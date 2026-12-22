import Mathlib

set_option linter.deprecated false
set_option linter.unusedVariables false

open Finset

namespace E612

/-! ## The layered graph -/

/-- Vertices: pairs (layer `i < L`, index `j < S i`). -/
abbrev Vx (L : ℕ) (S : ℕ → ℕ) := Σ i : Fin L, Fin (S i)

/-- Two vertices are adjacent when they lie in consecutive layers, or in the same layer `i`
and their indices are different modulo `g i`. -/
def LG (L : ℕ) (S g : ℕ → ℕ) : SimpleGraph (Vx L S) where
  Adj u v := (u.1.val = v.1.val ∧ u.2.val % g u.1 ≠ v.2.val % g v.1) ∨
    u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val
  symm := ⟨by
    rintro u v (⟨h1, h2⟩ | h | h)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by rintro u (⟨_, h⟩ | h | h) <;> first | exact h rfl | omega⟩

instance (L : ℕ) (S g : ℕ → ℕ) : DecidableRel (LG L S g).Adj := fun u v => by
  unfold LG; infer_instance

theorem card_Vx (L : ℕ) (S : ℕ → ℕ) : Fintype.card (Vx L S) = ∑ i ∈ range L, S i := by
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]; simp

/-- number of neighbours of `(i,j)` in layer `i'` -/
def nb (S g : ℕ → ℕ) (i j i' : ℕ) : ℕ :=
  ((range (S i')).filter (fun j' => (i = i' ∧ j % g i ≠ j' % g i') ∨ i + 1 = i' ∨ i' + 1 = i)).card

theorem degree_eq (L : ℕ) (S g : ℕ → ℕ) (u : Vx L S) :
    (LG L S g).degree u = ∑ i' ∈ range L, nb S g u.1 u.2 i' := by
  rw [← Fin.sum_univ_eq_sum_range]
  have h : (LG L S g).neighborFinset u = (univ : Finset (Fin L)).sigma (fun i' =>
      (univ : Finset (Fin (S i'))).filter (fun j' =>
        (u.1.val = i'.val ∧ u.2.val % g u.1 ≠ j'.val % g i') ∨
          u.1.val + 1 = i'.val ∨ i'.val + 1 = u.1.val)) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, mem_sigma, mem_univ, true_and, mem_filter]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_sigma]
  refine sum_congr rfl fun i' _ => ?_
  unfold nb
  rw [card_filter, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun j' => if (u.1.val = i'.val ∧ u.2.val % g u.1 ≠ j' % g i') ∨
          u.1.val + 1 = i'.val ∨ i'.val + 1 = u.1.val then 1 else 0) (S i')

/-- a residue class modulo `g` in `{0,…,s-1}` has at most `Q` elements when `s ≤ g Q` -/
theorem class_card (s g Q c : ℕ) (hg : 0 < g) (h : s ≤ g * Q) :
    ((range s).filter (fun x => x % g = c)).card ≤ Q := by
  have := card_le_card_of_injOn (s := (range s).filter (fun x => x % g = c)) (t := range Q)
    (fun x => x / g) (by
      intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx
      simp only [coe_range, Set.mem_Iio]
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx.1 h)) (by
      intro x hx y hy hxy
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
      simp only at hxy
      rw [← Nat.div_add_mod x g, ← Nat.div_add_mod y g, hxy, hx.2, hy.2])
  simpa using this

theorem nb_same (S g Q : ℕ → ℕ) (i j : ℕ) (hg : 0 < g i) (h : S i ≤ g i * Q i) :
    S i ≤ nb S g i j i + Q i := by
  have h1 := class_card (S i) (g i) (Q i) (j % g i) hg h
  have h2 : range (S i) ⊆
      ((range (S i)).filter (fun j' => (i = i ∧ j % g i ≠ j' % g i) ∨ i + 1 = i ∨ i + 1 = i)) ∪
      ((range (S i)).filter (fun x => x % g i = j % g i)) := by
    intro x hx
    simp only [mem_union, mem_filter]
    by_cases hc : x % g i = j % g i
    · exact Or.inr ⟨hx, hc⟩
    · exact Or.inl ⟨hx, Or.inl (by simpa using fun h => hc h.symm)⟩
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  rw [card_range] at h3
  unfold nb
  omega

theorem nb_adj (S g : ℕ → ℕ) (i j i' : ℕ) (h : i + 1 = i' ∨ i' + 1 = i) :
    nb S g i j i' = S i' := by
  unfold nb
  rw [filter_true_of_mem (fun x _ => Or.inr h), card_range]

theorem nb_far (S g : ℕ → ℕ) (i j i' : ℕ) (h0 : i ≠ i') (h1 : i + 1 ≠ i') (h2 : i' + 1 ≠ i) :
    nb S g i j i' = 0 := by
  unfold nb
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro x _ (⟨h, _⟩ | h | h)
  · exact h0 h
  · exact h1 h
  · exact h2 h

theorem deg_lower (L : ℕ) (S g Q : ℕ → ℕ) (d : ℕ) (hL : 2 ≤ L)
    (hg : ∀ i, 0 < g i) (hQ : ∀ i, i < L → S i ≤ g i * Q i)
    (c0 : d + Q 0 ≤ S 0 + S 1)
    (cm : ∀ i, i + 2 < L → d + Q (i + 1) ≤ S i + S (i + 1) + S (i + 2))
    (cl : d + Q (L - 1) ≤ S (L - 2) + S (L - 1)) (u : Vx L S) :
    d ≤ (LG L S g).degree u := by
  rw [degree_eq]
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := u
  simp only
  have hs := nb_same S g Q i j (hg i) (hQ i hi)
  by_cases h0 : i = 0
  · subst h0
    have hsub : ({0, 1} : Finset ℕ) ⊆ range L := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
    have h := sum_le_sum_of_subset (f := nb S g 0 j) hsub
    rw [sum_pair (by omega), nb_adj S g 0 j 1 (Or.inl rfl)] at h
    omega
  · by_cases h1 : i + 1 = L
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hsub : ({i, i + 1} : Finset ℕ) ⊆ range L := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
      have h := sum_le_sum_of_subset (f := nb S g (i + 1) j) hsub
      rw [sum_pair (by omega), nb_adj S g (i + 1) j i (Or.inr rfl)] at h
      have e1 : L - 1 = i + 1 := by omega
      have e2 : L - 2 = i := by omega
      rw [e1, e2] at cl
      omega
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hsub : ({i, i + 1, i + 2} : Finset ℕ) ⊆ range L := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
      have h := sum_le_sum_of_subset (f := nb S g (i + 1) j) hsub
      rw [sum_insert (by simp), sum_pair (by omega), nb_adj S g (i + 1) j i (Or.inr rfl),
        nb_adj S g (i + 1) j (i + 2) (Or.inl rfl)] at h
      have := cm i (by omega)
      omega

theorem deg_first (L : ℕ) (S g : ℕ → ℕ) (s : ℕ) (hL : 2 ≤ L) (hg : g 0 = 2) (hS : S 0 = 2 * s)
    (h0 : 0 < L) (h1 : 0 < S 0) :
    (LG L S g).degree ⟨⟨0, h0⟩, ⟨0, h1⟩⟩ ≤ s + S 1 := by
  rw [degree_eq]
  simp only
  have hsub : ({0, 1} : Finset ℕ) ⊆ range L := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
  rw [← sum_subset hsub (fun x _ hx => by
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact nb_far S g 0 0 x (by omega) (by omega) (by omega)), sum_pair (by omega),
    nb_adj S g 0 0 1 (Or.inl rfl)]
  have : nb S g 0 0 0 ≤ s := by
    unfold nb
    refine (card_le_card (t := (range (S 0)).filter (fun x => x % 2 = 1)) ?_).trans
      (class_card (S 0) 2 s 1 (by norm_num) hS.le)
    intro x hx
    simp only [mem_filter, hg] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rcases hx.2 with ⟨_, h⟩ | h | h <;> omega
  omega

theorem cliqueFree (L : ℕ) (S g : ℕ → ℕ) (k : ℕ) (hg : ∀ i, 0 < g i)
    (hk : ∀ i, i < L → g i + g (i + 1) ≤ k) : (LG L S g).CliqueFree (k + 1) := by
  intro t ht
  have hne : t.Nonempty := by rw [← card_pos, ht.card_eq]; omega
  obtain ⟨u, hu, hmin⟩ := exists_min_image t (fun v => v.1.val) hne
  have hlay : ∀ v ∈ t, v.1.val = u.1.val ∨ v.1.val = u.1.val + 1 := by
    intro v hv
    by_cases huv : u = v
    · left; rw [huv]
    · have hm := hmin v hv
      rcases ht.isClique (mem_coe.2 hu) (mem_coe.2 hv) huv with ⟨h, _⟩ | h | h <;> omega
  have hc := card_le_card_of_injOn (s := t) (t := range (g u.1 + g (u.1 + 1)))
    (fun v => if v.1.val = u.1.val then v.2.val % g u.1 else g u.1 + v.2.val % g (u.1 + 1))
    (by
      intro v _
      simp only [coe_range, Set.mem_Iio]
      have h1 := Nat.mod_lt v.2.val (hg u.1)
      have h2 := Nat.mod_lt v.2.val (hg (u.1 + 1))
      split_ifs <;> omega)
    (by
      intro v hv w hw hvw
      by_contra hne
      have hadj := ht.isClique hv hw hne
      have h1 := Nat.mod_lt v.2.val (hg u.1)
      have h2 := Nat.mod_lt w.2.val (hg u.1)
      have h3 := hlay v (mem_coe.1 hv)
      have h4 := hlay w (mem_coe.1 hw)
      simp only at hvw
      by_cases hv0 : v.1.val = u.1.val
      · by_cases hw0 : w.1.val = u.1.val
        · rw [if_pos hv0, if_pos hw0] at hvw
          rcases hadj with ⟨_, h⟩ | h | h
          · rw [congrArg g hv0, congrArg g hw0] at h; exact h hvw
          · omega
          · omega
        · rw [if_pos hv0, if_neg hw0] at hvw; omega
      · by_cases hw0 : w.1.val = u.1.val
        · rw [if_neg hv0, if_pos hw0] at hvw; omega
        · rw [if_neg hv0, if_neg hw0] at hvw
          have hv1 : v.1.val = u.1.val + 1 := by omega
          have hw1 : w.1.val = u.1.val + 1 := by omega
          rcases hadj with ⟨_, h⟩ | h | h
          · rw [congrArg g hv1, congrArg g hw1] at h; exact h (by omega)
          · omega
          · omega)
  rw [ht.card_eq, card_range] at hc
  have := hk u.1.val u.1.isLt
  omega

theorem connected (L : ℕ) (S g : ℕ → ℕ) (hL : 2 ≤ L) (hS : ∀ i, i < L → 0 < S i) :
    (LG L S g).Connected := by
  let root : Vx L S := ⟨⟨0, by omega⟩, ⟨0, hS 0 (by omega)⟩⟩
  have key : ∀ n, ∀ u : Vx L S, u.1.val = n → (LG L S g).Reachable root u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      let w : Vx L S := ⟨⟨1, by omega⟩, ⟨0, hS 1 (by omega)⟩⟩
      have a1 : (LG L S g).Adj root w := Or.inr (Or.inl rfl)
      have a2 : (LG L S g).Adj w u := Or.inr (Or.inr (by rw [hu]))
      exact a1.reachable.trans a2.reachable
    | succ n ih =>
      intro u hu
      have hn : n < L := by have := u.1.isLt; omega
      let w : Vx L S := ⟨⟨n, hn⟩, ⟨0, hS n hn⟩⟩
      have a2 : (LG L S g).Adj w u := Or.inr (Or.inl (by rw [hu]))
      exact (ih w rfl).trans a2.reachable
  have : Nonempty (Vx L S) := ⟨root⟩
  exact SimpleGraph.Connected.mk fun u v => (key _ u rfl).symm.trans (key _ v rfl)

theorem walk_len (L : ℕ) (S g : ℕ → ℕ) {u v : Vx L S} (p : (LG L S g).Walk u v) :
    v.1.val ≤ u.1.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases h with ⟨h, _⟩ | h | h <;> omega

theorem diam_lower (L : ℕ) (S g : ℕ → ℕ) (hL : 2 ≤ L) (hS : ∀ i, i < L → 0 < S i) :
    L - 1 ≤ (LG L S g).diam := by
  have hc := connected L S g hL hS
  let u : Vx L S := ⟨⟨0, by omega⟩, ⟨0, hS 0 (by omega)⟩⟩
  let v : Vx L S := ⟨⟨L - 1, by omega⟩, ⟨0, hS (L - 1) (by omega)⟩⟩
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  have h1 := walk_len L S g p
  have : Nonempty (Vx L S) := ⟨u⟩
  have h2 := SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hc) (u := u) (v := v)
  have e1 : u.1.val = 0 := rfl
  have e2 : v.1.val = L - 1 := rfl
  omega

/-! ## Periodic blocks -/

/-- `A` (layer sizes), `G` (numbers of classes), `Q` (bounds for class sizes) are `p`-periodic
and satisfy the local conditions for degree `d`, with at most `k` classes in two
consecutive layers. -/
structure Good (k p d : ℕ) (A G Q : ℕ → ℕ) : Prop where
  posG : ∀ i, 0 < G i
  posA : ∀ i, 0 < A i
  cls : ∀ i, A i ≤ G i * Q i
  qle : ∀ i, Q i ≤ A i
  clq : ∀ i, G i + G (i + 1) ≤ k
  deg : ∀ i, d + Q (i + 1) ≤ A i + A (i + 1) + A (i + 2)
  a0 : A 0 < d
  a1 : Q 0 + A 0 ≤ d + A 1
  g0 : 2 + G 0 ≤ k
  g1 : ∀ m, G (m * p + (p - 1)) + 2 ≤ k

/-- sizes of the capped sequence `cap, m blocks, cap` -/
def capS (d n : ℕ) (A : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 2 * (d - A 0) else if i ≤ n then A (i - 1) else 2 * d
def capG (n : ℕ) (G : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i ≤ n then G (i - 1) else if i = n + 1 then 2 else 1
def capQ (d n : ℕ) (A Q : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then d - A 0 else if i ≤ n then Q (i - 1) else d

theorem capped (k p d : ℕ) (A G Q : ℕ → ℕ) (h : Good k p d A G Q) (hp : 2 ≤ p) (m : ℕ)
    (hm : 1 ≤ m) : ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.CliqueFree (k + 1) ∧ H.minDegree = d ∧ m * p + 1 ≤ H.diam ∧
      Fintype.card V ≤ (∑ i ∈ range (m * p), A i) + 4 * d := by
  have hn : 2 ≤ m * p := le_trans hp (Nat.le_mul_of_pos_left p hm)
  have hlast : G (m * p - 1) + 2 ≤ k := by
    have := h.g1 (m - 1)
    have e : (m - 1) * p + (p - 1) = m * p - 1 := by
      obtain ⟨m, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul]; omega
    rwa [e] at this
  generalize hN : m * p = n at *
  have hk := h.g0
  have hG0 := h.posG 0
  have ha0 := h.a0
  have ha1 := h.a1
  have hSpos : ∀ i, i < n + 2 → 0 < capS d n A i := by
    intro i _
    unfold capS
    split_ifs
    · omega
    · exact h.posA _
    · omega
  have hGpos : ∀ i, 0 < capG n G i := by
    intro i
    unfold capG
    split_ifs
    · omega
    · exact h.posG _
    · omega
    · omega
  have hcls : ∀ i, i < n + 2 → capS d n A i ≤ capG n G i * capQ d n A Q i := by
    intro i hi
    unfold capS capG capQ
    split_ifs
    · omega
    · exact h.cls _
    · omega
    · omega
  have hclq : ∀ i, i < n + 2 → capG n G i + capG n G (i + 1) ≤ k := by
    intro i hi
    unfold capG
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]; exact h.g0
    · by_cases h1 : i + 1 ≤ n
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos h1]
        have := h.clq (i - 1)
        rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this
      · by_cases h2 : i = n
        · subst h2
          rw [if_neg (by omega), if_pos le_rfl, if_neg (by omega), if_neg h1, if_pos rfl]
          exact hlast
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]
          omega
  have hlow : ∀ u, d ≤ (LG (n + 2) (capS d n A) (capG n G)).degree u := by
    refine deg_lower (n + 2) _ _ (capQ d n A Q) d (by omega) hGpos hcls ?_ ?_ ?_
    · have e : capS d n A 1 = A 0 := by
        unfold capS; rw [if_neg (by omega), if_pos (by omega)]
      have e0 : capS d n A 0 = 2 * (d - A 0) := by simp [capS]
      have e1 : capQ d n A Q 0 = d - A 0 := by simp [capQ]
      rw [e, e0, e1]
      omega
    · intro i hi
      simp only [capS, capQ]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [if_neg (by omega), if_pos (by omega), if_pos rfl, if_neg (by omega),
          if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        have e1 : 0 + 1 - 1 = 0 := rfl
        have e2 : 0 + 2 - 1 = 1 := rfl
        rw [e1, e2]; omega
      · have hd := h.deg (i - 1)
        rw [show i - 1 + 1 = i + 1 - 1 by omega, show i - 1 + 2 = i + 2 - 1 by omega] at hd
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
          if_neg (by omega), if_pos (by omega), if_neg (by omega)]
        by_cases h2 : i + 2 ≤ n
        · rw [if_pos h2]; exact hd
        · rw [if_neg h2]
          -- the layer before the last cap
          have hq : Q (i + 1 - 1) ≤ A (i + 1 - 1) + d := by
            have := h.qle (i + 1 - 1)
            omega
          omega
    · simp only [capS, capQ]
      rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos le_rfl,
        if_neg (by omega), if_neg (by omega)]
      omega
  have : Nonempty (Vx (n + 2) (capS d n A)) := ⟨⟨⟨0, by omega⟩, ⟨0, hSpos 0 (by omega)⟩⟩⟩
  refine ⟨Vx (n + 2) (capS d n A), inferInstance, LG (n + 2) (capS d n A) (capG n G),
    inferInstance, connected _ _ _ (by omega) hSpos, cliqueFree _ _ _ k hGpos hclq, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree _ _ hlow)
    refine (SimpleGraph.minDegree_le_degree _ ⟨⟨0, by omega⟩, ⟨0, hSpos 0 (by omega)⟩⟩).trans ?_
    refine (deg_first (n + 2) (capS d n A) (capG n G) (d - A 0) (by omega) (by simp [capG])
      (by simp [capS]) (by omega) (hSpos 0 (by omega))).trans ?_
    simp only [capS]
    rw [if_neg (by omega), if_pos (by omega), Nat.sub_self]
    omega
  · have := diam_lower (n + 2) (capS d n A) (capG n G) (by omega) hSpos
    omega
  · rw [card_Vx, sum_range_succ, sum_range_succ']
    have e0 : capS d n A 0 = 2 * (d - A 0) := by simp [capS]
    have e1 : capS d n A (n + 1) = 2 * d := by simp [capS]
    have e2 : ∑ i ∈ range n, capS d n A (i + 1) = ∑ i ∈ range n, A i := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [capS]
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
    rw [e0, e1, e2]
    omega

/-! ## The conjecture -/

/-- Part (i) of the conjecture of Erdős, Pach, Pollack and Tuza for the fixed values `r`, `d`
(`K_{2r}`-free graphs of minimum degree `d`), with an additive constant that may depend on both. -/
def EvenConjAt (r d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
    H.Connected → H.CliqueFree (2 * r) → H.minDegree = d →
      (H.diam : ℝ) ≤ 2 * (r - 1) * (3 * r + 2) / (2 * r ^ 2 - 1) * (Fintype.card V / d) + C

theorem sum_blocks (A : ℕ → ℕ) (p : ℕ) (hA : ∀ i, A (i + p) = A i) (m : ℕ) :
    ∑ i ∈ range (m * p), A i = m * ∑ i ∈ range p, A i := by
  have hA' : ∀ m i, A (m * p + i) = A i := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [← ih i, ← hA (m * p + i)]; congr 1; ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
    congr 1
    exact sum_congr rfl fun i _ => hA' m i

theorem refute (r p t : ℕ) (hr : 2 ≤ r) (ht : 0 < t) (hp : 2 ≤ p) (A G Q : ℕ → ℕ)
    (hper : ∀ i, A (i + p) = A i)
    (h : Good (2 * r - 1) p (t * ((r - 1) * (3 * r + 2))) A G Q)
    (hsum : 2 * (∑ i ∈ range p, A i) + 1 ≤ (2 * r ^ 2 - 1) * p * t) :
    ¬ EvenConjAt r (t * ((r - 1) * (3 * r + 2))) := by
  rintro ⟨C, hC⟩
  set d := t * ((r - 1) * (3 * r + 2)) with hd
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 * r ^ 2 - 1 := ⟨_, rfl⟩
  have hr2 : 1 ≤ 2 * r ^ 2 := by nlinarith
  have hMr : (M : ℝ) = 2 * (r : ℝ) ^ 2 - 1 := by rw [hM, Nat.cast_sub hr2]; push_cast; ring
  have hMpos : (0 : ℝ) < M := by
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    rw [hMr]; nlinarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hdr : (d : ℝ) = t * ((r - 1) * (3 * r + 2)) := by
    rw [hd]; push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; ring
  have hd0 : (0 : ℝ) < ((r : ℝ) - 1) * (3 * r + 2) := by
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    apply mul_pos <;> linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * (d : ℝ) + |C| * (M * t))
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exfalso
      have : (0 : ℝ) ≤ 8 * (d : ℝ) + |C| * (M * t) := by positivity
      simp at hm; linarith
    · exact h0
  obtain ⟨V, iV, H, iH, hcon, hcl, hmin, hdiam, hcard⟩ := capped _ p d A G Q h hp m hm1
  have hcl' : H.CliqueFree (2 * r) := by
    have e : 2 * r - 1 + 1 = 2 * r := by omega
    rwa [e] at hcl
  have hb := hC V H hcon hcl' hmin
  rw [sum_blocks A p hper m] at hcard
  have hcard' : (Fintype.card V : ℝ) ≤ m * (∑ i ∈ range p, A i : ℕ) + 4 * d := by
    exact_mod_cast hcard
  have hsum' : 2 * ((∑ i ∈ range p, A i : ℕ) : ℝ) + 1 ≤ M * p * t := by
    rw [hM]; exact_mod_cast hsum
  have hdiam' : (m : ℝ) * p + 1 ≤ H.diam := by exact_mod_cast hdiam
  have e1 : 2 * ((r : ℝ) - 1) * (3 * r + 2) / (2 * r ^ 2 - 1) * (Fintype.card V / d)
      = 2 * Fintype.card V / (M * t) := by
    have hr1 : (r : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      exact ne_of_gt (by linarith)
    rw [← hMr, hdr]
    field_simp
  rw [e1] at hb
  have hMt : (0 : ℝ) < M * t := mul_pos hMpos htpos
  have h5 : (m : ℝ) * p + 1 ≤ 2 * Fintype.card V / (M * t) + C := hdiam'.trans hb
  have h6 : ((m : ℝ) * p + 1) * (M * t) ≤ 2 * Fintype.card V + C * (M * t) := by
    have := mul_le_mul_of_nonneg_right h5 hMt.le
    rwa [add_mul (2 * (Fintype.card V : ℝ) / (M * t)), div_mul_cancel₀ _ hMt.ne'] at this
  have h7 : C * (M * t) ≤ |C| * (M * t) := mul_le_mul_of_nonneg_right (le_abs_self C) hMt.le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h8 := mul_le_mul_of_nonneg_left hsum' hm0
  nlinarith

/-! ## Certificates -/

/-- the `p`-periodic sequence given by a list -/
def per (p : ℕ) (l : List ℕ) (i : ℕ) : ℕ := l.getD (i % p) 0

theorem per_add (p : ℕ) (l : List ℕ) (i j : ℕ) : per p l (i % p + j) = per p l (i + j) := by
  unfold per; rw [Nat.mod_add_mod]

/-- finite check for one row of a table -/
def Row (k p d : ℕ) (G A Q : List ℕ) : Prop :=
  (∀ i < p, 0 < per p G i ∧ 0 < per p A i ∧ per p A i ≤ per p G i * per p Q i ∧
    per p Q i ≤ per p A i ∧
    per p G i + per p G (i + 1) ≤ k ∧
    d + per p Q (i + 1) ≤ per p A i + per p A (i + 1) + per p A (i + 2)) ∧
  per p A 0 < d ∧ per p Q 0 + per p A 0 ≤ d + per p A 1 ∧ 2 + per p G 0 ≤ k ∧
  per p G (p - 1) + 2 ≤ k

instance (k p d : ℕ) (G A Q : List ℕ) : Decidable (Row k p d G A Q) := by
  unfold Row; infer_instance

/-- rows are additive: `c` times a row for degree `d₁` plus a row for degree `d₂` -/
theorem Row.good {k p d₁ d₂ : ℕ} {G A₁ Q₁ A₂ Q₂ : List ℕ} (hp : 2 ≤ p) (c : ℕ)
    (h1 : Row k p d₁ G A₁ Q₁) (h2 : Row k p d₂ G A₂ Q₂) :
    Good k p (c * d₁ + d₂) (fun i => c * per p A₁ i + per p A₂ i) (per p G)
      (fun i => c * per p Q₁ i + per p Q₂ i) := by
  have hp0 : 0 < p := by omega
  have ext : ∀ {d : ℕ} {A Q : List ℕ}, Row k p d G A Q → ∀ i, 0 < per p G i ∧ 0 < per p A i ∧
      per p A i ≤ per p G i * per p Q i ∧ per p Q i ≤ per p A i ∧
      per p G i + per p G (i + 1) ≤ k ∧
      d + per p Q (i + 1) ≤ per p A i + per p A (i + 1) + per p A (i + 2) := by
    intro d A Q h i
    have := h.1 (i % p) (Nat.mod_lt i hp0)
    have e : ∀ l, per p l (i % p) = per p l i := fun l => per_add p l i 0
    simpa only [per_add, e] using this
  have e1 := ext h1
  have e2 := ext h2
  obtain ⟨-, a1, b1, -, -⟩ := h1
  obtain ⟨-, a2, b2, g2, l2⟩ := h2
  refine ⟨fun i => (e2 i).1, fun i => Nat.add_pos_right _ (e2 i).2.1, fun i => ?_, fun i => ?_,
    fun i => (e2 i).2.2.2.2.1, fun i => ?_, ?_, ?_, g2, fun m => ?_⟩
  · have x := Nat.mul_le_mul_left c (e1 i).2.2.1
    have y := (e2 i).2.2.1
    calc c * per p A₁ i + per p A₂ i ≤ c * (per p G i * per p Q₁ i) + per p G i * per p Q₂ i :=
          Nat.add_le_add x y
      _ = _ := by ring
  · exact Nat.add_le_add (Nat.mul_le_mul_left c (e1 i).2.2.2.1) (e2 i).2.2.2.1
  · have x := Nat.mul_le_mul_left c (e1 i).2.2.2.2.2
    have y := (e2 i).2.2.2.2.2
    simp only [Nat.mul_add] at x
    omega
  · have x := Nat.mul_le_mul_left c a1.le
    omega
  · have x := Nat.mul_le_mul_left c b1
    simp only [Nat.mul_add] at x
    omega
  · have : per p G (m * p + (p - 1)) = per p G (p - 1) := by
      unfold per; rw [Nat.mul_comm m p, Nat.mul_add_mod]
    rw [this]; exact l2

theorem finish (r p t₁ t₂ : ℕ) (hr : 2 ≤ r) (ht : 0 < t₂) (hp : 2 ≤ p) {G A₁ Q₁ A₂ Q₂ : List ℕ}
    (h1 : Row (2 * r - 1) p (t₁ * ((r - 1) * (3 * r + 2))) G A₁ Q₁)
    (h2 : Row (2 * r - 1) p (t₂ * ((r - 1) * (3 * r + 2))) G A₂ Q₂)
    (s1 : 2 * (∑ i ∈ range p, per p A₁ i) ≤ (2 * r ^ 2 - 1) * p * t₁)
    (s2 : 2 * (∑ i ∈ range p, per p A₂ i) + 1 ≤ (2 * r ^ 2 - 1) * p * t₂) (c : ℕ) :
    ¬ EvenConjAt r ((c * t₁ + t₂) * ((r - 1) * (3 * r + 2))) := by
  have hg := Row.good hp c h1 h2
  have e : c * (t₁ * ((r - 1) * (3 * r + 2))) + t₂ * ((r - 1) * (3 * r + 2))
      = (c * t₁ + t₂) * ((r - 1) * (3 * r + 2)) := by ring
  rw [e] at hg
  refine refute r p (c * t₁ + t₂) hr (by omega) hp _ _ _ (fun i => ?_) hg ?_
  · simp only [per, Nat.add_mod_right]
  · rw [sum_add_distrib, ← mul_sum]
    have x := Nat.mul_le_mul_left c s1
    have e2 : (2 * r ^ 2 - 1) * p * (c * t₁ + t₂)
        = c * ((2 * r ^ 2 - 1) * p * t₁) + (2 * r ^ 2 - 1) * p * t₂ := by ring
    rw [e2]
    have e3 : c * (2 * ∑ i ∈ range p, per p A₁ i) = 2 * (c * ∑ i ∈ range p, per p A₁ i) := by ring
    omega

/-! ### r = 2, period 7 -/
def r2G : List ℕ :=
  [1, 2, 1, 1, 1, 2, 1]
def r2A3 : List ℕ :=
  [1, 23, 12, 1, 12, 23, 1]
def r2Q3 : List ℕ :=
  [1, 12, 12, 1, 12, 12, 1]
theorem r2_3 : Row (2 * 2 - 1) 7 (3 * ((2 - 1) * (3 * 2 + 2))) r2G r2A3 r2Q3 := by
  decide +kernel
theorem r2_s3 : 2 * (∑ i ∈ range 7, per 7 r2A3 i) + 1 ≤ (2 * 2 ^ 2 - 1) * 7 * 3 := by
  decide +kernel
def r2A4 : List ℕ :=
  [1, 31, 16, 1, 16, 31, 1]
def r2Q4 : List ℕ :=
  [1, 16, 16, 1, 16, 16, 1]
theorem r2_4 : Row (2 * 2 - 1) 7 (4 * ((2 - 1) * (3 * 2 + 2))) r2G r2A4 r2Q4 := by
  decide +kernel
theorem r2_s4 : 2 * (∑ i ∈ range 7, per 7 r2A4 i) + 1 ≤ (2 * 2 ^ 2 - 1) * 7 * 4 := by
  decide +kernel
def r2A5 : List ℕ :=
  [1, 39, 20, 1, 20, 39, 1]
def r2Q5 : List ℕ :=
  [1, 20, 20, 1, 20, 20, 1]
theorem r2_5 : Row (2 * 2 - 1) 7 (5 * ((2 - 1) * (3 * 2 + 2))) r2G r2A5 r2Q5 := by
  decide +kernel
theorem r2_s5 : 2 * (∑ i ∈ range 7, per 7 r2A5 i) + 1 ≤ (2 * 2 ^ 2 - 1) * 7 * 5 := by
  decide +kernel

/-! ### r = 3, period 23 -/
def r3G : List ℕ :=
  [2, 3, 2, 2, 3, 2, 2, 3, 2, 3, 2, 3, 2, 2, 3, 2, 2, 3, 2, 3, 2, 3, 2]
def r3A3 : List ℕ :=
  [22, 51, 10, 10, 51, 22, 4, 42, 34, 7, 28, 45, 8, 17, 50, 16, 8, 46, 28, 7, 34, 42, 4]
def r3Q3 : List ℕ :=
  [11, 17, 5, 5, 17, 11, 2, 14, 17, 3, 14, 15, 4, 9, 17, 8, 4, 16, 14, 3, 17, 14, 2]
theorem r3_3 : Row (2 * 3 - 1) 23 (3 * ((3 - 1) * (3 * 3 + 2))) r3G r3A3 r3Q3 := by
  decide +kernel
theorem r3_s3 : 2 * (∑ i ∈ range 23, per 23 r3A3 i) + 1 ≤ (2 * 3 ^ 2 - 1) * 23 * 3 := by
  decide +kernel
def r3A4 : List ℕ :=
  [28, 69, 14, 12, 69, 30, 4, 56, 47, 9, 35, 62, 12, 20, 66, 24, 10, 60, 38, 9, 44, 57, 6]
def r3Q4 : List ℕ :=
  [14, 23, 7, 6, 23, 15, 2, 19, 24, 3, 18, 21, 6, 10, 22, 12, 5, 20, 19, 3, 22, 19, 3]
theorem r3_4 : Row (2 * 3 - 1) 23 (4 * ((3 - 1) * (3 * 3 + 2))) r3G r3A4 r3Q4 := by
  decide +kernel
theorem r3_s4 : 2 * (∑ i ∈ range 23, per 23 r3A4 i) + 1 ≤ (2 * 3 ^ 2 - 1) * 23 * 4 := by
  decide +kernel
def r3A5 : List ℕ :=
  [36, 84, 18, 17, 84, 37, 8, 69, 56, 13, 46, 75, 14, 28, 82, 28, 14, 75, 46, 12, 56, 70, 8]
def r3Q5 : List ℕ :=
  [18, 28, 9, 9, 28, 19, 4, 23, 28, 5, 23, 25, 7, 14, 28, 14, 7, 25, 23, 4, 28, 24, 4]
theorem r3_5 : Row (2 * 3 - 1) 23 (5 * ((3 - 1) * (3 * 3 + 2))) r3G r3A5 r3Q5 := by
  decide +kernel
theorem r3_s5 : 2 * (∑ i ∈ range 23, per 23 r3A5 i) + 1 ≤ (2 * 3 ^ 2 - 1) * 23 * 5 := by
  decide +kernel

/-! ### r = 4, period 29 -/
def r4sG : List ℕ :=
  [3, 4, 3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4, 3]
def r4sA3 : List ℕ :=
  [56, 86, 6, 36, 96, 18, 18, 96, 36, 6, 86, 56, 3, 68, 72, 12, 45, 84, 18, 30, 88, 30, 18, 84,
   45, 12, 72, 68, 3]
def r4sQ3 : List ℕ :=
  [19, 22, 2, 12, 24, 6, 6, 24, 12, 2, 22, 19, 1, 17, 24, 3, 15, 21, 6, 10, 22, 10, 6, 21, 15,
   3, 24, 17, 1]
theorem r4s_3 : Row (2 * 4 - 1) 29 (3 * ((4 - 1) * (3 * 4 + 2))) r4sG r4sA3 r4sQ3 := by
  decide +kernel
theorem r4s_s3 : 2 * (∑ i ∈ range 29, per 29 r4sA3 i) + 1 ≤ (2 * 4 ^ 2 - 1) * 29 * 3 := by
  decide +kernel

/-! ### r = 4, period 45 -/
def r4G : List ℕ :=
  [3, 4, 3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4, 3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4,
   3, 3, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 4, 3]
def r4A4 : List ℕ :=
  [74, 115, 8, 48, 128, 24, 24, 128, 48, 8, 115, 75, 3, 91, 98, 12, 61, 116, 20, 39, 122, 38,
   21, 116, 60, 12, 100, 81, 14, 78, 102, 14, 57, 116, 24, 36, 120, 42, 21, 112, 63, 14, 95, 92,
   4]
def r4Q4 : List ℕ :=
  [25, 29, 3, 16, 32, 8, 8, 32, 16, 3, 29, 25, 1, 23, 33, 3, 21, 29, 7, 13, 31, 13, 7, 29, 20,
   4, 25, 27, 4, 26, 26, 5, 19, 29, 8, 12, 30, 14, 7, 28, 21, 4, 32, 23, 2]
theorem r4_4 : Row (2 * 4 - 1) 45 (4 * ((4 - 1) * (3 * 4 + 2))) r4G r4A4 r4Q4 := by
  decide +kernel
theorem r4_s4 : 2 * (∑ i ∈ range 45, per 45 r4A4 i) + 1 ≤ (2 * 4 ^ 2 - 1) * 45 * 4 := by
  decide +kernel
def r4A5 : List ℕ :=
  [93, 144, 10, 60, 160, 30, 30, 161, 60, 9, 144, 93, 4, 115, 120, 15, 79, 143, 24, 51, 152, 45,
   28, 147, 72, 15, 128, 99, 16, 99, 128, 15, 72, 147, 28, 45, 152, 51, 24, 143, 79, 15, 120,
   115, 4]
def r4Q5 : List ℕ :=
  [31, 36, 4, 20, 40, 10, 10, 41, 20, 3, 36, 31, 2, 29, 40, 4, 27, 36, 8, 17, 38, 15, 10, 37,
   24, 5, 32, 33, 4, 33, 32, 5, 24, 37, 10, 15, 38, 17, 8, 36, 27, 4, 40, 29, 2]
theorem r4_5 : Row (2 * 4 - 1) 45 (5 * ((4 - 1) * (3 * 4 + 2))) r4G r4A5 r4Q5 := by
  decide +kernel
theorem r4_s5 : 2 * (∑ i ∈ range 45, per 45 r4A5 i) + 1 ≤ (2 * 4 ^ 2 - 1) * 45 * 5 := by
  decide +kernel
def r4A6 : List ℕ :=
  [111, 172, 12, 72, 192, 36, 36, 192, 72, 12, 172, 111, 6, 137, 144, 19, 94, 171, 30, 61, 183,
   54, 33, 176, 87, 18, 155, 118, 19, 120, 153, 18, 87, 176, 33, 54, 183, 61, 30, 171, 94, 19,
   144, 137, 6]
def r4Q6 : List ℕ :=
  [37, 43, 4, 24, 48, 12, 12, 48, 24, 4, 43, 37, 2, 35, 48, 5, 32, 43, 10, 21, 46, 18, 11, 44,
   29, 6, 39, 40, 5, 40, 39, 6, 29, 44, 11, 18, 46, 21, 10, 43, 32, 5, 48, 35, 2]
theorem r4_6 : Row (2 * 4 - 1) 45 (6 * ((4 - 1) * (3 * 4 + 2))) r4G r4A6 r4Q6 := by
  decide +kernel
theorem r4_s6 : 2 * (∑ i ∈ range 45, per 45 r4A6 i) + 1 ≤ (2 * 4 ^ 2 - 1) * 45 * 6 := by
  decide +kernel
def r4A7 : List ℕ :=
  [130, 202, 13, 84, 225, 42, 41, 226, 84, 12, 202, 131, 5, 160, 169, 22, 109, 200, 35, 71, 212,
   64, 40, 204, 101, 23, 178, 138, 24, 138, 178, 23, 101, 204, 40, 64, 212, 71, 35, 200, 109,
   22, 169, 160, 6]
def r4Q7 : List ℕ :=
  [44, 51, 5, 28, 57, 14, 14, 57, 28, 4, 51, 44, 2, 40, 57, 6, 37, 50, 12, 24, 53, 22, 14, 51,
   34, 8, 45, 46, 6, 46, 45, 8, 34, 51, 14, 22, 53, 24, 12, 50, 37, 6, 57, 40, 2]
theorem r4_7 : Row (2 * 4 - 1) 45 (7 * ((4 - 1) * (3 * 4 + 2))) r4G r4A7 r4Q7 := by
  decide +kernel
theorem r4_s7 : 2 * (∑ i ∈ range 45, per 45 r4A7 i) + 1 ≤ (2 * 4 ^ 2 - 1) * 45 * 7 := by
  decide +kernel

/-! ### r = 5, period 22 -/
def r5sG : List ℕ :=
  [3, 2, 5, 4, 1, 4, 5, 2, 3, 6, 1, 3, 6, 3, 3, 6, 3, 3, 6, 3, 1, 6]
def r5sA3 : List ℕ :=
  [78, 2, 125, 102, 3, 102, 125, 2, 78, 150, 1, 54, 167, 11, 30, 173, 30, 11, 167, 54, 1, 150]
def r5sQ3 : List ℕ :=
  [26, 1, 25, 26, 3, 26, 25, 1, 26, 25, 1, 18, 28, 4, 10, 29, 10, 4, 28, 18, 1, 25]
theorem r5s_3 : Row (2 * 5 - 1) 22 (3 * ((5 - 1) * (3 * 5 + 2))) r5sG r5sA3 r5sQ3 := by
  decide +kernel
theorem r5s_s3 : 2 * (∑ i ∈ range 22, per 22 r5sA3 i) + 1 ≤ (2 * 5 ^ 2 - 1) * 22 * 3 := by
  decide +kernel

/-! ### r = 5, period 19 -/
def r5G : List ℕ :=
  [4, 5, 4, 4, 5, 4, 4, 5, 4, 4, 5, 4, 4, 5, 4, 5, 4, 5, 4]
def r5A4 : List ℕ :=
  [103, 183, 23, 72, 195, 44, 44, 195, 72, 23, 183, 103, 12, 160, 132, 13, 132, 160, 12]
def r5Q4 : List ℕ :=
  [26, 37, 6, 18, 39, 11, 11, 39, 18, 6, 37, 26, 3, 32, 33, 3, 33, 32, 3]
theorem r5_4 : Row (2 * 5 - 1) 19 (4 * ((5 - 1) * (3 * 5 + 2))) r5G r5A4 r5Q4 := by
  decide +kernel
theorem r5_s4 : 2 * (∑ i ∈ range 19, per 19 r5A4 i) + 1 ≤ (2 * 5 ^ 2 - 1) * 19 * 4 := by
  decide +kernel
def r5A5 : List ℕ :=
  [127, 221, 37, 92, 235, 60, 60, 235, 92, 36, 221, 128, 23, 195, 161, 25, 160, 195, 24]
def r5Q5 : List ℕ :=
  [32, 45, 10, 23, 47, 15, 15, 47, 23, 9, 45, 32, 6, 39, 41, 5, 40, 39, 6]
theorem r5_5 : Row (2 * 5 - 1) 19 (5 * ((5 - 1) * (3 * 5 + 2))) r5G r5A5 r5Q5 := by
  decide +kernel
theorem r5_s5 : 2 * (∑ i ∈ range 19, per 19 r5A5 i) + 1 ≤ (2 * 5 ^ 2 - 1) * 19 * 5 := by
  decide +kernel
def r5A6 : List ℕ :=
  [153, 265, 43, 111, 282, 72, 72, 282, 111, 43, 265, 153, 29, 234, 192, 30, 192, 234, 29]
def r5Q6 : List ℕ :=
  [39, 53, 11, 28, 57, 18, 18, 57, 28, 11, 53, 39, 8, 47, 48, 6, 48, 47, 8]
theorem r5_6 : Row (2 * 5 - 1) 19 (6 * ((5 - 1) * (3 * 5 + 2))) r5G r5A6 r5Q6 := by
  decide +kernel
theorem r5_s6 : 2 * (∑ i ∈ range 19, per 19 r5A6 i) + 1 ≤ (2 * 5 ^ 2 - 1) * 19 * 6 := by
  decide +kernel
def r5A7 : List ℕ :=
  [178, 311, 50, 128, 330, 84, 83, 330, 129, 50, 310, 178, 33, 274, 224, 34, 225, 274, 32]
def r5Q7 : List ℕ :=
  [45, 63, 13, 32, 66, 21, 21, 66, 33, 13, 62, 45, 9, 55, 56, 7, 57, 55, 8]
theorem r5_7 : Row (2 * 5 - 1) 19 (7 * ((5 - 1) * (3 * 5 + 2))) r5G r5A7 r5Q7 := by
  decide +kernel
theorem r5_s7 : 2 * (∑ i ∈ range 19, per 19 r5A7 i) + 1 ≤ (2 * 5 ^ 2 - 1) * 19 * 7 := by
  decide +kernel

/-! ### r = 6, period 28 -/
def r6G : List ℕ :=
  [3, 8, 2, 3, 8, 3, 3, 8, 3, 3, 8, 3, 2, 8, 3, 4, 7, 4, 4, 6, 5, 4, 5, 6, 4, 4, 7, 3]
def r6A3 : List ℕ :=
  [92, 236, 2, 63, 256, 13, 36, 263, 34, 15, 256, 61, 4, 237, 89, 4, 208, 118, 4, 179, 147, 4,
   150, 176, 4, 121, 206, 3]
def r6Q3 : List ℕ :=
  [31, 30, 1, 21, 32, 5, 12, 33, 12, 5, 32, 21, 2, 30, 30, 1, 30, 30, 1, 30, 30, 1, 30, 30, 1,
   31, 30, 1]
theorem r6_3 : Row (2 * 6 - 1) 28 (3 * ((6 - 1) * (3 * 6 + 2))) r6G r6A3 r6Q3 := by
  decide +kernel
theorem r6_s3 : 2 * (∑ i ∈ range 28, per 28 r6A3 i) + 1 ≤ (2 * 6 ^ 2 - 1) * 28 * 3 := by
  decide +kernel
def r6A4 : List ℕ :=
  [121, 316, 3, 83, 342, 18, 46, 352, 46, 18, 342, 83, 3, 316, 121, 4, 276, 160, 4, 237, 199, 4,
   198, 238, 4, 159, 277, 4]
def r6Q4 : List ℕ :=
  [41, 40, 2, 28, 43, 6, 16, 44, 16, 6, 43, 28, 2, 40, 41, 1, 40, 40, 1, 40, 40, 1, 40, 40, 1,
   40, 40, 2]
theorem r6_4 : Row (2 * 6 - 1) 28 (4 * ((6 - 1) * (3 * 6 + 2))) r6G r6A4 r6Q4 := by
  decide +kernel
theorem r6_s4 : 2 * (∑ i ∈ range 28, per 28 r6A4 i) + 1 ≤ (2 * 6 ^ 2 - 1) * 28 * 4 := by
  decide +kernel
def r6A5 : List ℕ :=
  [150, 398, 2, 101, 431, 22, 58, 440, 57, 22, 429, 103, 3, 396, 151, 4, 346, 200, 4, 297, 249,
   4, 248, 298, 4, 199, 348, 3]
def r6Q5 : List ℕ :=
  [50, 50, 1, 34, 54, 8, 20, 55, 19, 8, 54, 35, 2, 50, 51, 1, 50, 50, 1, 50, 50, 1, 50, 50, 1,
   50, 50, 1]
theorem r6_5 : Row (2 * 6 - 1) 28 (5 * ((6 - 1) * (3 * 6 + 2))) r6G r6A5 r6Q5 := by
  decide +kernel
theorem r6_s5 : 2 * (∑ i ∈ range 28, per 28 r6A5 i) + 1 ≤ (2 * 6 ^ 2 - 1) * 28 * 5 := by
  decide +kernel

theorem case_r2 (t : ℕ) (ht : 3 ≤ t) : ¬ EvenConjAt 2 (t * ((2 - 1) * (3 * 2 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 3 + 3 ∨ t = c * 3 + 4 ∨ t = c * 3 + 5 :=
    ⟨t / 3 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl
  · exact finish 2 7 3 3 (by norm_num) (by norm_num) (by norm_num) r2_3 r2_3
      (Nat.le_of_succ_le r2_s3) r2_s3 c
  · exact finish 2 7 3 4 (by norm_num) (by norm_num) (by norm_num) r2_3 r2_4
      (Nat.le_of_succ_le r2_s3) r2_s4 c
  · exact finish 2 7 3 5 (by norm_num) (by norm_num) (by norm_num) r2_3 r2_5
      (Nat.le_of_succ_le r2_s3) r2_s5 c

theorem case_r3 (t : ℕ) (ht : 3 ≤ t) : ¬ EvenConjAt 3 (t * ((3 - 1) * (3 * 3 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 3 + 3 ∨ t = c * 3 + 4 ∨ t = c * 3 + 5 :=
    ⟨t / 3 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl
  · exact finish 3 23 3 3 (by norm_num) (by norm_num) (by norm_num) r3_3 r3_3
      (Nat.le_of_succ_le r3_s3) r3_s3 c
  · exact finish 3 23 3 4 (by norm_num) (by norm_num) (by norm_num) r3_3 r3_4
      (Nat.le_of_succ_le r3_s3) r3_s4 c
  · exact finish 3 23 3 5 (by norm_num) (by norm_num) (by norm_num) r3_3 r3_5
      (Nat.le_of_succ_le r3_s3) r3_s5 c

theorem case_r4s : ¬ EvenConjAt 4 (3 * ((4 - 1) * (3 * 4 + 2))) := by
  simpa using finish 4 29 3 3 (by norm_num) (by norm_num) (by norm_num) r4s_3 r4s_3
    (Nat.le_of_succ_le r4s_s3) r4s_s3 0

theorem case_r4 (t : ℕ) (ht : 4 ≤ t) : ¬ EvenConjAt 4 (t * ((4 - 1) * (3 * 4 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 4 + 4 ∨ t = c * 4 + 5 ∨ t = c * 4 + 6 ∨ t = c * 4 + 7 :=
    ⟨t / 4 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl | rfl
  · exact finish 4 45 4 4 (by norm_num) (by norm_num) (by norm_num) r4_4 r4_4
      (Nat.le_of_succ_le r4_s4) r4_s4 c
  · exact finish 4 45 4 5 (by norm_num) (by norm_num) (by norm_num) r4_4 r4_5
      (Nat.le_of_succ_le r4_s4) r4_s5 c
  · exact finish 4 45 4 6 (by norm_num) (by norm_num) (by norm_num) r4_4 r4_6
      (Nat.le_of_succ_le r4_s4) r4_s6 c
  · exact finish 4 45 4 7 (by norm_num) (by norm_num) (by norm_num) r4_4 r4_7
      (Nat.le_of_succ_le r4_s4) r4_s7 c

theorem case_r5s : ¬ EvenConjAt 5 (3 * ((5 - 1) * (3 * 5 + 2))) := by
  simpa using finish 5 22 3 3 (by norm_num) (by norm_num) (by norm_num) r5s_3 r5s_3
    (Nat.le_of_succ_le r5s_s3) r5s_s3 0

theorem case_r5 (t : ℕ) (ht : 4 ≤ t) : ¬ EvenConjAt 5 (t * ((5 - 1) * (3 * 5 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 4 + 4 ∨ t = c * 4 + 5 ∨ t = c * 4 + 6 ∨ t = c * 4 + 7 :=
    ⟨t / 4 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl | rfl
  · exact finish 5 19 4 4 (by norm_num) (by norm_num) (by norm_num) r5_4 r5_4
      (Nat.le_of_succ_le r5_s4) r5_s4 c
  · exact finish 5 19 4 5 (by norm_num) (by norm_num) (by norm_num) r5_4 r5_5
      (Nat.le_of_succ_le r5_s4) r5_s5 c
  · exact finish 5 19 4 6 (by norm_num) (by norm_num) (by norm_num) r5_4 r5_6
      (Nat.le_of_succ_le r5_s4) r5_s6 c
  · exact finish 5 19 4 7 (by norm_num) (by norm_num) (by norm_num) r5_4 r5_7
      (Nat.le_of_succ_le r5_s4) r5_s7 c

theorem case_r6 (t : ℕ) (ht : 3 ≤ t) : ¬ EvenConjAt 6 (t * ((6 - 1) * (3 * 6 + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, t = c * 3 + 3 ∨ t = c * 3 + 4 ∨ t = c * 3 + 5 :=
    ⟨t / 3 - 1, by omega⟩
  rcases hc with rfl | rfl | rfl
  · exact finish 6 28 3 3 (by norm_num) (by norm_num) (by norm_num) r6_3 r6_3
      (Nat.le_of_succ_le r6_s3) r6_s3 c
  · exact finish 6 28 3 4 (by norm_num) (by norm_num) (by norm_num) r6_3 r6_4
      (Nat.le_of_succ_le r6_s3) r6_s4 c
  · exact finish 6 28 3 5 (by norm_num) (by norm_num) (by norm_num) r6_3 r6_5
      (Nat.le_of_succ_le r6_s3) r6_s5 c

/-- **Main theorem.** For `2 ≤ r ≤ 6` and every multiple `d = t (r-1)(3r+2)` with `t ≥ 3`, part (i)
of the conjecture of Erdős, Pach, Pollack and Tuza (Erdős Problem 612) is false for `K_{2r}`-free
graphs of minimum degree exactly `d`. -/
theorem erdos612_even_false (r t : ℕ) (hr : 2 ≤ r) (hr6 : r ≤ 6) (ht : 3 ≤ t) :
    ¬ EvenConjAt r (t * ((r - 1) * (3 * r + 2))) := by
  interval_cases r
  · exact case_r2 t ht
  · exact case_r3 t ht
  · rcases Nat.eq_or_lt_of_le ht with rfl | h
    · exact case_r4s
    · exact case_r4 t h
  · rcases Nat.eq_or_lt_of_le ht with rfl | h
    · exact case_r5s
    · exact case_r5 t h
  · exact case_r6 t ht

end E612

#print axioms E612.erdos612_even_false
