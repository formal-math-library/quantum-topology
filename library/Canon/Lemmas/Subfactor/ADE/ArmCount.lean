import Canon.Lemmas.Graph.SmallNorm.Dynkin
import Canon.Lemmas.PrincipalGraph.Walks
import Canon.Lemmas.Subfactor.ADE.ArmAngles

/-!
# Recognising a pointed Dynkin diagram from its closed walks

In a tree with arms of `p`, `q`, `r` edges pointed at the end of the first, the closed walks of
length `2 j` at the base are those of a half-line for `j ≤ p`; for `j = p + 1` there is one more
at a branch and one fewer at an end. So the numbers up to `j = p + 1` give the length of the first
arm, and together with the norm they single out the pointed diagrams `A_n`, `D_{2 n}`, `E₆`, `E₈`
among the finite Dynkin diagrams.

## Main results

* `Subfactor.isomorphic_dynkinTypeA_of_walkCount`,
  `Subfactor.isomorphic_dynkinTypeD_of_walkCount`,
  `Subfactor.isomorphic_dynkinTypeE_six_of_walkCount`,
  `Subfactor.isomorphic_dynkinTypeE_eight_of_walkCount`.
-/

open scoped Real
open PointedGraph

namespace Subfactor

/-- The closed walks of length `2 j` at a vertex, by their middle. -/
theorem walkCount_two_mul {V : Type*} [Fintype V] (G : PointedGraph V) (j : ℕ) :
    G.walkCount (2 * j) G.base = ∑ v, G.walkCount j v ^ 2 := by
  classical
  have hs : (Matrix.of G.adj).IsSymm := Matrix.IsSymm.ext fun v w => G.adj_comm w v
  rw [walkCount_eq_pow, two_mul, pow_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(hs.pow j).apply G.base v, walkCount_eq_pow, sq]

/-- The walks of length `j` from the end of a half-line. -/
def stemWalk : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 1 else 0
  | j + 1, 0 => stemWalk j 1
  | j + 1, i + 1 => stemWalk j i + stemWalk j (i + 2)

/-- No walk of length `j` gets further than `j` along a half-line. -/
theorem stemWalk_eq_zero : ∀ {j i : ℕ}, j < i → stemWalk j i = 0
  | 0, i, h => if_neg (by omega)
  | j + 1, 0, h => absurd h (by omega)
  | j + 1, i + 1, h => by
    rw [stemWalk, stemWalk_eq_zero (by omega), stemWalk_eq_zero (by omega)]

/-- Exactly one walk of length `j` reaches the vertex at distance `j`. -/
theorem stemWalk_self : ∀ j, stemWalk j j = 1
  | 0 => if_pos rfl
  | j + 1 => by rw [stemWalk, stemWalk_self j, stemWalk_eq_zero (by omega)]

/-- The closed walks of length `2 j` at the end of a half-line. -/
def stemClosed (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j + 1), stemWalk j i ^ 2

variable {p q r : ℕ}

/-- A step of the walks from the first end of a tree with three arms, up to the branch. -/
theorem walkCount_threeArm_step {j : ℕ} (hj : j ≤ p)
    (h : ∀ w : Fin (p + q + r + 1), (threeArmTree p q r).walkCount j w =
      if w.val ≤ p then stemWalk j w else 0) (v : Fin (p + q + r + 1)) :
    (threeArmTree p q r).walkCount (j + 1) v = if v.val ≤ p then stemWalk (j + 1) v
      else if ArmRel p q v p then stemWalk j p else 0 := by
  rw [walkCount_succ, finsum_eq_sum_of_fintype]
  simp only [h, threeArmTree_adj]
  rw [Fin.sum_univ_eq_sum_range
    (fun b => (if b ≤ p then stemWalk j b else 0) * if ArmRel p q v b then 1 else 0)]
  have hz : ∀ b, p < b → stemWalk j b = 0 := fun b hb => stemWalk_eq_zero (by omega)
  have hv := v.isLt
  generalize hi : v.val = i at hv ⊢
  have e : ∀ b ∈ Finset.range (p + q + r + 1),
      ((if b ≤ p then stemWalk j b else 0) * if ArmRel p q i b then 1 else 0) =
        (if b + 1 = i ∧ i ≤ p then stemWalk j b else 0) +
          (if b = i + 1 ∧ i + 1 ≤ p then stemWalk j b else 0) +
          (if b = p ∧ p < i ∧ ArmRel p q i p then stemWalk j b else 0) := by
    intro b hb
    by_cases hR : ArmRel p q i b
    · rw [if_pos hR, mul_one]
      by_cases hbp : b = p
      · subst hbp
        simp only [hR, and_true, true_and, le_refl, if_true]
        unfold ArmRel at hR
        split_ifs <;> omega
      · simp only [hbp, false_and, if_false, add_zero]
        unfold ArmRel at hR
        split_ifs <;> omega
    · rw [if_neg hR, mul_zero]
      by_cases hbp : b = p
      · subst hbp
        simp only [hR, and_false, if_false, add_zero]
        unfold ArmRel at hR
        split_ifs <;> omega
      · simp only [hbp, false_and, if_false, add_zero]
        unfold ArmRel at hR
        split_ifs <;> omega
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s3 : ∑ b ∈ Finset.range (p + q + r + 1),
      (if b = p ∧ p < i ∧ ArmRel p q i p then stemWalk j b else 0) =
      if p < i ∧ ArmRel p q i p then stemWalk j p else 0 := by
    rw [Finset.sum_eq_single p (fun b _ hb => if_neg (by tauto))
      (fun hb => absurd (Finset.mem_range.mpr (by omega)) hb)]
    exact if_congr (and_iff_right rfl) rfl rfl
  have s2 : ∑ b ∈ Finset.range (p + q + r + 1),
      (if b = i + 1 ∧ i + 1 ≤ p then stemWalk j b else 0) =
      if i ≤ p then stemWalk j (i + 1) else 0 := by
    by_cases hip : i + 1 ≤ p
    · rw [Finset.sum_eq_single (i + 1) (fun b _ hb => if_neg (by tauto))
        (fun hb => absurd (Finset.mem_range.mpr (by omega)) hb), if_pos ⟨rfl, hip⟩,
        if_pos (by omega)]
    · rw [Finset.sum_eq_zero fun b _ => if_neg (by tauto)]
      split_ifs
      · rw [hz _ (by omega)]
      · rfl
  rw [s2, s3]
  by_cases hip : i ≤ p
  · rw [if_pos hip, if_neg (by omega : ¬(p < i ∧ _)), add_zero, if_pos hip]
    obtain rfl | ⟨l, rfl⟩ : i = 0 ∨ ∃ l, i = l + 1 := by
      rcases i with _ | l
      exacts [.inl rfl, .inr ⟨l, rfl⟩]
    · rw [Finset.sum_eq_zero fun b _ => if_neg (by omega), zero_add, stemWalk]
    · rw [Finset.sum_eq_single l (fun b _ hb => if_neg (by omega))
        (fun hb => absurd (Finset.mem_range.mpr (by omega)) hb), if_pos ⟨rfl, hip⟩, stemWalk]
  · rw [if_neg hip, if_neg hip, Finset.sum_eq_zero fun b _ => if_neg (by omega), zero_add,
      zero_add]
    exact if_congr (and_iff_right (by omega)) rfl rfl

/-- Up to the branch the walks stay on the first arm. -/
theorem walkCount_threeArm_of_le : ∀ {j : ℕ}, j ≤ p → ∀ v : Fin (p + q + r + 1),
    (threeArmTree p q r).walkCount j v = if v.val ≤ p then stemWalk j v else 0
  | 0, _, v => by
    have hbase : (threeArmTree p q r).base = 0 := rfl
    rw [walkCount_zero, hbase]
    by_cases hv : v.val = 0
    · rw [if_pos (Fin.ext hv), if_pos (by omega), stemWalk, if_pos hv]
    · rw [if_neg fun h => hv (by rw [h]; rfl)]
      split_ifs
      · rw [stemWalk, if_neg hv]
      · rfl
  | j + 1, hj, v => by
    rw [walkCount_threeArm_step (by omega) (walkCount_threeArm_of_le (by omega)) v,
      stemWalk_eq_zero (j := j) (i := p) (by omega), ite_self]

/-- Up to the branch the closed walks are those of the half-line. -/
theorem walkCount_threeArm_two_mul {j : ℕ} (hj : j ≤ p) :
    (threeArmTree p q r).walkCount (2 * j) (threeArmTree p q r).base = stemClosed j := by
  rw [walkCount_two_mul]
  simp only [walkCount_threeArm_of_le hj]
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i ≤ p then stemWalk j i else 0) ^ 2)]
  refine Finset.sum_congr_of_eq_on_inter (fun i hi hi' => ?_) (fun i hi hi' => ?_)
    fun i hi hi' => ?_
  · simp only [Finset.mem_range] at hi'
    rw [stemWalk_eq_zero (show j < i by omega), ite_self, zero_pow two_ne_zero]
  · simp only [Finset.mem_range] at hi hi'
    omega
  · simp only [Finset.mem_range] at hi'
    rw [if_pos (by omega)]

/-- The closed walks that reach one step beyond the first arm. -/
theorem walkCount_threeArm_two_mul_succ :
    (threeArmTree p q r).walkCount (2 * (p + 1)) (threeArmTree p q r).base + 1 =
      stemClosed (p + 1) +
        ((Finset.Ico (p + 1) (p + q + r + 1)).filter fun i => ArmRel p q i p).card := by
  rw [walkCount_two_mul]
  simp only [walkCount_threeArm_step (le_refl p) (walkCount_threeArm_of_le le_rfl), stemWalk_self]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
      (if i ≤ p then stemWalk (p + 1) i else if ArmRel p q i p then 1 else 0) ^ 2),
    ← Finset.sum_range_add_sum_Ico _ (show p + 1 ≤ p + q + r + 1 by omega), stemClosed,
    Finset.sum_range_succ _ (p + 1), stemWalk_self, one_pow, Finset.card_filter]
  have e1 : ∀ i ∈ Finset.range (p + 1),
      (if i ≤ p then stemWalk (p + 1) i else if ArmRel p q i p then 1 else 0) ^ 2 =
        stemWalk (p + 1) i ^ 2 := fun i hi => by
    rw [if_pos (by simp at hi; omega)]
  have e2 : ∀ i ∈ Finset.Ico (p + 1) (p + q + r + 1),
      (if i ≤ p then stemWalk (p + 1) i else if ArmRel p q i p then 1 else 0) ^ 2 =
        if ArmRel p q i p then 1 else 0 := fun i hi => by
    rw [if_neg (by simp at hi; omega)]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  ring

/-- One more closed walk at a branch. -/
theorem walkCount_threeArm_branch (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (threeArmTree p q r).walkCount (2 * (p + 1)) (threeArmTree p q r).base =
      stemClosed (p + 1) + 1 := by
  have h : ((Finset.Ico (p + 1) (p + q + r + 1)).filter fun i => ArmRel p q i p) =
      {p + 1, p + q + 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton,
      ArmRel, true_and]
    omega
  have h2 := walkCount_threeArm_two_mul_succ (p := p) (q := q) (r := r)
  rw [h, Finset.card_pair (by omega)] at h2
  omega

/-- One closed walk fewer at an end. -/
theorem walkCount_threeArm_end :
    (threeArmTree p 0 0).walkCount (2 * (p + 1)) (threeArmTree p 0 0).base + 1 =
      stemClosed (p + 1) := by
  rw [walkCount_threeArm_two_mul_succ]
  simp

/-- The first arm and the presence of a branch are fixed by the closed walks up to one step
beyond the first arm. -/
theorem arm_eq_of_walkCount {a b c : ℕ} (hqr : 1 ≤ q ∧ 1 ≤ r ∨ q = 0 ∧ r = 0)
    (hbc : 1 ≤ b ∧ 1 ≤ c ∨ b = 0 ∧ c = 0)
    (h : ∀ j, 1 ≤ j → j ≤ p + 1 → (threeArmTree a b c).walkCount (2 * j)
      (threeArmTree a b c).base = (threeArmTree p q r).walkCount (2 * j)
        (threeArmTree p q r).base) :
    a = p ∧ (b = 0 ↔ q = 0) := by
  have hpast : ∀ {p q r : ℕ}, (1 ≤ q ∧ 1 ≤ r ∨ q = 0 ∧ r = 0) →
      (threeArmTree p q r).walkCount (2 * (p + 1)) (threeArmTree p q r).base =
          stemClosed (p + 1) + 1 ∧ q ≠ 0 ∨
        (threeArmTree p q r).walkCount (2 * (p + 1)) (threeArmTree p q r).base + 1 =
          stemClosed (p + 1) ∧ q = 0 := by
    intro p q r hqr
    rcases hqr with ⟨hq, hr⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨walkCount_threeArm_branch hq hr, by omega⟩
    · exact .inr ⟨walkCount_threeArm_end, rfl⟩
  have hT := hpast (p := p) hqr
  have hA := hpast (p := a) hbc
  rcases lt_trichotomy a p with hlt | heq | hgt
  · have e := h (a + 1) (by omega) (by omega)
    rw [walkCount_threeArm_two_mul (show a + 1 ≤ p by omega)] at e
    omega
  · subst heq
    have e := h (a + 1) (by omega) le_rfl
    refine ⟨rfl, ?_⟩
    omega
  · have e := h (p + 1) (by omega) le_rfl
    rw [walkCount_threeArm_two_mul (show p + 1 ≤ a by omega)] at e
    omega

/-- A map of trees with three arms that keeps the edges is an isomorphism. -/
theorem threeArm_isomorphic_of {p' q' r' : ℕ} (b : Fin (p + q + r + 1)) (f : ℕ → ℕ)
    (hn : p + q + r = p' + q' + r') (hf : ∀ i ≤ p + q + r, f i ≤ p + q + r)
    (hinj : ∀ i ≤ p + q + r, ∀ i' ≤ p + q + r, f i = f i' → i = i') (hb : f b.val = 0)
    (hrel : ∀ i ≤ p + q + r, ∀ i' ≤ p + q + r, ArmRel p' q' (f i) (f i') ↔ ArmRel p q i i') :
    ({threeArmTree p q r with base := b} : PointedGraph (Fin (p + q + r + 1))).Isomorphic
      (threeArmTree p' q' r') := by
  let g : Fin (p + q + r + 1) → Fin (p' + q' + r' + 1) := fun i =>
    ⟨f i, by have := hf i (by have := i.isLt; omega); omega⟩
  have hg : Function.Injective g := fun i i' h => Fin.ext <|
    hinj i (by have := i.isLt; omega) i' (by have := i'.isLt; omega) (congrArg Fin.val h)
  have hbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hg, by simp [hn]⟩
  refine ⟨Equiv.ofBijective g hbij, Fin.ext hb, fun v w => ?_⟩
  show (threeArmTree p' q' r').adj (g v) (g w) = (threeArmTree p q r).adj v w
  rw [threeArmTree_adj, threeArmTree_adj]
  exact if_congr (hrel v (by have := v.isLt; omega) w (by have := w.isLt; omega)) rfl rfl

/-- A tree with three arms pointed at the end of its second arm. -/
theorem threeArm_second (p q r : ℕ) :
    ({threeArmTree p q r with base := ⟨p + q, by omega⟩} :
      PointedGraph (Fin (p + q + r + 1))).Isomorphic (threeArmTree q p r) := by
  refine threeArm_isomorphic_of _ (fun i => if i ≤ p + q then p + q - i else i) (by omega)
    (fun i hi => by split_ifs <;> omega) (fun i hi i' hi' h => by split_ifs at h <;> omega)
    (by simp) fun i hi i' hi' => ?_
  simp only [ArmRel]
  split_ifs <;> omega

/-- A tree with three arms pointed at the end of its third arm. -/
theorem threeArm_third (p q r : ℕ) (hr : 1 ≤ r) :
    ({threeArmTree p q r with base := ⟨p + q + r, by omega⟩} :
      PointedGraph (Fin (p + q + r + 1))).Isomorphic (threeArmTree r p q) := by
  refine threeArm_isomorphic_of _
    (fun i => if i ≤ p then r + p - i else if i ≤ p + q then r + i else p + q + r - i) (by omega)
    (fun i hi => by split_ifs <;> omega) (fun i hi i' hi' h => by split_ifs at h <;> omega)
    (by dsimp only; split_ifs <;> omega) fun i hi i' hi' => ?_
  simp only [ArmRel]
  split_ifs <;> omega

/-- The path is the tree with one arm. -/
theorem dynkinTypeA_isomorphic_threeArm (n : ℕ) :
    (dynkinTypeA n).Isomorphic (threeArmTree (n - 1) 0 0) := by
  refine ⟨finCongr (by omega), Fin.ext rfl, fun v w => ?_⟩
  have hR : ArmRel (n - 1) 0 (finCongr (show n - 1 + 1 = n - 1 + 0 + 0 + 1 by omega) v).val
      (finCongr (show n - 1 + 1 = n - 1 + 0 + 0 + 1 by omega) w).val ↔
      v.val + 1 = w.val ∨ w.val + 1 = v.val := by
    have := v.isLt
    have := w.isLt
    simp only [ArmRel, finCongr_apply, Fin.val_cast]
    omega
  rw [threeArmTree_adj]
  refine (if_congr hR rfl rfl).trans ?_
  refine ((SimpleGraph.adjMatrix_apply _ _ _).trans ?_).symm
  refine if_congr ?_ rfl rfl
  simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  omega

variable {V : Type*} {Γ : PointedGraph V}

/-- Composition of isomorphisms of pointed graphs. -/
theorem isomorphic_trans {W X : Type*} {G : PointedGraph V} {H : PointedGraph W}
    {K : PointedGraph X} (h : G.Isomorphic H) (h' : H.Isomorphic K) : G.Isomorphic K := by
  obtain ⟨e, he, hadj⟩ := h
  obtain ⟨e', he', hadj'⟩ := h'
  exact ⟨e.trans e', by simp [he, he'], fun v w => by simp [hadj', hadj]⟩

/-- The inverse of an isomorphism of pointed graphs. -/
theorem isomorphic_symm {W : Type*} {G : PointedGraph V} {H : PointedGraph W}
    (h : G.Isomorphic H) : H.Isomorphic G := by
  obtain ⟨e, he, hadj⟩ := h
  exact ⟨e.symm, by simp [← he], fun v w => by rw [← hadj]; simp⟩

/-- A graph with the underlying graph of a tree with three arms, whose base has one edge, is one
of its three pointings at ends. -/
theorem isomorphic_threeArm_of_leaf (h : Γ.UnderlyingIsomorphic (threeArmTree p q r))
    (hp : 1 ≤ p) (hleaf : Γ.walkCount 2 Γ.base = 1) :
    Γ.Isomorphic (threeArmTree p q r) ∨ Γ.Isomorphic (threeArmTree q p r) ∨
      (1 ≤ r ∧ Γ.Isomorphic (threeArmTree r p q)) := by
  obtain ⟨e, he⟩ := h
  let G : PointedGraph (Fin (p + q + r + 1)) := {threeArmTree p q r with base := e Γ.base}
  have hG : Γ.Isomorphic G := ⟨e, rfl, he⟩
  have hGl : G.walkCount 2 G.base = 1 :=
    (Γ.walkCount_congr G e rfl he 2 Γ.base).trans hleaf
  have hsum : ∑ v, G.adj v G.base ^ 2 = 1 := by
    have h2 := walkCount_two_mul G 1
    simp only [walkCount_one, mul_one] at h2
    exact h2.symm.trans hGl
  have hends : (e Γ.base).val = 0 ∨ (e Γ.base).val = p + q ∨
      (1 ≤ r ∧ (e Γ.base).val = p + q + r) := by
    by_contra hne
    have hlt := (e Γ.base).isLt
    obtain ⟨u, u', hu, hu', huu, h1, h2⟩ : ∃ u u', u < p + q + r + 1 ∧ u' < p + q + r + 1 ∧
        u ≠ u' ∧ ArmRel p q u (e Γ.base).val ∧ ArmRel p q u' (e Γ.base).val := by
      refine ⟨if (e Γ.base).val = p + q + 1 then p else (e Γ.base).val - 1, (e Γ.base).val + 1,
        ?_, ?_, ?_, ?_, ?_⟩ <;> try unfold ArmRel
      all_goals first | omega | (split_ifs <;> omega)
    have : 2 ≤ ∑ v, G.adj v G.base ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset
        (Finset.subset_univ ({⟨u, hu⟩, ⟨u', hu'⟩} : Finset (Fin (p + q + r + 1)))))
      rw [Finset.sum_pair (by simpa [Fin.ext_iff] using huu)]
      show 2 = (threeArmTree p q r).adj _ (e Γ.base) ^ 2 +
        (threeArmTree p q r).adj _ (e Γ.base) ^ 2
      rw [threeArmTree_adj, threeArmTree_adj, if_pos h1, if_pos h2]
      norm_num
    omega
  rcases hends with h0 | h0 | ⟨hr, h0⟩
  · refine .inl ?_
    have : G = threeArmTree p q r := by
      show ({threeArmTree p q r with base := e Γ.base} : PointedGraph _) = _
      rw [show e Γ.base = (threeArmTree p q r).base from Fin.ext h0]
    rwa [this] at hG
  · refine .inr (.inl (isomorphic_trans hG ?_))
    have : e Γ.base = ⟨p + q, by omega⟩ := Fin.ext h0
    show ({threeArmTree p q r with base := e Γ.base} : PointedGraph _).Isomorphic _
    rw [this]
    exact threeArm_second p q r
  · refine .inr (.inr ⟨hr, isomorphic_trans hG ?_⟩)
    have : e Γ.base = ⟨p + q + r, by omega⟩ := Fin.ext h0
    show ({threeArmTree p q r with base := e Γ.base} : PointedGraph _).Isomorphic _
    rw [this]
    exact threeArm_third p q r hr

/-- The norm of a graph with the underlying graph of another. -/
theorem graphNorm_eq_of_underlyingIsomorphic {W : Type*} {H : PointedGraph W}
    (h : Γ.UnderlyingIsomorphic H) : Γ.graphNorm = H.graphNorm := by
  obtain ⟨e, he⟩ := h
  refine le_antisymm
    (FinsuppOpNorm.le_of_embedding (fun w v => (Γ.adj w v : ℝ)) _ rfl
      (fun w v => (H.adj w v : ℝ)) _ rfl e.toEmbedding (fun _ _ => Nat.cast_nonneg _)
      fun v w => ?_)
    (FinsuppOpNorm.le_of_embedding (fun w v => (H.adj w v : ℝ)) _ rfl
      (fun w v => (Γ.adj w v : ℝ)) _ rfl e.symm.toEmbedding (fun _ _ => Nat.cast_nonneg _)
      fun v w => ?_)
  · exact (congrArg Nat.cast (he v w)).ge
  · have := he (e.symm v) (e.symm w)
    simp only [Equiv.apply_symm_apply] at this
    exact (congrArg Nat.cast this).le

/-- The pointed shapes of a finite Dynkin graph whose base has one edge: the lengths of the arms,
with the Coxeter number in the form of the angle. -/
theorem exists_arms_of_finite (hΓ : SmallNormGraph.Finite Γ.adj)
    (hleaf : Γ.walkCount 2 Γ.base = 1) :
    (∃ a, Γ.Isomorphic (threeArmTree a 0 0)) ∨
      ∃ a b c, Γ.Isomorphic (threeArmTree a b c) ∧ 1 ≤ b ∧ 1 ≤ c ∧
        ((∃ k, Γ.graphNorm = (threeArmTree (k + 1) 1 1).graphNorm ∧
            (a = k + 1 ∧ b = 1 ∧ c = 1 ∨ a = 1 ∧ b = k + 1 ∧ c = 1)) ∨
          (Γ.graphNorm = (threeArmTree 2 2 1).graphNorm ∧
            (a = 2 ∧ b = 2 ∧ c = 1 ∨ a = 1)) ∨
          (Γ.graphNorm = (threeArmTree 3 2 1).graphNorm ∧ (a = 3 ∨ a = 2 ∨ a = 1)) ∨
          (Γ.graphNorm = (threeArmTree 4 2 1).graphNorm ∧
            (a = 4 ∧ b = 2 ∧ c = 1 ∨ a = 2 ∨ a = 1))) := by
  rcases SmallNormGraph.Finite.underlyingIsomorphic hΓ with
    ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · obtain ⟨e, -, he⟩ := dynkinTypeA_isomorphic_threeArm n
    obtain ⟨d, hd⟩ := h
    have h' : Γ.UnderlyingIsomorphic (threeArmTree (n - 1) 0 0) :=
      ⟨d.trans e, fun v w => by simp [he, hd]⟩
    obtain ⟨g, hg⟩ := h'
    rcases Nat.eq_zero_or_pos (n - 1) with h0 | h0
    · have hz : ∀ v w, Γ.adj v w = 0 := fun v w => by
        rw [← hg v w, threeArmTree_adj, if_neg]
        have := (g v).isLt
        have := (g w).isLt
        simp only [ArmRel]
        omega
      have : Finite V := Finite.of_equiv _ g.symm
      have := Fintype.ofFinite V
      rw [show (2 : ℕ) = 2 * 1 from rfl, walkCount_two_mul] at hleaf
      simp [walkCount_one, hz] at hleaf
    · rcases isomorphic_threeArm_of_leaf (q := 0) (r := 0) ⟨g, hg⟩ h0 hleaf with h1 | h1 | ⟨h2, -⟩
      · exact .inl ⟨_, h1⟩
      · refine .inl ⟨n - 1, isomorphic_trans h1 ?_⟩
        exact threeArm_isomorphic_of (p := 0) (q := n - 1) (r := 0) 0 id (by omega)
          (fun i hi => hi) (fun i hi i' hi' h => h) rfl fun i hi i' hi' => by
            simp only [ArmRel, id]
            omega
      · omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have h' : Γ.UnderlyingIsomorphic (threeArmTree (k + 1) 1 1) := by
      rw [show k + 1 = k + 4 - 3 by omega]
      exact h
    have hn' := graphNorm_eq_of_underlyingIsomorphic h'
    rcases isomorphic_threeArm_of_leaf h' (by omega) hleaf with h1 | h1 | ⟨-, h1⟩
    · exact .inr ⟨_, _, _, h1, le_rfl, le_rfl, .inl ⟨k, hn', .inl ⟨rfl, rfl, rfl⟩⟩⟩
    · exact .inr ⟨_, _, _, h1, by omega, le_rfl, .inl ⟨k, hn', .inr ⟨rfl, rfl, rfl⟩⟩⟩
    · exact .inr ⟨_, _, _, h1, by omega, le_rfl, .inl ⟨k, hn', .inr ⟨rfl, rfl, rfl⟩⟩⟩
  · have h' : Γ.UnderlyingIsomorphic (threeArmTree 2 2 1) := h
    have hn' := graphNorm_eq_of_underlyingIsomorphic h'
    rcases isomorphic_threeArm_of_leaf h' (by omega) hleaf with h1 | h1 | ⟨-, h1⟩ <;>
      refine .inr ⟨_, _, _, h1, by omega, by omega, .inr (.inl ⟨hn', ?_⟩)⟩ <;> omega
  · have h' : Γ.UnderlyingIsomorphic (threeArmTree 3 2 1) := h
    have hn' := graphNorm_eq_of_underlyingIsomorphic h'
    rcases isomorphic_threeArm_of_leaf h' (by omega) hleaf with h1 | h1 | ⟨-, h1⟩ <;>
      refine .inr ⟨_, _, _, h1, by omega, by omega, .inr (.inr (.inl ⟨hn', ?_⟩))⟩ <;> omega
  · have h' : Γ.UnderlyingIsomorphic (threeArmTree 4 2 1) := h
    have hn' := graphNorm_eq_of_underlyingIsomorphic h'
    rcases isomorphic_threeArm_of_leaf h' (by omega) hleaf with h1 | h1 | ⟨-, h1⟩ <;>
      refine .inr ⟨_, _, _, h1, by omega, by omega, .inr (.inr (.inr ⟨hn', ?_⟩))⟩ <;> omega

/-- The first arm of a finite Dynkin graph whose closed walks agree with those of a tree with
three arms up to one step beyond its first arm. -/
theorem exists_arms_of_walkCount (hΓ : SmallNormGraph.Finite Γ.adj) (hp : 1 ≤ p)
    (hqr : 1 ≤ q ∧ 1 ≤ r ∨ q = 0 ∧ r = 0)
    (hwalk : ∀ j, 1 ≤ j → j ≤ p + 1 → Γ.walkCount (2 * j) Γ.base =
      (threeArmTree p q r).walkCount (2 * j) (threeArmTree p q r).base) :
    (q = 0 ∧ Γ.Isomorphic (threeArmTree p 0 0)) ∨
      (q ≠ 0 ∧ ∃ b c, Γ.Isomorphic (threeArmTree p b c) ∧
        ((∃ k, Γ.graphNorm = (threeArmTree (k + 1) 1 1).graphNorm ∧
            (p = k + 1 ∧ b = 1 ∧ c = 1 ∨ p = 1 ∧ b = k + 1 ∧ c = 1)) ∨
          (Γ.graphNorm = (threeArmTree 2 2 1).graphNorm ∧
            (p = 2 ∧ b = 2 ∧ c = 1 ∨ p = 1)) ∨
          (Γ.graphNorm = (threeArmTree 3 2 1).graphNorm ∧ (p = 3 ∨ p = 2 ∨ p = 1)) ∨
          (Γ.graphNorm = (threeArmTree 4 2 1).graphNorm ∧
            (p = 4 ∧ b = 2 ∧ c = 1 ∨ p = 2 ∨ p = 1)))) := by
  have hleaf : Γ.walkCount 2 Γ.base = 1 := by
    have h := hwalk 1 le_rfl (by omega)
    rw [walkCount_threeArm_two_mul hp] at h
    exact h
  have transfer : ∀ {a b c : ℕ}, Γ.Isomorphic (threeArmTree a b c) →
      ∀ j, 1 ≤ j → j ≤ p + 1 → (threeArmTree a b c).walkCount (2 * j)
        (threeArmTree a b c).base = (threeArmTree p q r).walkCount (2 * j)
          (threeArmTree p q r).base := by
    rintro a b c ⟨e, he, hadj⟩ j h1 h2
    rw [← hwalk j h1 h2, ← he]
    exact Γ.walkCount_congr _ e he hadj _ _
  rcases exists_arms_of_finite hΓ hleaf with ⟨a, h⟩ | ⟨a, b, c, h, hb, hc, hlist⟩
  · obtain ⟨rfl, hq⟩ := arm_eq_of_walkCount hqr (.inr ⟨rfl, rfl⟩) (transfer h)
    exact .inl ⟨hq.1 rfl, h⟩
  · obtain ⟨rfl, hq⟩ := arm_eq_of_walkCount hqr (.inl ⟨hb, hc⟩) (transfer h)
    exact .inr ⟨fun h0 => by have := hq.2 h0; omega, b, c, h, hlist⟩

/-- **The pointed diagram `A_n`.** -/
theorem isomorphic_dynkinTypeA_of_walkCount (hΓ : SmallNormGraph.Finite Γ.adj) {n : ℕ}
    (hn : 2 ≤ n)
    (hwalk : ∀ j, 1 ≤ j → j ≤ n → Γ.walkCount (2 * j) Γ.base =
      (dynkinTypeA n).walkCount (2 * j) (dynkinTypeA n).base) :
    Γ.Isomorphic (dynkinTypeA n) := by
  rcases exists_arms_of_walkCount hΓ (show 1 ≤ n - 1 by omega) (.inr ⟨rfl, rfl⟩)
    (fun j h1 h2 => by
      obtain ⟨e, he, hadj⟩ := dynkinTypeA_isomorphic_threeArm n
      rw [hwalk j h1 (by omega), ← he]
      exact ((dynkinTypeA n).walkCount_congr _ e he hadj _ _).symm) with ⟨-, h⟩ | ⟨h, -⟩
  · exact isomorphic_trans h (isomorphic_symm (dynkinTypeA_isomorphic_threeArm n))
  · exact absurd rfl h

/-- **The pointed diagram `D_{2 n}`.** -/
theorem isomorphic_dynkinTypeD_of_walkCount (hΓ : SmallNormGraph.Finite Γ.adj) {n : ℕ}
    (hn : 2 ≤ n) (hnorm : Γ.graphNorm = (dynkinTypeD (2 * n)).graphNorm)
    (hwalk : ∀ j, 1 ≤ j → j ≤ 2 * n - 2 → Γ.walkCount (2 * j) Γ.base =
      (dynkinTypeD (2 * n)).walkCount (2 * j) (dynkinTypeD (2 * n)).base) :
    Γ.Isomorphic (dynkinTypeD (2 * n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hp : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  have hnorm' : Γ.graphNorm = (threeArmTree (2 * m + 1) 1 1).graphNorm := by
    rw [hnorm]
    show (threeArmTree (2 * (m + 2) - 3) 1 1).graphNorm = _
    rw [hp]
  have hwalk' : ∀ j, 1 ≤ j → j ≤ 2 * m + 1 + 1 → Γ.walkCount (2 * j) Γ.base =
      (threeArmTree (2 * m + 1) 1 1).walkCount (2 * j) (threeArmTree (2 * m + 1) 1 1).base := by
    intro j h1 h2
    rw [← hp]
    exact hwalk j h1 (by omega)
  show Γ.Isomorphic (threeArmTree (2 * (m + 2) - 3) 1 1)
  rw [hp]
  rcases exists_arms_of_walkCount hΓ (show 1 ≤ 2 * m + 1 by omega) (.inl ⟨le_rfl, le_rfl⟩) hwalk'
    with ⟨h, -⟩ | ⟨-, b, c, hiso, hlist⟩
  · omega
  rw [hnorm'] at hlist
  rcases hlist with ⟨k, hk, hab⟩ | ⟨hk, hab⟩ | ⟨hk, hab⟩ | ⟨hk, hab⟩
  · rcases hab with ⟨-, rfl, rfl⟩ | ⟨ha, hb, rfl⟩
    · exact hiso
    · obtain rfl : m = 0 := by omega
      have hx := (ArmAngle.typeD 0).eq_of_graphNorm_eq (ArmAngle.typeD k) hk
      simp only [ArmAngle.typeD] at hx
      field_simp at hx
      push_cast at hx
      obtain rfl : k = 0 := by
        have : (k : ℝ) = 0 := by linarith
        exact_mod_cast this
      subst hb
      exact hiso
  all_goals
    exfalso
    first
    | (have hx := (ArmAngle.typeD (2 * m)).eq_of_graphNorm_eq ArmAngle.typeE6 hk
       simp only [ArmAngle.typeD, ArmAngle.typeE6] at hx
       field_simp at hx
       norm_cast at hx
       omega)
    | (have hx := (ArmAngle.typeD (2 * m)).eq_of_graphNorm_eq ArmAngle.typeE7 hk
       simp only [ArmAngle.typeD, ArmAngle.typeE7] at hx
       field_simp at hx
       norm_cast at hx
       omega)
    | (have hx := (ArmAngle.typeD (2 * m)).eq_of_graphNorm_eq ArmAngle.typeE8 hk
       simp only [ArmAngle.typeD, ArmAngle.typeE8] at hx
       field_simp at hx
       norm_cast at hx
       omega)

/-- **The pointed diagram `E₆`.** -/
theorem isomorphic_dynkinTypeE_six_of_walkCount (hΓ : SmallNormGraph.Finite Γ.adj)
    (hnorm : Γ.graphNorm = (dynkinTypeE 6).graphNorm)
    (hwalk : ∀ j, 1 ≤ j → j ≤ 3 → Γ.walkCount (2 * j) Γ.base =
      (dynkinTypeE 6).walkCount (2 * j) (dynkinTypeE 6).base) :
    Γ.Isomorphic (dynkinTypeE 6) := by
  have hnorm' : Γ.graphNorm = (threeArmTree 2 2 1).graphNorm := hnorm
  rcases exists_arms_of_walkCount (p := 2) (q := 2) (r := 1) hΓ (by omega)
    (.inl ⟨by omega, le_rfl⟩) hwalk with ⟨h, -⟩ | ⟨-, b, c, hiso, hlist⟩
  · omega
  rw [hnorm'] at hlist
  rcases hlist with ⟨k, hk, hab⟩ | ⟨-, hab⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
  · have hx := ArmAngle.typeE6.eq_of_graphNorm_eq (ArmAngle.typeD k) hk
    simp only [ArmAngle.typeE6, ArmAngle.typeD] at hx
    field_simp at hx
    norm_cast at hx
    omega
  · rcases hab with ⟨-, rfl, rfl⟩ | ha
    · exact hiso
    · omega
  · have hx := ArmAngle.typeE6.eq_of_graphNorm_eq ArmAngle.typeE7 hk
    simp only [ArmAngle.typeE6, ArmAngle.typeE7] at hx
    linarith [Real.pi_pos]
  · have hx := ArmAngle.typeE6.eq_of_graphNorm_eq ArmAngle.typeE8 hk
    simp only [ArmAngle.typeE6, ArmAngle.typeE8] at hx
    linarith [Real.pi_pos]

/-- **The pointed diagram `E₈`.** -/
theorem isomorphic_dynkinTypeE_eight_of_walkCount (hΓ : SmallNormGraph.Finite Γ.adj)
    (hnorm : Γ.graphNorm = (dynkinTypeE 8).graphNorm)
    (hwalk : ∀ j, 1 ≤ j → j ≤ 5 → Γ.walkCount (2 * j) Γ.base =
      (dynkinTypeE 8).walkCount (2 * j) (dynkinTypeE 8).base) :
    Γ.Isomorphic (dynkinTypeE 8) := by
  have hnorm' : Γ.graphNorm = (threeArmTree 4 2 1).graphNorm := hnorm
  rcases exists_arms_of_walkCount (p := 4) (q := 2) (r := 1) hΓ (by omega)
    (.inl ⟨by omega, le_rfl⟩) hwalk with ⟨h, -⟩ | ⟨-, b, c, hiso, hlist⟩
  · omega
  rw [hnorm'] at hlist
  rcases hlist with ⟨k, hk, hab⟩ | ⟨hk, hab⟩ | ⟨hk, -⟩ | ⟨-, hab⟩
  · have hx := ArmAngle.typeE8.eq_of_graphNorm_eq (ArmAngle.typeD k) hk
    simp only [ArmAngle.typeE8, ArmAngle.typeD] at hx
    field_simp at hx
    norm_cast at hx
    omega
  · omega
  · have hx := ArmAngle.typeE8.eq_of_graphNorm_eq ArmAngle.typeE7 hk
    simp only [ArmAngle.typeE8, ArmAngle.typeE7] at hx
    linarith [Real.pi_pos]
  · rcases hab with ⟨-, rfl, rfl⟩ | ha
    · exact hiso
    · omega

end Subfactor
