/-
Diagonal exchanges of triangulations are mutations of the exchange matrix and of the orientation
matrix.
-/
import Canon.Lemmas.Cluster.Mutation
import Canon.Lemmas.Surface.DartPattern.OrientationMatrix
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Surface.IdealTriangulation.Moves

/-!
# A diagonal exchange is a mutation

For a labelling of the sides of finitely many triangles without interior vertices, the diagonal
exchange `Surface.flipSide` in the square of two faces glued along an edge changes the
skew-adjacency matrix by the matrix mutation at that edge, and the orientation matrix `Λ` into
`Eᵀ * Λ * E` for the matrix `E` of Berenstein and Zelevinsky.  The first is the rule of Fomin,
Shapiro and Thurston for the exchange matrices of the triangulations of a surface; together they
say that the quantum seeds of the triangulations of a marked surface all of whose marked points
lie on the boundary are mutations of one another (Muller, Theorem 7.9).

The proofs identify the labelling after the exchange with the flip of the dart pattern of the
labelling.  For the skew-adjacency matrix the rule is `Surface.DartPattern.NoPuncture.adj_flip`.
For the orientation matrix, the entry at a label `i` and the label of a dart is the sum of the
excesses of `i` at the two corners of the dart, where the excess at a corner counts the darts
labelled `i` that start at or before the corner minus those that end at or after it; a flip
moves the excesses of the labels other than that of the flipped dart in a simple way.

## Main results

* `Surface.DartPattern.skewAdjacency_flipSide_of_noPuncture`,
  `Surface.DartPattern.orientationMatrix_flipSide_of_noPuncture`: the two rules for side
  labellings.
* `Surface.DartPattern.NoPuncture.ori_flip`: the rule for the orientation matrix of a labelled
  dart pattern.
* `Surface.DartPattern.existsUnique_flipSide_iff`: a diagonal exchange does not change which
  edges are a side of one face only.
* `Surface.DartPattern.side_injective_of_noPuncture`,
  `Surface.DartPattern.flipSide_injective_of_noPuncture`,
  `Surface.IdealTriangulation.IsDiagonalExchange.side_injective`: without interior vertices no
  triangle is folded, before and after a diagonal exchange.
* `Surface.IdealTriangulation.IsDiagonalExchange.skewAdjacency_eq`,
  `Surface.IdealTriangulation.IsDiagonalExchange.exchangeMatrix_apply`,
  `Surface.IdealTriangulation.IsDiagonalExchange.orientationMatrix_eq`: the rules for two ideal
  triangulations related by a diagonal exchange, all the ideal vertices lying on the boundary.
-/

open Finset

namespace Cluster

open Matrix in
/-- The conjugate of a skew-symmetric matrix by the identity plus a matrix with a single
nonzero column `c`, the column of `k`: only the row and the column of `k` change, by the products
of `c` with the matrix. -/
theorem transpose_mul_mul_one_add_vecMulVec_apply {p : Type*} [Fintype p] [DecidableEq p]
    (Λ : Matrix p p ℤ) (hΛ : ∀ i j, Λ i j = -Λ j i) (c : p → ℤ) (k i j : p) :
    ((1 + vecMulVec c (Pi.single k 1) : Matrix p p ℤ)ᵀ * Λ *
      (1 + vecMulVec c (Pi.single k 1))) i j =
      Λ i j + (if i = k then (c ᵥ* Λ) j else 0) + (if j = k then (Λ *ᵥ c) i else 0) := by
  have h0 : (c ᵥ* Λ) ⬝ᵥ c = 0 := by
    have h1 : (c ᵥ* Λ) ⬝ᵥ c = ∑ a, ∑ b, c b * Λ b a * c a := by
      simp only [dotProduct, vecMul, Finset.sum_mul]
    have h2 : ∑ a, ∑ b, c b * Λ b a * c a = -∑ a, ∑ b, c b * Λ b a * c a := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hΛ a b]
      ring
    rw [h1]
    linarith
  rw [transpose_add, transpose_one, transpose_vecMulVec, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, vecMulVec_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul_vecMulVec, h0]
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.single_apply, zero_smul, Pi.zero_apply,
    mul_zero, add_zero]
  split_ifs <;> ring

end Cluster

namespace Surface

namespace DartPattern

section Labels

variable {E : Type*} {F : Type*} [DecidableEq F] (side : F → Fin 3 → E)

/-- The diagonal exchange does not change the sides of the faces outside the square. -/
theorem flipSide_of_ne {f₁ f₂ f : F} (k₁ k₂ k : Fin 3) (h1 : f ≠ f₁) (h2 : f ≠ f₂) :
    flipSide side f₁ k₁ f₂ k₂ f k = side f k := by
  simp [flipSide, h1, h2]

/-- The diagonal exchange permutes the labels of the sides: the new label of a side is the old
label of its image under the cyclic permutation of the four sides of the square. -/
theorem flipSide_eq_comp_cycle4 {f₁ f₂ : F} (k₁ k₂ : Fin 3) (hne : f₁ ≠ f₂) (p : F × Fin 3) :
    flipSide side f₁ k₁ f₂ k₂ p.1 p.2 =
      side (cycle4 (f₁, k₁ + 1) (f₂, k₂ + 2) (f₂, k₂ + 1) (f₁, k₁ + 2) p).1
        (cycle4 (f₁, k₁ + 1) (f₂, k₂ + 2) (f₂, k₂ + 1) (f₁, k₁ + 2) p).2 := by
  have k1 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  have hab : ((f₁, k₁ + 1) : F × Fin 3) ≠ (f₂, k₂ + 2) := fun h => hne (congrArg Prod.fst h)
  have hac : ((f₁, k₁ + 1) : F × Fin 3) ≠ (f₂, k₂ + 1) := fun h => hne (congrArg Prod.fst h)
  have had : ((f₁, k₁ + 1) : F × Fin 3) ≠ (f₁, k₁ + 2) := fun h => k1 _ (congrArg Prod.snd h)
  have hbc : ((f₂, k₂ + 2) : F × Fin 3) ≠ (f₂, k₂ + 1) := fun h => k1 _ (congrArg Prod.snd h).symm
  have hbd : ((f₂, k₂ + 2) : F × Fin 3) ≠ (f₁, k₁ + 2) := fun h => hne (congrArg Prod.fst h).symm
  have hcd : ((f₂, k₂ + 1) : F × Fin 3) ≠ (f₁, k₁ + 2) := fun h => hne (congrArg Prod.fst h).symm
  obtain ⟨f, k⟩ := p
  by_cases h1 : (f, k) = (f₁, k₁ + 1)
  · rw [h1, cycle4_fst had hbd hcd]
    simp [flipSide, hne]
  by_cases h2 : (f, k) = (f₁, k₁ + 2)
  · rw [h2, cycle4_fth hac hbc]
    simp [flipSide, hne, (k1 k₁).symm]
  by_cases h3 : (f, k) = (f₂, k₂ + 1)
  · rw [h3, cycle4_trd hac hcd]
    simp [flipSide, hne, hne.symm]
  by_cases h4 : (f, k) = (f₂, k₂ + 2)
  · rw [h4, cycle4_snd hab hbc hbd]
    simp [flipSide, hne, hne.symm, (k1 k₂).symm]
  · rw [cycle4_of_ne h1 h4 h3 h2]
    simp only [Prod.mk.injEq, not_and] at h1 h2 h3 h4
    simp only [flipSide, if_neg hne]
    rw [if_neg (fun h => h1 h.1 h.2), if_neg (fun h => h2 h.1 h.2), if_neg (fun h => h3 h.1 h.2),
      if_neg (fun h => h4 h.1 h.2)]

/-- The diagonal exchange does not change which labels are carried by exactly one side. -/
theorem existsUnique_flipSide_iff (f₁ f₂ : F) (k₁ k₂ : Fin 3) (e : E) :
    (∃! p : F × Fin 3, flipSide side f₁ k₁ f₂ k₂ p.1 p.2 = e) ↔
      ∃! p : F × Fin 3, side p.1 p.2 = e := by
  by_cases hne : f₁ = f₂
  · simp [flipSide, hne]
  · simp only [flipSide_eq_comp_cycle4 side k₁ k₂ hne]
    exact (cycle4 (f₁, k₁ + 1) (f₂, k₂ + 2) (f₂, k₂ + 1) (f₁, k₁ + 2)).existsUnique_congr_right
      (q := fun r : F × Fin 3 => side r.1 r.2 = e)

end Labels

section Injective

variable {E : Type*} {F : Type*} (side : F → Fin 3 → E)
  (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r)

/-- In a labelling without interior vertices no triangle is folded: the three sides of every
face carry three different labels. -/
theorem side_injective_of_noPuncture (hP : (ofSide side h0).NoPuncture) (f : F) :
    Function.Injective (side f) := by
  have k1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  refine Surface.injective_of_forall_ne_add_one fun k h => ?_
  have htw : (ofSide side h0).tw (f, k) = (f, k + 1) :=
    sideTwin_eq_of side h0 (fun h' => k1 k (congrArg Prod.snd h')) h.symm
  exact hP.tw_ne_nx (f, k) htw

/-- In a labelling without interior vertices the diagonal exchange in the square of two
different faces glued along an edge creates no folded triangle: the three sides of every face
of the new labelling carry three different labels. -/
theorem flipSide_injective_of_noPuncture [DecidableEq F] (hP : (ofSide side h0).NoPuncture)
    {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂) (h : side f₁ k₁ = side f₂ k₂) (f : F) :
    Function.Injective (flipSide side f₁ k₁ f₂ k₂ f) := by
  have hinj := side_injective_of_noPuncture side h0 hP
  have k1 : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide
  have k3 : ∀ k l : Fin 3, k = l ∨ k = l + 1 ∨ k = l + 2 := by decide
  have k4 : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k := by decide
  have htw : (ofSide side h0).tw (f₁, k₁) = (f₂, k₂) :=
    sideTwin_eq_of side h0 (fun h' => hne (congrArg Prod.fst h').symm) h.symm
  have hx : (ofSide side h0).tw (f₁, k₁) ≠ (f₁, k₁) := by
    rw [htw]
    exact fun h' => hne (congrArg Prod.fst h').symm
  have hx' : (ofSide side h0).tw (f₂, k₂) ≠ (f₂, k₂) := by
    rw [← htw]
    exact (ofSide side h0).tw_tw_ne hx
  have htw' : (ofSide side h0).tw (f₂, k₂) = (f₁, k₁) := by
    rw [← htw, (ofSide side h0).tw_tw]
  -- the side after the diagonal in one face is not glued to the side before it in the other
  have hc : side f₁ (k₁ + 2) ≠ side f₂ (k₂ + 1) := by
    intro hs
    have h1 : (ofSide side h0).tw (f₂, k₂ + 1) = (f₁, k₁ + 2) :=
      sideTwin_eq_of side h0 (fun h' => hne (congrArg Prod.fst h')) hs
    have h2 : (ofSide side h0).tw (f₂, k₂ + 1) ≠ (f₂, k₂ + 1) := by
      rw [h1]
      exact fun h' => hne (congrArg Prod.fst h')
    have d1 : (ofSide side h0).dist (f₁, k₁) = (ofSide side h0).dist (f₂, k₂ + 1) + 1 := by
      have := hP.dist_rot hx
      rw [DartPattern.rot, htw] at this
      exact this
    have d2 : (ofSide side h0).dist (f₂, k₂ + 1) =
        (ofSide side h0).dist (f₁, k₁ + 2 + 1) + 1 := by
      have := hP.dist_rot h2
      rw [DartPattern.rot, h1] at this
      exact this
    rw [(k4 k₁).2] at d2
    omega
  have hd : side f₂ (k₂ + 2) ≠ side f₁ (k₁ + 1) := by
    intro hs
    have h1 : (ofSide side h0).tw (f₁, k₁ + 1) = (f₂, k₂ + 2) :=
      sideTwin_eq_of side h0 (fun h' => hne (congrArg Prod.fst h').symm) hs
    have h2 : (ofSide side h0).tw (f₁, k₁ + 1) ≠ (f₁, k₁ + 1) := by
      rw [h1]
      exact fun h' => hne (congrArg Prod.fst h').symm
    have d1 : (ofSide side h0).dist (f₂, k₂) = (ofSide side h0).dist (f₁, k₁ + 1) + 1 := by
      have := hP.dist_rot hx'
      rw [DartPattern.rot, htw'] at this
      exact this
    have d2 : (ofSide side h0).dist (f₁, k₁ + 1) =
        (ofSide side h0).dist (f₂, k₂ + 2 + 1) + 1 := by
      have := hP.dist_rot h2
      rw [DartPattern.rot, h1] at this
      exact this
    rw [(k4 k₂).2] at d2
    omega
  by_cases hf1 : f = f₁
  · subst hf1
    refine Surface.injective_of_forall_ne_add_one fun k => ?_
    rcases k3 k k₁ with rfl | rfl | rfl
    · simp only [flipSide, true_and, (k1 k).1.symm, (k1 k).2.1.symm, hne, false_and,
        if_false, if_true]
      exact fun h' => (k1 k).2.1 (hinj f h').symm
    · simp only [flipSide, true_and, (k4 k₁).1, (k1 k₁).2.2.symm, (k1 k₁).2.2, hne,
        false_and, if_false, if_true]
      exact hc
    · simp only [flipSide, true_and, (k4 k₁).2, (k1 k₁).1.symm, (k1 k₁).2.1.symm,
        (k1 k₁).2.2, hne, false_and, if_false, if_true]
      rw [h]
      exact fun h' => (k1 k₂).1 (hinj f₂ h')
  by_cases hf2 : f = f₂
  · subst hf2
    refine Surface.injective_of_forall_ne_add_one fun k => ?_
    rcases k3 k k₂ with rfl | rfl | rfl
    · simp only [flipSide, if_neg hne, true_and, (k1 k).1.symm, (k1 k).2.1.symm, hf1, false_and,
        if_false, if_true]
      exact fun h' => (k1 k).2.1 (hinj f h').symm
    · simp only [flipSide, if_neg hne, true_and, (k4 k₂).1, (k1 k₂).2.2.symm, (k1 k₂).2.2, hf1,
        false_and, if_false, if_true]
      exact hd
    · simp only [flipSide, if_neg hne, true_and, (k4 k₂).2, (k1 k₂).1.symm, (k1 k₂).2.1.symm,
        (k1 k₂).2.2, hf1, false_and, if_false, if_true]
      rw [← h]
      exact fun h' => (k1 k₁).1 (hinj f₁ h')
  · have : flipSide side f₁ k₁ f₂ k₂ f = side f := by
      funext k
      exact flipSide_of_ne side k₁ k₂ k hf1 hf2
    rw [this]
    exact hinj f

end Injective

section Matrix

variable {E : Type*} {F : Type*} [Fintype F] [DecidableEq F] [DecidableEq E]
  (side : F → Fin 3 → E)
  (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r)

/-- The diagonal exchange of a side labelling is the flip of its dart pattern: in a labelling
without interior vertices, the skew-adjacency matrix of the labelling after the diagonal exchange
in the square of two faces glued along an edge is the signed adjacency matrix of the flipped dart
pattern. -/
theorem skewAdjacency_flipSide_eq_adj_flip (hP : (ofSide side h0).NoPuncture) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂) (h : side f₁ k₁ = side f₂ k₂) :
    skewAdjacency (flipSide side f₁ k₁ f₂ k₂) =
      adj ((ofSide side h0).flip (f₁, k₁)) (fun p : F × Fin 3 => side p.1 p.2) := by
  have htw : (ofSide side h0).tw (f₁, k₁) = (f₂, k₂) :=
    sideTwin_eq_of side h0 (fun h' => hne (congrArg Prod.fst h').symm) h.symm
  have hx : (ofSide side h0).tw (f₁, k₁) ≠ (f₁, k₁) := by
    rw [htw]
    exact fun h' => hne (congrArg Prod.fst h').symm
  have FF := hP.flipFacts hx
  have e1 := FF.nx_x
  have e2 := FF.nx_a
  have e3 := FF.nx_b
  have e4 := FF.nx_x'
  have e5 := FF.nx_c
  have e6 := FF.nx_d
  rw [htw] at e1 e3 e4 e5 e6
  simp only [ofSide_nx] at e1 e2 e3 e4 e5 e6
  have k1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have k2 : ∀ k : Fin 3, k + 1 + 1 ≠ k := by decide
  have k4 : ∀ k : Fin 3, k + 1 + 1 + 1 = k := by decide
  have k5 : ∀ k : Fin 3, k + 2 = k + 1 + 1 := by decide
  have k6 : ∀ k l : Fin 3, k = l ∨ k = l + 1 ∨ k = l + 1 + 1 := by decide
  ext i j
  simp only [skewAdjacency, adj, Matrix.of_apply]
  rw [← Fintype.sum_prod_type (f := fun p : F × Fin 3 =>
    ((if flipSide side f₁ k₁ f₂ k₂ p.1 p.2 = i ∧ flipSide side f₁ k₁ f₂ k₂ p.1 (p.2 + 1) = j
      then (1 : ℤ) else 0) -
    (if flipSide side f₁ k₁ f₂ k₂ p.1 p.2 = j ∧ flipSide side f₁ k₁ f₂ k₂ p.1 (p.2 + 1) = i
      then 1 else 0)))]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, FF.sum_eq]
  · rw [htw]
    simp only [ofSide_nx, e1, e2, e3, e4, e5, e6, flipSide, k1, k4, k5,
      hne, hne.symm, Ne.symm (k1 _), Ne.symm (k2 _), h, and_false,
      false_and, if_true, if_false, and_self]
    ring
  · intro d h1 h2 h3 h4 h5 h6
    have hnx := flip_nx_of_ne (P := ofSide side h0) h1 h2 h3 h4 h5 h6
    rw [htw] at h4 h5 h6
    simp only [ofSide_nx] at h2 h3 h5 h6 hnx
    obtain ⟨f, k⟩ := d
    have hf1 : f ≠ f₁ := by
      rintro rfl
      rcases k6 k k₁ with rfl | rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl
    have hf2 : f ≠ f₂ := by
      rintro rfl
      rcases k6 k k₂ with rfl | rfl | rfl
      · exact h4 rfl
      · exact h5 rfl
      · exact h6 rfl
    simp only [flipSide_of_ne side _ _ _ hf1 hf2, hnx, sub_self]

/-- **A diagonal exchange is a mutation, for side labellings.**  For a labelling of the sides of
finitely many triangles with no label used three times and without interior vertices, the
diagonal exchange in the square of two different faces glued along an edge changes the
skew-adjacency matrix by the matrix mutation at that edge. -/
theorem skewAdjacency_flipSide_of_noPuncture (hP : (ofSide side h0).NoPuncture) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂) (h : side f₁ k₁ = side f₂ k₂) :
    skewAdjacency (flipSide side f₁ k₁ f₂ k₂) =
      Cluster.matrixMutation id (skewAdjacency side) (side f₁ k₁) := by
  have htw : (ofSide side h0).tw (f₁, k₁) = (f₂, k₂) :=
    sideTwin_eq_of side h0 (fun h' => hne (congrArg Prod.fst h').symm) h.symm
  have hx : (ofSide side h0).tw (f₁, k₁) ≠ (f₁, k₁) := by
    rw [htw]
    exact fun h' => hne (congrArg Prod.fst h').symm
  rw [skewAdjacency_flipSide_eq_adj_flip side h0 hP hne h,
    hP.adj_flip (isLabelling_ofSide side h0) hx, adj_ofSide]

end Matrix

section Excess

variable {D E : Type*} [Fintype D] [DecidableEq E] {P : DartPattern D} {lab : D → E}

/-- The entries of the orientation matrix in the column of a label that no dart carries
vanish. -/
theorem ori_of_forall_ne (P : DartPattern D) (lab : D → E) (i : E) {j : E}
    (h : ∀ d, lab d ≠ j) : ori P lab i j = 0 := by
  classical
  simp only [ori, Matrix.of_apply]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => ?_
  rw [ind_of_ne (h _), ind_of_ne (h _)]
  simp

omit [Fintype D] [DecidableEq E] in
/-- The corners at or after the corner of a boundary dart are the corners of its vertex. -/
theorem NoPuncture.before_iff_out_eq (hP : P.NoPuncture) {o c' : D} (ho : P.tw o = o) :
    P.Before o c' ↔ P.out c' = o := by
  constructor
  · intro h
    induction h with
    | refl => exact out_of_bdry ho
    | tail _ hstep ih =>
      obtain ⟨hq, rfl⟩ := hstep
      rw [← ih]
      exact (hP.out_rot hq).symm
  · rintro rfl
    have key : ∀ {n : ℕ} {d b : D}, P.Reach n d b → P.Before b d := by
      intro n d b h
      induction h with
      | base _ => exact before_refl P _
      | step hd _ ih => exact Relation.ReflTransGen.tail ih ⟨hd, rfl⟩
    exact key (hP.reach c')

open Classical in
/-- The ends at or after the corner of a boundary dart are the darts whose head lies at its
vertex. -/
theorem NoPuncture.endsAfter_of_bdry (hP : P.NoPuncture) (i : E) {o : D} (ho : P.tw o = o) :
    endsAfter P lab i o = ∑ e, if P.out (P.nx e) = o then ind (lab e) i else 0 := by
  unfold endsAfter
  rw [← Equiv.sum_comp P.nx]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [P.nx_cube]
  by_cases h : P.out (P.nx e) = o
  · rw [if_pos h, if_pos ((hP.before_iff_out_eq ho).2 h)]
  · rw [if_neg h, if_neg fun h' => h ((hP.before_iff_out_eq ho).1 h')]

/-- The excess, at a corner, of the darts labelled `i` that start at that corner or before it
over the darts labelled `i` that end at that corner or after it. -/
noncomputable def excess (P : DartPattern D) (lab : D → E) (i : E) (c : D) : ℤ :=
  startsBefore P lab i c - endsAfter P lab i c

/-- The excess grows by twice the indicator of the label across an interior dart. -/
theorem NoPuncture.excess_of_interior (hP : P.NoPuncture) (hlab : IsLabelling P lab) (i : E)
    {q : D} (hq : P.tw q ≠ q) :
    excess P lab i q = excess P lab i (P.rot q) + 2 * ind (lab q) i := by
  unfold excess
  rw [hP.startsBefore_of_interior i hq, hP.endsAfter_rot hlab i hq]
  ring

/-- The entry of the orientation matrix at a label `i` and the label of a dart: the sum of the
excesses at the two corners of the dart. -/
theorem NoPuncture.ori_apply_lab_eq_excess (hP : P.NoPuncture) (hlab : IsLabelling P lab)
    (i : E) (o : D) : ori P lab i (lab o) = excess P lab i o + excess P lab i (P.nx o) :=
  hP.ori_apply_lab hlab i o

end Excess

section OriFlip

variable {D E : Type*} [Fintype D] [DecidableEq D] [DecidableEq E] {P : DartPattern D}
  {lab : D → E}

/-- The excess that the flip at `x` gives to a corner, in terms of the pattern before the flip:
the corners of `x` and of its twin take the excesses of the third darts of their triangles, and
the other corners keep theirs. -/
noncomputable def flipExcess (P : DartPattern D) (lab : D → E) (x : D) (i : E) (e : D) : ℤ :=
  if e = x then excess P lab i (P.nx (P.nx x))
  else if e = P.tw x then excess P lab i (P.nx (P.nx (P.tw x)))
  else excess P lab i e

/-- The expected excess at the head of a dart, after the flip at `x`, is the excess at its head
before the flip, for every dart other than `x` and its twin and every label other than that of
`x`. -/
theorem NoPuncture.flipExcess_nx (hP : P.NoPuncture) (hlab : IsLabelling P lab) {x : D}
    (hx : P.tw x ≠ x) {i : E} (hi : i ≠ lab x) {t : D} (ht : t ≠ x) (ht' : t ≠ P.tw x) :
    flipExcess P lab x i ((P.flip x).nx t) = excess P lab i (P.nx t) := by
  have F := hP.flipFacts hx
  have hk : ind (lab x) i = 0 := ind_of_ne (Ne.symm hi)
  have hk' : ind (lab (P.tw x)) i = 0 := by rw [hlab.lab_tw]; exact hk
  have hWx : excess P lab i x = excess P lab i (P.nx (P.tw x)) := by
    have h := hP.excess_of_interior hlab i hx
    rwa [hk, mul_zero, add_zero, rot] at h
  have hWx' : excess P lab i (P.tw x) = excess P lab i (P.nx x) := by
    have h := hP.excess_of_interior hlab i (P.tw_tw_ne hx)
    rwa [hk', mul_zero, add_zero, rot, P.tw_tw] at h
  unfold flipExcess
  by_cases ha : t = P.nx x
  · rw [ha, F.nx_a, if_pos rfl]
  by_cases hb : t = P.nx (P.nx x)
  · rw [hb, F.nx_b, if_neg F.x_c.symm, if_neg F.x'_c.symm, P.nx_cube, hWx]
  by_cases hc : t = P.nx (P.tw x)
  · rw [hc, F.nx_c, if_neg (Ne.symm F.x_x'), if_pos rfl]
  by_cases hd : t = P.nx (P.nx (P.tw x))
  · rw [hd, F.nx_d, if_neg F.x_a.symm, if_neg F.x'_a.symm, P.nx_cube, hWx']
  · rw [flip_nx_of_ne ht ha hb ht' hc hd, if_neg, if_neg]
    · intro h
      refine hd ?_
      have := congrArg (fun y => P.nx (P.nx y)) h
      simpa [P.nx_cube] using this
    · intro h
      refine hb ?_
      have := congrArg (fun y => P.nx (P.nx y)) h
      simpa [P.nx_cube] using this

/-- **The excess after a flip.**  In a pattern without interior vertices, for a label other than
that of the flipped dart `x`, the flip does not change the excess at the corners other than those
of `x` and its twin, and gives these two corners the excesses of the third darts of their
triangles. -/
theorem NoPuncture.excess_flip (hP : P.NoPuncture) (hlab : IsLabelling P lab) {x : D}
    (hx : P.tw x ≠ x) {i : E} (hi : i ≠ lab x) (e : D) :
    excess (P.flip x) lab i e = flipExcess P lab x i e := by
  have F := hP.flipFacts hx
  have hP' := hP.flip hx
  have hlab' : IsLabelling (P.flip x) lab := hlab
  have hk : ind (lab x) i = 0 := ind_of_ne (Ne.symm hi)
  have hk' : ind (lab (P.tw x)) i = 0 := by rw [hlab.lab_tw]; exact hk
  refine hP'.induction (C := fun e => excess (P.flip x) lab i e = flipExcess P lab x i e)
    (fun b hb => ?_) (fun q hq ih => ?_) e
  · have hb' : P.tw b = b := hb
    have h1 : b ≠ x := fun h => hx (h ▸ hb')
    have h2 : b ≠ P.tw x := fun h => P.tw_tw_ne hx (h ▸ hb')
    rw [flipExcess, if_neg h1, if_neg h2]
    unfold excess
    rw [startsBefore_of_bdry i hb, startsBefore_of_bdry i hb', hP'.endsAfter_of_bdry i hb,
      hP.endsAfter_of_bdry i hb']
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e = x
    · rw [he, hk]
      simp
    by_cases he' : e = P.tw x
    · rw [he', hk']
      simp
    rw [hP.out_flip_nx hx he he']
  · have hq' : P.tw q ≠ q := hq
    rw [hP'.excess_of_interior hlab' i hq, ih, flip_rot]
    by_cases h1 : q = x
    · rw [h1, F.nx_x', hk, flipExcess, if_neg F.x_b.symm, if_neg F.x'_b.symm, flipExcess,
        if_pos rfl]
      ring
    by_cases h2 : q = P.tw x
    · rw [h2, P.tw_tw, F.nx_x, hk', flipExcess, if_neg F.x_d.symm, if_neg F.x'_d.symm,
        flipExcess, if_neg (Ne.symm F.x_x'), if_pos rfl]
      ring
    · have t1 : P.tw q ≠ x := fun h => h2 (by rw [← h, P.tw_tw])
      have t2 : P.tw q ≠ P.tw x := fun h => h1 (P.tw_injective h)
      rw [hP.flipExcess_nx hlab hx hi t1 t2, flipExcess, if_neg h1, if_neg h2,
        hP.excess_of_interior hlab i hq', rot]

/-- A flip does not change the entries of the orientation matrix at two labels other than that
of the flipped dart. -/
theorem NoPuncture.ori_flip_of_ne (hP : P.NoPuncture) (hlab : IsLabelling P lab) {x : D}
    (hx : P.tw x ≠ x) {i j : E} (hi : i ≠ lab x) (hj : j ≠ lab x) :
    ori (P.flip x) lab i j = ori P lab i j := by
  have hlab' : IsLabelling (P.flip x) lab := hlab
  by_cases h : ∃ o, lab o = j
  · obtain ⟨o, rfl⟩ := h
    have ho : o ≠ x := fun h => hj (by rw [h])
    have ho' : o ≠ P.tw x := fun h => hj (by rw [h, hlab.lab_tw])
    rw [(hP.flip hx).ori_apply_lab_eq_excess hlab' i o, hP.ori_apply_lab_eq_excess hlab i o,
      hP.excess_flip hlab hx hi, hP.excess_flip hlab hx hi, hP.flipExcess_nx hlab hx hi ho ho',
      flipExcess, if_neg ho, if_neg ho']
  · have h' : ∀ d, lab d ≠ j := fun d hd => h ⟨d, hd⟩
    rw [ori_of_forall_ne _ _ _ h', ori_of_forall_ne _ _ _ h']

/-- The column of the label of the flipped dart in the orientation matrix after a flip: for the
flip at `x`, in the triangles `x, a, b` and `tw x, c, d`, the entry at a label `i` other than
that of `x` is the sum of the entries at the labels of `b` and `d`, minus the entry at the label
of `x`. -/
theorem NoPuncture.ori_flip_lab (hP : P.NoPuncture) (hlab : IsLabelling P lab) {x : D}
    (hx : P.tw x ≠ x) {i : E} (hi : i ≠ lab x) :
    ori (P.flip x) lab i (lab x) = -ori P lab i (lab x) + ori P lab i (lab (P.nx (P.nx x))) +
      ori P lab i (lab (P.nx (P.nx (P.tw x)))) := by
  have F := hP.flipFacts hx
  have hlab' : IsLabelling (P.flip x) lab := hlab
  have hk' : ind (lab (P.tw x)) i = 0 := by rw [hlab.lab_tw]; exact ind_of_ne (Ne.symm hi)
  have hWx' : excess P lab i (P.tw x) = excess P lab i (P.nx x) := by
    have h := hP.excess_of_interior hlab i (P.tw_tw_ne hx)
    rwa [hk', mul_zero, add_zero, rot, P.tw_tw] at h
  rw [(hP.flip hx).ori_apply_lab_eq_excess hlab' i x, hP.ori_apply_lab_eq_excess hlab i x,
    hP.ori_apply_lab_eq_excess hlab i (P.nx (P.nx x)),
    hP.ori_apply_lab_eq_excess hlab i (P.nx (P.nx (P.tw x))),
    hP.excess_flip hlab hx hi, hP.excess_flip hlab hx hi, F.nx_x, P.nx_cube, P.nx_cube,
    flipExcess, if_pos rfl, flipExcess, if_neg F.x_d.symm, if_neg F.x'_d.symm, hWx']
  ring

/-- **The orientation matrix after a flip, entries.**  For the flip at an interior dart `x`, in
the triangles `x, a, b` and `tw x, c, d`, of a pattern without interior vertices: with `k` the
label of `x` and `β`, `δ` the labels of `b`, `d`, the new matrix is
`Λ' i j = Λ i j + [i = k] (Λ β j + Λ δ j - 2 Λ k j) + [j = k] (Λ i β + Λ i δ - 2 Λ i k)`. -/
theorem NoPuncture.ori_flip_apply (hP : P.NoPuncture) (hlab : IsLabelling P lab) {x : D}
    (hx : P.tw x ≠ x) (i j : E) :
    ori (P.flip x) lab i j = ori P lab i j +
      ind (lab x) i * (ori P lab (lab (P.nx (P.nx x))) j +
        ori P lab (lab (P.nx (P.nx (P.tw x)))) j - 2 * ori P lab (lab x) j) +
      ind (lab x) j * (ori P lab i (lab (P.nx (P.nx x))) +
        ori P lab i (lab (P.nx (P.nx (P.tw x)))) - 2 * ori P lab i (lab x)) := by
  have s1 := ori_skew P lab (lab x) (lab x)
  by_cases hi : i = lab x <;> by_cases hj : j = lab x
  · subst hi hj
    have s2 := ori_skew (P.flip x) lab (lab x) (lab x)
    have s3 := ori_skew P lab (lab (P.nx (P.nx x))) (lab x)
    have s4 := ori_skew P lab (lab (P.nx (P.nx (P.tw x)))) (lab x)
    rw [ind_self]
    linarith
  · subst hi
    rw [ind_self, ind_of_ne (Ne.symm hj), ori_skew (P.flip x) lab, hP.ori_flip_lab hlab hx hj,
      ori_skew P lab j (lab x), ori_skew P lab j (lab (P.nx (P.nx x))),
      ori_skew P lab j (lab (P.nx (P.nx (P.tw x))))]
    ring
  · subst hj
    rw [ind_self, ind_of_ne (Ne.symm hi), hP.ori_flip_lab hlab hx hi]
    ring
  · rw [ind_of_ne (Ne.symm hi), ind_of_ne (Ne.symm hj), hP.ori_flip_of_ne hlab hx hi hj]
    ring

/-- The column of the label of an interior dart `x` in the signed adjacency matrix of a pattern
without interior vertices: in the triangles `x, a, b` and `tw x, c, d`, the darts `b` and `d`
count `+1` and the darts `a` and `c` count `-1`. -/
theorem NoPuncture.adj_apply_lab (hP : P.NoPuncture) (hlab : IsLabelling P lab) {x : D}
    (hx : P.tw x ≠ x) (j : E) :
    adj P lab j (lab x) = ind (lab (P.nx (P.nx x))) j + ind (lab (P.nx (P.nx (P.tw x)))) j -
      (ind (lab (P.nx x)) j + ind (lab (P.nx (P.tw x))) j) := by
  have F := hP.flipFacts hx
  have hne : ∀ {p q : D}, p ≠ q → P.tw p ≠ q → lab p ≠ lab q := fun {p q} h1 h2 h =>
    ((hlab p q).1 h).elim (fun h3 => h1 h3.symm) (fun h3 => h2 h3.symm)
  have uA : lab x ≠ lab (P.nx x) := hne F.x_a F.x'_a
  have uB : lab x ≠ lab (P.nx (P.nx x)) := hne F.x_b F.x'_b
  have uC : lab x ≠ lab (P.nx (P.tw x)) := hne F.x_c F.x'_c
  have uD : lab x ≠ lab (P.nx (P.nx (P.tw x))) := hne F.x_d F.x'_d
  rw [adj_apply, F.sum_eq]
  · simp only [P.nx_cube, hlab.lab_tw x, ind_self, ind_of_ne uA.symm, ind_of_ne uB.symm,
      ind_of_ne uC.symm, ind_of_ne uD.symm]
    ring
  · intro d h1 h2 h3 h4 h5 h6
    have e1 : lab d ≠ lab x := (hne h1.symm (Ne.symm h4)).symm
    have e2 : lab (P.nx d) ≠ lab x := by
      refine (hne (fun h => h3 ?_) (fun h => h6 ?_)).symm
      · rw [h, P.nx_cube]
      · rw [h, P.nx_cube]
    rw [ind_of_ne e1, ind_of_ne e2]
    ring

/-- The positive part of the column of the label of an interior dart `x` in the signed adjacency
matrix: the indicators of the labels of the third darts of the two triangles at `x`. -/
theorem NoPuncture.max_adj_apply_lab (hP : P.NoPuncture) (hlab : IsLabelling P lab) {x : D}
    (hx : P.tw x ≠ x) (j : E) :
    max (adj P lab j (lab x)) 0 =
      ind (lab (P.nx (P.nx x))) j + ind (lab (P.nx (P.nx (P.tw x)))) j := by
  have F := hP.flipFacts hx
  have hne : ∀ {p q : D}, p ≠ q → P.tw p ≠ q → lab p ≠ lab q := fun {p q} h1 h2 h =>
    ((hlab p q).1 h).elim (fun h3 => h1 h3.symm) (fun h3 => h2 h3.symm)
  have AB : lab (P.nx x) ≠ lab (P.nx (P.nx x)) := hne F.a_b (hP.tw_ne_nx _)
  have AD : lab (P.nx x) ≠ lab (P.nx (P.nx (P.tw x))) := hne F.a_d (hP.tw_nx_ne hx)
  have CD : lab (P.nx (P.tw x)) ≠ lab (P.nx (P.nx (P.tw x))) := hne F.c_d (hP.tw_ne_nx _)
  have CB : lab (P.nx (P.tw x)) ≠ lab (P.nx (P.nx x)) := by
    refine hne F.b_c.symm ?_
    have := hP.tw_nx_ne (P.tw_tw_ne hx)
    rwa [P.tw_tw] at this
  rw [hP.adj_apply_lab hlab hx]
  refine max_sub_of_mul_eq_zero (add_nonneg (ind_nonneg _ _) (ind_nonneg _ _))
    (add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) ?_
  have h1 := ind_mul_ind_of_ne AB j
  have h2 := ind_mul_ind_of_ne AD j
  have h3 := ind_mul_ind_of_ne CB j
  have h4 := ind_mul_ind_of_ne CD j
  linear_combination h1 + h2 + h3 + h4

omit [Fintype D] [DecidableEq D] in
/-- A sum weighted by the indicator of a label is the value at the label. -/
theorem sum_ind_mul [Fintype E] (p : E) (f : E → ℤ) : ∑ a, ind p a * f a = f p := by
  simp [ind]

open Matrix in
/-- **The orientation matrix after a flip** (Muller, Theorem 7.9).  In a pattern without
interior vertices, the flip at an interior dart changes the orientation matrix `Λ` into
`Eᵀ * Λ * E`, where `E` is the matrix of Berenstein and Zelevinsky for the mutation at the label
of the dart of any matrix whose column at that label is the column of the signed adjacency
matrix: the rule for the compatibility matrix of a mutated quantum seed. -/
theorem NoPuncture.ori_flip [Fintype E] (hP : P.NoPuncture) (hlab : IsLabelling P lab) {x : D}
    (hx : P.tw x ≠ x) {ex : Finset E} (hk : lab x ∈ ex) (B : Matrix E ex ℤ)
    (hB : ∀ j, B j ⟨lab x, hk⟩ = adj P lab j (lab x)) :
    ori (P.flip x) lab = (Cluster.QuantumSeed.mutationE B ⟨lab x, hk⟩)ᵀ * ori P lab *
      Cluster.QuantumSeed.mutationE B ⟨lab x, hk⟩ := by
  have F := hP.flipFacts hx
  have hne : ∀ {p q : D}, p ≠ q → P.tw p ≠ q → lab p ≠ lab q := fun {p q} h1 h2 h =>
    ((hlab p q).1 h).elim (fun h3 => h1 h3.symm) (fun h3 => h2 h3.symm)
  have uB : lab x ≠ lab (P.nx (P.nx x)) := hne F.x_b F.x'_b
  have uD : lab x ≠ lab (P.nx (P.nx (P.tw x))) := hne F.x_d F.x'_d
  have hc : (fun a => if a = lab x then (-2 : ℤ) else max (B a ⟨lab x, hk⟩) 0) =
      fun a => ind (lab (P.nx (P.nx x))) a + ind (lab (P.nx (P.nx (P.tw x)))) a -
        2 * ind (lab x) a := by
    funext a
    by_cases ha : a = lab x
    · subst ha
      rw [if_pos rfl, ind_self, ind_of_ne uB.symm, ind_of_ne uD.symm]
      ring
    · rw [if_neg ha, hB, hP.max_adj_apply_lab hlab hx, ind_of_ne (Ne.symm ha)]
      ring
  ext i j
  rw [Cluster.QuantumSeed.mutationE_eq_one_add_vecMulVec,
    Cluster.transpose_mul_mul_one_add_vecMulVec_apply _ (ori_skew P lab), hP.ori_flip_apply hlab hx]
  simp only [hc]
  have h1 : ((fun a => ind (lab (P.nx (P.nx x))) a + ind (lab (P.nx (P.nx (P.tw x)))) a -
      2 * ind (lab x) a) ᵥ* ori P lab) j = ori P lab (lab (P.nx (P.nx x))) j +
        ori P lab (lab (P.nx (P.nx (P.tw x)))) j - 2 * ori P lab (lab x) j := by
    simp only [Matrix.vecMul, dotProduct, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_ind_mul]
  have h2 : (ori P lab *ᵥ fun a => ind (lab (P.nx (P.nx x))) a +
      ind (lab (P.nx (P.nx (P.tw x)))) a - 2 * ind (lab x) a) i =
        ori P lab i (lab (P.nx (P.nx x))) + ori P lab i (lab (P.nx (P.nx (P.tw x)))) -
          2 * ori P lab i (lab x) := by
    have h3 : ∀ a, ori P lab i a * (ind (lab (P.nx (P.nx x))) a +
        ind (lab (P.nx (P.nx (P.tw x)))) a - 2 * ind (lab x) a) =
        ind (lab (P.nx (P.nx x))) a * ori P lab i a +
          ind (lab (P.nx (P.nx (P.tw x)))) a * ori P lab i a -
          2 * (ind (lab x) a * ori P lab i a) := fun a => by ring
    simp only [Matrix.mulVec, dotProduct, h3, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_ind_mul]
  rw [h1, h2]
  by_cases hi : i = lab x <;> by_cases hj : j = lab x
  · rw [if_pos hi, if_pos hj, hi, hj, ind_self]
    ring
  · rw [if_pos hi, if_neg hj, hi, ind_self, ind_of_ne (Ne.symm hj)]
    ring
  · rw [if_neg hi, if_pos hj, hj, ind_self, ind_of_ne (Ne.symm hi)]
    ring
  · rw [if_neg hi, if_neg hj, ind_of_ne (Ne.symm hi), ind_of_ne (Ne.symm hj)]
    ring

end OriFlip

section Equiv

variable {D₁ D₂ E : Type*} {P₁ : DartPattern D₁} {P₂ : DartPattern D₂}

/-- A map of dart patterns that commutes with the successors and the twins and reflects boundary
darts carries the corners before a corner to corners before its image. -/
theorem Before.map (τ : D₁ → D₂) (hnx : ∀ d, τ (P₁.nx d) = P₂.nx (τ d))
    (htw : ∀ d, τ (P₁.tw d) = P₂.tw (τ d)) (hinj : Function.Injective τ) {c c' : D₁}
    (h : P₁.Before c c') : P₂.Before (τ c) (τ c') := by
  induction h with
  | refl => exact before_refl _ _
  | tail _ hstep ih =>
    obtain ⟨hq, rfl⟩ := hstep
    refine Relation.ReflTransGen.tail ih ⟨fun h' => hq (hinj ((htw _).trans h')), ?_⟩
    rw [rot, rot, hnx, htw]

variable [Fintype D₁] [Fintype D₂] [DecidableEq E]

/-- Isomorphic labelled dart patterns have the same orientation matrix. -/
theorem ori_eq_of_equiv {lab₁ : D₁ → E} {lab₂ : D₂ → E} (τ : D₁ ≃ D₂)
    (hnx : ∀ d, τ (P₁.nx d) = P₂.nx (τ d)) (htw : ∀ d, τ (P₁.tw d) = P₂.tw (τ d))
    (hlab : ∀ d, lab₁ d = lab₂ (τ d)) : ori P₁ lab₁ = ori P₂ lab₂ := by
  classical
  have hbefore : ∀ c c', P₁.Before c c' ↔ P₂.Before (τ c) (τ c') := by
    intro c c'
    refine ⟨Before.map τ hnx htw τ.injective, fun h => ?_⟩
    have h' := Before.map (P₁ := P₂) (P₂ := P₁) τ.symm
      (fun d => by rw [Equiv.symm_apply_eq, hnx, Equiv.apply_symm_apply])
      (fun d => by rw [Equiv.symm_apply_eq, htw, Equiv.apply_symm_apply]) τ.symm.injective h
    simpa using h'
  ext i j
  simp only [ori, Matrix.of_apply]
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun c' _ => ?_
  by_cases h : P₁.Before c c'
  · rw [if_pos h, if_pos ((hbefore c c').1 h), hlab, hlab, hnx, hnx]
  · rw [if_neg h, if_neg fun h' => h ((hbefore c c').2 h')]

end Equiv

section FlipDart

variable {E : Type*} {F : Type*} [DecidableEq F]

/-- The bijection of the sides that carries the side labelling after a diagonal exchange to the
flipped dart pattern: it exchanges the two sides of the diagonal and turns the four sides of the
square. -/
def flipDart (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) : Equiv.Perm (F × Fin 3) :=
  Equiv.swap (f₁, k₁) (f₂, k₂) * cycle4 (f₁, k₁ + 1) (f₂, k₂ + 2) (f₂, k₂ + 1) (f₁, k₁ + 2)

variable {f₁ f₂ : F} (k₁ k₂ : Fin 3) (hne : f₁ ≠ f₂)
include hne

/-- The bijection sends the side of the diagonal in the first face to its side in the second. -/
theorem flipDart_x : flipDart f₁ k₁ f₂ k₂ (f₁, k₁) = (f₂, k₂) := by
  have k1 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have k2 : ∀ k : Fin 3, k ≠ k + 2 := by decide
  rw [flipDart, Equiv.Perm.mul_apply, cycle4_of_ne, Equiv.swap_apply_left]
  · exact fun h => k1 _ (congrArg Prod.snd h)
  · exact fun h => hne (congrArg Prod.fst h)
  · exact fun h => hne (congrArg Prod.fst h)
  · exact fun h => k2 _ (congrArg Prod.snd h)

/-- The bijection sends the side of the diagonal in the second face to its side in the first. -/
theorem flipDart_x' : flipDart f₁ k₁ f₂ k₂ (f₂, k₂) = (f₁, k₁) := by
  have k1 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have k2 : ∀ k : Fin 3, k ≠ k + 2 := by decide
  rw [flipDart, Equiv.Perm.mul_apply, cycle4_of_ne, Equiv.swap_apply_right]
  · exact fun h => hne (congrArg Prod.fst h).symm
  · exact fun h => k2 _ (congrArg Prod.snd h)
  · exact fun h => k1 _ (congrArg Prod.snd h)
  · exact fun h => hne (congrArg Prod.fst h).symm

/-- The bijection sends the side after the diagonal in the first face to the side before it. -/
theorem flipDart_a : flipDart f₁ k₁ f₂ k₂ (f₁, k₁ + 1) = (f₁, k₁ + 2) := by
  have k1 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  have k2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
  rw [flipDart, Equiv.Perm.mul_apply, cycle4_fst, Equiv.swap_apply_of_ne_of_ne]
  · exact fun h => k2 _ (congrArg Prod.snd h)
  · exact fun h => hne (congrArg Prod.fst h)
  · exact fun h => k1 _ (congrArg Prod.snd h)
  · exact fun h => hne (congrArg Prod.fst h).symm
  · exact fun h => hne (congrArg Prod.fst h).symm

/-- The bijection sends the side before the diagonal in the first face to the side after the
diagonal in the second face. -/
theorem flipDart_b : flipDart f₁ k₁ f₂ k₂ (f₁, k₁ + 2) = (f₂, k₂ + 1) := by
  have k1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have k2 : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
  rw [flipDart, Equiv.Perm.mul_apply, cycle4_fth, Equiv.swap_apply_of_ne_of_ne]
  · exact fun h => hne (congrArg Prod.fst h).symm
  · exact fun h => k1 _ (congrArg Prod.snd h)
  · exact fun h => hne (congrArg Prod.fst h)
  · exact fun h => k2 _ (congrArg Prod.snd h)

/-- The bijection sends the side after the diagonal in the second face to the side before
it. -/
theorem flipDart_c : flipDart f₁ k₁ f₂ k₂ (f₂, k₂ + 1) = (f₂, k₂ + 2) := by
  have k1 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  have k2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
  rw [flipDart, Equiv.Perm.mul_apply, cycle4_trd, Equiv.swap_apply_of_ne_of_ne]
  · exact fun h => hne (congrArg Prod.fst h).symm
  · exact fun h => k2 _ (congrArg Prod.snd h)
  · exact fun h => hne (congrArg Prod.fst h)
  · exact fun h => hne (congrArg Prod.fst h).symm

/-- The bijection sends the side before the diagonal in the second face to the side after the
diagonal in the first face. -/
theorem flipDart_d : flipDart f₁ k₁ f₂ k₂ (f₂, k₂ + 2) = (f₁, k₁ + 1) := by
  have k1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have k2 : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
  rw [flipDart, Equiv.Perm.mul_apply, cycle4_snd, Equiv.swap_apply_of_ne_of_ne]
  · exact fun h => k1 _ (congrArg Prod.snd h)
  · exact fun h => hne (congrArg Prod.fst h)
  · exact fun h => hne (congrArg Prod.fst h)
  · exact fun h => k2 _ (congrArg Prod.snd h)
  · exact fun h => hne (congrArg Prod.fst h).symm

omit hne in
/-- The bijection fixes the sides of the faces outside the square. -/
theorem flipDart_of_ne {f : F} (k : Fin 3) (h1 : f ≠ f₁) (h2 : f ≠ f₂) :
    flipDart f₁ k₁ f₂ k₂ (f, k) = (f, k) := by
  rw [flipDart, Equiv.Perm.mul_apply, cycle4_of_ne, Equiv.swap_apply_of_ne_of_ne]
  all_goals first
    | exact fun h => h1 (congrArg Prod.fst h)
    | exact fun h => h2 (congrArg Prod.fst h)

end FlipDart

section FlipSideOri

variable {E : Type*} {F : Type*} [DecidableEq F] (side : F → Fin 3 → E)

/-- The labelling after a diagonal exchange is the labelling composed with the bijection of the
sides. -/
theorem flipSide_eq_comp_flipDart {f₁ f₂ : F} (k₁ k₂ : Fin 3) (hne : f₁ ≠ f₂)
    (h : side f₁ k₁ = side f₂ k₂) (p : F × Fin 3) :
    flipSide side f₁ k₁ f₂ k₂ p.1 p.2 =
      side (flipDart f₁ k₁ f₂ k₂ p).1 (flipDart f₁ k₁ f₂ k₂ p).2 := by
  have k1 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have k2 : ∀ k : Fin 3, k ≠ k + 2 := by decide
  have k3 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  have k6 : ∀ k l : Fin 3, k = l ∨ k = l + 1 ∨ k = l + 2 := by decide
  obtain ⟨f, k⟩ := p
  by_cases hf1 : f = f₁
  · subst hf1
    rcases k6 k k₁ with hk | hk | hk
    · rw [hk, flipDart_x k₁ k₂ hne]
      simp [flipSide, hne, h, k1, k2]
    · rw [hk, flipDart_a k₁ k₂ hne]
      simp [flipSide, hne]
    · rw [hk, flipDart_b k₁ k₂ hne]
      simp [flipSide, hne, (k3 _).symm]
  by_cases hf2 : f = f₂
  · subst hf2
    rcases k6 k k₂ with hk | hk | hk
    · rw [hk, flipDart_x' k₁ k₂ hne]
      simp [flipSide, hne, hne.symm, h, k1, k2]
    · rw [hk, flipDart_c k₁ k₂ hne]
      simp [flipSide, hne, hne.symm]
    · rw [hk, flipDart_d k₁ k₂ hne]
      simp [flipSide, hne, hne.symm, (k3 _).symm]
  · rw [flipDart_of_ne k₁ k₂ k hf1 hf2, flipSide_of_ne side k₁ k₂ k hf1 hf2]

omit [DecidableEq F] in
/-- The twins of two side labellings that differ by a bijection of the sides correspond under
the bijection. -/
theorem sideTwin_comp_equiv {side' : F → Fin 3 → E}
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) (τ : Equiv.Perm (F × Fin 3))
    (hτ : ∀ p : F × Fin 3, side' p.1 p.2 = side (τ p).1 (τ p).2) (p : F × Fin 3) :
    τ (sideTwin side' p) = sideTwin side (τ p) := by
  by_cases hp : sideTwin side' p = p
  · rw [hp]
    by_contra hcon
    obtain ⟨q, -, huniq⟩ := (sideTwin_eq_self_iff side' p).1 hp
    have h1 : side' (τ.symm (sideTwin side (τ p))).1 (τ.symm (sideTwin side (τ p))).2 =
        side' p.1 p.2 := by
      rw [hτ, hτ, Equiv.apply_symm_apply, side_sideTwin side (τ p)]
    have h2 := (huniq _ h1).trans (huniq p rfl).symm
    rw [Equiv.symm_apply_eq] at h2
    exact hcon h2.symm
  · refine (sideTwin_eq_of side h0 (fun h => hp (τ.injective h)) ?_).symm
    rw [← hτ, ← hτ, side_sideTwin side' p]

variable [Fintype F] [DecidableEq E]
  (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r)

/-- The diagonal exchange of a side labelling is the flip of its dart pattern, for the
orientation matrix: in a labelling without interior vertices, the orientation matrix of the
labelling after the diagonal exchange in the square of two faces glued along an edge is the
orientation matrix of the flipped dart pattern. -/
theorem orientationMatrix_flipSide_eq_ori_flip (hP : (ofSide side h0).NoPuncture) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂) (h : side f₁ k₁ = side f₂ k₂) :
    orientationMatrix (flipSide side f₁ k₁ f₂ k₂) =
      ori ((ofSide side h0).flip (f₁, k₁)) (fun p : F × Fin 3 => side p.1 p.2) := by
  have hτ := flipSide_eq_comp_flipDart side k₁ k₂ hne h
  have h0' : ∀ p q r : F × Fin 3,
      flipSide side f₁ k₁ f₂ k₂ p.1 p.2 = flipSide side f₁ k₁ f₂ k₂ q.1 q.2 →
      flipSide side f₁ k₁ f₂ k₂ q.1 q.2 = flipSide side f₁ k₁ f₂ k₂ r.1 r.2 →
      p = q ∨ q = r ∨ p = r := by
    intro p q r h1 h2
    rw [hτ, hτ] at h1 h2
    rcases h0 _ _ _ h1 h2 with h3 | h3 | h3
    · exact Or.inl ((flipDart f₁ k₁ f₂ k₂).injective h3)
    · exact Or.inr (Or.inl ((flipDart f₁ k₁ f₂ k₂).injective h3))
    · exact Or.inr (Or.inr ((flipDart f₁ k₁ f₂ k₂).injective h3))
  have htw : (ofSide side h0).tw (f₁, k₁) = (f₂, k₂) :=
    sideTwin_eq_of side h0 (fun h' => hne (congrArg Prod.fst h').symm) h.symm
  have hx : (ofSide side h0).tw (f₁, k₁) ≠ (f₁, k₁) := by
    rw [htw]
    exact fun h' => hne (congrArg Prod.fst h').symm
  have FF := hP.flipFacts hx
  have e1 := FF.nx_x
  have e2 := FF.nx_a
  have e3 := FF.nx_b
  have e4 := FF.nx_x'
  have e5 := FF.nx_c
  have e6 := FF.nx_d
  rw [htw] at e1 e3 e4 e5 e6
  simp only [ofSide_nx] at e1 e2 e3 e4 e5 e6
  have k4 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have k5 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  have k6 : ∀ k l : Fin 3, k = l ∨ k = l + 1 ∨ k = l + 2 := by decide
  rw [k5] at e1 e3 e4 e6
  rw [← ori_ofSide (flipSide side f₁ k₁ f₂ k₂) h0']
  refine ori_eq_of_equiv (flipDart f₁ k₁ f₂ k₂) (fun d => ?_) (fun d => ?_) hτ
  · obtain ⟨f, k⟩ := d
    rw [ofSide_nx]
    by_cases hf1 : f = f₁
    · subst hf1
      rcases k6 k k₁ with hk | hk | hk
      · rw [hk, flipDart_a k₁ k₂ hne, flipDart_x k₁ k₂ hne, e4]
      · rw [hk, k5, flipDart_b k₁ k₂ hne, flipDart_a k₁ k₂ hne, e3]
      · rw [hk, k4, flipDart_x k₁ k₂ hne, flipDart_b k₁ k₂ hne, e5]
    by_cases hf2 : f = f₂
    · subst hf2
      rcases k6 k k₂ with hk | hk | hk
      · rw [hk, flipDart_c k₁ k₂ hne, flipDart_x' k₁ k₂ hne, e1]
      · rw [hk, k5, flipDart_d k₁ k₂ hne, flipDart_c k₁ k₂ hne, e6]
      · rw [hk, k4, flipDart_x' k₁ k₂ hne, flipDart_d k₁ k₂ hne, e2]
    · rw [flipDart_of_ne k₁ k₂ _ hf1 hf2, flipDart_of_ne k₁ k₂ _ hf1 hf2, flip_nx_of_ne,
        ofSide_nx]
      all_goals first
        | exact fun h => hf1 (congrArg Prod.fst h)
        | (rw [htw]; exact fun h => hf2 (congrArg Prod.fst h))
  · rw [flip_tw, ofSide_tw, ofSide_tw]
    exact sideTwin_comp_equiv side h0 _ hτ d

end FlipSideOri

section FlipSideMatrix

variable {E : Type*} {F : Type*} [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E]
  (side : F → Fin 3 → E)
  (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r)

open Matrix in
/-- **A diagonal exchange mutates the orientation matrix, for side labellings.**  For a
labelling of the sides of finitely many triangles with no label used three times and without
interior vertices, the diagonal exchange in the square of two different faces glued along an
edge changes the orientation matrix `Λ` into `Eᵀ * Λ * E`, where `E` is the matrix of Berenstein
and Zelevinsky for the mutation at that edge of any matrix whose column at the edge is the
column of the skew-adjacency matrix. -/
theorem orientationMatrix_flipSide_of_noPuncture (hP : (ofSide side h0).NoPuncture) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂) (h : side f₁ k₁ = side f₂ k₂) {ex : Finset E}
    (hk : side f₁ k₁ ∈ ex) (B : Matrix E ex ℤ)
    (hB : ∀ j, B j ⟨side f₁ k₁, hk⟩ = skewAdjacency side j (side f₁ k₁)) :
    orientationMatrix (flipSide side f₁ k₁ f₂ k₂) =
      (Cluster.QuantumSeed.mutationE B ⟨side f₁ k₁, hk⟩)ᵀ * orientationMatrix side *
        Cluster.QuantumSeed.mutationE B ⟨side f₁ k₁, hk⟩ := by
  have htw : (ofSide side h0).tw (f₁, k₁) = (f₂, k₂) :=
    sideTwin_eq_of side h0 (fun h' => hne (congrArg Prod.fst h').symm) h.symm
  have hx : (ofSide side h0).tw (f₁, k₁) ≠ (f₁, k₁) := by
    rw [htw]
    exact fun h' => hne (congrArg Prod.fst h').symm
  rw [orientationMatrix_flipSide_eq_ori_flip side h0 hP hne h, ← ori_ofSide side h0]
  exact hP.ori_flip (isLabelling_ofSide side h0) hx hk B fun j => by rw [hB, adj_ofSide]

end FlipSideMatrix

end DartPattern

namespace IdealTriangulation

open DartPattern

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq F]
  [DecidableEq E] {T T' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **A diagonal exchange is a mutation** (Fomin, Shapiro and Thurston; Muller, Theorem 7.9).
For an ideal triangulation all of whose ideal vertices lie on the boundary, the diagonal exchange
of the side labelling in the square of two different faces glued along an edge changes the
skew-adjacency matrix by the matrix mutation at that edge. -/
theorem skewAdjacency_flipSide (T : IdealTriangulation S F E)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) (hne : f₁ ≠ f₂)
    (h : T.side f₁ k₁ = T.side f₂ k₂) :
    Surface.skewAdjacency (flipSide T.side f₁ k₁ f₂ k₂) =
      Cluster.matrixMutation id (Surface.skewAdjacency T.side) (T.side f₁ k₁) :=
  skewAdjacency_flipSide_of_noPuncture T.side T.side_le_two
    (noPuncture_ofSide T.side T.side_le_two (T.exists_boundary_end_of_isBoundaryVertex hT)) hne h

omit [Fintype F] [DecidableEq E] in
/-- Two ideal triangulations related by a diagonal exchange have the same boundary edges. -/
theorem IsDiagonalExchange.isBoundaryEdge_iff (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (e : E) : T'.IsBoundaryEdge e ↔ T.IsBoundaryEdge e := by
  unfold IsBoundaryEdge
  rw [hex.2.2.1]
  exact existsUnique_flipSide_iff T.side f₁ f₂ k₁ k₂ e

omit [Fintype F] [DecidableEq E] in
/-- The diagonal of a diagonal exchange is not a boundary edge. -/
theorem IsDiagonalExchange.not_isBoundaryEdge (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) :
    ¬ T.IsBoundaryEdge (T.side f₁ k₁) := by
  rintro ⟨p, -, huniq⟩
  have h1 := huniq (f₁, k₁) rfl
  have h2 := huniq (f₂, k₂) hex.2.1.symm
  exact hex.1 (h1.trans h2.symm)

omit [DecidableEq E] in
/-- In an ideal triangulation all of whose ideal vertices lie on the boundary no face is folded,
so a diagonal exchange takes place in a square: its two faces are different. -/
theorem IsDiagonalExchange.face_ne (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) : f₁ ≠ f₂ := by
  intro hf
  have hP := noPuncture_ofSide T.side T.side_le_two (T.exists_boundary_end_of_isBoundaryVertex hT)
  have htw : (DartPattern.ofSide T.side T.side_le_two).tw (f₁, k₁) = (f₂, k₂) :=
    sideTwin_eq_of T.side T.side_le_two (fun h' => hex.1 h'.symm) hex.2.1.symm
  have key : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 1 + 1 := by decide
  have hk : k₂ = k₁ + 1 ∨ k₂ = k₁ + 1 + 1 := key k₁ k₂ fun h' => hex.1 (Prod.ext hf h')
  rcases hk with hk | hk
  · exact hP.tw_ne_nx (f₁, k₁) (by rw [htw, DartPattern.ofSide_nx]; exact Prod.ext hf.symm hk)
  · exact hP.tw_ne_nx_nx (f₁, k₁)
      (by rw [htw, DartPattern.ofSide_nx, DartPattern.ofSide_nx]; exact Prod.ext hf.symm hk)

omit [DecidableEq E] in
/-- A diagonal exchange of an ideal triangulation all of whose ideal vertices lie on the boundary
creates no self-folded triangle: the three sides of every face of the new triangulation lie on
three different edges. -/
theorem IsDiagonalExchange.side_injective (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) (f : F) : Function.Injective (T'.side f) := by
  rw [hex.2.2.1]
  exact flipSide_injective_of_noPuncture T.side T.side_le_two
    (noPuncture_ofSide T.side T.side_le_two (T.exists_boundary_end_of_isBoundaryVertex hT))
    (hex.face_ne hT) hex.2.1 f

/-- **A diagonal exchange is a mutation, for ideal triangulations.**  If the ideal triangulation
`T'` is obtained from `T` by the diagonal exchange at an edge and all the ideal vertices of `T`
lie on the boundary, neither triangulation has a self-folded triangle, and the skew-adjacency
matrix of `T'` is the matrix mutation of that of `T` at the edge. -/
theorem IsDiagonalExchange.skewAdjacency_eq (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) :
    T'.skewAdjacency = Cluster.matrixMutation id T.skewAdjacency (T.side f₁ k₁) := by
  rw [T'.skewAdjacency_eq, T.skewAdjacency_eq, hex.2.2.1]
  exact T.skewAdjacency_flipSide hT (hex.face_ne hT) hex.2.1

/-- **A diagonal exchange is a mutation of the exchange matrix.**  If the ideal triangulation
`T'` is obtained from `T` by the diagonal exchange at an edge and all the ideal vertices of `T`
lie on the boundary, the exchange matrix of `T'` is the mutation of the exchange matrix of `T`
at that edge: the two matrices have the same entries, the edges that are not boundary edges being
the same for `T` and `T'`. -/
theorem IsDiagonalExchange.exchangeMatrix_apply (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) (i : E) (j : {e : E // ¬ T'.IsBoundaryEdge e}) :
    T'.exchangeMatrix i j =
      Cluster.matrixMutation Subtype.val T.exchangeMatrix
        ⟨T.side f₁ k₁, hex.not_isBoundaryEdge⟩ i
        ⟨j, fun h => j.2 ((hex.isBoundaryEdge_iff j).2 h)⟩ := by
  simp only [exchangeMatrix, hex.skewAdjacency_eq hT, Matrix.submatrix_apply, id,
    Cluster.matrixMutation, Matrix.of_apply, Subtype.mk.injEq]

open Matrix in
/-- **A diagonal exchange mutates the orientation matrix** (Muller, Theorem 7.9).  If the ideal
triangulation `T'` is obtained from `T` by the diagonal exchange at an edge and all the ideal
vertices of `T` lie on the boundary, the orientation matrix of `T'` is `Eᵀ * Λ * E`, where `Λ` is
the orientation matrix of `T` and `E` is the matrix of Berenstein and Zelevinsky for the mutation
at that edge of any matrix whose column at the edge is the column of the skew-adjacency matrix
of `T`. -/
theorem IsDiagonalExchange.orientationMatrix_eq [Fintype E]
    (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p)
    {ex : Finset E} (hk : T.side f₁ k₁ ∈ ex) (B : Matrix E ex ℤ)
    (hB : ∀ j, B j ⟨T.side f₁ k₁, hk⟩ = T.skewAdjacency j (T.side f₁ k₁)) :
    T'.orientationMatrix =
      (Cluster.QuantumSeed.mutationE B ⟨T.side f₁ k₁, hk⟩)ᵀ * T.orientationMatrix *
        Cluster.QuantumSeed.mutationE B ⟨T.side f₁ k₁, hk⟩ := by
  rw [T.skewAdjacency_eq] at hB
  unfold IdealTriangulation.orientationMatrix
  rw [hex.2.2.1]
  exact orientationMatrix_flipSide_of_noPuncture T.side T.side_le_two
    (noPuncture_ofSide T.side T.side_le_two (T.exists_boundary_end_of_isBoundaryVertex hT))
    (hex.face_ne hT) hex.2.1 hk B hB

end IdealTriangulation

end Surface
