import Canon.Lemmas.StateSum.Graded.Labels
import Canon.Lemmas.StateSum.OneFour
import Canon.Lemmas.StateSum.PivotalSwap
import Canon.Lemmas.StateSum.SphericalTraceDual

/-!
# The move identities of a graded category

For a finite family of labels of a spherical fusion category graded by a group, the weights of
the tetrahedra vanish unless the degrees multiply along the triangles, and satisfy the two move
identities with the degrees of the new edges prescribed.

* `StateSum.Graded.gp_eq_zero`, `StateSum.Graded.gn_eq_zero`: the vanishing.
* `StateSum.Graded.sum_fibre_sq`: every component has the dimension of the neutral one.
* `StateSum.Graded.twoThree`: the identity of the two-to-three move, the new edge having the
  degree forced by its neighbours.
* `StateSum.Graded.oneFour`: the identity of the one-to-four move; whatever the degree at the new
  vertex, the factor is the dimension of the neutral component.
* `StateSum.Graded.sum_fibre_label_sq`: for representatives, that dimension is their dimension.
* `StateSum.Graded.exists_swapData`: the symmetry under exchanges of neighbouring vertices.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorNetwork

universe w w' v u z z₀

noncomputable section

namespace StateSum.Graded

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {J : Type z} [Fintype J]

/-- The labels of degree `g`. -/
def fibre (deg : J → G) (g : G) : Finset J :=
  Finset.univ.filter fun j => deg j = g

omit [Group G] in
/-- Membership in a fibre. -/
@[simp]
theorem mem_fibre {deg : J → G} {g : G} {j : J} : j ∈ fibre deg g ↔ deg j = g := by
  simp [fibre]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} {deg : J → G} {S : J → C}
  (hS : IsLabelFamily k γ deg S) {I₀ : Type z₀} [Fintype I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

include hS

section Vanishing

omit [DecidableEq G] [Fintype J] [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype I₀]

/-- Vectors of a triangle whose degrees do not multiply vanish. -/
theorem vec_eq_zero {a b c : J} (h : deg b ≠ deg a * deg c) (f : S b ⟶ S a ⊗ S c) : f = 0 :=
  γ.eq_zero_of_ne h (hS.mem b) (γ.tensor_mem (hS.mem a) (hS.mem c)) f

/-- Covectors of a triangle whose degrees do not multiply vanish. -/
theorem covec_eq_zero {a b c : J} (h : deg b ≠ deg a * deg c) (f : S a ⊗ S c ⟶ S b) : f = 0 :=
  γ.eq_zero_of_ne (Ne.symm h) (γ.tensor_mem (hS.mem a) (hS.mem c)) (hS.mem b) f

end Vanishing

section Weights

variable (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

omit [DecidableEq G] [Fintype J] in
/-- The weight of a positive tetrahedron vanishes unless the degrees multiply along its four
triangles. -/
theorem gp_eq_zero {a b c d e f : J}
    (h : ¬ (deg e = deg d * deg c ∧ deg f = deg d * deg b ∧ deg f = deg e * deg a ∧
      deg b = deg c * deg a)) (i₀ i₁ i₂ i₃ : I₀) :
    (categoryLabelModel tr S B B' hB).gp a b c d e f i₀ i₁ i₂ i₃ = 0 := by
  show posWeight tr (S a) (S b) (S c) (S d) (S e) (S f) (B d f b i₁) (B c b a i₃) (B' d e c i₀)
    (B' e f a i₂) = 0
  simp only [not_and_or] at h
  rcases h with h | h | h | h
  · simp [posWeight, covec_eq_zero hS h (B' d e c i₀)]
  · simp [posWeight, vec_eq_zero hS h (B d f b i₁)]
  · simp [posWeight, covec_eq_zero hS h (B' e f a i₂)]
  · simp [posWeight, vec_eq_zero hS h (B c b a i₃)]

omit [DecidableEq G] [Fintype J] in
/-- The weight of a negative tetrahedron vanishes unless the degrees multiply along its four
triangles. -/
theorem gn_eq_zero {a b c d e f : J}
    (h : ¬ (deg e = deg d * deg c ∧ deg f = deg d * deg b ∧ deg f = deg e * deg a ∧
      deg b = deg c * deg a)) (i₀ i₁ i₂ i₃ : I₀) :
    (categoryLabelModel tr S B B' hB).gn a b c d e f i₀ i₁ i₂ i₃ = 0 := by
  show negWeight tr (S a) (S b) (S c) (S d) (S e) (S f) (B d e c i₀) (B e f a i₂) (B' d f b i₁)
    (B' c b a i₃) = 0
  simp only [not_and_or] at h
  rcases h with h | h | h | h
  · simp [negWeight, vec_eq_zero hS h (B d e c i₀)]
  · simp [negWeight, covec_eq_zero hS h (B' d f b i₁)]
  · simp [negWeight, vec_eq_zero hS h (B e f a i₂)]
  · simp [negWeight, covec_eq_zero hS h (B' c b a i₃)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The completeness relation on an object of a covered degree. -/
theorem sum_fibre_smul_sum_comp {g : G} (hg : Covers γ deg S g) {X : C} (hX : γ.component g X)
    {ι : J → Type*} [∀ j, Fintype (ι j)] (b : ∀ j, ι j → (S j ⟶ X)) (b' : ∀ j, ι j → (X ⟶ S j))
    (hb : ∀ j ∈ fibre deg g, IsDualPair (tracePairing tr (S j) X) (b j) (b' j)) :
    ∑ j ∈ fibre deg g, tr (S j) (𝟙 (S j)) • ∑ i, b' j i ≫ b j i = 𝟙 X := by
  obtain ⟨n, a, ha⟩ := hg X hX
  exact sum_tr_id_smul_sum_comp_of_cover tr (fibre deg g) (fun j _ => hS.exists_smul_id_eq j)
    (fun i _ j _ hij => hS.eq_zero i j hij) X
    ⟨n, fun m => ⟨⟨(a m).1.1, mem_fibre.2 (a m).1.2⟩, (a m).2⟩, ha⟩ b b' hb

end Weights

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] (hγ : γ.IsGFusion k)

include hγ

omit [DecidableEq G] [Fintype J] in
/-- A member has non-zero dimension. -/
theorem tr_id_ne_zero (j : J) : scalarTraceForm k (S j) (𝟙 (S j)) ≠ 0 := by
  have hX := hS.isSimpleObject j
  rw [scalarTraceForm_id k hγ.unit_end]
  exact scalarDim_ne_zero_of_isSimpleObject k hγ.unit_end hγ.isNonDegenerate hX

/-- The dimension of an object of a covered degree is the sum over the members of that degree of
their dimensions times the dimensions of the spaces of morphisms to them. -/
theorem tr_id_eq_sum {g : G} (hg : Covers γ deg S g) {Y : C} (hY : γ.component g Y) :
    scalarTraceForm k Y (𝟙 Y) = ∑ j ∈ fibre deg g,
      scalarTraceForm k (S j) (𝟙 (S j)) * (Module.finrank k (Y ⟶ S j) : k) := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  choose b b' hb using fun j =>
    exists_isDualPair_tracePairing k hγ.unit_end hγ.isNonDegenerate (S j) Y
  conv_lhs => rw [← sum_fibre_smul_sum_comp hS (scalarTraceForm k) hg hY b b' fun j _ => hb j]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have h' : IsDualPair (tracePairing (scalarTraceForm k) (S j) Y).flip (b' j) (b j) :=
    ⟨(hb j).2, (hb j).1⟩
  rw [← h'.sum_pairing_eq_finrank]
  exact Finset.sum_congr rfl fun i _ => scalarTraceForm_comp_comm k _ _

/-- The bubble identity, summed over the second factor. -/
theorem sum_fibre_bubble {b c : J} {g : G} (hg : g = (deg c)⁻¹ * deg b)
    (hcov : Covers γ deg S g) :
    ∑ a ∈ fibre deg g, scalarTraceForm k (S a) (𝟙 (S a)) *
        (Module.finrank k (S b ⟶ S c ⊗ S a) : k) =
      scalarTraceForm k (S c) (𝟙 (S c)) * scalarTraceForm k (S b) (𝟙 (S b)) := by
  have hY : γ.component g (((S c)ᘁ : C) ⊗ S b) :=
    hg ▸ γ.tensor_mem (γ.of_exactPairing_right (S c) _ (hS.mem c)) (hS.mem b)
  simp_rw [← (fun a => (Semisimple.tensorLeftHomLinearEquiv (k := k) (S b) (S c) ((S c)ᘁ : C)
    (S a)).finrank_eq)]
  rw [← tr_id_eq_sum hS hγ hcov hY, scalarTraceForm_id k hγ.unit_end,
    scalarTraceForm_id k hγ.unit_end, scalarTraceForm_id k hγ.unit_end,
    PivotalCategoryB.scalarDim_tensor k hγ.unit_end,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hγ.unit_end]

/-- The bubble identity, summed over the first factor. -/
theorem sum_fibre_bubble' {a b : J} {g : G} (hg : g = deg b * (deg a)⁻¹)
    (hcov : Covers γ deg S g) :
    ∑ c ∈ fibre deg g, scalarTraceForm k (S c) (𝟙 (S c)) *
        (Module.finrank k (S b ⟶ S c ⊗ S a) : k) =
      scalarTraceForm k (S a) (𝟙 (S a)) * scalarTraceForm k (S b) (𝟙 (S b)) := by
  let _ := PivotalCategoryB.leftDualPairing (S a)
  have hY : γ.component g (S b ⊗ ((S a)ᘁ : C)) :=
    hg ▸ γ.tensor_mem (hS.mem b) (γ.of_exactPairing_right (S a) _ (hS.mem a))
  simp_rw [← (fun c => (Semisimple.tensorRightHomLinearEquiv (k := k) (S b) ((S a)ᘁ : C) (S a)
    (S c)).finrank_eq)]
  rw [← tr_id_eq_sum hS hγ hcov hY, scalarTraceForm_id k hγ.unit_end,
    scalarTraceForm_id k hγ.unit_end, scalarTraceForm_id k hγ.unit_end,
    PivotalCategoryB.scalarDim_tensor k hγ.unit_end,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hγ.unit_end, mul_comm]

/-- **Every component has the dimension of the neutral one.** -/
theorem sum_fibre_sq {g : G} (hg : Covers γ deg S g) (h1 : Covers γ deg S 1) :
    ∑ j ∈ fibre deg g, scalarTraceForm k (S j) (𝟙 (S j)) ^ 2 =
      ∑ j ∈ fibre deg 1, scalarTraceForm k (S j) (𝟙 (S j)) ^ 2 := by
  obtain ⟨b, hb⟩ := hS.exists_deg_eq hγ hg
  refine mul_right_cancel₀ (tr_id_ne_zero hS hγ b) ?_
  calc (∑ c ∈ fibre deg g, scalarTraceForm k (S c) (𝟙 (S c)) ^ 2) *
        scalarTraceForm k (S b) (𝟙 (S b))
      = ∑ c ∈ fibre deg g, scalarTraceForm k (S c) (𝟙 (S c)) *
          ∑ a ∈ fibre deg 1, scalarTraceForm k (S a) (𝟙 (S a)) *
            (Module.finrank k (S b ⟶ S c ⊗ S a) : k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [sum_fibre_bubble hS hγ (by rw [mem_fibre.1 hc, hb, inv_mul_cancel]) h1]
        ring
    _ = ∑ a ∈ fibre deg 1, scalarTraceForm k (S a) (𝟙 (S a)) *
          ∑ c ∈ fibre deg g, scalarTraceForm k (S c) (𝟙 (S c)) *
            (Module.finrank k (S b ⟶ S c ⊗ S a) : k) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [sum_fibre_bubble' hS hγ (by rw [mem_fibre.1 ha, hb, inv_one, mul_one]) hg]
        ring

variable (hB : ∀ a b c : J,
  IsDualPair (tracePairing (scalarTraceForm k) (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

omit [IsAdditiveSpherical k C] hγ in
/-- **The identity of the two-to-three move with degrees.**  The new edge `(13)` runs over the
labels of the degree forced by the edges `(23)` and `(12)`. -/
theorem twoThree {e01 e02 e03 e04 e12 e14 e23 e24 e34 : J} {g : G}
    (hg : g = deg e23 * deg e12) (hcov : Covers γ deg S g) (s012 s014 s023 s034 s124 s234 : I₀) :
    let M := categoryLabelModel (scalarTraceForm k) S B B' hB
    ∑ m, M.gp e02 e03 e23 e34 e24 e04 s234 s034 m s023 *
        M.gp e01 e02 e12 e24 e14 e04 s124 m s014 s012 =
      ∑ e13 ∈ fibre deg g, M.d e13 * ∑ p, ∑ q, ∑ r,
        M.gp e01 e02 e12 e23 e13 e03 p s023 q s012 *
        M.gp e01 e03 e13 e34 e14 e04 r s034 s014 q *
          M.gp e12 e13 e23 e34 e24 e14 s234 r s124 p :=
  categoryLabelModel_twoThree_at (scalarTraceForm k) B B' hB (fibre deg g)
    (sum_fibre_smul_sum_comp hS (scalarTraceForm k) hcov
      (hg ▸ γ.tensor_mem (hS.mem e23) (hS.mem e12)) (fun q => B e23 q e12)
      (fun q => B' e23 q e12) fun q _ => hB e23 q e12) s012 s014 s023 s034 s124 s234

/-- **The identity of the one-to-four move with degrees.**  The new edge `(01)` has any degree
`h`, those of `(12)`, `(13)`, `(14)` are forced by it, and the factor is the dimension of the
neutral component. -/
theorem oneFour {e02 e03 e04 e23 e24 e34 : J} {h g12 g13 g14 : G} (h12 : g12 * h = deg e02)
    (h13 : g13 = deg e23 * g12) (h14 : g14 = deg e24 * g12) (c01 : Covers γ deg S h)
    (c12 : Covers γ deg S g12) (c13 : Covers γ deg S g13) (c14 : Covers γ deg S g14)
    (c1 : Covers γ deg S 1) (s023 s024 s034 s234 : I₀) :
    let M := categoryLabelModel (scalarTraceForm k) S B B' hB
    ∑ e01 ∈ fibre deg h, ∑ e12 ∈ fibre deg g12, ∑ e13 ∈ fibre deg g13, ∑ e14 ∈ fibre deg g14,
      M.d e01 * M.d e12 * M.d e13 * M.d e14 *
        ∑ s012, ∑ s013, ∑ s014, ∑ s123, ∑ s124, ∑ s134,
          M.gp e01 e02 e12 e23 e13 e03 s123 s023 s013 s012 *
          M.gp e01 e03 e13 e34 e14 e04 s134 s034 s014 s013 *
          M.gp e12 e13 e23 e34 e24 e14 s234 s134 s124 s123 *
          M.gn e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 =
      (∑ j ∈ fibre deg 1, M.d j ^ 2) *
        M.gp e02 e03 e23 e34 e24 e04 s234 s034 s024 s023 := by
  intro M
  show _ = (∑ j ∈ fibre deg 1, scalarTraceForm k (S j) (𝟙 (S j)) ^ 2) * _
  rw [← sum_fibre_sq hS hγ c12 c1]
  exact categoryLabelModel_oneFour_at (scalarTraceForm k) S B B' hS.exists_smul_id_eq hB
    (fibre deg h) (fibre deg g12) (fibre deg g13) (fibre deg g14)
    (tr_id_ne_zero hS hγ e02)
    (fun c hc => sum_fibre_bubble hS hγ (by rw [mem_fibre.1 hc, ← h12, inv_mul_cancel_left]) c01)
    (fun c hc => sum_fibre_smul_sum_comp hS (scalarTraceForm k) c13
      (by rw [h13, ← mem_fibre.1 hc]; exact γ.tensor_mem (hS.mem e23) (hS.mem c))
      (fun q => B e23 q c) (fun q => B' e23 q c) fun q _ => hB e23 q c)
    (fun c hc => sum_fibre_smul_sum_comp hS (scalarTraceForm k) c14
      (by rw [h14, ← mem_fibre.1 hc]; exact γ.tensor_mem (hS.mem e24) (hS.mem c))
      (fun q => B e24 q c) (fun q => B' e24 q c) fun q _ => hB e24 q c)
    s023 s024 s034 s234

omit [DecidableEq G] [Fintype J] hγ in
/-- When the inverse of every degree is covered, exchanges of neighbouring vertices are a
symmetry, reversed edges having the inverse degree. -/
theorem exists_swapData (hinv : ∀ j, Covers γ deg S (deg j)⁻¹) :
    ∃ D : (categoryLabelModel (scalarTraceForm k) S B B' hB).SwapData,
      ∀ j, deg (D.star j) = (deg j)⁻¹ := by
  obtain ⟨star, hstar⟩ := hS.exists_star hinv
  exact ⟨categoryLabelModel_swapData (fun X Y f g => scalarTraceForm_comp_comm k f g) S star
    (fun j => traceDualOfIso k (hstar j).2.some) B B' hB, fun j => (hstar j).1⟩

omit hS [Fintype J] [IsAdditiveSpherical k C] in
/-- The sum of the squared dimensions of the representatives of one of the degrees of the family
is their dimension. -/
theorem sum_fibre_label_sq {n : G → ℕ} (T : ∀ g, Fin (n g) → C) {F : Finset G} {g : G}
    (hg : g ∈ F) :
    ∑ j ∈ fibre (labelDeg (n := n) F) g,
        scalarTraceForm k (label T F j) (𝟙 (label T F j)) ^ 2 =
      PivotalCategoryB.categoryDim k (T g) := by
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  symm
  refine Finset.sum_bij (fun i _ => ⟨⟨g, hg⟩, i⟩) (fun i _ => by simp) (fun i _ i' _ h => by
    simpa using h) (fun j hj => ?_) fun i _ => by rw [scalarTraceForm_id k hγ.unit_end]
  obtain ⟨⟨g', hg'⟩, i⟩ := j
  obtain rfl : g' = g := mem_fibre.1 hj
  exact ⟨i, Finset.mem_univ _, rfl⟩

end StateSum.Graded
