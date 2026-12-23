/-
Complex frames of a real bundle of rank three from two sections.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Identities
import Canon.Lemmas.Manifold.ChernWeil.ComplexFrame
import Canon.Lemmas.Manifold.ChernWeil.TracelessForms

/-!
# Complex frames from two sections

Two independent sections `a` and `b` of the complexification of a real vector bundle of rank three
with the group `SO(3)` extend to a frame of determinant one: the third vector is the conjugate of
`a × b`, divided by the square of its length.

## Main definitions

* `ChernWeil.IsComplexSection`: a smooth section of the complexification.
* `ChernWeil.crossFrame`: the frame.

## Main results

* `ChernWeil.IsComplexSection.isComplexFrame_crossFrame`: it is a frame of determinant one.
-/

open Bundle Module Set Filter Matrix
open scoped ComplexOrder Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

/-- The matrix with the columns `a`, `b` and the conjugate of `a × b` divided by the square of its
length. -/
def crossFrame (a b : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Matrix.of ![a, b, (star (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b))⁻¹ • star (a ⨯₃ b)])ᵀ

/-- The first column of the frame. -/
theorem crossFrame_mulVec_single_zero (a b : Fin 3 → ℂ) : crossFrame a b *ᵥ Pi.single 0 1 = a := by
  rw [mulVec_single_one]
  rfl

/-- The second column of the frame. -/
theorem crossFrame_mulVec_single_one (a b : Fin 3 → ℂ) : crossFrame a b *ᵥ Pi.single 1 1 = b := by
  rw [mulVec_single_one]
  rfl

/-- The determinant of this matrix is one if the vectors are independent. -/
theorem det_crossFrame {a b : Fin 3 → ℂ} (h : a ⨯₃ b ≠ 0) : (crossFrame a b).det = 1 := by
  rw [crossFrame, Matrix.det_transpose]
  refine (triple_product_eq_det _ _ _).symm.trans ?_
  rw [← triple_product_permutation, smul_dotProduct, smul_eq_mul]
  exact inv_mul_cancel₀ fun h0 => h (dotProduct_star_self_eq_zero.1 h0)

/-- A real matrix of `SO(3)` carries the frames to each other. -/
theorem crossFrame_mulVec {C : Matrix (Fin 3) (Fin 3) ℂ} (hdet : C.det = 1) (hC : Cᵀ * C = 1)
    (hr : C.map star = C) (a b : Fin 3 → ℂ) :
    crossFrame (C *ᵥ a) (C *ᵥ b) = C * crossFrame a b := by
  have hC' : C * Cᵀ = 1 := mul_eq_one_comm.1 hC
  have h1 : C.adjugateᵀ = C := by
    rw [← mul_one C.adjugate, ← hC', ← mul_assoc, adjugate_mul, hdet, one_smul, one_mul,
      transpose_transpose]
  have h2 : (C *ᵥ a) ⨯₃ (C *ᵥ b) = C *ᵥ (a ⨯₃ b) := by
    rw [GarsideBaxter.MooreTachikawa.SlThree.Triple.crossProduct_mulVec, h1]
  have h3 (w : Fin 3 → ℂ) : star (C *ᵥ w) = C *ᵥ star w := by
    rw [star_mulVec, ← vecMul_transpose, conjTranspose, transpose_map, hr]
  have h4 (w : Fin 3 → ℂ) : star (C *ᵥ w) ⬝ᵥ (C *ᵥ w) = star w ⬝ᵥ w := by
    rw [h3, dotProduct_mulVec, vecMul_mulVec, hC, vecMul_one]
  rw [crossFrame, crossFrame, h2, h4, h3]
  ext i k
  fin_cases k
  · rfl
  · rfl
  · exact congrFun (mulVec_smul C (star (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b))⁻¹ (star (a ⨯₃ b))).symm i

/-- The complex matrix of a real endomorphism is real. -/
theorem map_star_complexMatrix {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (complexMatrix n L).map star = complexMatrix n L := by
  ext i k
  rw [map_apply, complexMatrix_apply]
  exact Complex.conj_ofReal _

/-- The complex matrix of an isometry is orthogonal. -/
theorem transpose_mul_complexMatrix {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hL : ∀ w, ‖L w‖ = ‖w‖) :
    (complexMatrix n L)ᵀ * complexMatrix n L = 1 := by
  ext i k
  have h := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) L).1 hL
    (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
  simp only [Matrix.mul_apply, transpose_apply, complexMatrix_apply, one_apply]
  have h1 : ∑ a, L (EuclideanSpace.single i 1) a * L (EuclideanSpace.single k 1) a =
      if i = k then 1 else 0 := by
    simpa [mul_comm, eq_comm, Pi.single_apply] using h
  simpa [apply_ite] using congrArg Complex.ofReal h1

/-- The frame depends smoothly on the vectors. -/
theorem contDiffAt_crossFrame {p : (Fin 3 → ℂ) × (Fin 3 → ℂ)} (h : p.1 ⨯₃ p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => crossFrame p.1 p.2) p := by
  let L : (Fin 3 → Fin 3 → ℂ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun c => (Matrix.of c)ᵀ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hw : ContDiff ℝ ∞ fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 ⨯₃ p.2 := by
    simp only [cross_apply]
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hs : ContDiff ℝ ∞ fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => star (p.1 ⨯₃ p.2) :=
    contDiff_pi.2 fun i => Complex.conjCLE.contDiff.comp (contDiff_pi.1 hw i)
  refine L.contDiff.contDiffAt.comp p (f := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
    ![p.1, p.2, (star (p.1 ⨯₃ p.2) ⬝ᵥ (p.1 ⨯₃ p.2))⁻¹ • star (p.1 ⨯₃ p.2)]) ?_
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact contDiffAt_fst
  · exact contDiffAt_snd
  · have hd : ContDiffAt ℝ ∞ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
        star (p.1 ⨯₃ p.2) ⬝ᵥ (p.1 ⨯₃ p.2)) p :=
      (ContDiff.sum fun i _ => (contDiff_pi.1 hs i).mul (contDiff_pi.1 hw i)).contDiffAt
    exact (hd.inv fun h0 => h (dotProduct_star_self_eq_zero.1 h0)).smul hs.contDiffAt

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {ι : Type*}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {B : Type*} [TopologicalSpace B] [ChartedSpace H' B] {j : B → M}

/-- A smooth section of the complexification of `Z` along a map `j`: its coordinates in the frames
of `Z`. -/
structure IsComplexSection (J : ModelWithCorners ℝ E' H')
    (Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin n)) ι) (j : B → M)
    (s : ι → B → Fin n → ℂ) : Prop where
  /-- The coordinates are smooth. -/
  contMDiffAt : ∀ i y, j y ∈ Z.baseSet i → ContMDiffAt J 𝓘(ℝ, Fin n → ℂ) ∞ (s i) y
  /-- The coordinates change with the frame of `Z`. -/
  eq_mulVec : ∀ i k y, j y ∈ Z.baseSet i ∩ Z.baseSet k →
    s k y = complexMatrix n (Z.coordChange i k (j y)) *ᵥ s i y

namespace IsComplexSection

variable {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin n)) ι} {a b : ι → B → Fin n → ℂ}

/-- The restriction of a section along a map. -/
theorem comp {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
    [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁} {B₁ : Type*} [TopologicalSpace B₁]
    [ChartedSpace H₁ B₁] {φ : B₁ → B} (ha : IsComplexSection J Z j a) (hφ : ContMDiff J₁ J ∞ φ) :
    IsComplexSection J₁ Z (fun y => j (φ y)) fun i y => a i (φ y) where
  contMDiffAt i y hi := (ha.contMDiffAt i (φ y) hi).comp y (hφ y)
  eq_mulVec i k y hy := ha.eq_mulVec i k (φ y) hy

/-- The independence of two sections does not depend on the frame. -/
theorem linearIndependent_of_mem (ha : IsComplexSection J Z j a) (hb : IsComplexSection J Z j b)
    {i k : ι} {y : B} (hi : j y ∈ Z.baseSet i) (hk : j y ∈ Z.baseSet k)
    (h : LinearIndependent ℂ ![a i y, b i y]) : LinearIndependent ℂ ![a k y, b k y] := by
  have h1 : complexMatrix n (Z.coordChange k i (j y)) * complexMatrix n (Z.coordChange i k (j y)) =
      1 := by
    rw [← map_mul, ← map_one (complexMatrix n)]
    exact congrArg _ (ContinuousLinearMap.ext fun w => (Z.coordChange_comp i k i (j y)
      ⟨⟨hi, hk⟩, hi⟩ w).trans (Z.coordChange_self i (j y) hi w))
  have h2 : LinearMap.ker (complexMatrix n (Z.coordChange i k (j y))).mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot_of_inverse (g := (complexMatrix n (Z.coordChange k i (j y))).mulVecLin)
      (by rw [← mulVecLin_mul, h1, mulVecLin_one])
  have h3 : ![a k y, b k y] =
      (complexMatrix n (Z.coordChange i k (j y))).mulVecLin ∘ ![a i y, b i y] := by
    rw [ha.eq_mulVec i k y ⟨hi, hk⟩, hb.eq_mulVec i k y ⟨hi, hk⟩]
    funext l
    fin_cases l <;> rfl
  rw [h3]
  exact h.map' _ h2

/-- Two sections are independent on an open set. -/
theorem isOpen_setOf_linearIndependent (hj : Continuous j) (ha : IsComplexSection J Z j a)
    (hb : IsComplexSection J Z j b) : IsOpen {y | LinearIndependent ℂ
      ![a (Z.indexAt (j y)) y, b (Z.indexAt (j y)) y]} := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  have hi := Z.mem_baseSet_at (j y)
  have h1 : ContinuousAt (fun y' => ![a (Z.indexAt (j y)) y', b (Z.indexAt (j y)) y']) y :=
    continuousAt_pi.2 fun l => by
      fin_cases l
      exacts [(ha.contMDiffAt _ y hi).continuousAt, (hb.contMDiffAt _ y hi).continuousAt]
  filter_upwards [h1.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hy),
    ((Z.isOpen_baseSet _).preimage hj).mem_nhds hi] with y' h2 h3
  exact ha.linearIndependent_of_mem hb h3 (Z.mem_baseSet_at _) h2

end IsComplexSection

/-- **Two independent complex sections** of a bundle of rank three with the group `SO(3)` give a
complex frame. -/
theorem IsComplexSection.isComplexFrame_crossFrame
    {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin 3)) ι}
    (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k, (∀ w, ‖Z.coordChange i k x w‖ = ‖w‖) ∧
      LinearMap.det (Z.coordChange i k x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1)
    {a b : ι → B → Fin 3 → ℂ} (ha : IsComplexSection J Z j a) (hb : IsComplexSection J Z j b)
    (h : ∀ i y, j y ∈ Z.baseSet i → LinearIndependent ℂ ![a i y, b i y]) :
    IsComplexFrame J Z j fun i y => crossFrame (a i y) (b i y) where
  contMDiffAt i y hi := by
    have h1 := crossProduct_ne_zero_iff_linearIndependent.2 (h i y hi)
    exact (contDiffAt_crossFrame (p := (a i y, b i y)) h1).contMDiffAt.comp
      (g := fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => crossFrame p.1 p.2) y
      ((ha.contMDiffAt i y hi).prodMk_space (hb.contMDiffAt i y hi))
  det_eq_one i y hi := det_crossFrame (crossProduct_ne_zero_iff_linearIndependent.2 (h i y hi))
  eq_mul i k y hy := by
    obtain ⟨hn, hdet⟩ := hZ i k _ hy
    rw [ha.eq_mulVec i k y hy, hb.eq_mulVec i k y hy]
    exact crossFrame_mulVec (by rw [det_complexMatrix, hdet, Complex.ofReal_one])
      (transpose_mul_complexMatrix hn) (map_star_complexMatrix _) _ _

end ChernWeil

end
