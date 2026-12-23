import Canon.Lemmas.VonNeumann.SmallAlgebras
import Canon.Lemmas.VonNeumann.SpatialTensor.Multiplication

/-!
# The tensor square of the diagonal operators

Multiplication is a normal homomorphism of the spatial tensor square of the diagonal operators on
`ℂ²` into these operators, which are in standard form there.

## Main results

* `VonNeumannAlgebra.Plane.exists_productHom_diag`: the multiplication homomorphism.
* `VonNeumannAlgebra.Plane.diagStandard`: the standard form of the diagonal operators.
-/

universe u

open Filter
open scoped InnerProductSpace ComplexOrder ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra.Plane

/-- A diagonal operator multiplies each coordinate by its entry. -/
theorem diag_apply {x : Space →L[ℂ] Space} (hx : x ∈ diag) (v : Space) (i : Fin 2) :
    x v i = mat x i i * v i := by
  obtain ⟨h01, h10⟩ := mem_diag_iff.1 hx
  rw [← op_mat x]
  show (Matrix.mulVec (mat x) (WithLp.ofLp v)) i = _
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, h01, h10]

/-- The coordinate vector. -/
abbrev basisVector (i : Fin 2) : Space := EuclideanSpace.single i 1

/-- A diagonal operator has the coordinate vectors as eigenvectors. -/
theorem diag_basisVector {x : Space →L[ℂ] Space} (hx : x ∈ diag) (i : Fin 2) :
    x (basisVector i) = mat x i i • basisVector i := by
  refine PiLp.ext fun j => ?_
  rw [diag_apply hx]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- The doubling of coordinates. -/
def double : Space →ₗᵢ[ℂ] HilbertTensor Space Space :=
  (∑ i, (EuclideanSpace.proj i : Space →L[ℂ] ℂ).toLinearMap.smulRight
    (tensorVector (basisVector i) (basisVector i)) :
      Space →ₗ[ℂ] HilbertTensor Space Space).isometryOfInner fun v w => by
    simp [Fin.sum_univ_two, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      HilbertTensor.inner_tensorVector, EuclideanSpace.inner_single_left, PiLp.inner_apply,
      mul_comm]

/-- The values of the doubling. -/
theorem double_apply (v : Space) :
    double v = v 0 • tensorVector (basisVector 0) (basisVector 0) +
      v 1 • tensorVector (basisVector 1) (basisVector 1) := by
  simp [double, Fin.sum_univ_two]

/-- Multiplication on the tensor square of the diagonal operators. -/
theorem exists_productHom_diag :
    ∃ Φ : NormalStarAlgHom (spatialTensor diag diag) diag,
      (∀ x, Φ (leftFactor diag x) = x) ∧ ∀ y, Φ (rightFactor diag y) = y := by
  refine exists_productHom diag double (fun x hx v => ?_) fun x hx v => ?_ <;>
    rw [double_apply, double_apply, map_add, map_smul, map_smul]
  · rw [leftAmp_tensorVector, leftAmp_tensorVector, diag_basisVector hx, diag_basisVector hx,
      HilbertTensor.smul_tensorVector, HilbertTensor.smul_tensorVector, smul_smul, smul_smul,
      diag_apply hx v 0, diag_apply hx v 1, mul_comm (v 0), mul_comm (v 1)]
  · rw [rightAmp_tensorVector, rightAmp_tensorVector, diag_basisVector hx, diag_basisVector hx,
      HilbertTensor.tensorVector_smul, HilbertTensor.tensorVector_smul, smul_smul, smul_smul,
      diag_apply hx v 0, diag_apply hx v 1, mul_comm (v 0), mul_comm (v 1)]

/-- Coordinatewise conjugation. -/
def conjugation : Space ≃ₗᵢ⋆[ℂ] Space where
  toFun v := WithLp.toLp 2 fun i => conj (v i)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp
  invFun v := WithLp.toLp 2 fun i => conj (v i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  norm_map' v := by simp [EuclideanSpace.norm_eq]

/-- Its values. -/
theorem conjugation_apply (v : Space) (i : Fin 2) : conjugation v i = conj (v i) := rfl

/-- An operator that commutes with the diagonal ones is diagonal. -/
theorem mem_diag_of_centralizer {z : Space →L[ℂ] Space}
    (hz : z ∈ Set.centralizer (Set.range diag.toStarSubalgebra.subtype)) : z ∈ diag := by
  have h : first * z = z * first := hz first ⟨⟨first, first_mem_diag⟩, rfl⟩
  have hs : star first ∈ Set.range diag.toStarSubalgebra.subtype :=
    ⟨⟨star first, star_mem first_mem_diag⟩, rfl⟩
  exact mem_ofCommutant.2 fun g hg => by
    rw [Set.mem_singleton_iff.1 hg]
    exact ⟨h, hz _ hs⟩

/-- The inclusion of the diagonal operators is normal. -/
theorem isNormalMap_subtype :
    IsNormalMap fun x : diag.toStarSubalgebra => diag.toStarSubalgebra.subtype x :=
  ⟨fun _ => le_rfl, fun _ _ => tendsto_comap.mono_left inf_le_left⟩

/-- The diagonal operators acting from the right. -/
def rightAct : diag.toStarSubalgebra →⋆ₐ[ℂ] (Space →L[ℂ] Space)ᵐᵒᵖ where
  toFun x := MulOpposite.op x.1
  map_one' := rfl
  map_mul' x y := by rw [diag_mul_comm x y]; rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- The diagonal operators are in standard form on `ℂ²`. -/
def diagStandard : StandardForm diag where
  space := Space
  rep := diag.toStarSubalgebra.subtype
  rep_injective := Subtype.coe_injective
  rep_normal := isNormalMap_subtype
  mem_range_rep z hz := by
    refine ⟨⟨z, mem_diag_of_centralizer fun g hg => ?_⟩, rfl⟩
    refine hz g ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hg
    exact congrArg Subtype.val (diag_mul_comm x y)
  J := conjugation
  J_J v := by ext i; simp [conjugation_apply]
  cone := {v | ∀ i, 0 ≤ v i}
  cone_eq := by
    refine Set.ext fun v => ⟨fun hv w hw => ?_, fun h i => ?_⟩
    · rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [RCLike.inner_apply']
      exact mul_nonneg (star_nonneg_iff.2 (hv i)) (hw i)
    · have h1 := h (basisVector i) fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
      rw [EuclideanSpace.inner_single_right, one_mul, RCLike.star_def.symm] at h1
      exact star_nonneg_iff.1 h1
  right := rightAct
  right_apply y v := by
    ext i
    show y.1 v i = conjugation ((star y).1 (conjugation v)) i
    rw [conjugation_apply, diag_apply y.2, diag_apply (star y).2, conjugation_apply]
    simp [mat_star]
  right_normal := isNormalMap_subtype
  mem_commutant z := by
    refine ⟨fun hz => ⟨⟨z, mem_diag_of_centralizer hz⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩ _ ⟨x, rfl⟩
    exact congrArg Subtype.val (diag_mul_comm x y)
  right_of_mem_center _ _ := rfl
  J_of_mem_cone v hv := by
    ext i
    rw [conjugation_apply, Complex.conj_eq_iff_im]
    exact (Complex.nonneg_iff.1 (hv i)).2.symm
  mul_right_mem_cone a v hv i := by
    show 0 ≤ a.1 ((star a).1 v) i
    rw [diag_apply a.2, diag_apply (star a).2, ← mul_assoc]
    simp only [StarMemClass.coe_star, mat_star, Matrix.conjTranspose_apply]
    exact mul_nonneg (mul_star_self_nonneg _) (hv i)

end VonNeumannAlgebra.Plane

end
