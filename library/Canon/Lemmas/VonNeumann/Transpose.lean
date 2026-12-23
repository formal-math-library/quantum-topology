/-
Transposes of operators and the opposite of a von Neumann algebra on the same space.
-/
import Canon.Lemmas.VonNeumann.CentralCorner.Extension
import Canon.Lemmas.VonNeumann.Modular.ConeUniqueness
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert
import Canon.VonNeumann.Generated
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Transposes

For an antiunitary involution `j` the transpose `a ↦ j a* j` is a normal linear antiautomorphism
of the bounded operators. It carries a von Neumann algebra onto one on the same space, and so
turns antihomomorphisms into homomorphisms.

## Main results

* `VonNeumannAlgebra.exists_conjugation`: every Hilbert space has an antiunitary involution.
* `VonNeumannAlgebra.exists_conjugation_tensor`: two of them give one of the tensor product.
* `VonNeumannAlgebra.transpose`: the transpose, with `transpose_mem_generated`.
* `VonNeumannAlgebra.exists_normalStarAlgHom_of_antihom`: normal antihomomorphisms as
  homomorphisms of the transposed algebra.
-/

universe u

open Filter Topology TomitaTakesaki
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (H) in
/-- Every Hilbert space has an antiunitary involution, complex conjugation in a Hilbert basis. -/
theorem exists_conjugation : ∃ j : H ≃ₗᵢ⋆[ℂ] H, ∀ v, j (j v) = v := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  exact ⟨(b.repr.trans (starₗᵢ ℂ)).trans b.repr.symm, fun v => by simp [star_star]⟩

omit [CompleteSpace H] [CompleteSpace K] in
/-- The tensor product of two antiunitary involutions. -/
theorem exists_conjugation_tensor (j : H ≃ₗᵢ⋆[ℂ] H) (k : K ≃ₗᵢ⋆[ℂ] K) (hj : ∀ v, j (j v) = v)
    (hk : ∀ v, k (k v) = v) :
    ∃ J : HilbertTensor H K ≃ₗᵢ⋆[ℂ] HilbertTensor H K, (∀ v, J (J v) = v) ∧
      ∀ x y, J (tensorVector x y) = tensorVector (j x) (k y) := by
  set g := TensorProduct.map j.toLinearEquiv.toLinearMap k.toLinearEquiv.toLinearMap
  have hg : ∀ z w, ⟪g z, g w⟫_ℂ = ⟪w, z⟫_ℂ := by
    intro z w
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x' y' => simp [g, inner_map_map_antiunitary]
      | add a b ha hb => simp [map_add, inner_add_left, inner_add_right, ha, hb]
    | add a b ha hb => simp [map_add, inner_add_left, inner_add_right, ha, hb]
  have hg' : ∀ z, g (g z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [g, hj, hk]
    | add a b ha hb => simp [map_add, ha, hb]
  have hn : ∀ z, ‖g z‖ = ‖z‖ := fun z => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hg]
  let e : TensorProduct ℂ H K →ₗᵢ[ℂ] HilbertTensor H K := UniformSpace.Completion.toComplₗᵢ
  let gi : TensorProduct ℂ H K →ₗᵢ⋆[ℂ] HilbertTensor H K :=
    ⟨e.toLinearMap.comp g, fun z => (e.norm_map _).trans (hn z)⟩
  let F := gi.toContinuousLinearMap.extend e.toContinuousLinearMap
  have hF : ∀ z, F (e z) = e (g z) := fun z =>
    gi.toContinuousLinearMap.extend_eq UniformSpace.Completion.denseRange_coe
      e.isometry.isUniformInducing z
  have hFn : ∀ z, ‖F z‖ = ‖z‖ := fun z => by
    induction z using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih z => exact (congrArg norm (hF z)).trans ((e.norm_map _).trans ((hn z).trans (e.norm_map z).symm))
  have hFF : ∀ z, F (F z) = z := fun z => by
    induction z using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih z =>
      exact (congrArg F (hF z)).trans ((hF _).trans (congrArg e (hg' z)))
  let Fi : HilbertTensor H K →ₗᵢ⋆[ℂ] HilbertTensor H K := ⟨F.toLinearMap, hFn⟩
  exact ⟨LinearIsometryEquiv.ofSurjective Fi fun v => ⟨F v, hFF v⟩, hFF,
    fun x y => hF (x ⊗ₜ[ℂ] y)⟩

variable (j : H ≃ₗᵢ⋆[ℂ] H)

/-- The transpose `a ↦ j a* j` of an operator. -/
def transpose : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun a := antiConj j (star a)
  map_add' a b := by ext v; simp [map_add]
  map_smul' c a := by ext v; simp [star_smul, map_smulₛₗ]

/-- The value of a transpose. -/
@[simp]
theorem transpose_apply (a : H →L[ℂ] H) (v : H) : transpose j a v = j (star a (j v)) := rfl

variable {j} (hj : ∀ v, j (j v) = v)

include hj in
/-- The transpose reverses products. -/
theorem transpose_mul (a b : H →L[ℂ] H) :
    transpose j (a * b) = transpose j b * transpose j a := by
  ext v
  simp [star_mul, hj]

include hj in
/-- The transpose of the unit is the unit. -/
theorem transpose_one : transpose j (1 : H →L[ℂ] H) = 1 := by
  ext v
  simp [hj]

include hj in
/-- The inner products of a transpose. -/
theorem inner_transpose_apply (a : H →L[ℂ] H) (v w : H) :
    ⟪v, transpose j a w⟫_ℂ = ⟪j w, a (j v)⟫_ℂ := by
  conv_lhs => rw [← hj v, transpose_apply, inner_map_map_antiunitary]
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

include hj in
/-- The transpose commutes with the adjoint. -/
theorem transpose_star (a : H →L[ℂ] H) : transpose j (star a) = star (transpose j a) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  conv_rhs => rw [ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_transpose_apply hj,
    inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right]
  rw [inner_transpose_apply hj, ContinuousLinearMap.star_eq_adjoint]

include hj in
/-- The transpose is an involution. -/
theorem transpose_transpose (a : H →L[ℂ] H) : transpose j (transpose j a) = a := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  rw [inner_transpose_apply hj, inner_transpose_apply hj, hj, hj]

/-- The transpose does not increase norms. -/
theorem norm_transpose_le (a : H →L[ℂ] H) : ‖transpose j a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun v => by
    rw [transpose_apply, j.norm_map]
    exact ((star a).le_opNorm _).trans_eq (by rw [norm_star, j.norm_map])

include hj in
/-- The transpose carries the algebra generated by a set into the algebra generated by the
transposed set. -/
theorem transpose_mem_generated {S : Set (H →L[ℂ] H)} {x : H →L[ℂ] H} (hx : x ∈ generated S) :
    transpose j x ∈ generated (transpose j '' S) := by
  have key : ∀ {T : Set (H →L[ℂ] H)} {g : H →L[ℂ] H},
      g ∈ StarSubalgebra.centralizer ℂ (transpose j '' T) →
        transpose j g ∈ StarSubalgebra.centralizer ℂ T := by
    intro T g hg
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 fun s hs => ?_
    obtain ⟨h1, h2⟩ := (StarSubalgebra.mem_centralizer_iff ℂ).1 hg _ ⟨s, hs, rfl⟩
    constructor
    · have h := congrArg (transpose j) h1
      rw [transpose_mul hj, transpose_mul hj, transpose_transpose hj] at h
      exact h.symm
    · rw [← transpose_star hj] at h2
      have h := congrArg (transpose j) h2
      rw [transpose_mul hj, transpose_mul hj, transpose_transpose hj] at h
      exact h.symm
  refine (StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => ?_
  obtain ⟨h1, h2⟩ := (StarSubalgebra.mem_centralizer_iff ℂ).1 hx _ (key hg)
  constructor
  · have h := congrArg (transpose j) h1
    rw [transpose_mul hj, transpose_mul hj, transpose_transpose hj] at h
    exact h.symm
  · rw [← transpose_star hj] at h2
    have h := congrArg (transpose j) h2
    rw [transpose_mul hj, transpose_mul hj, transpose_transpose hj] at h
    exact h.symm

include hj in
/-- The transpose carries the transposed algebra back. -/
theorem transpose_mem_of_mem_generated {M : VonNeumannAlgebra H} {x : H →L[ℂ] H}
    (hx : x ∈ generated (transpose j '' (M : Set (H →L[ℂ] H)))) : transpose j x ∈ M := by
  refine generated_le ?_ (transpose_mem_generated hj hx)
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact (transpose_transpose hj a).symm ▸ ha

include hj in
/-- The transpose is normal on every von Neumann algebra. -/
theorem isNormalMap_transpose (M : VonNeumannAlgebra H) :
    IsNormalMap fun x : M.toStarSubalgebra => transpose j (x : H →L[ℂ] H) := by
  refine ⟨fun x => norm_transpose_le _, fun x hx => ?_⟩
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  show Tendsto (fun y : M.toStarSubalgebra => ⟪w, transpose j (y : H →L[ℂ] H) v⟫_ℂ) _
    (𝓝 ⟪w, transpose j (x : H →L[ℂ] H) v⟫_ℂ)
  simp only [inner_transpose_apply hj]
  exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    ((isNormalMap_subtype M).2 x hx) (j w) (j v)

include hj in
/-- **A normal antihomomorphism is a normal homomorphism of the transposed algebra.** -/
theorem exists_normalStarAlgHom_of_antihom {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (φ : M.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra) (h1 : φ 1 = 1)
    (hstar : ∀ x, φ (star x) = star (φ x)) (hmul : ∀ x y, φ (x * y) = φ y * φ x)
    (hn : IsNormalMap fun x => (φ x : K →L[ℂ] K)) :
    ∃ ψ : NormalStarAlgHom (generated (transpose j '' (M : Set (H →L[ℂ] H)))) N,
      ∀ x, ψ x = φ ⟨transpose j x.1, transpose_mem_of_mem_generated hj x.2⟩ := by
  let τ : (generated (transpose j '' (M : Set (H →L[ℂ] H)))).toStarSubalgebra →ₗ[ℂ]
      M.toStarSubalgebra :=
    ((transpose j).domRestrict
      (generated (transpose j '' (M : Set (H →L[ℂ] H)))).toStarSubalgebra.toSubalgebra.toSubmodule).codRestrict
      M.toStarSubalgebra.toSubalgebra.toSubmodule fun x => transpose_mem_of_mem_generated hj x.2
  have hτ1 : τ 1 = 1 := Subtype.ext (transpose_one hj)
  have hτm : ∀ x y, τ (x * y) = τ y * τ x := fun x y => Subtype.ext (transpose_mul hj x.1 y.1)
  have hτs : ∀ x, τ (star x) = star (τ x) := fun x => Subtype.ext (transpose_star hj x.1)
  let f : (generated (transpose j '' (M : Set (H →L[ℂ] H)))).toStarSubalgebra →⋆ₐ[ℂ]
      N.toStarSubalgebra :=
    { toFun := fun x => φ (τ x)
      map_one' := by rw [hτ1, h1]
      map_mul' := fun x y => by rw [hτm, hmul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun x y => by rw [map_add, map_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hτ1,
          map_smul, h1]
      map_star' := fun x => by rw [hτs, hstar] }
  exact ⟨⟨f, hn.comp_map (φ := fun x => τ x) (isNormalMap_transpose hj _)⟩, fun x => rfl⟩

end VonNeumannAlgebra
