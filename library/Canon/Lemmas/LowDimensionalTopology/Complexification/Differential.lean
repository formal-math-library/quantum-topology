/-
Existence of the complexification of a simply connected compact Lie group with its differential.
-/
import Canon.Lemmas.LowDimensionalTopology.Complexification.Derivations
import Canon.Lemmas.LowDimensionalTopology.Complexification.Functions
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Lie.RepresentationDifferential
import Canon.Lie.ComplexificationDifferential
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The complexification of a simply connected compact Lie group

The closure of a faithful unitary representation is the complexification.  Differentiating along
the group gives the differential at the identity, whose image spans the Lie algebra of the
complexification; it is a totally real subspace, so a bilinear form on the Lie algebra of the
group extends to the complexification.

## Main results

* `LowDimensionalTopology.Complexification.exists_complexification`.
-/

noncomputable section

open HopfAlgebra Matrix LieGroup.ChartCalculus TensorProduct
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace LowDimensionalTopology.Complexification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {N : ℕ} {ρ : G →* Matrix (Fin N) (Fin N) ℂ}
  (hρ : Continuous ρ) (hu : ∀ g, ρ g ∈ unitaryGroup (Fin N) ℂ)

variable (E) in
/-- An entry of a matrix as a continuous linear map. -/
def entryCLM (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

variable (E ρ) in
/-- The derivative at the identity of a function on the closure, read in the chart. -/
def derivAtOne (f : ClosureRing ρ) : E →L[ℝ] ℂ :=
  fderiv ℝ (fun a => (toPoints ρ (param 𝓘(ℝ, E) G a)).ofConv f) (origin 𝓘(ℝ, E) G)

include hρ hu in
/-- The functions on the closure are differentiable at the identity. -/
theorem differentiableAt_toPoints (f : ClosureRing ρ) :
    DifferentiableAt ℝ (fun a => (toPoints ρ (param 𝓘(ℝ, E) G a)).ofConv f)
      (origin 𝓘(ℝ, E) G) := by
  have hd : DifferentiableAt ℝ (fun a => ρ (param 𝓘(ℝ, E) G a)) (origin 𝓘(ℝ, E) G) :=
    LieGroup.differentiableAt_rep_param hρ
  induction f using closureRing_induction ρ with
  | const a => simp
  | coord c i j =>
    simp only [toPoints_coord]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((entryCLM i j).differentiableAt).comp _ hd
    · simp only [↓reduceIte, map_inv_apply_eq_star hu]
      exact (Complex.conjCLE.toContinuousLinearMap.differentiableAt).comp _
        (((entryCLM j i).differentiableAt).comp _ hd)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | mul x y hx hy =>
    simp only [map_mul]
    exact hx.mul hy

variable (E) in
/-- The derivation given by differentiating along a tangent vector at the identity. -/
def tangentDerivation (v : E) : PointDerivation ℂ (ClosureRing ρ) :=
  PointDerivation.mk
    { toFun := fun f => derivAtOne E ρ f v
      map_add' := fun x y => by
        simp only [derivAtOne, map_add]
        rw [fderiv_fun_add (differentiableAt_toPoints hρ hu x) (differentiableAt_toPoints hρ hu y)]
        rfl
      map_smul' := fun a x => by
        simp only [derivAtOne, map_smul]
        rw [fderiv_fun_const_smul (differentiableAt_toPoints hρ hu x)]
        rfl }
    fun x y => by
      show derivAtOne E ρ (x * y) v = _ * derivAtOne E ρ y v + derivAtOne E ρ x v * _
      simp only [derivAtOne, map_mul]
      rw [fderiv_fun_mul (differentiableAt_toPoints hρ hu x) (differentiableAt_toPoints hρ hu y)]
      simp [mul_comm]

variable (E) in
/-- The differential at the identity as a real linear map. -/
def differential : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] PointDerivation ℂ (ClosureRing ρ) where
  toFun v := tangentDerivation E hρ hu v
  map_add' v w := PointDerivation.ext fun f => by
    rw [map_add, LinearMap.add_apply]
    exact map_add (derivAtOne E ρ f) v w
  map_smul' a v := PointDerivation.ext fun f => by
    refine (map_smul (derivAtOne E ρ f) a v).trans ?_
    show a • derivAtOne E ρ f v =
      PointDerivation.toForm ℂ _ ((a : ℂ) • tangentDerivation E hρ hu v) f
    rw [map_smul, LinearMap.smul_apply, Complex.real_smul, smul_eq_mul]
    rfl

/-- The differential is the differential at the identity of the homomorphism to the points. -/
theorem isDifferential_differential :
    IsDifferential 𝓘(ℝ, E) (toPoints ρ) (differential E hρ hu) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  exact fun f => ⟨derivAtOne E ρ f, ⟨(continuous_toPoints hρ f).continuousAt,
    (differentiableAt_toPoints hρ hu f).hasFDerivAt.hasFDerivWithinAt⟩, fun _ => rfl⟩

/-- The matrix of the derivation of a tangent vector is the differential of the representation. -/
theorem derivMatrix_differential (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    derivMatrix ρ (differential E hρ hu v) = LieGroup.repDeriv (E := E) ρ v := by
  ext i j
  show derivAtOne E ρ (coord ρ false i j) v = _
  have h : HasFDerivAt (fun a => (toPoints ρ (param 𝓘(ℝ, E) G a)).ofConv (coord ρ false i j))
      ((entryCLM i j).comp (LieGroup.repDeriv ρ)) (origin 𝓘(ℝ, E) G) := by
    simp only [toPoints_coord]
    exact (entryCLM i j).hasFDerivAt.comp _ (LieGroup.hasFDerivAt_rep_param hρ)
  rw [derivAtOne, h.fderiv]
  rfl

variable [SimplyConnectedSpace G] (hinj : Function.Injective ρ)

include hinj in
/-- The differential spans the Lie algebra of the complexification over `ℂ`. -/
theorem span_range_differential :
    Submodule.span ℂ (Set.range (differential E hρ hu)) = ⊤ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hlie := LieGroup.range_repDeriv (E := E) hρ hinj
  refine eq_top_iff.2 fun ξ _ => ?_
  have hmap : (Submodule.span ℂ (Set.range (differential E hρ hu))).map (derivMatrix ρ) =
      Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ρ)) := by
    rw [Submodule.map_span, ← Set.range_comp, ← hlie]
    congr 1
    exact congrArg Set.range (funext (derivMatrix_differential hρ hu))
  have hsub : Gauge.lieAlgebra (MonoidHom.mrange ρ) ⊆ Set.range (derivMatrix ρ) := by
    rw [← hlie]
    rintro _ ⟨v, rfl⟩
    exact ⟨_, derivMatrix_differential hρ hu v⟩
  obtain ⟨η, hη, he⟩ := hmap ▸ derivMatrix_mem_span hρ hinj hu hsub ξ
  exact derivMatrix_injective he ▸ hη

omit [SimplyConnectedSpace G] in
include hinj hu in
/-- The complexified differential of the representation is injective. -/
theorem liftBaseChange_differential_injective :
    Function.Injective ((differential E hρ hu).liftBaseChange ℂ) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨a, b, rfl⟩ : ∃ a b, z = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul c x =>
      refine ⟨c.re • x, c.im • x, ?_⟩
      rw [← smul_tmul, ← smul_tmul, ← add_tmul, Complex.real_smul, Complex.real_smul, mul_one,
        Complex.re_add_im]
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨a', b', rfl⟩ := hy
      exact ⟨a + a', b + b', by simp [tmul_add]; abel⟩
  have hskew : ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G, (LieGroup.repDeriv (E := E) ρ v)ᴴ =
    -LieGroup.repDeriv (E := E) ρ v := by
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    exact fun v => WittenVolume.conjTranspose_eq_neg hu
      ((LieGroup.range_repDeriv (E := E) hρ hinj).subset ⟨v, rfl⟩)
  have h := congrArg (derivMatrix ρ) hz
  simp only [map_add, LinearMap.liftBaseChange_tmul, one_smul, map_smul, map_zero,
    derivMatrix_differential] at h
  have h' := congrArg conjTranspose h
  simp only [conjTranspose_add, conjTranspose_smul, hskew, Complex.star_def, Complex.conj_I,
    smul_neg, neg_smul, neg_neg, conjTranspose_zero] at h'
  set A := LieGroup.repDeriv (E := E) ρ a
  have hA : A = 0 := by
    have h2 : A + A = 0 := by linear_combination (norm := module) h - h'
    rw [← two_smul ℂ A] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hB : LieGroup.repDeriv (E := E) ρ b = 0 := by
    rw [hA, zero_add] at h
    exact (smul_eq_zero.1 h).resolve_left Complex.I_ne_zero
  have hinj' := LieGroup.repDeriv_injective (E := E) hρ hinj
  have ha : a = 0 := hinj' (hA.trans (map_zero _).symm)
  have hb : b = 0 := hinj' (hB.trans (map_zero _).symm)
  rw [ha, hb, tmul_zero, tmul_zero, add_zero]

omit hρ hu hinj in
/-- **Complexification.** A simply connected compact Lie group has a complexification whose Lie
algebra is spanned by that of the group, and a bilinear form on the latter extends to it. -/
theorem exists_complexification (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℂ A) (_ : Algebra.FiniteType ℂ A)
      (ι : G →* WithConv (A →ₐ[ℂ] ℂ))
      (δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] PointDerivation ℂ A)
      (b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)),
      IsComplexification ι ∧ IsDifferential 𝓘(ℝ, E) ι δ ∧
        Submodule.span ℂ (Set.range δ) = ⊤ ∧ ∀ Z W, b (δ Z) (δ W) = -(B Z W : ℂ) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ρ, hρ, hinj, hu⟩ := LieGroup.exists_injective_unitary_representation E G
  let δ := differential E hρ hu
  have hsurj : Function.Surjective (δ.liftBaseChange ℂ) := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 ?_)
    rw [← span_range_differential (E := E) hρ hu hinj]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨(1 : ℂ) ⊗ₜ v, by simp [δ]⟩
  let e := LinearEquiv.ofBijective (δ.liftBaseChange ℂ)
    ⟨liftBaseChange_differential_injective hρ hu hinj, hsurj⟩
  have he : ∀ v, e.symm (δ v) = (1 : ℂ) ⊗ₜ v := fun v => by
    rw [LinearEquiv.symm_apply_eq]
    show δ v = δ.liftBaseChange ℂ ((1 : ℂ) ⊗ₜ v)
    rw [LinearMap.liftBaseChange_tmul, one_smul]
  refine ⟨ClosureRing ρ, inferInstance, inferInstance, inferInstance, toPoints ρ, δ,
    (-B.baseChange ℂ).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap,
    isComplexification_toPoints hρ hinj hu, isDifferential_differential hρ hu,
    span_range_differential hρ hu hinj, fun Z W => ?_⟩
  simp [he, LinearMap.BilinForm.baseChange_tmul]

end LowDimensionalTopology.Complexification
