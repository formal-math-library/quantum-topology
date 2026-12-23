/-
Conformal changes of variable of holomorphic curves; the inversion of the plane.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Energy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Conformal changes of variable

A change of variable whose derivative commutes with the turn by a right angle carries curves to
curves and keeps the energy.  The inversion `z ↦ 1 / z` is one; it preserves the plane and the
half plane.

## Main definitions

* `IsConformalAt φ z`: the derivative at `z` commutes with the turn by a right angle.
* `planeInv`: the inversion, in real coordinates.

## Main results

* `IsHolomorphicOn.comp_isConformalAt`: the new curve.
* `energyOn_comp_conformal`: the energy does not change.
* `isConformalAt_planeInv`, `planeInv_mem_iff`: the inversion.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- The map is differentiable at `z` with a derivative that commutes with the turn by a right
angle. -/
def IsConformalAt (φ : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ φ z ∧
    fderiv ℝ φ z (0, 1) = (-(fderiv ℝ φ z (1, 0)).2, (fderiv ℝ φ z (1, 0)).1)

/-- A linear map of the plane at a vector, by its values at the two unit vectors. -/
theorem apply_eq_smul_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (T : ℝ × ℝ →L[ℝ] V) (x : ℝ × ℝ) : T x = x.1 • T (1, 0) + x.2 • T (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]; simp

variable {φ : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}

/-- The Jacobian of a conformal map. -/
theorem IsConformalAt.det_fderiv (h : IsConformalAt φ z) :
    (fderiv ℝ φ z).det = (fderiv ℝ φ z (1, 0)).1 ^ 2 + (fderiv ℝ φ z (1, 0)).2 ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, ContinuousLinearMap.coe_coe, h.2]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S S' D D' : Set (ℝ × ℝ)} {v : ℝ × ℝ → X}

/-- **Change of variable.**  A curve after a conformal map that carries the one side to the other,
interior to interior, is a curve, if the structure squares to minus one. -/
theorem IsHolomorphicOn.comp_isConformalAt (hv : IsHolomorphicOn L J S D v)
    (hsq : ∀ (x : X) (ξ : TangentSpace 𝓘(ℝ, E) x), J x (J x ξ) = -ξ) (hD' : IsOpen D')
    (hφ : ContDiffOn ℝ ∞ φ D') (hmaps : MapsTo φ D' D)
    (hside : ∀ ζ ∈ D', φ ζ ∈ S ↔ ζ ∈ S')
    (hint : ∀ ζ ∈ D', φ ζ ∈ interior S ↔ ζ ∈ interior S')
    (hconf : ∀ ζ ∈ D' ∩ interior S', IsConformalAt φ ζ) :
    IsHolomorphicOn L J S' D' (v ∘ φ) := by
  have hmem : MapsTo φ (D' ∩ S') (D ∩ S) := fun x hx => ⟨hmaps hx.1, (hside x hx.1).2 hx.2⟩
  refine ⟨hD', hv.contMDiffOn.comp (hφ.mono inter_subset_left).contMDiffOn hmem,
    fun z hz => ?_, fun z hz hzi => hv.edge _ (hmem hz) fun hi => hzi ((hint z hz.1).1 hi)⟩
  obtain ⟨hdφ, hrot⟩ := hconf z hz
  have hp : φ z ∈ D ∩ interior S := ⟨hmaps hz.1, (hint z hz.1).2 hz.2⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (φ z) :=
    (hv.contMDiffOn.contMDiffAt (inter_mem (hv.isOpen.mem_nhds hp.1)
      (mem_interior_iff_mem_nhds.1 hp.2))).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hd hdφ.mdifferentiableAt, mfderiv_eq_fderiv]
  let P : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (φ z)
  let A : E →L[ℝ] E := J (v (φ z))
  have hA : ∀ x, A (A x) = -x := hsq (v (φ z))
  have heq : P (1, 0) + A (P (0, 1)) = 0 := hv.equation _ hp
  set a := fderiv ℝ φ z (1, 0)
  show P a + A (P (fderiv ℝ φ z (0, 1))) = 0
  have h1 : P (1, 0) = -A (P (0, 1)) := eq_neg_of_add_eq_zero_left heq
  rw [hrot, apply_eq_smul_add_smul P a, apply_eq_smul_add_smul P (-a.2, a.1)]
  simp only [map_add, map_smul, h1, map_neg, hA]
  module

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}

/-- The density of the energy at an interior point after a conformal map. -/
theorem IsHolomorphicOn.energyDensity_comp_conformal (hv : IsHolomorphicOn L J S D v)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hself : ∀ x w, Ω x w w = 0)
    (hφ : IsConformalAt φ z) (hz : φ z ∈ D ∩ interior S) (hz' : z ∈ interior S') :
    energyDensity Ω e S' (v ∘ φ) z = |(fderiv ℝ φ z).det| * energyDensity Ω e S v (φ z) := by
  have hS : S ∈ 𝓝 (φ z) := mem_interior_iff_mem_nhds.1 hz.2
  have hd : DifferentiableAt ℝ (e ∘ v) (φ z) :=
    ((hv.contDiffOn_embedding he).contDiffAt
      (inter_mem (hv.isOpen.mem_nhds hz.1) hS)).differentiableAt (by simp)
  have hanti : ∀ P Q : W, Ω (v (φ z)) Q P = -Ω (v (φ z)) P Q := fun P Q => by
    have h := hself (v (φ z)) (P + Q)
    simp only [map_add, add_apply, hself, zero_add, add_zero] at h
    linarith
  rw [hφ.det_fderiv, abs_of_nonneg (by positivity)]
  unfold energyDensity
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hz'), fderivWithin_of_mem_nhds hS,
    ← Function.comp_assoc, fderiv_comp z hd hφ.1, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hφ.2, apply_eq_smul_add_smul (fderiv ℝ (e ∘ v) (φ z)),
    apply_eq_smul_add_smul (fderiv ℝ (e ∘ v) (φ z)) (-(fderiv ℝ φ z (1, 0)).2, _)]
  simp only [Function.comp_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hself,
    hanti (fderiv ℝ (e ∘ v) (φ z) (1, 0))]
  ring

/-- **The energy after a conformal map** that is injective on the part in question. -/
theorem energyOn_comp_conformal (hv : IsHolomorphicOn L J S D v)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hself : ∀ x w, Ω x w w = 0) (hS : IsSideSet S)
    (hS' : IsSideSet S') {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hmaps : MapsTo φ A D)
    (hint : ∀ ζ ∈ A, φ ζ ∈ interior S ↔ ζ ∈ interior S') (hinj : InjOn φ A)
    (hconf : ∀ ζ ∈ A ∩ interior S', IsConformalAt φ ζ) :
    energyOn Ω e S' (v ∘ φ) A = energyOn Ω e S v (φ '' A) := by
  have himage : φ '' (interior S' ∩ A) = interior S ∩ φ '' A := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hyA⟩, rfl⟩
      exact ⟨(hint y hyA).2 hy, y, hyA, rfl⟩
    · rintro ⟨hx, y, hyA, rfl⟩
      exact ⟨y, ⟨(hint y hyA).1 hx, hyA⟩, rfl⟩
  have hm : MeasurableSet (interior S' ∩ A) := measurableSet_interior.inter hA
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [energyOn_eq_interior hS', energyOn_eq_interior hS, ← himage,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
      (fun x hx => (hconf x ⟨hx.2, hx.1⟩).1.hasFDerivAt.hasFDerivWithinAt)
      (hinj.mono inter_subset_right)]
  refine setLIntegral_congr_fun hm fun x hx => ?_
  rw [hv.energyDensity_comp_conformal he hself (hconf x ⟨hx.2, hx.1⟩)
    ⟨hmaps hx.2, (hint x hx.2).2 hx.1⟩ hx.1, ENNReal.ofReal_mul (abs_nonneg _)]

/-- The inversion `z ↦ 1 / z` of the plane, with value `0` at `0`. -/
def planeInv (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2))

/-- The inversion read in the complex numbers. -/
theorem planeInv_eq_inv (z : ℝ × ℝ) :
    planeInv z = Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm z)⁻¹ := by
  ext <;> simp [planeInv, Complex.normSq_apply, sq]

/-- The value at `0`. -/
@[simp] theorem planeInv_zero : planeInv 0 = 0 := by simp [planeInv]

/-- The inversion is an involution. -/
@[simp] theorem planeInv_planeInv (z : ℝ × ℝ) : planeInv (planeInv z) = z := by
  simp only [planeInv_eq_inv, ContinuousLinearEquiv.symm_apply_apply, inv_inv,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The inversion is injective. -/
theorem injective_planeInv : Function.Injective planeInv :=
  Function.Involutive.injective planeInv_planeInv

/-- Only `0` goes to `0`. -/
@[simp] theorem planeInv_eq_zero {z : ℝ × ℝ} : planeInv z = 0 ↔ z = 0 :=
  ⟨fun h => by simpa [h] using (planeInv_planeInv z).symm, fun h => h ▸ planeInv_zero⟩

/-- The inversion is smooth off `0`. -/
theorem contDiffOn_planeInv {n : WithTop ℕ∞} : ContDiffOn ℝ n planeInv {0}ᶜ := by
  intro z hz
  rw [funext planeInv_eq_inv]
  refine (Complex.equivRealProdCLM.contDiff.contDiffAt.comp z ((contDiffAt_inv ℝ ?_).comp z
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt)).contDiffWithinAt
  simpa using hz

/-- The inversion is conformal off `0`. -/
theorem isConformalAt_planeInv (hz : z ≠ 0) : IsConformalAt planeInv z := by
  set e := Complex.equivRealProdCLM
  have hne : e.symm z ≠ 0 := by simpa using hz
  set d : ℂ := -((e.symm z) ^ 2)⁻¹
  have h : HasFDerivAt planeInv ((e : ℂ →L[ℝ] ℝ × ℝ).comp
      (((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).comp
        (e.symm : ℝ × ℝ →L[ℝ] ℂ))) z := by
    rw [funext planeInv_eq_inv]
    exact e.hasFDerivAt.comp z
      (((hasDerivAt_inv hne).hasFDerivAt.restrictScalars ℝ).comp z e.symm.hasFDerivAt)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp [e, Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply]

/-- The inversion preserves the plane and the half plane. -/
theorem planeInv_mem_iff (hS : IsCurveSide S) (z : ℝ × ℝ) : planeInv z ∈ S ↔ z ∈ S := by
  have key : ∀ {y : ℝ × ℝ}, y ∈ halfPlane → planeInv y ∈ halfPlane := fun {y} hy =>
    ⟨div_nonneg (show (0 : ℝ) ≤ y.1 from hy.1) (by positivity), mem_univ _⟩
  rcases hS with rfl | rfl
  · simp
  · exact ⟨fun h => by simpa using key h, key⟩

/-- The inversion preserves their interiors. -/
theorem planeInv_mem_interior_iff (hS : IsCurveSide S) (z : ℝ × ℝ) :
    planeInv z ∈ interior S ↔ z ∈ interior S := by
  have key : ∀ {y : ℝ × ℝ}, y ∈ interior halfPlane → planeInv y ∈ interior halfPlane := by
    intro y hy
    rw [interior_halfPlane] at hy ⊢
    have hy1 : (0 : ℝ) < y.1 := hy.1
    exact ⟨div_pos hy1 (by positivity), mem_univ _⟩
  rcases hS with rfl | rfl
  · simp
  · exact ⟨fun h => by simpa using key h, key⟩

/-- The size of the inverse. -/
theorem norm_planeInv (z : ℝ × ℝ) : ‖planeInv z‖ = ‖z‖ / (z.1 ^ 2 + z.2 ^ 2) := by
  have hden : 0 ≤ z.1 ^ 2 + z.2 ^ 2 := by positivity
  simp only [planeInv, Prod.norm_def, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hden]
  exact max_div_div_right hden _ _

/-- The inversion does not increase sizes beyond their inverse. -/
theorem norm_planeInv_le (z : ℝ × ℝ) : ‖planeInv z‖ ≤ ‖z‖⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hm : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hn : ‖z‖ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
    rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [Prod.norm_def, h, Real.norm_eq_abs, sq_abs] <;>
      nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  rw [norm_planeInv, inv_eq_one_div, div_le_div_iff₀ ((pow_pos hm 2).trans_le hn) hm, one_mul]
  nlinarith

/-- The inversion does not decrease sizes below half their inverse. -/
theorem le_norm_planeInv (z : ℝ × ℝ) : (2 * ‖z‖)⁻¹ ≤ ‖planeInv z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hm : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : z.1 ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq' (abs_le.1 (norm_fst_le z)).1 (abs_le.1 (norm_fst_le z)).2
  have h2 : z.2 ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq' (abs_le.1 (norm_snd_le z)).1 (abs_le.1 (norm_snd_le z)).2
  have hden : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    by_contra h
    exact hz (Prod.ext (by simp; nlinarith [sq_nonneg z.1, sq_nonneg z.2])
      (by simp; nlinarith [sq_nonneg z.1, sq_nonneg z.2]))
  rw [norm_planeInv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hden]
  nlinarith

/-- Small punctured squares are inverted into the outside of a given one. -/
theorem planeInv_mem_compl_closedBall {R : ℝ} {z : ℝ × ℝ} (hz : ‖z‖ < (2 * max R 1)⁻¹)
    (hz0 : z ≠ 0) : planeInv z ∈ (closedBall (0 : ℝ × ℝ) R)ᶜ := by
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
  refine lt_of_lt_of_le ?_ (le_norm_planeInv z)
  have hm : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine (le_max_left R 1).trans_lt ?_
  rw [lt_inv_comm₀ hm (by linarith [le_max_right R 1])] at hz
  rw [mul_inv]
  linarith

end Symplectic.GromovCompactness
