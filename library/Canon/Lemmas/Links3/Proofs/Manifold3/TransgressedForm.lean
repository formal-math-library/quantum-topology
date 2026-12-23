import Canon.Lemmas.Manifold3.KKT.Anomaly.TwistedForm
import Canon.Published3.ConfigurationSpace.GlobalAngularForm
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# The transgressed form of an edge and the global angular form

The proof of the theorem of Kuperberg and Thurston puts on an edge of a graph the solid angle form
plus a multiple of the exterior derivative of the component of an `𝔰𝔬(3)`-connection along the edge.
For the multiple that makes the form closed, `-1 / 4π`, this is the official global angular form of
the curvature `dA + A × A` at the direction of the edge, where the vertical part of a tangent vector
is its covariant part: the velocity of the edge plus the rotation of the edge by the connection.

## Main results

* `Published3.Links.TransgressedForm.transgressedForm_eq_globalAngularForm`
* `Published3.Links.TransgressedForm.exists_curvatureForm`: the curvature is an alternating form.
-/

open Manifold3.KKT

noncomputable section

namespace Published3.Links.TransgressedForm

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The values of the global angular form. -/
theorem globalAngularForm_apply (F : W [⋀^Fin 2]→L[ℝ] R3) (y ξ ξ' : R3) (v v' : W) :
    globalAngularForm F y ![(v, ξ), (v', ξ')] =
      Manifold.solidAngleForm y ![ξ, ξ'] - (4 * Real.pi * ‖y‖)⁻¹ * inner ℝ y (F ![v, v']) := by
  have h1 : (ContinuousLinearMap.snd ℝ W R3) ∘ ![(v, ξ), (v', ξ')] = ![ξ, ξ'] := by
    ext i : 1
    fin_cases i <;> rfl
  have h2 : (ContinuousLinearMap.fst ℝ W R3) ∘ ![(v, ξ), (v', ξ')] = ![v, v'] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [← h1, ← h2]
  rfl

/-- **The transgressed form** of an edge is the global angular form of the curvature. -/
theorem transgressedForm_eq_globalAngularForm {V : Type*} {p : V × Fin 3 → V × Fin 3}
    (u : V → R3) (h : V × Fin 3) (A : W →ₗ[ℝ] R3) (dA : Fin 3 → W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    {F : W [⋀^Fin 2]→L[ℝ] R3} (hF : ∀ v v' i, F ![v, v'] i = curvature A dA i v v')
    (X X' : W × (V → R3)) :
    transgressedForm anomalyConstant p u A dA h X X' =
      globalAngularForm F (edgeDifference p h u)
        ![(X.1, edgeDifference p h X.2 + cross (A X.1) (edgeDifference p h u)),
          (X'.1, edgeDifference p h X'.2 + cross (A X'.1) (edgeDifference p h u))] := by
  by_cases hne : edgeDifference p h u = 0
  · rw [globalAngularForm_apply, hne]
    simp [transgressedForm, flatEdgeForm_apply, directionDeriv_apply, hne, Manifold.solidAngleForm]
  have hrot : ∀ w : W, edgeDifference p h (rotationShear A u w) =
      cross (A w) (edgeDifference p h u) := fun w => by
    simp [edgeDifference, map_sub]
  rw [transgressedForm_eq u A dA h hne, globalAngularForm_apply, inner_eq_sum]
  simp only [LinearMap.compl₁₂_apply, flatEdgeForm_apply, LinearMap.prod_apply, Function.prod,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    hrot, Fin.sum_univ_three, hF, anomalyConstant]
  have h0 : ‖edgeDifference p h u‖ ≠ 0 := norm_ne_zero_iff.2 hne
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The curvature of alternating data is an alternating form with values in three-space. -/
theorem exists_curvatureForm [FiniteDimensional ℝ W] (A : W →ₗ[ℝ] R3)
    {dA : Fin 3 → W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hdA : ∀ i v v', dA i v' v = -dA i v v') :
    ∃ F : W [⋀^Fin 2]→L[ℝ] R3, ∀ v v' i, F ![v, v'] i = curvature A dA i v v' := by
  have hc : ∀ i v v', curvature A dA i v' v = -curvature A dA i v v' := fun i v v' => by
    simp only [curvature_apply, hdA i v v', cross_apply]
    fin_cases i <;> simp <;> ring
  let B : W →L[ℝ] W →L[ℝ] R3 := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
      (fun v v' => WithLp.toLp 2 fun i => (1 / 2 : ℝ) * curvature A dA i v v')
      (fun u u' v => by ext i; simp [mul_add])
      (fun c u v => by ext i; simp [mul_left_comm])
      (fun u v v' => by ext i; simp [mul_add])
      (fun c u v => by ext i; simp [mul_left_comm]))
  let T : W →L[ℝ] W [⋀^Fin 1]→L[ℝ] R3 := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := W) (F := R3) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap ∘L B
  have hT : ∀ v v', T v ![v'] = B v v' := fun v v' => rfl
  refine ⟨.alternatizeUncurryFin T, fun v v' i => ?_⟩
  have h : ContinuousAlternatingMap.alternatizeUncurryFin T ![v, v'] = T v ![v'] - T v' ![v] := by
    have h0 : (0 : Fin 2).removeNth ![v, v'] = ![v'] := by
      ext i : 1
      fin_cases i
      rfl
    have h1 : (1 : Fin 2).removeNth ![v, v'] = ![v] := by
      ext i : 1
      fin_cases i
      rfl
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, h0, h1]
    simp [sub_eq_add_neg]
  rw [h, hT, hT, PiLp.sub_apply]
  show (1 / 2 : ℝ) * curvature A dA i v v' - 1 / 2 * curvature A dA i v' v = _
  rw [hc]
  ring

end Published3.Links.TransgressedForm

end
