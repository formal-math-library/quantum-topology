/-
The areas of curves for a form with a magnetic term.
-/
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Canon.Lemmas.SkeinCount.Magnetic.Curve
import Canon.Lemmas.SkeinCount.StableArea

/-!
# The areas of curves for a form with a magnetic term

The standard form has a primitive which vanishes over `ℝ³`.  So the area of a curve with boundary in
`ℝ³` is that of its magnetic term.

## Main results

* `SkeinsOnBranes.Flat.integral_form_eq_zero`: the standard area of curves with boundary in `ℝ³`.
* `SkeinsOnBranes.MagneticTerm.componentArea_lift_pos`: the sign of the area of a curve.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace SkeinsOnBranes

namespace Flat

/-- The imaginary part of a vector, as a vector. -/
def imaginary : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
  ContinuousLinearMap.pi fun k => Complex.I • Complex.ofRealCLM.comp
    (Complex.imCLM.comp (ContinuousLinearMap.proj k))

theorem imaginary_apply (z : Fin 3 → ℂ) (k : Fin 3) : imaginary z k = Complex.I * (z k).im := rfl

/-- The primitive of the standard form which vanishes over `ℝ³`. -/
def primitive : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  form.curryLeft.comp imaginary

theorem primitive_apply (z : Fin 3 → ℂ) (v : Fin 1 → Fin 3 → ℂ) :
    primitive z v = -∑ k, (v 0 k).re * (z k).im := by
  have h : primitive z v = form ![imaginary z, v 0] :=
    congrArg form (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [h, form_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp [imaginary_apply]

theorem extDeriv_primitive (z : Fin 3 → ℂ) : extDeriv (fun z => primitive z) z = form := by
  ext v
  rw [extDeriv, primitive.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, primitive_apply, primitive_apply]
  refine Eq.trans ?_ ((form_apply (v 0) (v 1)).symm.trans (congrArg form
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))))
  rw [Finset.sum_sub_distrib]
  simp [Fin.removeNth]
  ring

/-- **The standard area of a curve with boundary in `ℝ³` is zero.** -/
theorem integral_form_eq_zero {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)}
    (hu : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ k, (u.toFun p k).im = 0) :
    Manifold.integral (𝓡∂ 2) u.orientation
      (Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun fun _ => form) = 0 := by
  have hs : Manifold.IsSmoothForm 𝓘(ℝ, Fin 3 → ℂ) (M := Fin 3 → ℂ) fun z => primitive z :=
    (Manifold.isSmoothForm_self_iff _).2 primitive.contDiff
  have hd : Manifold.extDeriv 𝓘(ℝ, Fin 3 → ℂ) (M := Fin 3 → ℂ) (fun z => primitive z) =
      fun _ => form :=
    (Manifold.extDeriv_self _).trans (funext extDeriv_primitive)
  rw [← hd, ← Manifold.extDeriv_pullback hs u.contMDiff_toFun]
  let : ChartedSpace (EuclideanHalfSpace (1 + 1)) u.carrier := u.chartedSpace
  have : IsManifold (𝓡∂ (1 + 1)) ∞ u.carrier := inferInstanceAs (IsManifold (𝓡∂ 2) ∞ u.carrier)
  exact Manifold.integral_extDeriv_eq_zero_of_tangential (k := 1) u.orientation
    (hs.pullback u.contMDiff_toFun) fun x hx v _ => (primitive_apply _ _).trans (by simp [hu x hx])

end Flat

namespace MagneticTerm

variable {T : MagneticTerm} {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} {hu : ∀ p, u.toFun p ∈ T.space}

/-- **The sign of the area**: a connected curve with boundary in `ℝ³` whose magnetic term is nowhere
negative and somewhere positive has positive area. -/
theorem componentArea_lift_pos [ConnectedSpace u.carrier]
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ k, (u.toFun p k).im = 0)
    (h0 : ∀ q, 0 ≤ T.factor (u.toFun q) * T.flux ![u.partialDeriv q 1, u.partialDeriv q 0])
    (hpos : ∃ q, 0 < T.factor (u.toFun q) * T.flux ![u.partialDeriv q 1, u.partialDeriv q 0])
    (p : u.carrier) : 0 < (T.lift u hu).componentArea T.symplectic p := by
  let α : (q : u.carrier) → TangentSpace (𝓡∂ 2) q [⋀^Fin 2]→L[ℝ] ℝ :=
    Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun fun _ => Flat.form
  let β : (q : u.carrier) → TangentSpace (𝓡∂ 2) q [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    (T.factor (u.toFun q) • T.flux).compContinuousLinearMap
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun q)
  have hα : Manifold.ContinuousInCharts (𝓡∂ 2) α :=
    (((Manifold.isSmoothForm_self_iff (E := Fin 3 → ℂ) fun _ => Flat.form).2
      contDiff_const).pullback u.contMDiff_toFun).continuousInCharts
  have hσ : Manifold.ContinuousInCharts (𝓡∂ 2)
      (Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (T.lift u hu).toFun T.symplectic.toFun) :=
    ((StatementNotions.CurveArea.isSmoothForm_symplecticForm T.symplectic).pullback
      (T.lift u hu).contMDiff_toFun).continuousInCharts
  have hadd (q : u.carrier) : Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (T.lift u hu).toFun
      T.symplectic.toFun q = α q + β q :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ =>
      (T.form (u.toFun q)).compContinuousLinearMap L) (mfderiv_lift q)
  have hβ : Manifold.ContinuousInCharts (𝓡∂ 2) β := fun c v =>
    ((hσ c v).sub (hα c v)).congr fun q _ => eq_sub_of_add_eq'
      (DFunLike.congr_fun (hadd q) fun i => tangentCoordChange (𝓡∂ 2) c q q (v i)).symm
  have hq (q : u.carrier) :
      β q ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] =
        T.factor (u.toFun q) * T.flux ![u.partialDeriv q 1, u.partialDeriv q 0] :=
    congrArg (fun v => T.factor (u.toFun q) * T.flux v) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have h := Manifold.integral_add_of_continuousInCharts (𝓡∂ 2) u.orientation hα hβ
    finrank_euclideanSpace_fin.symm
  rw [Flat.integral_form_eq_zero hb, zero_add] at h
  refine (u.integral_pos hβ (fun q => (hq q).symm ▸ h0 q)
    (hpos.imp fun q h => (hq q).symm ▸ h)).trans_eq (h.symm.trans
      (congrArg (Manifold.integral (𝓡∂ 2) u.orientation) (funext fun q => ?_)))
  have hp : q ∈ connectedComponent p := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  exact (hadd q).symm.trans (if_pos hp).symm

end MagneticTerm

end SkeinsOnBranes
