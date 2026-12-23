import Canon.Lemmas.Supergeometry.Line.CoreSpinor
import Canon.Lemmas.Supergeometry.Line.DomainObject
import Canon.Lemmas.Supergeometry.Line.PointSpinor
import Canon.Supergeometry.EuclideanLine.Twist.GreenForm

/-!
# The boundary term of Green's formula over a point

## Main results

* `Supermanifold.LineObject.existsUnique_isGreenForm`: the spinors on the core of an object over a
  point have exactly one quadratic form that gives the boundary term.
* `Supermanifold.isGreenForm_pointObject_iff`: on a point it is the square of the coefficient.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold.LineObject

variable {S : Supermanifold.{u}} (Y : LineObject S)

/-- The contribution of a point of the core to the boundary term does not depend on the chart. -/
theorem mul_sq_eq_mul_sq (hS : S.IsPoint) {a : Y.Spinor} {y : Y.core.space}
    {c c' : LineChart Y.total} (hc : c ∈ Y.atlas) (hc' : c' ∈ Y.atlas) (hy : Y.incl y ∈ c.domain)
    (hy' : Y.incl y ∈ c'.domain) {ε ε' r r' : ℝ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hp : ∀ᶠ z : c.domain in 𝓝 ⟨Y.incl y, hy⟩, z.1 ∈ Y.plus →
      0 < ε * Y.total.evalAt z c.coords.time)
    (hp' : ∀ᶠ z : c'.domain in 𝓝 ⟨Y.incl y, hy'⟩, z.1 ∈ Y.plus →
      0 < ε' * Y.total.evalAt z c'.coords.time)
    (hr : IsMultipleAt a.1 (Y.incl.pullback c.domain c.coords.odd) y r)
    (hr' : IsMultipleAt a.1 (Y.incl.pullback c'.domain c'.coords.odd) y r') :
    ε * r ^ 2 = ε' * r' ^ 2 := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨s, hs, h⟩ := (Y.isometricAt c hc c' hc' _ hy hy').exists_isMultipleAt hS.2.1
  rw [Y.sign_unique hy hε hε' hp (Y.eventually_of_eventually hS hc' hc hy' hy hp'),
    (Y.existsUnique_isMultipleAt hS hc hy a).unique hr (hr'.trans (h.pullback Y.incl)), mul_pow,
    sq_eq_one_iff.2 hs, mul_one]

/-- The spinors on the core of an object over a point have exactly one quadratic form that gives the
boundary term of Green's formula. -/
theorem existsUnique_isGreenForm (hS : S.IsPoint) :
    ∃! Q : QuadraticForm ℝ Y.Spinor, Y.IsGreenForm Q := by
  have := Y.finite_core hS
  have inst := Fintype.ofFinite Y.core.space
  choose c hc hy using fun y => Y.exists_chart (Y.incl y)
  choose ε hε hp using fun y => Y.exists_sign hS (hc y) (hy y)
  choose r hr hr' using fun y => Y.existsUnique_isMultipleAt hS (hc y) (hy y)
  let L (y : Y.core.space) : Y.Spinor →ₗ[ℝ] ℝ :=
    { toFun := r y
      map_add' := fun a b => (hr' y _ _ ((hr y a).add (hr y b))).symm
      map_smul' := fun s a => (hr' y _ _ ((hr y a).smul s)).symm }
  have hQ (a : Y.Spinor) : (∑ y, ε y • (QuadraticMap.sq (R := ℝ)).comp (L y)) a =
      ∑ y, ε y * r y a ^ 2 := by
    rw [sum_apply]
    exact Finset.sum_congr rfl fun y _ => congrArg (ε y * ·) (sq _).symm
  have hp' y := (hp y).mono fun _ h => h.1
  refine ⟨_, ⟨hS, inst, fun a => ⟨ε, (r · a), hQ a, fun y =>
    ⟨hε y, c y, hc y, hy y, hp' y, hr y a⟩⟩⟩, fun Q ⟨_, i, h⟩ => QuadraticMap.ext fun a => ?_⟩
  obtain rfl := Subsingleton.elim i inst
  obtain ⟨ε', r', e, h'⟩ := h a
  refine e.trans ((Finset.sum_congr rfl fun y _ => ?_).trans (hQ a).symm)
  obtain ⟨hε', c', hc', hy', hp'', hr''⟩ := h' y
  exact Y.mul_sq_eq_mul_sq hS hc' (hc y) hy' (hy y) hε' (hε y) hp'' (hp' y) hr'' (hr y a)

/-- If the two sides are exchanged, the form changes its sign. -/
theorem IsGreenForm.reverse {Y : LineObject S} {Q : QuadraticForm ℝ Y.Spinor}
    (h : Y.IsGreenForm Q) : Y.reverse.IsGreenForm (-Q) := by
  obtain ⟨hS, i, h⟩ := h
  refine ⟨hS, i, fun a => ?_⟩
  obtain ⟨ε, r, e, h⟩ := h a
  refine ⟨-ε, r, ?_, fun y => ?_⟩
  · refine (congrArg (-·) e).trans ((Finset.sum_neg_distrib _).symm.trans ?_)
    exact Finset.sum_congr rfl fun y _ => (neg_mul _ _).symm
  · obtain ⟨hε, c, hc, hy, hp, hr⟩ := h y
    obtain ⟨ε', hε', h'⟩ := Y.exists_sign hS hc hy
    obtain rfl := Y.sign_unique hy hε hε' hp (h'.mono fun _ h => h.1)
    exact ⟨hε.symm.imp neg_eq_iff_eq_neg.2 (congrArg _), c, hc, hy, h'.mono fun z h hz =>
      (neg_pos.2 (h.2 hz)).trans_eq (neg_mul _ _).symm, hr⟩

end Supermanifold.LineObject

/-- If the core is a point and the positive side is that of positive time, the form is the square of
the coefficient of the odd coordinate. -/
theorem Supermanifold.isGreenForm_pointObject_iff {Q : QuadraticForm ℝ pointObject.Spinor} :
    pointObject.IsGreenForm Q ↔ Q = pointGreenForm := by
  have h : pointObject.IsGreenForm pointGreenForm := by
    refine ⟨isPoint_superDomain, inferInstance, fun a => ?_⟩
    obtain ⟨r, rfl⟩ := pointSpinor.surjective a
    refine ⟨1, fun _ => r, ?_, fun y => ⟨.inl rfl, ?_⟩⟩
    · rw [pointGreenForm_pointSpinor, Fintype.sum_unique, Pi.one_apply, one_mul]
    · obtain ⟨c, hc, hy⟩ := pointObject.exists_chart (pointObject.incl y)
      refine ⟨c, hc, hy, .of_forall fun z hz => ?_, (isMultipleAt_pointSpinor_iff hc hy).2 rfl⟩
      rw [Pi.one_apply, one_mul, evalAt_time_pointObject hc]
      exact hz
  exact ⟨fun hQ => (pointObject.existsUnique_isGreenForm isPoint_superDomain).unique hQ h,
    fun e => e ▸ h⟩

end
