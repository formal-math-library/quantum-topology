import Canon.Bridge.Proofs.Knot.Movie.PlaneMove
import Canon.Diagram.PlaneConnected

/-!
# Plane diagrams of period one

The official plane diagrams have curves of period `2π` in the Euclidean plane; a second notion,
`Canon.PlaneDiagram`, has curves of period one in `ℝ × ℝ`, and its number of components is part of
the diagram.  Rescaling the parameter is a bijection of the two kinds of diagrams.  It keeps the
points of the plane that a diagram covers, its crossings and which branch passes over, so the two
notions of connected diagrams and of trivial diagrams agree as well.

## Main results

* `SharedLemmasB.PlaneDiagram.equivPeriodOne`: the bijection.
* `SharedLemmasB.PlaneDiagram.crossings_toPeriodOne`, `isConnected_toPeriodOne_iff`,
  `isTrivial_toPeriodOne_iff`.
-/

noncomputable section

open Set Real
open scoped ContDiff
open Diagram (coordPairL planeDet)

namespace SharedLemmasB.PlaneDiagram

variable {n : ℕ}

/-- The coordinates of a vector of the plane. -/
def coordPair : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The coordinates of a vector of the plane are its two entries. -/
theorem coordPair_apply (v : EuclideanSpace ℝ (Fin 2)) : coordPair v = (v 0, v 1) := rfl

/-- The coordinates of a vector are those of the library's linear map. -/
theorem coordPair_eq (v : EuclideanSpace ℝ (Fin 2)) : coordPair v = coordPairL v := rfl

/-- The velocity of a curve that is run through `2π` times as fast. -/
theorem deriv_coordPair_comp (D : Diagram.PlaneDiagram n) (i : Fin n) (t : ℝ) :
    deriv (fun t => coordPair (D i (2 * π * t))) t =
      (2 * π) • coordPair (deriv (D i) (2 * π * t)) := by
  have h : HasDerivAt (fun u => coordPair (D i u)) (coordPair (deriv (D i) (2 * π * t)))
      (2 * π * t) :=
    coordPair.hasFDerivAt.comp_hasDerivAt _
      ((D.contDiff i).differentiable (by simp) _).hasDerivAt
  exact (h.scomp t (by simpa using (hasDerivAt_id t).const_mul (2 * π))).deriv

/-- The plane diagram read with period one. -/
def toPeriodOne (D : Diagram.PlaneDiagram n) : Canon.PlaneDiagram where
  numComponents := n
  curve i t := coordPair (D i (2 * π * t))
  IsOver i t := D.IsOver i (2 * π * t)
  smooth i := coordPair.contDiff.comp ((D.contDiff i).comp (by fun_prop))
  periodic i t := by
    dsimp only
    rw [mul_add, mul_one, D.periodic i]
  deriv_ne_zero i t := by
    rw [deriv_coordPair_comp]
    exact smul_ne_zero (by positivity)
      ((map_ne_zero_iff _ coordPair.injective).2 (D.deriv_ne_zero i _))
  no_triple p q r h h' := by
    have h := coordPair.injective h
    have h' := coordPair.injective h'
    simp only [Canon.CurveFamily.sameParam_iff_two_pi_mul]
    rcases D.no_triple h (h.symm.trans h') with h₁ | h₁ | h₁
    exacts [.inl h₁, .inr (.inr h₁), .inr (.inl h₁)]
  transverse p q h hne := by
    rw [deriv_coordPair_comp, deriv_coordPair_comp, coordPair_eq, coordPair_eq,
      Diagram.planeCross_smul_coordPairL]
    exact mul_ne_zero (by positivity) (D.planeDet_deriv_ne_zero (coordPair.injective h)
      fun h' => hne (Canon.CurveFamily.sameParam_iff_two_pi_mul.2 h'))
  over_iff p q h hne := D.isOver_xor (coordPair.injective h)
    fun h' => hne (Canon.CurveFamily.sameParam_iff_two_pi_mul.2 h')
  over_double p hp := by
    obtain ⟨j, t, h, hne⟩ := D.isOver_crossing hp
    refine ⟨(j, t / (2 * π)), ?_, fun h' => hne ?_⟩
    · rw [mul_div_cancel₀ t (by positivity), h]
    · simpa [mul_div_cancel₀ t (show 2 * π ≠ 0 by positivity)] using
        Canon.CurveFamily.sameParam_iff_two_pi_mul.1 h'

/-- Overcrossings of a diagram of period one have period one. -/
theorem isOver_add_int_iff (D : Canon.PlaneDiagram) (i : Fin D.numComponents) (t : ℝ) (k : ℤ) :
    D.IsOver i (t + k) ↔ D.IsOver i t := by
  have hp : D.curve i (t + k) = D.curve i t := by
    simpa using (D.periodic i).int_mul k t
  have hs : Canon.SameParam (i, t) (i, t + k) := ⟨rfl, k, rfl⟩
  constructor
  · intro h
    obtain ⟨q, hq, hne⟩ := D.over_double (i, t + k) h
    have hne' : ¬ Canon.SameParam (i, t) q := fun h' => hne (hs.symm.trans h')
    exact (D.over_iff (i, t) q (hp.symm.trans hq) hne').2 ((D.over_iff (i, t + k) q hq hne).1 h)
  · intro h
    obtain ⟨q, hq, hne⟩ := D.over_double (i, t) h
    have hne' : ¬ Canon.SameParam (i, t + k) q := fun h' => hne (hs.trans h')
    exact (D.over_iff (i, t + k) q (hp.trans hq) hne').2 ((D.over_iff (i, t) q hq hne).1 h)

/-- Parameters of period `2π` are the same point exactly when the rescaled parameters are. -/
theorem sameParam_div_iff {i j : Fin n} {s t : ℝ} :
    Canon.SameParam (i, s / (2 * π)) (j, t / (2 * π)) ↔ Diagram.SameParam i j s t := by
  rw [Canon.CurveFamily.sameParam_iff_two_pi_mul]
  simp [mul_div_cancel₀ _ (show 2 * π ≠ 0 by positivity)]

/-- The velocity of a curve that is run through slower by the factor `2π`. -/
theorem deriv_coordPair_symm_comp (D : Canon.PlaneDiagram) (i : Fin D.numComponents) (t : ℝ) :
    deriv (fun t => coordPair.symm (D.curve i (t / (2 * π)))) t =
      (2 * π)⁻¹ • coordPair.symm (deriv (D.curve i) (t / (2 * π))) := by
  have h : HasDerivAt (fun u => coordPair.symm (D.curve i u))
      (coordPair.symm (deriv (D.curve i) (t / (2 * π)))) (t / (2 * π)) :=
    coordPair.symm.hasFDerivAt.comp_hasDerivAt _
      ((D.smooth i).differentiable (by simp) _).hasDerivAt
  exact (HasDerivAt.scomp (h := fun t => t / (2 * π)) t h
    (by simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 * π)⁻¹)).deriv

/-- The determinant of two vectors is the cross product of their coordinate pairs. -/
theorem planeDet_coordPair_symm (u v : ℝ × ℝ) :
    planeDet (coordPair.symm u) (coordPair.symm v) = Canon.Link.planeCross u v := by
  have h := Diagram.planeCross_smul_coordPairL 1 1 (coordPair.symm u) (coordPair.symm v)
  rw [← coordPair_eq, ← coordPair_eq] at h
  simpa using h.symm

/-- The plane diagram of period one read with period `2π`. -/
def ofPeriodOne (D : Canon.PlaneDiagram) : Diagram.PlaneDiagram D.numComponents where
  toFun i t := coordPair.symm (D.curve i (t / (2 * π)))
  contDiff' i := coordPair.symm.contDiff.comp ((D.smooth i).comp (by fun_prop))
  periodic' i t := by
    dsimp only
    rw [add_div, div_self (by positivity), D.periodic i]
  deriv_ne_zero' i t := by
    rw [deriv_coordPair_symm_comp]
    exact smul_ne_zero (by positivity)
      ((map_ne_zero_iff _ coordPair.symm.injective).2 (D.deriv_ne_zero i _))
  transversal' i j s t h hne := by
    refine Diagram.linearIndependent_of_planeDet_ne_zero ?_
    rw [deriv_coordPair_symm_comp, deriv_coordPair_symm_comp, ← map_smul, ← map_smul,
      planeDet_coordPair_symm]
    have := D.transverse (i, s / (2 * π)) (j, t / (2 * π)) (coordPair.symm.injective h)
      fun h' => hne (sameParam_div_iff.1 h')
    simp only [Canon.Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    intro h0
    refine this (mul_left_cancel₀ (a := (2 * π)⁻¹ * (2 * π)⁻¹) (by positivity) ?_)
    linear_combination h0
  no_triple' i j k s t u h h' := by
    have h := coordPair.symm.injective h
    have h' := coordPair.symm.injective h'
    rcases D.no_triple (i, s / (2 * π)) (j, t / (2 * π)) (k, u / (2 * π)) h (h.trans h') with
      h₁ | h₁ | h₁
    exacts [.inl (sameParam_div_iff.1 h₁), .inr (.inr (sameParam_div_iff.1 h₁)),
      .inr (.inl (sameParam_div_iff.1 h₁))]
  IsOver i t := D.IsOver i (t / (2 * π))
  isOver_periodic' i t := by
    have := isOver_add_int_iff D i (t / (2 * π)) 1
    rwa [Int.cast_one, ← div_self (show 2 * π ≠ 0 by positivity), ← add_div] at this
  isOver_crossing' i s h := by
    obtain ⟨q, hq, hne⟩ := D.over_double (i, s / (2 * π)) h
    have hc : 2 * π * q.2 / (2 * π) = q.2 := mul_div_cancel_left₀ _ (by positivity)
    refine ⟨q.1, 2 * π * q.2, by rw [hc]; exact congrArg _ hq, fun h' => hne ?_⟩
    have := sameParam_div_iff.2 h'
    rwa [hc] at this
  isOver_xor' i j s t h hne := D.over_iff (i, s / (2 * π)) (j, t / (2 * π))
    (coordPair.symm.injective h) fun h' => hne (sameParam_div_iff.1 h')

/-- **The two kinds of plane diagrams correspond**: a diagram of the official kind, with any
number of components, is read with period one. -/
def equivPeriodOne : (Σ n, Diagram.PlaneDiagram n) ≃ Canon.PlaneDiagram where
  toFun D := toPeriodOne D.2
  invFun D := ⟨D.numComponents, ofPeriodOne D⟩
  left_inv := by
    rintro ⟨n, D⟩
    have h : ofPeriodOne (toPeriodOne D) = D := by
      refine Diagram.PlaneDiagram.ext (fun i t => ?_) fun i t => ?_
      · change coordPair.symm (coordPair (D i (2 * π * (t / (2 * π))))) = D i t
        rw [ContinuousLinearEquiv.symm_apply_apply, mul_div_cancel₀ t (by positivity)]
      · change D.IsOver i (2 * π * (t / (2 * π))) ↔ D.IsOver i t
        rw [mul_div_cancel₀ t (by positivity)]
    exact congrArg (Sigma.mk n) h
  right_inv := by
    rintro ⟨n, curve, IsOver, _⟩
    simp only [toPeriodOne, ofPeriodOne]
    congr 1
    · funext i t
      change coordPair (coordPair.symm (curve i (2 * π * t / (2 * π)))) = curve i t
      rw [ContinuousLinearEquiv.apply_symm_apply, mul_div_cancel_left₀ t (by positivity)]
    · funext i t
      change IsOver i (2 * π * t / (2 * π)) = IsOver i t
      rw [mul_div_cancel_left₀ t (by positivity)]

variable (D : Diagram.PlaneDiagram n)

/-- Rescaling the parameter keeps the points of the plane that a diagram covers. -/
theorem image_toPeriodOne : (toPeriodOne D).image = coordPair '' ⋃ i, range (D i) := by
  rw [image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← range_comp]
  exact Function.Surjective.range_comp (f := fun t : ℝ => 2 * π * t)
    (fun t => ⟨t / (2 * π), mul_div_cancel₀ t (by positivity)⟩) (coordPair ∘ D i)

/-- **The crossings agree**: rescaling the parameter keeps the crossings. -/
theorem crossings_toPeriodOne : (toPeriodOne D).crossings = coordPair '' D.crossings := by
  ext x
  constructor
  · rintro ⟨p, q, hp, hq, hne⟩
    refine ⟨D p.1 (2 * π * p.2), ⟨p.1, q.1, 2 * π * p.2, 2 * π * q.2, rfl, ?_, fun h => hne ?_⟩, hp⟩
    · exact coordPair.injective (hq.trans hp.symm)
    · exact Canon.CurveFamily.sameParam_iff_two_pi_mul.2 h
  · rintro ⟨y, ⟨i, j, s, t, hs, ht, hne⟩, rfl⟩
    have hc (t : ℝ) : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t (by positivity)
    refine ⟨(i, s / (2 * π)), (j, t / (2 * π)), ?_, ?_, fun h => hne (sameParam_div_iff.1 h)⟩
    · exact congrArg coordPair ((congrArg (D i) (hc s)).trans hs)
    · exact congrArg coordPair ((congrArg (D j) (hc t)).trans ht)

/-- The numbers of crossings agree. -/
theorem numCrossings_toPeriodOne : (toPeriodOne D).numCrossings = D.crossingNumber := by
  rw [Canon.PlaneDiagram.numCrossings, crossings_toPeriodOne,
    ncard_image_of_injective _ coordPair.injective, Diagram.PlaneDiagram.crossingNumber]

/-- **Connected diagrams agree.** -/
theorem isConnected_toPeriodOne_iff : (toPeriodOne D).IsConnected ↔ D.IsConnected := by
  rw [Canon.PlaneDiagram.IsConnected, image_toPeriodOne]
  exact coordPair.toHomeomorph.isConnected_image

/-- **Trivial diagrams agree**: the trivial diagrams of period one are the knot diagrams whose
official form is trivial. -/
theorem isTrivial_toPeriodOne_iff {D : Diagram.PlaneDiagram n} :
    (toPeriodOne D).IsTrivial ↔ ∃ h : n = 1, (h ▸ D).IsTrivial := by
  rw [Canon.PlaneDiagram.IsTrivial, crossings_toPeriodOne, image_eq_empty]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩

end SharedLemmasB.PlaneDiagram
