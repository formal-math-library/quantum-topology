import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.Deframe
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.Renormalized
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal

/-!
# The framed integrals of a link with reversed components

Reversal fixes the framing factor and the deframed inverse of the integral of the hump, and it
commutes with deframing, so it carries the framed and the modified integral.

## Main results

* `Canon.SpatialFramedLink.IsFramedKontsevichIntegral.reverseComponents`.
* `Canon.SpatialFramedLink.IsModifiedKontsevichIntegral.reverseComponents`.
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

namespace FiniteType

variable {X : Skeleton} {R : Type*} [CommRing R]

namespace CircleChordSeries

/-- Reversal with signs fixes every part of the series. -/
def IsReversalInvariant (x : CircleChordSeries R) : Prop :=
  ∀ k, FramedChordSpace.reverse (fun _ => true) (component R k x) = component R k x

/-- Products of invariant series are invariant. -/
theorem IsReversalInvariant.mul {x y : CircleChordSeries R} (hx : IsReversalInvariant x)
    (hy : IsReversalInvariant y) : IsReversalInvariant (x * y) := fun k => by
  rw [component_mul', map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [FramedChordSpace.reverse_connectSumAt, hx, hy]

/-- The unit is invariant. -/
theorem isReversalInvariant_one : IsReversalInvariant (1 : CircleChordSeries R) := by
  intro k
  rw [component, LinearMap.comp_apply, GradedCompletion.component_one]
  split_ifs with hk
  · subst hk
    have h : DirectSum.component R ℕ (FramedChordSpace R Skeleton.circle) 0
        (1 : CircleChordSum R) = FramedChordSpace.circleOne :=
      DirectSum.component.lof_self R (M := FramedChordSpace R Skeleton.circle) 0 _
    rw [h, FramedChordSpace.circleOne, FramedChordSpace.one,
      FramedChordSpace.closeUpEquiv_ofDiagram, ChordDiagram.empty, ChordDiagram.closeUp_mk,
      FramedChordSpace.reverse_ofDiagram, ChordSpace.endsSign_circle (ChordWord.count_eq_two _),
      one_smul]
    exact congrArg _ (congrArg _ (ChordWord.ext (funext fun c => List.eq_nil_iff_forall_not_mem.2
      (fun a => a.elim0) |>.trans (List.eq_nil_iff_forall_not_mem.2 fun a => a.elim0).symm)))
  · simp

/-- Powers of invariant series are invariant. -/
theorem IsReversalInvariant.pow {x : CircleChordSeries R} (hx : IsReversalInvariant x) :
    ∀ k, IsReversalInvariant (x ^ k)
  | 0 => pow_zero x ▸ isReversalInvariant_one
  | k + 1 => pow_succ x k ▸ (IsReversalInvariant.pow hx k).mul hx

/-- An invariant series acts equivariantly at a circle. -/
theorem IsReversalInvariant.reverse_connectSumAt {z : CircleChordSeries R}
    (hz : IsReversalInvariant z) (r : X.Component → Bool) (c : Fin X.numCircles)
    (Y : ∀ m, FramedChordSpace R X m) (m : ℕ) :
    FramedChordSpace.reverse r (connectSumAt (.inl c) z Y m) =
      connectSumAt (.inl c) z (fun k => FramedChordSpace.reverse r (Y k)) m := by
  simp only [connectSumAt, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [FramedChordSpace.reverse_connectSumAt]
  cases r (.inl c)
  · rw [FramedChordSpace.reverse_none]
  · rw [hz]

end CircleChordSeries

/-- Deframing an invariant series gives an invariant series. -/
theorem UnframedCircleSeries.IsReversalInvariant.deframe {z : UnframedCircleSeries R}
    (hz : z.IsReversalInvariant) : z.deframe.IsReversalInvariant := fun k => by
  rw [UnframedCircleSeries.deframe, CircleChordSeries.component_mk, ChordSpace.reverse_deframe, hz]

/-- The framing factor is invariant. -/
theorem isReversalInvariant_framingFactor (w : ℤ) : (framingFactor w).IsReversalInvariant := by
  intro k
  have hθ : thetaSeries.IsReversalInvariant := fun j => by
    rw [thetaSeries, CircleChordSeries.component_mk]
    by_cases hj : j = 1
    · subst hj
      rw [Pi.single_eq_same, ChordDiagram.theta, FramedChordSpace.reverse_ofDiagram,
        ChordSpace.endsSign_circle (ChordWord.count_eq_two _), one_smul]
      exact congrArg _ (congrArg _ (ChordWord.ext (funext fun c => rfl)))
    · rw [Pi.single_eq_of_ne hj, map_zero]
  rw [component_framingFactor, map_smul, hθ.pow]

end FiniteType

namespace SpatialFramedLink

/-- Reversal commutes with invariant series acting on all components. -/
theorem reverse_actOnComponents (F : SpatialFramedLink) (r : Fin F.numComponents → Bool)
    {z : Fin F.numComponents → CircleChordSeries ℂ} (hz : ∀ i, (z i).IsReversalInvariant)
    (Y : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m) :
    (fun m => FramedChordSpace.reverse (reversedCircles r) (F.actOnComponents z Y m)) =
      F.actOnComponents z fun m => FramedChordSpace.reverse (reversedCircles r) (Y m) := by
  rw [actOnComponents, actOnComponents]
  induction List.finRange F.numComponents with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    exact funext fun m => (hz i).reverse_connectSumAt (reversedCircles r) i _ m

/-- The framed integral of a framed link with reversed components is the reversed one. -/
theorem IsFramedKontsevichIntegral.reverseComponents {F : SpatialFramedLink}
    {J : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m}
    (h : F.IsFramedKontsevichIntegral J) (r : Fin F.numComponents → Bool) :
    (F.reverseComponents r).IsFramedKontsevichIntegral
      fun m => FramedChordSpace.reverse (reversedCircles r) (J m) := by
  obtain ⟨Z, H, ν, hZ, hH, hν, rfl⟩ := h
  have hνi : ν.IsReversalInvariant := (isReversalInvariant_hump hH).of_mul_eq_one hν
  refine ⟨_, H, ν, hZ.reverseComponents r, hH, hν, ?_⟩
  rw [F.reverse_actOnComponents r fun i => isReversalInvariant_framingFactor _]
  simp only [ChordSpace.reverse_deframeOnComponents]
  have e : (fun m => ChordSpace.reverse (reversedCircles r) (F.toLink.maximaCorrection ν Z m)) =
      (F.reverseComponents r).toLink.maximaCorrection ν
        fun m => ChordSpace.reverse (reversedCircles r) (Z m) := by
    refine (UnframedCircleSeries.reverse_foldr_connectSumAt
      (X := Skeleton.circles F.numComponents) (reversedCircles r)
      (List.finRange F.numComponents) id (fun i => ν ^ (F.toLink.numCriticalPoints i / 2))
      (fun i => hνi.pow _) Z).trans ?_
    show _ = List.foldr (fun i : Fin F.numComponents => _) _ (List.finRange F.numComponents)
    exact congrArg (fun f => List.foldr f _ _) (funext fun i => by
      rw [← F.toLink.numCriticalPoints_reverseComponents r i]; rfl)
  show F.actOnComponents _ (fun m => ChordSpace.deframeOnComponents _) =
    List.foldr (fun i : Fin F.numComponents => _) _ (List.finRange F.numComponents)
  rw [actOnComponents, ← e]
  exact congrArg (fun f => List.foldr f _ _) (funext fun i => by
    rw [← F.framingNumber_reverseComponents r i]; rfl)

/-- The modified integral of a framed link with reversed components is the reversed one. -/
theorem IsModifiedKontsevichIntegral.reverseComponents {F : SpatialFramedLink}
    {J : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m}
    (h : F.IsModifiedKontsevichIntegral J) (r : Fin F.numComponents → Bool) :
    (F.reverseComponents r).IsModifiedKontsevichIntegral
      fun m => FramedChordSpace.reverse (reversedCircles r) (J m) := by
  obtain ⟨J', H, ν, hJ, hH, hν, rfl⟩ := h
  refine ⟨_, H, ν, hJ.reverseComponents r, hH, hν, ?_⟩
  exact F.reverse_actOnComponents r
    (fun _ => ((isReversalInvariant_hump hH).of_mul_eq_one hν).deframe) J'

end SpatialFramedLink

end Canon
