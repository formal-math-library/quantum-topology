/-
Extended variations along monopole trajectories which run backwards.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Trajectory
import Canon.MonopoleFloer.Orientation.NormalBorder

/-!
# Extended variations and the opposite orientation

For opposite data the operator of a critical point is the opposite operator, if functions and
one-forms change their signs and spinors do not.  So the linearised flow equation with gauge fixing
along a path becomes that along the path run backwards.

## Main definitions

* `MonopoleFloer.oppositeExtended`, `MonopoleFloer.reverseExtended`: extended variations in the
  opposite frame, and paths of them run backwards.
* `MonopoleFloer.reverseBorder`: the border for the path run backwards.

## Main results

* `MonopoleFloer.AreOpposite.extendedHessian`, `MonopoleFloer.AreOpposite.pathOperator`: the
  operators.
* `MonopoleFloer.velocity_reversePath`: the velocity.
* `MonopoleFloer.IsCompleted.reverse`: the outward normal.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SingularInstanton (Border)
open FurtherProofs.PropertyP (frameVolume_neg_frame)

noncomputable section

namespace MonopoleFloer

section Turn

variable {Y : Type*}

/-- The extended variation read in the opposite frame, with the opposite function. -/
def oppositeExtended (w : Extended Y) : Extended Y := (-w.1, oppositeField w.2)

/-- The path of extended variations run backwards, read in the opposite frame. -/
def reverseExtended (v : ExtendedPath Y) : ExtendedPath Y := fun t => oppositeExtended (v (-t))

/-- The border for the path run backwards: its vectors run backwards, and its equations are the
opposite ones. -/
def reverseBorder (β : Border (ExtendedPath Y) (ExtendedPath Y)) :
    Border (ExtendedPath Y) (ExtendedPath Y) :=
  ⟨β.m, β.n, fun j => reverseExtended (β.ψ j), fun v => -β.Q (reverseExtended v), β.M⟩

/-- Reading an extended variation in the opposite frame twice changes nothing. -/
@[simp]
theorem oppositeExtended_oppositeExtended (w : Extended Y) :
    oppositeExtended (oppositeExtended w) = w :=
  Prod.ext (neg_neg _) (oppositeField_oppositeField _)

/-- A path of extended variations run backwards twice. -/
@[simp]
theorem reverseExtended_reverseExtended (v : ExtendedPath Y) :
    reverseExtended (reverseExtended v) = v := by
  funext t
  simp [reverseExtended]

/-- Extended variations in the opposite frame depend linearly on the given ones. -/
theorem isLinearMap_oppositeExtended : IsLinearMap ℝ (oppositeExtended (Y := Y)) :=
  ⟨fun v w => Prod.ext (neg_add v.1 w.1) (Prod.ext (neg_add v.2.1 w.2.1) rfl),
    fun c v => Prod.ext (smul_neg c v.1).symm (Prod.ext (smul_neg c v.2.1).symm rfl)⟩

/-- Paths run backwards depend linearly on the given ones. -/
theorem isLinearMap_reverseExtended : IsLinearMap ℝ (reverseExtended (Y := Y)) :=
  ⟨fun v w => funext fun t => isLinearMap_oppositeExtended.map_add (v (-t)) (w (-t)),
    fun c v => funext fun t => isLinearMap_oppositeExtended.map_smul c (v (-t))⟩

/-- The derivative in time of a path run backwards. -/
theorem extendedTimeDeriv_reverseExtended (v : ExtendedPath Y) (t : ℝ) :
    extendedTimeDeriv (reverseExtended v) t = -oppositeExtended (extendedTimeDeriv v (-t)) := by
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · show deriv (fun s => -(v (-s)).1 y) t = - -deriv (fun s => (v s).1 y) (-t)
    rw [deriv.fun_neg, deriv_comp_neg fun s => (v s).1 y]
  · show deriv (fun s => -(v (-s)).2.1 y k) t = - -deriv (fun s => (v s).2.1 y k) (-t)
    rw [deriv.fun_neg, deriv_comp_neg fun s => (v s).2.1 y k]
  · exact deriv_comp_neg (fun s => (v s).2.2 y) t

/-- The velocity of a path run backwards. -/
theorem velocity_reversePath (γ : ℝ → BlownUp Y) :
    velocity (reversePath γ) = -reverseExtended (velocity γ) := by
  funext t
  have h := tangentTimeDeriv_reverseTangent (coordinates γ) t
  have h' : tangentTimeDeriv (coordinates (reversePath γ)) t =
    -oppositeTangent (tangentTimeDeriv (coordinates γ) (-t)) := h
  refine Prod.ext (funext fun y => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · show (0 : ℝ) = - - 0
    simp
  · exact (congrArg (fun v : Tangent Y => v.1) h' :)
  · have h1 := congrFun (congrArg (fun v : Tangent Y => v.2.2) h') y
    have h2 := congrArg (fun v : Tangent Y => v.2.1) h'
    show (tangentTimeDeriv (coordinates (reversePath γ)) t).2.2 y +
      (tangentTimeDeriv (coordinates (reversePath γ)) t).2.1 • (γ (-t)).spinor y = _
    rw [h1, h2]
    show -(tangentTimeDeriv (coordinates γ) (-t)).2.2 y +
      -(tangentTimeDeriv (coordinates γ) (-t)).2.1 • (γ (-t)).spinor y = _
    rw [neg_smul, ← neg_add]
    rfl

/-- The outward normal to the boundary. -/
theorem IsObstructingVector.reverse {γ : ℝ → BlownUp Y} {ψ : ExtendedPath Y}
    (h : IsObstructingVector γ ψ) : IsObstructingVector (reversePath γ) (reverseExtended ψ) := by
  obtain ⟨χ, hχ, hs, h0, h1, rfl⟩ := h
  refine ⟨fun t => χ (-t), hχ.comp contDiff_neg, hs.comp_homeomorph (Homeomorph.neg ℝ),
    fun t => h0 (-t), fun h2 => h1 (funext fun t => ?_), funext fun t => ?_⟩
  · have h3 := congrFun h2 (-t)
    rwa [neg_neg] at h3
  · exact Prod.ext neg_zero (Prod.ext neg_zero rfl)

/-- Borders which the outward normal completes. -/
theorem IsCompleted.reverse {γ : ℝ → BlownUp Y} {β : Border (ExtendedPath Y) (ExtendedPath Y)}
    (h : IsCompleted γ β) : IsCompleted (reversePath γ) (reverseBorder β) :=
  ⟨h.1, fun j => (h.2 j).reverse⟩

end Turn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {q q' : Field Y → Field Y}

namespace AreOpposite

variable (h : AreOpposite e e' u u' q q')
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
include h

include he in
/-- Pairs as variations of the blow-up. -/
theorem toTangent (c : BlownUp Y) (x : Field Y) :
    MonopoleFloer.toTangent e' (oppositePoint c) (oppositeField x) =
      oppositeTangent (MonopoleFloer.toTangent e c x) := by
  obtain rfl := h.frame
  simp only [MonopoleFloer.toTangent, frameVolume_neg_frame he]
  rfl

/-- The gauge fixing. -/
theorem gaugeFixing (c : BlownUp Y) (x : Field Y) :
    MonopoleFloer.gaugeFixing he' u' (oppositePoint c) (oppositeField x) =
      MonopoleFloer.gaugeFixing he u c x := by
  have h1 (i : Fin 3) (y : Y) : frameDivergence he' i y = -frameDivergence he i y := by
    simp only [frameDivergence, h.structureFunction he he', Finset.sum_neg_distrib]
  have h2 (i : Fin 3) (y : Y) : Manifold.frameDeriv e' i (fun z => -x.1 z i) y =
      Manifold.frameDeriv e i (fun z => x.1 z i) y := by
    rw [h.frameDeriv, Manifold.frameDeriv, show (fun z => -x.1 z i) = -fun z => x.1 z i from rfl,
      mfderiv_neg]
    exact neg_neg _
  have h3 : frameVolume e' = frameVolume e := by
    obtain rfl := h.frame
    exact frameVolume_neg_frame he
  have h4 (i : Fin 3) (y : Y) : (oppositeField x).1 y i = -x.1 y i := rfl
  funext y
  simp only [MonopoleFloer.gaugeFixing, h1, h2, h3, h4, h.direction he he', neg_mul_neg]
  rfl

/-- **The operators of points** are the opposite ones. -/
theorem extendedHessian (c : BlownUp Y) (w : Extended Y) :
    MonopoleFloer.extendedHessian he' u' q' (oppositePoint c) (oppositeExtended w) =
      -oppositeExtended (MonopoleFloer.extendedHessian he u q c w) := by
  have h1 := h.toTangent he c w.2
  have h2 := h.gaugeFixing he he' c w.2
  have h3 := h.blownGradient he he' c
  have h4 : MonopoleFloer.hessian he' u' q' (oppositePoint c)
      (MonopoleFloer.toTangent e' (oppositePoint c) (oppositeField w.2)) +
        MonopoleFloer.gaugeDirection he' u' (oppositePoint c) (-w.1) =
      -oppositeTangent (MonopoleFloer.hessian he u q c (MonopoleFloer.toTangent e c w.2) +
        MonopoleFloer.gaugeDirection he u c w.1) := by
    rw [h1, h.hessian he he', h.gaugeDirection he he', gaugeDirection_neg he]
    refine Prod.ext ?_ (neg_add _ _).symm
    show - -(MonopoleFloer.hessian he u q c (MonopoleFloer.toTangent e c w.2)).1 +
      -(-MonopoleFloer.gaugeDirection he u c w.1).1 = - -(_ + _)
    rw [Prod.fst_neg, neg_neg, neg_neg, neg_neg]
  refine Prod.ext (h2.trans (neg_neg _).symm) (Prod.ext (congrArg (fun v : Tangent Y => v.1) h4)
    (funext fun y => ?_))
  have h5 := congrFun (congrArg (fun v : Tangent Y => v.2.2) h4) y
  have h6 := congrArg (fun v : Tangent Y => v.2.1) h4
  have h7 := congrArg (fun v : Tangent Y => v.2.1) h1
  have h8 := congrFun (congrArg (fun v : Tangent Y => v.2.2) h3) y
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) h5 (congrArg (· • c.spinor y) h6))
    (congrArg₂ (· • ·) h7 h8)).trans ?_
  show -_ + -_ • _ + _ • -_ = -(_ + _ + _)
  rw [neg_smul, smul_neg, neg_add, neg_add]
  rfl

/-- **The linearised flow equation with gauge fixing** along a path run backwards. -/
theorem pathOperator (γ : ℝ → BlownUp Y) (v : ExtendedPath Y) :
    MonopoleFloer.pathOperator he' u' q' (reversePath γ) (fun _ => 0) (reverseExtended v) =
      -reverseExtended (MonopoleFloer.pathOperator he u q γ (fun _ => 0) v) := by
  have h1 (c : BlownUp Y) (x : Extended Y) : deformedHessian he u q 0 c x =
      MonopoleFloer.extendedHessian he u q c x := by
    simp [deformedHessian]
  have h2 (c : BlownUp Y) (x : Extended Y) : deformedHessian he' u' q' 0 c x =
      MonopoleFloer.extendedHessian he' u' q' c x := by
    simp [deformedHessian]
  funext t
  show extendedTimeDeriv (reverseExtended v) t +
    deformedHessian he' u' q' 0 (oppositePoint (γ (-t))) (oppositeExtended (v (-t))) =
      -oppositeExtended (extendedTimeDeriv v (-t) + deformedHessian he u q 0 (γ (-t)) (v (-t)))
  rw [h1, h2, extendedTimeDeriv_reverseExtended, h.extendedHessian he he',
    isLinearMap_oppositeExtended.map_add, neg_add]

end AreOpposite

end MonopoleFloer
