/-
Sides of surfaces lifted out of a cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Lift

/-!
# Lifted sides

A side of a surface of the cut complex without points on the cuts is one of the lifted surface,
and the signed number on an old dart is the sum over its segments.

## Main definitions

* `PatternedComplex.Pattern.liftSide`: the lifted side.

## Main results

* `PatternedComplex.Pattern.IsCoorientation.lift`, `PatternedComplex.Pattern.signedCount_liftSide`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern} {Q : (C.cut P).Pattern}
  (hQ : IsOnSegments Q) (s : Point Q.count → Bool)

/-- A side at the lifted points. -/
noncomputable def liftSide (p : Point (lift hQ).count) : Bool :=
  s ((liftPoint hQ).symm p)

variable {s}

include hQ in
/-- A lifted coorientation is one. -/
theorem IsCoorientation.lift (hs : Q.IsCoorientation s) :
    (Pattern.lift hQ).IsCoorientation (liftSide hQ s) := by
  refine ⟨fun p => ?_, fun p => ?_, fun p hp => ?_⟩ <;>
    obtain ⟨q, rfl⟩ := (liftPoint hQ).surjective p
  · rw [lift_flipPoint]
    show s ((liftPoint hQ).symm _) = !s ((liftPoint hQ).symm _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hs.flip]
  · rw [lift_arc]
    show s ((liftPoint hQ).symm _) = !s ((liftPoint hQ).symm _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hs.arc]
  · rw [lift_gluePoint]
    show s ((liftPoint hQ).symm _) = !s ((liftPoint hQ).symm _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hs.glue]
    obtain ⟨x, rfl⟩ := hQ.segPoint_surjective q
    rw [fst_liftPoint_segPoint] at hp
    rw [show (segPoint x).1 = cutEquiv P (.seg x.1) from rfl, cut_kind]
    exact hp

/-- The signed number on an old dart is the sum over its segments. -/
theorem signedCount_liftSide (d : Fin C.size) :
    (lift hQ).signedCount (liftSide hQ s) d =
      ∑ i, Q.signedCount s (cutEquiv P (.seg ⟨d, i⟩)) := by
  show ∑ j : Fin (liftCount Q d), sideSign (s ((liftPoint hQ).symm ⟨d, j⟩)) = _
  refine (Equiv.sum_comp finSigmaFinEquiv
    fun j : Fin (liftCount Q d) => sideSign (s ((liftPoint hQ).symm ⟨d, j⟩))).symm.trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (sideSign <| s ·) ((Equiv.symm_apply_eq _).2 ?_)
  exact (liftPoint_segPoint hQ ⟨⟨d, i⟩, j⟩).symm

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
