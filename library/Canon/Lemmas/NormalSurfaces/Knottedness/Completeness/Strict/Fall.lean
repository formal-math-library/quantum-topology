/-
The double of a surface keeps potential and pairs only for a surface of zero class.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Double
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Class
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cutting along a double

The double of a two-sided surface is two-sided with twice the signed numbers of points, so it has
zero class only with the surface.  Hence a cut along the double of a surface of non-zero class does
not at once keep potential and pairs and give main children to the prisms beside plates.

## Main results

* `PatternedComplex.Pattern.IsDouble.exists_coorientation`.
* `PatternedComplex.Pattern.IsDouble.isNull_of_keepsPotential`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- **The double of a two-sided surface is two-sided** with twice the signed numbers. -/
theorem Pattern.IsDouble.exists_coorientation {P Q : C.Pattern} (h : Q.IsDouble P)
    {s : Point P.count → Bool} (hs : P.IsCoorientation s) :
    ∃ t, Q.IsCoorientation t ∧ ∀ d, Q.signedCount t d = 2 * P.signedCount s d := by
  let t : Point Q.count → Bool := fun q => s ⟨q.1, ⟨q.2.1 / 2, by
    have := q.2.2
    have := h.count q.1
    omega⟩⟩
  have hl : ∀ p, t (h.lower p) = s p := fun p =>
    congrArg s (Point.ext_val rfl (show 2 * p.2.1 / 2 = p.2.1 by omega))
  have hu : ∀ p, t (h.upper p) = s p := fun p =>
    congrArg s (Point.ext_val rfl (show (2 * p.2.1 + 1) / 2 = p.2.1 by omega))
  refine ⟨t, ⟨fun q => ?_, fun q => ?_, fun q hq => ?_⟩, fun d => ?_⟩
  · rcases h.eq_lower_or_upper q with ⟨p, rfl | rfl⟩
    · rw [h.flipPoint_lower, hl, hu, hs.flip]
    · rw [h.flipPoint_upper, hl, hu, hs.flip]
  · rcases h.eq_lower_or_upper q with ⟨p, rfl | rfl⟩
    · rw [h.arc_lower, hl, hu, hs.arc]
    · rw [h.arc_upper, hl, hu, hs.arc]
  · rcases h.eq_lower_or_upper q with ⟨p, rfl | rfl⟩
    · have hk : C.kind (P.gluePoint p).1 = .glued := by
        rw [P.fst_gluePoint, C.kind_glue]
        exact hq
      have e := h.gluePoint_upper hk
      rw [P.gluePoint_gluePoint] at e
      rw [← e, Q.gluePoint_gluePoint, e, hu, hl, hs.glue p hq]
    · rw [h.gluePoint_upper hq, hl, hu, hs.glue p hq]
  · simp only [Pattern.signedCount]
    rw [show 2 * ∑ i, Pattern.sideSign (s ⟨d, i⟩) =
      ∑ x : Fin (P.count d) × Fin 2, Pattern.sideSign (s ⟨d, x.1⟩) by
        simp [Fintype.sum_prod_type, Finset.mul_sum]]
    refine (Fintype.sum_equiv (finProdFinEquiv.trans (finCongr (by rw [h.count]; ring))) _ _
      fun x => ?_).symm
    refine congrArg (fun p => Pattern.sideSign (s p)) (Point.ext_val rfl ?_)
    have := x.2.2
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    omega

/-- **A surface whose double keeps potential and pairs has zero class** when the prisms beside
plates have main children or at most one counted region. -/
theorem Pattern.IsDouble.isNull_of_keepsPotential {P Q : C.Pattern} (hd : Q.IsDouble P)
    (hP : Q.KeepsPotential) {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (hsteady : C.HasSteadyBridges) (hpairs : (C.cut Q).bridgePairs = C.bridgePairs)
    {A : Fin C.size → Prop} {main : Fin C.size → Q.CutDart} (hM : Q.HasMainChildren A main)
    (htwo : ∀ d, A d → C.IsCore d ∨ C.HasTwoGluedRegions d)
    (hrest : ∀ d, A d ∨ C.IsPlatedCell d ∨ ∀ a b, C.cellSetoid d a → C.cellSetoid d b →
      C.IsCounted a → C.IsCounted b → C.SameRegion a b) : C.IsNull (P.signedCount s) := by
  obtain ⟨t, ht, hts⟩ := hd.exists_coorientation hs
  exact IsNull.of_two_mul (funext hts ▸ hP.isNull_signedCount ht hsteady hpairs hM htwo hrest)

end NormalSurfaces.Knottedness.PatternedComplex
