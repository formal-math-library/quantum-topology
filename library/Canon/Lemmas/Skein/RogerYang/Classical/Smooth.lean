/-
Generalized traces are smooth functions on decorated Teichmüller space.
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaSmooth
import Canon.Skein.RogerYang.Simple

/-!
# Smoothness of the values of crossingless links

The generalized trace of a loop is a constant or twice the hyperbolic cosine of half its length,
that of an arc a constant or its lambda length.  So the value of any parametrised family of loops
and arcs is smooth in the lambda lengths of every ideal triangulation.

## Main statements

* `Skein.RogerYang.isSmooth_loopValue`, `Skein.RogerYang.isSmooth_arcValue`.
* `Skein.RogerYang.isSmooth_classicalValue`: the value of a crossingless link is smooth.
-/

open Teichmuller Set

noncomputable section

namespace Skein.RogerYang

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The generalized trace of a closed curve is smooth. -/
theorem isSmooth_loopValue (hS : Surface.IsPuncturedSurface ι g n) (k : ℝ → Sbar) :
    DecoratedSpace.IsSmooth fun x : DecoratedSpace ι => loopValue x k := by
  unfold loopValue
  split_ifs
  · exact DecoratedSpace.IsSmooth.const _
  · exact DecoratedSpace.isSmooth_two_cosh_lengthFunction hS _
  · exact DecoratedSpace.IsSmooth.const _

/-- The generalized trace of an arc is smooth. -/
theorem isSmooth_arcValue (hS : Surface.IsPuncturedSurface ι g n) (k : ℝ → Sbar) :
    DecoratedSpace.IsSmooth fun x : DecoratedSpace ι => arcValue x k := by
  unfold arcValue
  split_ifs
  · exact DecoratedSpace.isSmooth_exp_signedLength hS _
  · exact DecoratedSpace.IsSmooth.const _

/-- **The value of a crossingless link is a smooth function.** -/
theorem isSmooth_classicalValue (hS : Surface.IsPuncturedSurface ι g n) {p q : ℕ}
    (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ) :
    DecoratedSpace.IsSmooth fun x : DecoratedSpace ι => classicalValue x c a := by
  have h : (fun x : DecoratedSpace ι => classicalValue x c a) =
      (∏ i, fun x => loopValue x fun s => (c i (s, 0)).1) *
        ∏ j, fun x => arcValue x fun t => (a j (t, 0)).1 := funext fun x => by
    simp only [classicalValue, Pi.mul_apply, Finset.prod_apply]
  rw [h]
  exact (DecoratedSpace.IsSmooth.prod fun i _ => isSmooth_loopValue hS _).mul
    (DecoratedSpace.IsSmooth.prod fun j _ => isSmooth_arcValue hS _)

end Skein.RogerYang
