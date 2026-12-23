/-
The relator of a sum of two blocks of handles.
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Data.List.OfFn

/-!
# The relator of `h + k` handles

* `Surface.FiniteOrderSimple.surfaceRelator_add`: it is the product of the two relators.
-/

noncomputable section

namespace Surface.FiniteOrderSimple

/-- The relator of `h + k` handles is the relator of the first `h` times that of the last `k`. -/
theorem surfaceRelator_add (h k : ℕ) :
    surfaceRelator (h + k) =
      FreeGroup.map (Sum.map (Fin.castAdd k) (Fin.castAdd k)) (surfaceRelator h) *
        FreeGroup.map (Sum.map (Fin.natAdd h) (Fin.natAdd h)) (surfaceRelator k) := by
  simp only [surfaceRelator, map_list_prod, List.map_ofFn, ← List.prod_append,
    ← List.ofFn_fin_append]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

end Surface.FiniteOrderSimple
