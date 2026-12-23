import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.DiagramBridge
import Canon.Bridge.Proofs.WRT.SO3Form.BandBend
import Canon.Published3.TemperleyLieb.Bending

/-!
# Turning the last top point of a planar matching

Some proofs turn the last top point of a planar matching down to the right: they put a strand to the
right of the matching and close it with a cap. On Temperley–Lieb diagrams this is the official
bending of one point around the right end of the strip.

## Main results

* `Published3.Links.toMatching_bend`: the two operations agree on every diagram.
-/

open TemperleyLiebB
open Canon (PlanarMatching)

namespace Published3.Links

variable {n m : ℕ}

/-- Where a boundary point goes when the last top point is turned down, in the proofs and in the
official bending. -/
theorem turnLastEquiv_eq (h : n + (m + 1) = n + 1 + m) (x : Fin n ⊕ Fin (m + 1)) :
    PlanarMatching.turnLastEquiv n m x = TemperleyLieb.bendPoints h x := by
  have hinj : Function.Injective (boundaryPos : Fin (n + 1) ⊕ Fin m → ℕ) := fun y z hyz =>
    (TemperleyLieb.boundaryEquiv _ _).injective (Fin.ext (by
      rwa [TemperleyLieb.val_boundaryEquiv, TemperleyLieb.val_boundaryEquiv]))
  refine hinj ?_
  rw [TemperleyLieb.boundaryPos_bendPoints]
  rcases x with i | j
  · simp [PlanarMatching.turnLastEquiv, boundaryPos]
  · induction j using Fin.lastCases <;> simp [PlanarMatching.turnLastEquiv, boundaryPos]
    omega

/-- **Turning the last top point down to the right** is the official bending of diagrams with `n`
bottom and `m + 1` top points to diagrams with `n + 1` bottom and `m` top points. -/
theorem toMatching_bend (h : n + (m + 1) = n + 1 + m) (D : Diagram n (m + 1)) :
    Diagram.toMatching (TemperleyLieb.bend h D) = (Diagram.toMatching D).turnLast := by
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨x, rfl⟩ := (PlanarMatching.turnLastEquiv n m).surjective x
  rw [(PlanarMatching.turnLast_spec _).1, turnLastEquiv_eq h, turnLastEquiv_eq h]
  exact congrArg (fun y => TemperleyLieb.bendPoints h (D.1 y))
    ((TemperleyLieb.bendPoints h).symm_apply_apply x)

end Published3.Links
