/-
Flips of linked triangulations commute and are carried along.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Commute
import Canon.Lemmas.SpineCalculus.Moves.Flip.Linked
import Canon.Lemmas.SpineCalculus.Moves.Flip.Transport

/-!
# Commuting flips of linked triangulations

A homeomorphism that carries a linked triangulation to another carries its flip at a site to the
flip of the other at the carried patch. Flips at two sites without a common tetrahedron give, in
either order, linked triangulations that the identity carries to one another.

## Main results

* `SpineCalculus.LinkedTriangulation.Carrying.nonempty_carrying_flip`
* `SpineCalculus.LinkedTriangulation.FlipSite.nonempty_carrying_flip_flip`
-/

noncomputable section

open Equiv TuraevViro QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M] {f : M ≃ₜ M} {X Y : LinkedTriangulation M}
  {P P' : Finset (Fin 5)}

/-- The flip at a site is carried to the flip at a site of the carried patch. -/
theorem Carrying.nonempty_carrying_flip (C : Carrying f X Y) (s : X.FlipSite P)
    (t : Y.FlipSite P) (ht : t.toPatch = C.mapPatch s.toPatch) (ord : ↥Pᶜ → Perm (Fin 4)) :
    Nonempty (Carrying f (s.flip ord) (t.flip ord)) := by
  obtain ⟨S, hP, hQ, hne, hmem⟩ := t
  obtain rfl : S = C.mapPatch s.toPatch := ht
  refine ⟨Carrying.ofImageCarrier (C.newTetEquiv s.toPatch) (C.newVertex s.toPatch)
    (fun z x => C.apply_flipMap s.toPatch ord s.nonempty z x) ?_⟩
  rw [FlipSite.carrier_flip, FlipSite.carrier_flip, C.image_carrier]

/-- Flips at sites apart give the same in either order, up to renaming. -/
theorem FlipSite.nonempty_carrying_flip_flip (s : X.FlipSite P) (s' : X.FlipSite P')
    (h : s.toPatch.IsApart s'.toPatch) (ord : ↥Pᶜ → Perm (Fin 4)) (ord' : ↥P'ᶜ → Perm (Fin 4))
    (t : (s.flip ord).FlipSite P') (t' : (s'.flip ord').FlipSite P)
    (ht : t.toPatch = Patch.lift ord X.quasiRegular.1 s.nonempty s.nonempty_compl h)
    (ht' : t'.toPatch = Patch.lift ord' X.quasiRegular.1 s'.nonempty s'.nonempty_compl h.symm) :
    Nonempty (Carrying (Homeomorph.refl M) (t.flip ord') (t'.flip ord)) := by
  obtain ⟨S, hP, hQ, hne, hmem⟩ := t
  obtain ⟨S', hP', hQ', hne', hmem'⟩ := t'
  obtain rfl : S = Patch.lift ord X.quasiRegular.1 s.nonempty s.nonempty_compl h := ht
  obtain rfl : S' = Patch.lift ord' X.quasiRegular.1 s'.nonempty s'.nonempty_compl h.symm := ht'
  refine ⟨Carrying.ofImageCarrier
    (Patch.swapEquiv ord ord' X.quasiRegular.1 s.nonempty s.nonempty_compl s'.nonempty
      s'.nonempty_compl h) (fun _ => 1)
    (fun z x => ?_) ?_⟩
  · rw [renamePoint_one]
    exact Patch.point_swapEquiv ord ord' X.quasiRegular.1 s.nonempty s.nonempty_compl s'.nonempty
      s'.nonempty_compl h z x
  · simp only [FlipSite.carrier_flip, Homeomorph.refl_apply, id_eq, Set.image_id']

end SpineCalculus.LinkedTriangulation

end
