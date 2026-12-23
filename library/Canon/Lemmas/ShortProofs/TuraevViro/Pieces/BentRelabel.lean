/-
Bending commutes with reading the ends of a cobordism through isomorphisms.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BentDiffeo

/-!
# Bent relabelled cobordisms

The class of a cobordism composed with that of an isomorphism bends to the class of the bent
cobordism composed with that of the bent isomorphism.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.mk_bendTwo_vcomp_ofDiffeo`,
  `mk_bendTwo_ofDiffeo_vcomp`: the two sides.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open BordismB ShortProofs.TuraevViro
open TwoBordism (Class)

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M N}

/-- A class followed by an isomorphism bends to the bent class followed by the bent
isomorphism. -/
theorem mk_bendTwo_vcomp_ofDiffeo {W : TwoBordism S T} {q : CollarDiffeo T U}
    {X : TwoBordism S U} (h : Class.mk X = Class.vcomp (Class.mk W) (Class.ofDiffeo q)) :
    Class.mk (bendTwo X) =
      Class.vcomp (Class.mk (bendTwo W)) (Class.ofDiffeo (bendInDiffeo q)) := by
  rw [← Class.mk_relabelTarget] at h ⊢
  refine (Class.mk_eq_mk_iff.2 (equiv_bendTwo (Class.mk_eq_mk_iff.1 h))).trans
    (Class.mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1,
      one_pos, fun _ _ => rfl, fun _ _ => rfl,
      fun p => isEmptyElim ((cylinderDiffeomorph _ p.2).2), fun _ _ => rfl⟩)

/-- An isomorphism followed by a class bends to the bent isomorphism followed by the bent
class. -/
theorem mk_bendTwo_ofDiffeo_vcomp {W : TwoBordism T U} {p : CollarDiffeo S T}
    {X : TwoBordism S U} (h : Class.mk X = Class.vcomp (Class.ofDiffeo p) (Class.mk W)) :
    Class.mk (bendTwo X) =
      Class.vcomp (Class.ofDiffeo (bendInDiffeo p)) (Class.mk (bendTwo W)) := by
  rw [← Class.mk_relabelSource] at h ⊢
  refine (Class.mk_eq_mk_iff.2 (equiv_bendTwo (Class.mk_eq_mk_iff.1 h))).trans
    (Class.mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1,
      one_pos, fun _ _ => rfl, fun _ _ => rfl,
      fun p => isEmptyElim ((cylinderDiffeomorph _ p.2).2), fun _ _ => rfl⟩)

end ShortProofs.TuraevViroExtended.Pieces

end
