/-
Bending the mapping cylinder of an isomorphism of bordisms.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.BendTwo

/-!
# The bent mapping cylinder

An isomorphism of bordisms is one of the bent bordisms, and the mapping cylinder of the one, bent,
is the mapping cylinder of the other.

## Main definitions

* `bendInDiffeo p`: the isomorphism of the bent bordisms with the same map.

## Main results

* `mk_bendTwo_mappingCylinder`: the class of the bent mapping cylinder.
* `mk_bendTwo_eq_ofDiffeo`: a cobordism with the class of `p` bends to one with that of the bent
  isomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open BordismB ShortProofs.TuraevViro
open TwoBordism (Class mappingCylinder)

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M N}

/-- An isomorphism of bordisms as one of the bent bordisms. -/
def bendInDiffeo (p : CollarDiffeo S T) : CollarDiffeo S.bendIn T.bendIn :=
  ⟨p.toDiffeomorph, p.preserves, ⟨1, one_pos, fun x => isEmptyElim x.2⟩, by
    obtain ⟨ε, hε, hi⟩ := p.inCollar
    obtain ⟨δ, hδ, ho⟩ := p.outCollar
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    rintro ⟨t, y | y⟩ ht
    · exact ho (t, y) (lt_of_lt_of_le ht (min_le_right _ _))
    · exact hi (t, y) (lt_of_lt_of_le ht (min_le_left _ _))⟩

@[simp]
theorem bendInDiffeo_apply (p : CollarDiffeo S T) (x : S.carrier) : bendInDiffeo p x = p x :=
  rfl

/-- Bending respects composition. -/
theorem bendInDiffeo_trans (p : CollarDiffeo S T) (q : CollarDiffeo T U) :
    bendInDiffeo (p.trans q) = (bendInDiffeo p).trans (bendInDiffeo q) :=
  CollarDiffeo.ext fun _ => rfl

/-- **The bent mapping cylinder has the class of the mapping cylinder of the bent isomorphism.** -/
theorem mk_bendTwo_mappingCylinder (p : CollarDiffeo S T) :
    Class.mk (bendTwo (mappingCylinder p.toDiffeomorph p.preserves p.inCollar p.outCollar)) =
      Class.ofDiffeo (bendInDiffeo p) := by
  refine Class.mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1,
    one_pos, fun _ _ => rfl, fun _ _ => rfl,
    fun q => isEmptyElim ((cylinderDiffeomorph _ q.2).2), ?_⟩
  rintro ⟨t, y⟩ -
  obtain ⟨⟨u, z⟩, rfl⟩ := (cylinderDiffeomorph (N.sum M.reverse)).symm.surjective y
  rcases z with z | z <;> rfl

/-- A cobordism with the class of an isomorphism bends to one with that of the bent
isomorphism. -/
theorem mk_bendTwo_eq_ofDiffeo {W : TwoBordism S T} {p : CollarDiffeo S T}
    (h : Class.mk W = Class.ofDiffeo p) :
    Class.mk (bendTwo W) = Class.ofDiffeo (bendInDiffeo p) :=
  (Class.mk_eq_mk_iff.2 (equiv_bendTwo (Class.mk_eq_mk_iff.1 h))).trans
    (mk_bendTwo_mappingCylinder p)

end ShortProofs.TuraevViroExtended.Pieces
