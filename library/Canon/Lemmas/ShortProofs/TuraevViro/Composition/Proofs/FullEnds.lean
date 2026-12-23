/-
Triangulated cobordisms with corners in which the two surfaces are full.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Converse
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Existence
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.FullSmoothedTriangulation

/-!
# Triangulations with full ends

A cobordism with corners that has a triangulation between two triangulated surfaces has one in
which a simplex with all its vertices on the surfaces is a simplex of one of them.

## Main definitions

* `IsEndFull`: the two surfaces are full subcomplexes.

## Main results

* `exists_isEndFull`: such triangulations exist.
-/

open Set BordismB TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {W : BordismB.TwoBordism S S'}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}

/-- Both surfaces are full: a simplex with all vertices on them is a simplex of one of them. -/
def IsEndFull (K : CobordismTriangulation W T T') : Prop :=
  ∀ s ∈ K.triangulation.faces,
    (∀ v ∈ s, v ∈ range K.relative.source ∨ v ∈ range K.relative.target) →
      (∃ t ∈ T.triangulation.faces, t.image K.relative.source = s) ∨
        ∃ t ∈ T'.triangulation.faces, t.image K.relative.target = s

/-- **A triangulated cobordism has a triangulation with the same ends, both full.** -/
theorem exists_isEndFull (K : CobordismTriangulation W T T') :
    ∃ K' : CobordismTriangulation W T T', IsEndFull K' := by
  obtain ⟨U, src, tgt, hsrc, htgt, hU, himg, himg', -, hfull, -, hsp, htp⟩ :=
    exists_fullSmoothedTriangulation W K.agreeOnCircles K.haveNoCommonChord
  obtain ⟨R, rfl, rfl⟩ :=
    exists_relativeComplex_of_points W U hU src tgt hsrc htgt himg himg' hsp htp
  exact ⟨⟨U, R, hsp, htp⟩, hfull⟩

end ShortProofs.TuraevViroExtended
