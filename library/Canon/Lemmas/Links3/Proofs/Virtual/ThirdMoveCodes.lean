import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.Diagram.OrientedMoveCodes
import Canon.Lemmas.Links3.Proofs.Diagram.VirtualCode
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosedMoves
import Canon.Virtual.DiagramMoves

/-!
# The third classical move of virtual diagrams and of tangle codes

A planar tangle code without boundary points is the code of an oriented virtual diagram without
virtual crossings.  Two such codes differ by a third Reidemeister move exactly when the diagrams
differ by a classical third move.

## Main results

* `Published3.Links.ThirdMoveCodes.isClassicalMove3_iff`: two diagrams without virtual crossings.
* `Published3.Links.ThirdMoveCodes.isReidemeisterThree_iff`: two planar tangle codes without
  boundary points.
-/

open Diagram Diagram.PD

namespace Published3.Links.ThirdMoveCodes

variable {X Y : Virtual.OrientedDiagram}

/-- On diagrams without virtual crossings a strand moves across a classical crossing exactly when
it does so in the oriented codes. -/
theorem flipsClassicalTriangle_iff (hX : ∀ c, X.isVirtual c = false)
    (hY : ∀ c, Y.isVirtual c = false) : X.FlipsClassicalTriangle Y ↔
      ∃ tm tb mb, FlipsOrientedTriangle tm tb mb ⟨X.code, X.orientation⟩
        ⟨Y.code, Y.orientation⟩ := by
  constructor
  · rintro ⟨a, b, c, ht, -, -, -, hover, hl, e, r, he, -, ho, hd⟩
    have key : ∀ a b c : X.code.Dart, X.IsTriangle a b c → X.code.isOver a = true →
        X.code.isOver c = false → X.code.FlipsAtCarrying a b c Y.code X.orientation.out
          Y.orientation.out → ∃ tm tb mb, FlipsOrientedTriangle tm tb mb ⟨X.code, X.orientation⟩
            ⟨Y.code, Y.orientation⟩ := fun a b c ⟨hab, hbc, hac, h₁, h₂, h₃⟩ ha hc hf =>
      ⟨decide _, decide _, decide _, a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc,
        decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, hf⟩
    have turn : ∀ a b c : X.code.Dart, X.IsTriangle a b c → X.IsTriangle b c a :=
      fun a b c ⟨hab, hbc, hac, h₁, h₂, h₃⟩ => ⟨hbc, hac.symm, hab.symm, h₂, h₃, h₁⟩
    have turn' : ∀ a b c : X.code.Dart, X.IsTriangle a b c → X.code.FlipsAtCarrying a b c Y.code
        X.orientation.out Y.orientation.out → X.code.FlipsAtCarrying b c a Y.code X.orientation.out
          Y.orientation.out := fun a b c ⟨hab, hbc, hac, _⟩ hf => by
      simpa only [FlipsAtCarrying, flipEdge, X.code.trianglePerm_rotate hab hbc hac] using hf
    have hf : X.code.FlipsAtCarrying a b c Y.code X.orientation.out Y.orientation.out :=
      ⟨hl, e, r, he, fun x i => ho x i (hX x), hd⟩
    have ht' := turn a b c ht
    have hf' := turn' a b c ht hf
    cases ha : X.code.isOver a <;> cases hb : X.code.isOver b <;> cases hc : X.code.isOver c
    all_goals first
      | exact key a b c ht ha hc hf
      | exact key b c a ht' hb ha hf'
      | exact key c a b (turn b c a ht') hc hb (turn' b c a ht' hf')
      | simp [ha, hb, hc] at hover
  · rintro ⟨tm, tb, mb, a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, -, -, -, hl, e, r, he, ho, hd⟩
    refine ⟨a, b, c, ⟨hab, hbc, hac, h₁, h₂, h₃⟩, hX _, hX _, hX _, fun h => ?_, hl, e, r, he,
      fun x => (hY _).trans (hX _).symm, fun x i _ => ho x i, hd⟩
    exact Bool.noConfusion (ha.symm.trans ((h.1.trans h.2).trans hc))

/-- **Diagrams without virtual crossings.**  They differ by a classical third move exactly when
their codes, as tangle codes without boundary points, differ by a third Reidemeister move. -/
theorem isClassicalMove3_iff (hX : ∀ c, X.isVirtual c = false) (hY : ∀ c, Y.isVirtual c = false) :
    X.IsClassicalMove3 Y ↔
      (Canon.VirtualTangleDiagram.ofLinkDiagram (X.code.toLinkDiagram X.orientation)
        ).IsReidemeisterThree
          (Canon.VirtualTangleDiagram.ofLinkDiagram (Y.code.toLinkDiagram Y.orientation)) := by
  rw [← Canon.VirtualTangleDiagram.toLinkDiagram_isReidemeisterThree_iff,
    Canon.VirtualTangleDiagram.toLinkDiagram_ofLinkDiagram,
    Canon.VirtualTangleDiagram.toLinkDiagram_ofLinkDiagram,
    Virtual.OrientedDiagram.IsClassicalMove3, flipsClassicalTriangle_iff hX hY,
    flipsClassicalTriangle_iff hY hX,
    OrientedMoveCodes.exists_flipsOrientedTriangle_iff,
    OrientedMoveCodes.exists_flipsOrientedTriangle_iff]
  exact ⟨fun h => h.elim id OrientedMoveCodes.isReidemeisterThree_symm, .inl⟩

/-- **Planar codes.**  Planar tangle codes without boundary points differ by a third Reidemeister
move exactly when the diagrams drawn from them, without virtual crossings, differ by a classical
third move. -/
theorem isReidemeisterThree_iff {D D' : Canon.VirtualTangleDiagram 0} (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) : D.IsReidemeisterThree D' ↔
      (VirtualCode.planarDiagram D.toLinkDiagram
        (Canon.VirtualTangleDiagram.toLinkDiagram_isPlanar_iff.2 hD)).IsClassicalMove3
          (VirtualCode.planarDiagram D'.toLinkDiagram
            (Canon.VirtualTangleDiagram.toLinkDiagram_isPlanar_iff.2 hD')) := by
  rw [isClassicalMove3_iff (fun _ => rfl) fun _ => rfl,
    ← Canon.VirtualTangleDiagram.toLinkDiagram_isReidemeisterThree_iff,
    ← Canon.VirtualTangleDiagram.toLinkDiagram_isReidemeisterThree_iff,
    Canon.VirtualTangleDiagram.toLinkDiagram_ofLinkDiagram,
    Canon.VirtualTangleDiagram.toLinkDiagram_ofLinkDiagram]
  simp only [VirtualCode.planarDiagram, toLinkDiagram_ofUnoriented]

end Published3.Links.ThirdMoveCodes
