/-
The link diagram code of a planar tangle diagram code without end points.
-/
import Canon.Lemmas.Tangle.Raw.LinkCode
import Canon.Lemmas.Tangle.LinkCodePlanar
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.Diagram.PlanarityCriterion

/-!
# Planar tangle diagram codes without end points are link diagram codes

A planar tangle diagram code with no end points on either line is the code of a link diagram.
This file makes the passage to `Diagram.PD` explicit, with orientations, and shows that it is
inverse to `TangleB.RawPD.ofLinkCode`.

## Main definitions and results

* `TangleB.RawPD.isPlanar_rawLinkCode_iff`: a code without end points is planar exactly when its raw
  code is planar.
* `TangleB.RawPD.toLinkCode`: the link diagram code of a planar tangle diagram code without end
  points.
* `TangleB.RawPD.isPlanar_ofLinkCode`: a link diagram code is a planar tangle diagram code.
* `TangleB.RawPD.toLinkCode_ofLinkCode`, `TangleB.RawPD.ofLinkCode_toLinkCode`: the two passages are
  inverse to each other.
* `TangleB.RawPD.Orientation.toLinkCode`: the same for orientations, a bijection
  (`TangleB.RawPD.Orientation.toLinkCode_bijective`).
-/

namespace TangleB

namespace RawPD

/-- A tangle diagram code without end points is planar exactly when its raw code is planar. -/
theorem isPlanar_rawLinkCode_iff (D : RawPD 0 0) : D.rawLinkCode.IsPlanar ↔ D.IsPlanar :=
  (Diagram.RawPD.isPlanar_iff_flows_coboundaries D.rawLinkCode).trans
    D.isPlanar_iff_linkFlows_coboundaries.symm

/-- The link diagram code of a planar tangle diagram code without end points: the same crossings,
arcs, strands in front and closed components without crossings. -/
abbrev toLinkCode (D : RawPD 0 0) (hD : D.IsPlanar) : Diagram.PD where
  numCrossings := D.numCrossings
  edge := fun d => Equiv.sumEmpty _ _ (D.edge (Sum.inl d))
  edge_edge := D.rawLinkCode.edge_edge
  edge_ne := D.rawLinkCode.edge_ne
  isOver := Diagram.PD.overOfOdd D.oddOver
  isOver_rot := Diagram.PD.overOfOdd_rot D.oddOver
  loops := D.loops
  planar := ⟨⟨D.rawLinkCode.edge_edge, Diagram.faceCount_eq_of_flows _ _ D.rawLinkCode.edge_ne
    fun z hz hc => hD.exists_linkFlow_potential z hz hc⟩⟩

/-- The link diagram code does not depend on the proof of planarity. -/
theorem toLinkCode_congr {D D' : RawPD 0 0} (h : D = D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    D.toLinkCode hD = D'.toLinkCode hD' := by
  subst h
  rfl

/-- An arc of a planar code without end points, in the link diagram code. -/
theorem inl_toLinkCode_edge (D : RawPD 0 0) (hD : D.IsPlanar) (d : D.Crossing × ZMod 4) :
    (Sum.inl ((D.toLinkCode hD).edge d) : D.Dart) = D.edge (Sum.inl d) :=
  D.inl_rawLinkCode_edge d

/-- The arcs of the link diagram code of a planar code without end points are the arcs of its raw
code. -/
theorem edgePerm_toLinkCode (D : RawPD 0 0) (hD : D.IsPlanar) :
    (D.toLinkCode hD).edgePerm = D.rawLinkCode.edgePerm :=
  rfl

/-- The orientation of the link diagram code given by an orientation of a planar tangle diagram
code without end points. -/
def Orientation.toLinkCode {D : RawPD 0 0} (o : D.Orientation) (hD : D.IsPlanar) :
    (D.toLinkCode hD).Orientation where
  out := fun d => o.out (Sum.inl d)
  out_edge := fun d => by
    rw [D.inl_toLinkCode_edge hD d]
    exact o.out_edge (Sum.inl d)
  out_opp := fun d => o.out_opp d
  loopDir := o.loopDir

/-- An orientation of the link diagram code of a planar tangle diagram code without end points,
as an orientation of the tangle diagram code. -/
def Orientation.ofLinkCode {D : RawPD 0 0} {hD : D.IsPlanar} (o : (D.toLinkCode hD).Orientation) :
    D.Orientation where
  out := fun w => o.out (Equiv.sumEmpty _ _ w)
  out_edge := by
    rintro (d | p)
    · exact o.out_edge d
    · exact isEmptyElim p
  out_opp := fun x => o.out_opp x
  loopDir := o.loopDir

/-- The orientations of a planar tangle diagram code without end points are the orientations of
its link diagram code. -/
theorem Orientation.toLinkCode_bijective (D : RawPD 0 0) (hD : D.IsPlanar) :
    Function.Bijective fun o : D.Orientation => o.toLinkCode hD := by
  refine ⟨fun o o' h => ?_, fun o => ⟨Orientation.ofLinkCode o, rfl⟩⟩
  obtain ⟨f, h1, h2, l⟩ := o
  obtain ⟨f', h1', h2', l'⟩ := o'
  have hf : f = f' := by
    funext w
    rcases w with d | p
    · exact congrFun (congrArg Diagram.PD.Orientation.out h) d
    · exact isEmptyElim p
  have hl : l = l' := congrArg Diagram.PD.Orientation.loopDir h
  subst hf
  subst hl
  rfl

/-- A link diagram code, as a tangle diagram code without end points, is planar. -/
theorem isPlanar_ofLinkCode (D : Diagram.PD) : (ofLinkCode D).IsPlanar :=
  isPlanar_of_linkFlows_coboundaries (ofLinkCode D) fun z hz hc =>
    D.isPlanar.exists_flow_potential z hz hc

/-- A link diagram code is recovered from the tangle diagram code without end points that it
gives. -/
theorem toLinkCode_ofLinkCode (D : Diagram.PD) :
    (ofLinkCode D).toLinkCode (isPlanar_ofLinkCode D) = D := by
  obtain ⟨n, e, h1, h2, ov, h3, l⟩ := D
  have hov : Diagram.PD.overOfOdd (fun c => ov (c, 1)) = ov := by
    funext d
    exact ((Diagram.PD.mk n e h1 h2 ov h3 l).isOver_eq d.1 d.2).symm
  unfold toLinkCode ofLinkCode Diagram.PD.oddOver
  simp only [hov]
  rfl

/-- A planar tangle diagram code without end points is recovered from its link diagram code. -/
theorem ofLinkCode_toLinkCode (D : RawPD 0 0) (hD : D.IsPlanar) :
    ofLinkCode (D.toLinkCode hD) = D := by
  obtain ⟨n, e, h1, h2, ov, l⟩ := D
  have he : (Sum.map (fun d => Equiv.sumEmpty _ _ (e (Sum.inl d))) id :
      (Fin n × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0) → (Fin n × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0)) = e := by
    funext w
    rcases w with d | p
    · exact (Equiv.sumEmpty _ _).symm_apply_apply (e (Sum.inl d))
    · exact isEmptyElim p
  have hov : (fun c => Diagram.PD.overOfOdd ov (c, 1)) = ov := by
    funext c
    have : ∀ t : Bool, (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == t) = t := by decide
    exact this (ov c)
  unfold toLinkCode ofLinkCode Diagram.PD.oddOver
  simp only [he, hov]

end RawPD

end TangleB
