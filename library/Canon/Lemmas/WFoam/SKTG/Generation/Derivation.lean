import Canon.Lemmas.WFoam.SKTG.Generation.Glue

/-!
# Derivations of small nets

A derivation says how a net is obtained from six nets by unzips, insertions and stick-ons. The
steps are computed, so that the net of a derivation can be checked by evaluation.

## Main definitions

* `WFoamB.SKTG.Seeded`: the six skeleta have the property.
* `WFoamB.SKTG.Derivation`, `WFoamB.SKTG.Derivation.eval`.
* `WFoamB.SKTG.Derivation.Gives`: the derivation can be carried out and gives the net.

## Main results

* `WFoamB.SKTG.Derivation.holds`.
-/

namespace WFoamB

namespace SKTG

open Diagram

namespace Net

/-- The net of a strand. -/
def strandNet : Net :=
  ⟨2, [], [(End.tangle 0, End.tangle 1)], 0⟩

/-- The net of the bubble. -/
def bubbleNet : Net :=
  ⟨2, [false, true], [(End.tangle 0, End.leg 0 0), (End.leg 0 2, End.leg 1 1),
    (End.leg 0 1, End.leg 1 2), (End.leg 1 0, End.tangle 1)], 0⟩

/-- The net of the twisted bubble. -/
def twistNet : Net :=
  ⟨2, [false, true], [(End.tangle 0, End.leg 0 0), (End.leg 0 1, End.leg 1 1),
    (End.leg 0 2, End.leg 1 2), (End.leg 1 0, End.tangle 1)], 0⟩

/-- The net of the right associator. -/
def associatorNet : Net :=
  ⟨2, [false, false, true, true], [(End.tangle 0, End.leg 0 0), (End.leg 0 2, End.leg 1 0),
    (End.leg 0 1, End.leg 2 2), (End.leg 1 2, End.leg 3 1), (End.leg 1 1, End.leg 2 1),
    (End.leg 2 0, End.leg 3 2), (End.leg 3 0, End.tangle 1)], 0⟩

/-- The net of the noose. -/
def nooseNet : Net :=
  ⟨1, [true], [(End.leg 0 0, End.tangle 0), (End.leg 0 1, End.leg 0 2)], 0⟩

/-- The net of the balloon. -/
def balloonNet : Net :=
  ⟨1, [false], [(End.tangle 0, End.leg 0 0), (End.leg 0 1, End.leg 0 2)], 0⟩

end Net

/-- A closed property that holds for the six nets from which the skeleta are generated. -/
structure Seeded (P : Skeleton → Prop) : Prop where
  /-- The property is closed under the operations. -/
  closed : Closed P
  /-- The strand. -/
  strand : Net.strandNet.Holds P
  /-- The bubble. -/
  bubble : Net.bubbleNet.Holds P
  /-- The twisted bubble. -/
  twist : Net.twistNet.Holds P
  /-- The right associator. -/
  associator : Net.associatorNet.Holds P
  /-- The noose. -/
  noose : Net.nooseNet.Holds P
  /-- The balloon. -/
  balloon : Net.balloonNet.Holds P

/-- The ways to obtain a net from the six: a vertex is named by its number and an edge by one of
its ends. -/
inductive Derivation
  /-- The strand. -/
  | strand
  /-- The bubble. -/
  | bubble
  /-- The twisted bubble. -/
  | twist
  /-- The right associator. -/
  | associator
  /-- The noose. -/
  | noose
  /-- The balloon. -/
  | balloon
  /-- The unzip of the edge between the legs `0` of two vertices. -/
  | unzip (d : Derivation) (v w : ℕ)
  /-- The insertion into the edge at an end, entered from that end. -/
  | insert (d d' : Derivation) (a : End)
  /-- The stick-on onto the edge at an end, entered from that end, at a vertex of a family. -/
  | stick (f : Bool) (d d' : Derivation) (a : End)

namespace Net

/-- The other end of the edge at an end. -/
def partner (L : List (End × End)) (e : End) : End :=
  match L.find? fun p => p.1 == e || p.2 == e with
  | some p => if p.1 = e then p.2 else p.1
  | none => e

/-- The pairs that avoid the given ends. -/
def avoiding (L : List (End × End)) (es : List End) : List (End × End) :=
  L.filter fun p => !(es.contains p.1 || es.contains p.2)

/-- The pairs are, up to their order and directions, those of the pattern. -/
def Shaped (U : Net) (L : List (End × End)) : Prop :=
  U.WF ∧ (U.pairs.map edge).Perm (L.map edge)

instance (U : Net) (L : List (End × End)) : Decidable (Shaped U L) := by
  unfold Shaped
  infer_instance

theorem Shaped.holds {P : Skeleton → Prop} (hP : Closed P) {U : Net} {L : List (End × End)}
    (h : U.Shaped L) (hU : U.Holds P) :
    WF ⟨U.ends, U.fams, L, U.loops⟩ ∧ Holds P ⟨U.ends, U.fams, L, U.loops⟩ :=
  ⟨h.1.of_perm rfl rfl (ports_perm_edge h.2.symm), Holds.congr hP h.2 h.1 hU⟩

/-- The unzip at two vertices, if it can be carried out. -/
def unzipped (U : Net) (v w : ℕ) : Option Net :=
  let p₁ := partner U.pairs (End.leg v 1)
  let p₂ := partner U.pairs (End.leg v 2)
  let q₁ := partner U.pairs (End.leg w 1)
  let q₂ := partner U.pairs (End.leg w 2)
  let rest := avoiding U.pairs
    [End.leg v 0, End.leg v 1, End.leg v 2, End.leg w 0, End.leg w 1, End.leg w 2]
  if U.fams.getD v true = true ∧ U.fams.getD w true = false ∧
      U.Shaped ((End.leg v 0, End.leg w 0) :: (p₁, End.leg v 1) :: (p₂, End.leg v 2) ::
        (End.leg w 1, q₁) :: (End.leg w 2, q₂) :: rest) then
    some ⟨U.ends, drop₂ U.fams v w,
      ((p₁, q₂) :: (p₂, q₁) :: rest).map (Prod.map (shift₂ v w) (shift₂ v w)), U.loops⟩
  else none

/-- The vertex and the leg of an end. -/
def legOf : End → ℕ × Leg
  | End.leg v l => (v, l)
  | _ => (0, 0)

/-- The insertion at an end, if it can be carried out. -/
def inserted (T S : Net) (a : End) : Option Net :=
  let b := partner T.pairs a
  let L := avoiding T.pairs [a]
  let x := legOf (partner S.pairs (End.tangle 0))
  let y := legOf (partner S.pairs (End.tangle 1))
  let M := avoiding S.pairs [End.tangle 0, End.tangle 1]
  if S.ends = 2 ∧ T.Shaped ((a, b) :: L) ∧
      S.Shaped ((End.tangle 0, End.leg x.1 x.2) :: (End.leg y.1 y.2, End.tangle 1) :: M) then
    some ⟨T.ends, T.fams ++ S.fams, (a, End.leg (x.1 + T.fams.length) x.2) ::
      (End.leg (y.1 + T.fams.length) y.2, b) ::
        (L ++ M.map (Prod.map (shiftV T.fams.length) (shiftV T.fams.length))), T.loops + S.loops⟩
  else none

/-- The stick-on at an end, if it can be carried out. -/
def stuck (f : Bool) (T S : Net) (a : End) : Option Net :=
  let b := partner T.pairs a
  let L := avoiding T.pairs [a]
  let x := legOf (partner S.pairs (End.tangle 0))
  let M := avoiding S.pairs [End.tangle 0]
  let v := T.fams.length + S.fams.length
  if S.ends = 1 ∧ T.Shaped ((a, b) :: L) ∧
      S.Shaped ((End.leg x.1 x.2, End.tangle 0) :: M) then
    some ⟨T.ends, T.fams ++ S.fams ++ [f], (a, End.leg v (if f then 1 else 0)) ::
      (End.leg v (if f then 0 else 2), b) ::
        (L ++ (End.leg (x.1 + T.fams.length) x.2, End.leg v (if f then 2 else 1)) ::
          M.map (Prod.map (shiftV T.fams.length) (shiftV T.fams.length))), T.loops + S.loops⟩
  else none

end Net

namespace Derivation

open Net

/-- The net of a derivation, when all its steps can be carried out. -/
def eval : Derivation → Option Net
  | strand => some strandNet
  | bubble => some bubbleNet
  | twist => some twistNet
  | associator => some associatorNet
  | noose => some nooseNet
  | balloon => some balloonNet
  | unzip d v w => d.eval.bind fun U => U.unzipped v w
  | insert d d' a => d.eval.bind fun T => d'.eval.bind fun S => inserted T S a
  | stick f d d' a => d.eval.bind fun T => d'.eval.bind fun S => stuck f T S a

variable {P : Skeleton → Prop}

theorem holds_eval (hP : Seeded P) : ∀ (d : Derivation) {U : Net}, d.eval = some U →
    U.Holds P
  | strand, _, h => Option.some.inj h ▸ hP.strand
  | bubble, _, h => Option.some.inj h ▸ hP.bubble
  | twist, _, h => Option.some.inj h ▸ hP.twist
  | associator, _, h => Option.some.inj h ▸ hP.associator
  | noose, _, h => Option.some.inj h ▸ hP.noose
  | balloon, _, h => Option.some.inj h ▸ hP.balloon
  | unzip d v w, U, h => by
    obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain rfl := Option.some.inj h
    have hs := hc.2.2.holds hP.closed (holds_eval hP d hT)
    exact Holds.unzip hP.closed hs.1 hc.1 hc.2.1 hs.2
  | insert d d' a, U, h => by
    obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain rfl := Option.some.inj h
    have hT' := hc.2.1.holds hP.closed (holds_eval hP d hT)
    have hS' := hc.2.2.holds hP.closed (holds_eval hP d' hS)
    rw [hc.1] at hS'
    exact (Holds.insert hP.closed hT'.1 hS'.1 hT'.2 hS'.2).2
  | stick f d d' a, U, h => by
    obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain rfl := Option.some.inj h
    have hT' := hc.2.1.holds hP.closed (holds_eval hP d hT)
    have hS' := hc.2.2.holds hP.closed (holds_eval hP d' hS)
    rw [hc.1] at hS'
    exact (Holds.stick hP.closed f hT'.1 hS'.1 hT'.2 hS'.2).2

/-- All steps of the derivation can be carried out, and it gives the net, up to the order and the
directions of its pairs. -/
def Gives (d : Derivation) (U : Net) : Prop :=
  ∃ W ∈ d.eval, W.ends = U.ends ∧ W.fams = U.fams ∧ W.loops = U.loops ∧ W.Shaped U.pairs

instance (d : Derivation) (U : Net) : Decidable (d.Gives U) := by
  unfold Gives
  infer_instance

/-- A derived net has the property. -/
theorem holds (hP : Seeded P) {d : Derivation} {U : Net} (h : d.Gives U) : U.Holds P := by
  obtain ⟨W, hW, he, hf, hl, hs⟩ := h
  have := (hs.holds hP.closed (holds_eval hP d hW)).2
  rw [he, hf, hl] at this
  exact this

end Derivation

end SKTG

end WFoamB
