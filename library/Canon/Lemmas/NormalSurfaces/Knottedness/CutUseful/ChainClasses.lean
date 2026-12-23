/-
The two directions along an edge.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SheetVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeEnds

/-!
# Counting directions along edges

The darts of one edge run in two directions, each one class of the darts that follow one another
through glued regions. So a property of these classes holds on as many classes as the sum, over
one dart for each edge, of how many of its two directions have it.

## Main results

* `PatternedComplex.card_chain_quotient_eq`: the count.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

open Classical in
/-- **The directions with a property**, counted over one dart for each edge. -/
theorem card_chain_quotient_eq (p : Fin C.size → Prop)
    (hp : ∀ x, C.kind x = .glued → (p (C.flip (C.glue x)) ↔ p x)) :
    Nat.card (Quotient (C.endSetoid.comap (Subtype.val : {x // p x} → _))) =
      ∑ r ∈ C.edgeReps, ((if p r then 1 else 0) + if p (C.flip r) then 1 else 0) := by
  have hchain : ∀ {x y}, C.endSetoid x y → (p x ↔ p y) := fun {x y} h => by
    induction h with
    | rel a b e => rw [e.2]; exact (hp a e.1).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let rep : Fin C.size → Fin C.size := fun d =>
    (Quotient.mk (circleSetoid C.flip C.glue) d).out
  have hrep : ∀ d, circleSetoid C.flip C.glue (rep d) d := fun d =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (circleSetoid C.flip C.glue) d))
  have hmem : ∀ d, rep d ∈ C.edgeReps := fun d =>
    Finset.mem_image.2 ⟨d, Finset.mem_univ _, rfl⟩
  have hfix : ∀ r ∈ C.edgeReps, rep r = r := fun r hr => by
    obtain ⟨e, -, he⟩ := Finset.mem_image.1 hr
    show (Quotient.mk _ r).out = r
    rw [← he, Quotient.out_eq]
  let T := {x : {x // x ∈ C.edgeReps} × Bool // p (if x.2 then x.1.1 else C.flip x.1.1)}
  let f : T → Quotient (C.endSetoid.comap (Subtype.val : {x // p x} → _)) :=
    fun x => ⟦⟨_, x.2⟩⟧
  have hf : Function.Bijective f := by
    refine ⟨fun ⟨⟨⟨r, hr⟩, b⟩, hx⟩ ⟨⟨⟨r', hr'⟩, b'⟩, hx'⟩ e => ?_, fun q => ?_⟩
    · replace e : C.endSetoid (if b then r else C.flip r) (if b' then r' else C.flip r') :=
        (@Quotient.exact _ (C.endSetoid.comap (Subtype.val : {x // p x} → _))
          ⟨_, hx⟩ ⟨_, hx'⟩ e :)
      have hc := circleSetoid_of_endSetoid e
      have hb : ∀ (c : Bool) (z : Fin C.size),
          circleSetoid C.flip C.glue z (if c then z else C.flip z) := fun c z => by
        cases c
        · exact circleSetoid_left _ _ z
        · exact Setoid.refl' _ _
      obtain rfl : r = r' := by
        rw [← hfix r hr, ← hfix r' hr']
        exact congrArg Quotient.out (Quotient.sound
          (Setoid.trans' _ (hb b r) (Setoid.trans' _ hc (Setoid.symm' _ (hb b' r')))))
      obtain rfl : b = b' := by
        cases b <;> cases b' <;> simp at e ⊢
        · exact not_endSetoid_flip_self r (Setoid.symm' _ e)
        · exact not_endSetoid_flip_self r e
      rfl
    · induction q using Quotient.inductionOn with | _ x => ?_
      rcases endSetoid_or_flip (hrep x.1) with e | e
      · exact ⟨⟨(⟨rep x.1, hmem _⟩, true), (hchain e).2 x.2⟩, Quotient.sound e⟩
      · exact ⟨⟨(⟨rep x.1, hmem _⟩, false), (hchain e).2 x.2⟩, Quotient.sound e⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  exact Finset.sum_coe_sort C.edgeReps fun r =>
    (if p r then 1 else 0) + if p (C.flip r) then 1 else 0

end NormalSurfaces.Knottedness.PatternedComplex
