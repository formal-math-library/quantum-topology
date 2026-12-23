/-
The codes of the classes of a colouring of the components that is constant at every crossing.
-/
import Canon.Lemmas.Diagram.SublinkCode
import Canon.Lemmas.Khovanov.DisjointUnion
import Canon.Diagram.Alternating

/-!
# Codes cut along a colouring of their components

Let the components of a code be coloured so that the two strands at every crossing have one
colour.  Then the code is the disjoint union of the codes that keep one colour each.  This is the
generalisation from one component to one class of components of
`Diagram.PD.nonempty_decomposition_components`.

## Main results

* `StandardForms.KhovanovTorsion.nonempty_decomposition_partCode`: the disjoint union.
* `StandardForms.KhovanovTorsion.isAlternating_of_decomposition`: the parts of an alternating code
  are alternating.
-/

namespace StandardForms.KhovanovTorsion

open Diagram Diagram.PD

variable {r : ℕ} {P : PD}

/-- The number of copies that keeps the components of colour `i` once and drops the others. -/
def partWeight (g : P.Component → Fin r) (i : Fin r) : P.Component → ℕ :=
  fun a => if g a = i then 1 else 0

/-- The code that keeps the components of colour `i` alone. -/
def partCode (g : P.Component → Fin r) (i : Fin r) : PD := P.cable (partWeight g i)

/-- The crossing of the code that a crossing of a part is. -/
def partCrossing (g : P.Component → Fin r) (i : Fin r) (q : (partCode g i).Crossing) :
    P.Crossing :=
  (P.cableTriple (partWeight g i) q).1

variable (g : P.Component → Fin r)

/-- A part carries each component at most once. -/
theorem partWeight_le_one (i : Fin r) (a : P.Component) : partWeight g i a ≤ 1 := by
  unfold partWeight
  split_ifs <;> simp

/-- The crossings of a part keep the order that they have in the code. -/
theorem partCrossing_strictMono (i : Fin r) : StrictMono (partCrossing g i) := by
  set m := partWeight g i with hm
  have hle : ∀ c u, P.strandMult m (c, u) ≤ 1 := fun c u => partWeight_le_one g i _
  have hinj : Function.Injective (partCrossing g i) := fun x y h => by
    obtain ⟨a1, a2⟩ := P.cableTriple_valid m x
    obtain ⟨b1, b2⟩ := P.cableTriple_valid m y
    have h1 := hle (P.cableTriple m x).1 1
    have h2 := hle (P.cableTriple m x).1 0
    have h3 := hle (P.cableTriple m y).1 1
    have h4 := hle (P.cableTriple m y).1 0
    exact P.cableTriple_injective m (Prod.ext h (Prod.ext (by omega) (by omega)))
  refine Monotone.strictMono_of_injective (fun x y hxy => not_lt.1 fun hlt => ?_) hinj
  let N : ℕ → ℕ := fun j => if h : j < P.numCrossings then
    P.strandMult m (⟨j, h⟩, 1) * P.strandMult m (⟨j, h⟩, 0) else 0
  have hv : ∀ z : (partCode g i).Crossing, ∃ u < N (partCrossing g i z).1,
      (z : ℕ) = ∑ j ∈ Finset.range (partCrossing g i z).1, N j + u := fun z => by
    let k := (finSigmaFinEquiv (n := fun c : P.Crossing =>
      P.strandMult m (c, 1) * P.strandMult m (c, 0))).symm z
    have hk : (z : ℕ) = ((finSigmaFinEquiv k : Fin _) : ℕ) :=
      congrArg Fin.val ((finSigmaFinEquiv (n := fun c : P.Crossing =>
        P.strandMult m (c, 1) * P.strandMult m (c, 0))).apply_symm_apply z).symm
    rw [finSigmaFinEquiv_apply] at hk
    refine ⟨k.2, ?_, hk.trans ?_⟩
    · show (k.2 : ℕ) < N k.1.1
      simp only [N, dif_pos k.1.2]
      exact k.2.2
    · rw [← Fin.sum_univ_eq_sum_range]
      refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
      simp only [N, dif_pos (j.2.trans k.1.2)]
      rfl
  obtain ⟨u, hu, hx⟩ := hv x
  obtain ⟨v, hv', hy⟩ := hv y
  have hsum : ∑ j ∈ Finset.range ((partCrossing g i y : ℕ) + 1), N j ≤
      ∑ j ∈ Finset.range (partCrossing g i x : ℕ), N j :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hlt)
  rw [Finset.sum_range_succ] at hsum
  have := Fin.le_def.1 hxy
  omega

variable {g} (hg : ∀ c : P.Crossing, g (P.componentOf (c, 1)) = g (P.componentOf (c, 0)))
include hg

/-- The darts at a crossing lie on components of one colour. -/
theorem colour_dart (c : P.Crossing) (u : ZMod 4) :
    g (P.componentOf (c, u)) = g (P.componentOf (c, 0)) := by
  have h2 : P.componentOf (c, 2) = P.componentOf (c, 0) := P.componentOf_opp (c, 0)
  have h3 : P.componentOf (c, 3) = P.componentOf (c, 1) := P.componentOf_opp (c, 1)
  have hall : ∀ v : ZMod 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
  rcases hall u with rfl | rfl | rfl | rfl
  exacts [rfl, hg c, congrArg g h2, (congrArg g h3).trans (hg c)]

/-- A crossing is kept in the part of the colour of its strands and in no other. -/
theorem inCable_partWeight_iff (i : Fin r) (c : P.Crossing) :
    P.InCable (partWeight g i) c ↔ g (P.componentOf (c, 0)) = i := by
  unfold InCable strandMult partWeight
  rw [hg c]
  by_cases h : g (P.componentOf (c, 0)) = i <;> simp [h]

/-- A part has the loops of its colour. -/
theorem card_loops_partCode (i : Fin r) :
    Fintype.card {l : Fin P.loops // g (P.loopComponent l) = i} = (partCode g i).loops := by
  show _ = ∑ a : P.Component, if ∀ d : P.Dart, P.componentOf d = a →
    ¬ P.InCable (partWeight g i) d.1 then partWeight g i a else 0
  have key : ∀ a : P.Component,
      (if ∀ d : P.Dart, P.componentOf d = a → ¬ P.InCable (partWeight g i) d.1 then
        partWeight g i a else 0) =
        if ∃ l : Fin P.loops, P.loopComponent l = a ∧ g a = i then 1 else 0 := by
    intro a
    rcases a with a | l
    · induction a using Quotient.inductionOn with
      | h d =>
        show (if ∀ d' : P.Dart, P.componentOf d' = P.componentOf d →
            ¬ P.InCable (partWeight g i) d'.1 then partWeight g i (P.componentOf d) else 0) =
          if ∃ l, P.loopComponent l = P.componentOf d ∧ g (P.componentOf d) = i then 1 else 0
        rw [if_neg (c := ∃ l, P.loopComponent l = P.componentOf d ∧ _)
          fun ⟨_, h, _⟩ => Sum.inr_ne_inl h]
        by_cases h : g (P.componentOf d) = i
        · refine if_neg fun hall => hall d rfl ((inCable_partWeight_iff hg i _).2 ?_)
          rw [← colour_dart hg d.1 d.2]
          exact h
        · simp [partWeight, h]
    · show (if ∀ d' : P.Dart, P.componentOf d' = P.loopComponent l →
            ¬ P.InCable (partWeight g i) d'.1 then partWeight g i (P.loopComponent l) else 0) =
          if ∃ l', P.loopComponent l' = P.loopComponent l ∧ g (P.loopComponent l) = i then 1 else 0
      rw [if_pos fun d' (hd : P.componentOf d' = P.loopComponent l) => absurd hd Sum.inl_ne_inr]
      exact if_congr ⟨fun h => ⟨l, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩ rfl rfl
  rw [Finset.sum_congr rfl fun a _ => key a, Finset.sum_boole, Fintype.card_subtype, Nat.cast_id]
  refine Finset.card_bij (fun l _ => P.loopComponent l) (fun l hl => ?_)
    (fun l _ l' _ h => Sum.inr.inj h) fun a ha => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, l, rfl, (Finset.mem_filter.1 hl).2⟩
  · obtain ⟨l, rfl, hl⟩ := (Finset.mem_filter.1 ha).2
    exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩

/-- **A code is the disjoint union of its parts.** -/
theorem nonempty_decomposition_partCode : Nonempty (P.Decomposition (partCode g)) := by
  classical
  have hkeep : ∀ i (q : (partCode g i).Crossing),
      g (P.componentOf (partCrossing g i q, 0)) = i := fun i q =>
    (inCable_partWeight_iff hg i _).1 (P.cableTriple_valid _ q).inCable
  refine ⟨{
    crossing := partCrossing g
    loop := (Equiv.sigmaCongrRight fun i =>
      (Fintype.equivFinOfCardEq (card_loops_partCode hg i)).symm).trans
        (Equiv.sigmaFiberEquiv fun l : Fin P.loops => g (P.loopComponent l))
    bijective := ⟨?_, fun c => ?_⟩
    strictMono := partCrossing_strictMono g
    edge_crossing := fun i x => ?_
    isOver_crossing := fun _ _ => rfl }⟩
  · rintro ⟨i, q⟩ ⟨i', q'⟩ h
    obtain rfl : i = i' := by
      have h1 := hkeep i q
      have h2 := hkeep i' q'
      dsimp only at h
      rw [h, h2] at h1
      exact h1.symm
    exact congrArg (Sigma.mk i) ((partCrossing_strictMono g i).injective h)
  · have hc := (inCable_partWeight_iff hg _ c).2 rfl
    exact ⟨⟨_, (P.cableCode _).symm ⟨c, ⟨0, hc.2⟩, ⟨0, hc.1⟩⟩⟩,
      congrArg Sigma.fst ((P.cableCode _).apply_symm_apply _)⟩
  · obtain ⟨h1, h2⟩ := cableTriple_edge_of_le_one (partWeight_le_one g i) x
    set d : P.Dart := (partCrossing g i x.1, x.2) with hd
    have hin : P.InCable (partWeight g i) (P.edge d).1 := by
      rw [inCable_partWeight_iff hg, ← colour_dart hg _ (P.edge d).2, Prod.mk.eta,
        P.componentOf_edge, colour_dart hg]
      exact hkeep i x.1
    have hn := P.nextInCable_eq_edge _ d hin
    have h1 : partCrossing g i ((partCode g i).edge x).1 = (P.edge d).1 :=
      h1.trans (congrArg Prod.fst hn)
    have h2 : ((partCode g i).edge x).2 = (P.edge d).2 := h2.trans (congrArg Prod.snd hn)
    exact Prod.ext h1.symm h2.symm

omit hg

/-- The parts of an alternating code are alternating. -/
theorem isAlternating_of_decomposition {Dc : Fin r → PD} (E : P.Decomposition Dc)
    (ha : P.IsAlternating) (i : Fin r) : (Dc i).IsAlternating := by
  intro d
  have h := ha (E.crossing i d.1, d.2)
  rw [E.edge_crossing, E.isOver_crossing, E.isOver_crossing] at h
  exact h

end StandardForms.KhovanovTorsion
