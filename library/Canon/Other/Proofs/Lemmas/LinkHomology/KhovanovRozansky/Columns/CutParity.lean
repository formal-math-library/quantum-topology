import Canon.Other.Proofs.Lemmas.FiniteType.LieSuperalgebra.PairedOrderSign
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.DisjointUnion
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.CutInterchange
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepParity

/-!
# The parity of the resolutions is additive in the pieces

The components of a cut diagram are the classes of the points of its pieces under their edges, the
arcs, the passages through crossings and those through the boundaries of the holes. Along a
component the directions alternate, so the parity of the number of classes is the sign of a
permutation, and this sign changes under a change at one hole by a factor that does not see the
other holes.

## Main results

* `resolutionParity_eq_of_cut`: the parity of the resolutions of a cut diagram;
* `DiscCut.resolutionParity_sub_square`: in a square of cut diagrams that differ over the disc and
  at one hole, opposite changes of the parity are the same.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open ArcCode Function Sum UnorientedVirtualTangleDiagram BarNatan

/-- The parity of the number of classes of two pairings that both exchange two colours is that of
the points of one colour and the permutation of these that the pairings compose to. -/
theorem neg_one_pow_numClassesUnder {P : Type*} [Fintype P] [DecidableEq P] {a s : P → P}
    (ha : Involutive a) (hs : Involutive s) (col : P → Bool)
    (hac : ∀ x, col (a x) = !col x) (hsc : ∀ x, col (s x) = !col x)
    (h : ∀ x, col ((hs.toPerm s * ha.toPerm a) x) = true ↔ col x = true) :
    (-1 : ℤˣ) ^ numClassesUnder a s = (-1) ^ Fintype.card {x // col x = true} *
      Equiv.Perm.sign ((hs.toPerm s * ha.toPerm a).subtypePerm (p := fun x => col x = true) h) := by
  classical
  set π := (hs.toPerm s * ha.toPerm a).subtypePerm (p := fun x => col x = true) h with hπ
  have hπv : ∀ x, (π x : P) = s (a x) := fun _ => rfl
  -- the point of the chosen colour beside a point
  let F : P → Quotient (Equiv.Perm.SameCycle.setoid π) := fun x =>
    if hx : col x = true then ⟦⟨x, hx⟩⟧
    else ⟦⟨s x, by rw [hsc, Bool.eq_false_iff.2 hx]; rfl⟩⟧
  have hFs : ∀ x, F (s x) = F x := fun x => by
    by_cases hx : col x = true
    · have hx' : ¬ col (s x) = true := by simp [hsc, hx]
      simp only [F, dif_pos hx, dif_neg hx', hs x]
    · have hx' : col (s x) = true := by simp [hsc, Bool.eq_false_iff.2 hx]
      simp only [F, dif_neg hx, dif_pos hx']
  have hFa : ∀ x, F (a x) = F x := fun x => by
    by_cases hx : col x = true
    · have hx' : ¬ col (a x) = true := by simp [hac, hx]
      simp only [F, dif_pos hx, dif_neg hx']
      exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, Subtype.ext (hπv ⟨x, hx⟩)⟩)
    · have hx' : col (a x) = true := by simp [hac, Bool.eq_false_iff.2 hx]
      simp only [F, dif_neg hx, dif_pos hx']
      exact Quotient.sound ⟨1, Subtype.ext ((hπv ⟨a x, hx'⟩).trans (congrArg s (ha x)))⟩
  let E : Quotient (generatedSetoid a s) → Quotient (Equiv.Perm.SameCycle.setoid π) :=
    Quotient.lift F fun x y e => Setoid.eqvGen_le (s := Setoid.ker F)
      (fun x y e => by rcases e with rfl | rfl; exacts [(hFa x).symm, (hFs x).symm]) e
  have hE : Bijective E := by
    refine bijective_iff_has_inverse.2 ⟨Quotient.lift
      (fun x => (⟦x.1⟧ : Quotient (generatedSetoid a s))) ?_, ?_, ?_⟩
    · intro x y e
      refine (?_ : Equiv.Perm.SameCycle.setoid π ≤
        Setoid.ker fun z => (⟦z.1⟧ : Quotient (generatedSetoid a s))) e
      refine sameCycle_setoid_le π fun z => ?_
      refine (Quotient.sound ?_ : (⟦z.1⟧ : Quotient (generatedSetoid a s)) = ⟦(π z).1⟧)
      rw [hπv]
      exact .trans _ _ _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl))
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        by_cases hx : col x = true
        · simp only [E, Quotient.lift_mk, F, dif_pos hx]
        · simp only [E, Quotient.lift_mk, F, dif_neg hx]
          exact Quotient.sound (.symm _ _ (.rel _ _ (.inr rfl)))
    · intro q
      induction q using Quotient.inductionOn with
      | h x => simp only [E, Quotient.lift_mk, F, dif_pos x.2]
  rw [numClassesUnder_eq_card_quotient ha.injective hs.injective,
    Nat.card_congr (Equiv.ofBijective E hE), Nat.card_eq_fintype_card]
  exact (FiniteType.neg_one_pow_card_mul_sign π).symm

section Glued

variable {d : ℕ} {k : Fin d → ℕ} {A : Fin d → Type*}

/-- On through the points inside the holes by the given maps and through the boundaries of the
holes. -/
def straightStep (σ : ∀ i, A i → A i) : GluePlace k 0 A → GluePlace k 0 A
  | inl ⟨i, inl a⟩ => inl ⟨i, inl (σ i a)⟩
  | x => glueSwap x

theorem straightStep_involutive {σ : ∀ i, A i → A i} (hσ : ∀ i, Involutive (σ i)) :
    Involutive (straightStep (k := k) σ) := by
  rintro (⟨i, a | j⟩ | ⟨i, j⟩ | o)
  exacts [congrArg (fun a : A i => (inl ⟨i, inl a⟩ : GluePlace k 0 A)) (hσ i a), rfl, rfl, o.elim0]

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (D : ArcCode k 0)
  {e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))} (he : ∀ i x, e i (e i x) = x)
  (hne : ∀ i x, e i x ≠ x) {σ : ∀ i, A i → A i} (hσ : ∀ i, Involutive (σ i))

include hσ in
/-- The classes of all points are those of the points inside the holes and the loops. -/
theorem numClassesUnder_glueArc :
    numClassesUnder (D.glueArc e) (straightStep σ) =
      numClassesUnder (D.pathPartner he hne) (innerStep σ) + (D.loops e).card := by
  classical
  have hi : Involutive (innerStep (l := 0) σ) := by
    rintro (⟨i, a⟩ | o)
    exacts [congrArg inl (Sigma.ext rfl (heq_of_eq (hσ i a))), o.elim0]
  have h₁ : generatedSetoid (D.glueArc e) (straightStep σ) = D.gluedClasses e [σ] := by
    refine le_antisymm (Setoid.eqvGen_le fun x y h => ?_) (Setoid.eqvGen_le fun x y h => ?_)
    · rcases h with rfl | rfl
      · exact .rel _ _ (.inl (.inl rfl))
      · rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o
        exacts [.rel _ _ (.inr ⟨σ, List.mem_singleton_self σ, inl ⟨i, a⟩, rfl, rfl⟩),
          .rel _ _ (.inl (.inr rfl)), .rel _ _ (.inl (.inr rfl)), o.elim0]
    · rcases h with (rfl | rfl) | ⟨τ, hτ, b, rfl, rfl⟩
      · exact .rel _ _ (.inl rfl)
      · rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o
        exacts [.refl _, .rel _ _ (.inr rfl), .rel _ _ (.inr rfl), o.elim0]
      · rcases b with ⟨i, a⟩ | o
        · obtain rfl := List.mem_singleton.1 hτ
          exact .rel _ _ (.inr rfl)
        · exact o.elim0
  have h₂ : generatedSetoid (D.pathPartner he hne) (innerStep σ) = D.pathClasses [σ] he hne :=
    le_antisymm
      (Setoid.eqvGen_le fun x y h => .rel _ _
        (h.imp_right fun h => ⟨σ, List.mem_singleton_self σ, h⟩))
      (Setoid.eqvGen_le fun x y h => .rel _ _
        (h.imp_right fun ⟨τ, hτ, h⟩ => by rwa [List.mem_singleton.1 hτ] at h))
  rw [numClassesUnder_eq_card_quotient (D.glueArc_involutive he).injective
      (straightStep_involutive hσ).injective,
    numClassesUnder_eq_card_quotient (Involutive.injective (D.pathPartner_pathPartner he hne))
      hi.injective, h₁, h₂, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_sum]
  let pt : {S // S ∈ D.loops e} → GluePlace k 0 A := fun S => (D.loops_nonempty he S.2).choose
  have hpt : ∀ S, pt S ∈ S.1 := fun S => (D.loops_nonempty he S.2).choose_spec
  let f : Quotient (D.pathClasses [σ] he hne) ⊕ {S // S ∈ D.loops e} →
      Quotient (D.gluedClasses e [σ]) :=
    Sum.elim (Quotient.map (remainingIncl k) fun _ _ h => D.gluedClasses_of_pathClasses he hne h)
      fun S => ⟦pt S⟧
  refine (Nat.card_eq_of_bijective f ⟨?_, fun q => ?_⟩).symm
  · rintro (p | S) (p' | S') h
    · induction p, p' using Quotient.inductionOn₂ with
      | h a b =>
        exact congrArg inl
          (Quotient.sound ((D.gluedClasses_remainingIncl_iff he hne).1 (Quotient.exact h)))
    · induction p using Quotient.inductionOn with
      | h a =>
        exact absurd (Setoid.symm' _ (Quotient.exact h))
          (D.not_gluedClasses_loop_remainingIncl he hne S'.2 (hpt S') a)
    · induction p' using Quotient.inductionOn with
      | h a =>
        exact absurd (Quotient.exact h)
          (D.not_gluedClasses_loop_remainingIncl he hne S.2 (hpt S) a)
    · have h' := D.glueSetoid_of_mem_loop he hne S.2 (hpt S) (Quotient.exact h)
      refine congrArg inr (Subtype.ext (Finset.ext fun z => ?_))
      rw [D.mem_loop_iff he S.2 (hpt S), D.mem_loop_iff he S'.2 (hpt S')]
      exact ⟨fun hz => .trans _ _ _ (.symm _ _ h') hz, fun hz => .trans _ _ _ h' hz⟩
  · induction q using Quotient.inductionOn with
    | h x =>
      rcases D.exists_glueSetoid_or_mem_loops he x with ⟨a, ha⟩ | hS
      · exact ⟨inl ⟦a⟧, Quotient.sound (D.gluedClasses_of_glueSetoid (.symm _ _ ha))⟩
      · refine ⟨inr ⟨_, hS⟩, Quotient.sound (D.gluedClasses_of_glueSetoid ?_)⟩
        exact (D.mem_loop_iff he hS (hpt ⟨_, hS⟩)).1 ((D.mem_glueClass_iff he).2 (.refl _))

end Glued

section Pieces

/-- The slot opposite to a slot. -/
def oppositeSlot {n : ℕ} (x : Fin n × Fin 4) : Fin n × Fin 4 :=
  (x.1, x.2 + 2)

theorem oppositeSlot_involutive {n : ℕ} : Involutive (oppositeSlot (n := n)) := by
  rintro ⟨c, t⟩
  exact Prod.ext rfl (by simp only [oppositeSlot]; revert t; decide)

variable {d : ℕ} {k : Fin d → ℕ} (A : ArcCode k 0)

/-- The classes of all points of pieces in the holes of an arc diagram. -/
def strandClasses (X : ∀ l, VirtualTangleDiagram (k l)) : ℕ :=
  numClassesUnder (A.glueArc fun l => (X l).edge)
    (straightStep fun l => oppositeSlot (n := (X l).numCrossings))

/-- The parity of the resolutions of a cut diagram is that of the classes of the points of its
pieces, the closed arcs and the crossings and free circles of the pieces. -/
theorem resolutionParity_eq_of_cut {X : ∀ l, VirtualTangleDiagram (k l)} {D : LinkDiagram}
    (c : Cut A X (VirtualTangleDiagram.ofLinkDiagram D)) :
    resolutionParity D = (A.numFreeCircles + strandClasses A X : ℕ) +
      ∑ l, ((X l).numCrossings + (X l).numFreeCircles : ℕ) := by
  have hf : D.numFreeCircles = A.numFreeCircles + ∑ l, (X l).numFreeCircles +
      (A.loops fun l => (X l).edge).card := by
    have h := Fintype.card_congr c.circle
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe] at h
    exact h.symm
  have hc : D.numCrossings = ∑ l, (X l).numCrossings := by
    have h := Fintype.card_congr c.crossing
    simp only [Fintype.card_sigma, Fintype.card_fin] at h
    exact h.symm
  let ρ : Remaining 0 (fun l => Fin (X l).numCrossings × Fin 4) ≃ Fin D.numCrossings × Fin 4 :=
    ((A.fillPlace c.pieces).trans (renumberPlace c.renumber)).trans (Equiv.sumEmpty _ _)
  have hclasses : numClassesUnder (A.pathPartner (e := fun l => (X l).edge)
        (fun l => (X l).edge_edge) fun l => (X l).edge_ne) (innerStep fun l => oppositeSlot) =
      numClassesUnder D.edge D.toUnorientedDiagram.opposite := by
    refine numClassesUnder_congr ρ (fun a => ?_) fun a => ?_
    · have h := c.isRenumbering (A.fillPlace c.pieces a)
      rw [A.fill_edge_fillPlace] at h
      refine (congrArg (Equiv.sumEmpty _ _) h).trans ?_
      show Equiv.sumEmpty _ _ (Equiv.sumCongr D.edge (Equiv.refl (Fin 0))
        (renumberPlace c.renumber (A.fillPlace c.pieces a))) = D.edge (ρ a)
      show _ = D.edge (Equiv.sumEmpty _ _ (renumberPlace c.renumber (A.fillPlace c.pieces a)))
      generalize renumberPlace c.renumber (A.fillPlace c.pieces a) = y
      rcases y with y | o
      exacts [rfl, o.elim0]
    · rcases a with ⟨l, q, t⟩ | o
      exacts [rfl, o.elim0]
  have hg : strandClasses A X = numClassesUnder D.edge D.toUnorientedDiagram.opposite +
      (A.loops fun l => (X l).edge).card := by
    rw [← hclasses]
    exact numClassesUnder_glueArc A _ _ fun _ => oppositeSlot_involutive
  have hc' : (D.numCrossings : ZMod 2) = ∑ l, ((X l).numCrossings : ZMod 2) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) hc
  rw [resolutionParity_eq, UnorientedDiagram.numComponents, hg, hf, Finset.sum_add_distrib]
  push_cast
  rw [hc']
  ring

variable {T : Bool → ∀ l, VirtualTangleDiagram (k l)}

/-- The slots of two choices of pieces together. -/
abbrev PairSlots (T : Bool → ∀ l, VirtualTangleDiagram (k l)) (l : Fin d) : Type :=
  Σ b : Bool, Fin (T b l).numCrossings × Fin 4

instance (l : Fin d) : DecidableEq (PairSlots T l) :=
  inferInstanceAs (DecidableEq (Σ _b : Bool, _))

/-- On the slots and ends of two pieces of a hole: the edges of the chosen one, and straight
through the crossings of the other. -/
def choiceEdge (T : Bool → ∀ l, VirtualTangleDiagram (k l)) (b₀ : Bool) (l : Fin d) :
    PairSlots T l ⊕ Fin (k l) → PairSlots T l ⊕ Fin (k l)
  | inl ⟨b, x⟩ =>
    if b = b₀ then Sum.map (Sigma.mk b) id ((T b l).edge (inl x))
    else inl ⟨b, oppositeSlot x⟩
  | inr j => Sum.map (Sigma.mk b₀) id ((T b₀ l).edge (inr j))

theorem choiceEdge_involutive (b₀ : Bool) (l : Fin d) :
    Involutive (choiceEdge T b₀ l) := by
  have key : ∀ z, choiceEdge T b₀ l (Sum.map (Sigma.mk b₀) id z) =
      Sum.map (Sigma.mk b₀) id ((T b₀ l).edge z) := by
    rintro (z | z)
    exacts [if_pos rfl, rfl]
  rintro (⟨b, x⟩ | j)
  · by_cases hb : b = b₀
    · subst b
      rw [show choiceEdge T b₀ l (inl ⟨b₀, x⟩) = _ from if_pos rfl, key, (T _ l).edge_edge]
      rfl
    · rw [show choiceEdge T b₀ l (inl ⟨b, x⟩) = _ from if_neg hb,
        show choiceEdge T b₀ l (inl ⟨b, oppositeSlot x⟩) = _ from if_neg hb,
        oppositeSlot_involutive x]
  · rw [show choiceEdge T b₀ l (inr j) = Sum.map (Sigma.mk b₀) id _ from rfl, key,
      (T _ l).edge_edge]
    rfl

/-- Straight through the crossings of both choices of pieces. -/
abbrev pairStep (T : Bool → ∀ l, VirtualTangleDiagram (k l)) :
    GluePlace k 0 (PairSlots T) → GluePlace k 0 (PairSlots T) :=
  straightStep fun _ => Sigma.map id fun _ => oppositeSlot

theorem pairStep_involutive : Involutive (pairStep T) :=
  straightStep_involutive fun _ x => Sigma.ext rfl (heq_of_eq (oppositeSlot_involutive x.2))

/-- The edges of the chosen pieces and the arcs. -/
abbrev choiceArc (T : Bool → ∀ l, VirtualTangleDiagram (k l)) (β : Fin d → Bool) :
    GluePlace k 0 (PairSlots T) → GluePlace k 0 (PairSlots T) :=
  A.glueArc fun l => (choiceEdge_involutive (T := T) (β l) l).toPerm _

theorem choiceArc_involutive (β : Fin d → Bool) : Involutive (choiceArc A T β) :=
  A.glueArc_involutive fun l => choiceEdge_involutive (β l) l

/-- The pieces that are not chosen do not change the parity of the classes. -/
theorem neg_one_pow_strandClasses (β : Fin d → Bool) :
    (-1 : ℤˣ) ^ strandClasses A (fun l => T (β l) l) =
      (-1) ^ numClassesUnder (choiceArc A T β) (pairStep T) := by
  classical
  let X : ∀ l, VirtualTangleDiagram (k l) := fun l => T (β l) l
  let U : Type := Σ l, Fin (T (!β l) l).numCrossings × Fin 4
  let opp : U → U := Sigma.map id fun _ => oppositeSlot
  have hopp : Involutive opp := fun x => Sigma.ext rfl (heq_of_eq (oppositeSlot_involutive x.2))
  let φ : GluePlace k 0 (fun l => Fin (X l).numCrossings × Fin 4) ⊕ U →
      GluePlace k 0 (PairSlots T) :=
    Sum.elim (Sum.map (fun x => ⟨x.1, Sum.map (Sigma.mk (β x.1)) id x.2⟩) id)
      fun x => inl ⟨x.1, inl ⟨!β x.1, x.2⟩⟩
  have hφ : Bijective φ := by
    constructor
    · rintro ((⟨l, x | j⟩ | y) | ⟨l, x⟩) ((⟨l', x' | j'⟩ | y') | ⟨l', x'⟩) h <;>
        simp only [φ, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, id_eq, Sigma.mk.injEq] at h <;>
        obtain ⟨rfl, h⟩ := h <;> simp_all
    · rintro (⟨l, ⟨b, x⟩ | j⟩ | y)
      · by_cases hb : b = β l
        · subst hb
          exact ⟨inl (inl ⟨l, inl x⟩), rfl⟩
        · obtain rfl : b = !β l := Bool.eq_not.2 hb
          exact ⟨inr ⟨l, x⟩, rfl⟩
      · exact ⟨inl (inl ⟨l, inr j⟩), rfl⟩
      · exact ⟨inl (inr y), rfl⟩
  have heven : Even (numClassesUnder opp opp) := by
    have hopp' : ∀ x : U, decide (((opp x).2.2 : ℕ) < 2) = !decide ((x.2.2 : ℕ) < 2) := by
      rintro ⟨l, q, t⟩
      show decide (((t + 2 : Fin 4) : ℕ) < 2) = !decide ((t : ℕ) < 2)
      revert t
      decide
    have h := neg_one_pow_numClassesUnder hopp hopp (fun x => decide ((x.2.2 : ℕ) < 2))
      hopp' hopp'
      (fun x => by show decide (((opp (opp x)).2.2 : ℕ) < 2) = true ↔ _; rw [hopp x])
    rw [show (hopp.toPerm opp * hopp.toPerm opp).subtypePerm _ = 1 from
      Equiv.ext fun x => Subtype.ext (hopp x.1), map_one, mul_one, Fintype.card_subtype,
      show (Finset.univ.filter fun x : U => decide ((x.2.2 : ℕ) < 2) = true) =
        Finset.univ.sigma fun _ => Finset.univ ×ˢ ({0, 1} : Finset (Fin 4)) by
          ext x
          obtain ⟨l, q, t⟩ := x
          refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_sigma.symm)
          fin_cases t <;> simp,
      Finset.card_sigma, Even.neg_one_pow (Finset.even_sum _ fun l _ => by simp)] at h
    exact (neg_one_pow_eq_one_iff_even (by decide)).1 h
  have hX := straightStep_involutive (k := k)
    fun l => oppositeSlot_involutive (n := (X l).numCrossings)
  rw [← numClassesUnder_congr (Equiv.ofBijective φ hφ)
      (f := Sum.map (A.glueArc fun l => (X l).edge) opp)
      (g := Sum.map (straightStep fun l => oppositeSlot) opp) ?_ ?_,
    ]
  · have e := numClassesUnder_sumMap (A.glueArc_involutive fun l => (X l).edge_edge).injective
      hX.injective hopp.injective hopp.injective
    calc _ = (-1 : ℤˣ) ^ (strandClasses A X + numClassesUnder opp opp) := by
          rw [pow_add, heven.neg_one_pow, mul_one]
      _ = _ := by
          convert congrArg (fun m : ℕ => (-1 : ℤˣ) ^ m) e.symm
          unfold strandClasses
          congr!
  · rintro ((⟨l, x | j⟩ | y) | ⟨l, x⟩)
    · exact congrArg
        (fun z : PairSlots T l ⊕ Fin (k l) => (inl ⟨l, z⟩ : GluePlace k 0 (PairSlots T)))
        (show choiceEdge T (β l) l (inl ⟨β l, x⟩) = _ from if_pos rfl).symm
    · rfl
    · rfl
    · exact congrArg
        (fun z : PairSlots T l ⊕ Fin (k l) => (inl ⟨l, z⟩ : GluePlace k 0 (PairSlots T)))
        (show choiceEdge T (β l) l (inl ⟨!β l, x⟩) = _ from if_neg (Bool.not_ne_self _)).symm
  · rintro ((⟨l, x | j⟩ | y | o) | ⟨l, x⟩)
    exacts [rfl, rfl, rfl, o.elim0, rfl]

variable {β₀ β₁ β₂ β₃ : Fin d → Bool} {A}

/-- Of four choices that change in two steps at different holes, the classes are even together. -/
theorem even_strandClasses_square (hin : ∀ b l, (T b l).isInward = (T false l).isInward)
    {t : Fin 0 → Bool} (hdir : A.IsDirected (fun l => (T false l).isInward) t)
    (hβ : ∀ l, (β₀ l = β₁ l ∧ β₂ l = β₃ l) ∨ (β₀ l = β₂ l ∧ β₁ l = β₃ l)) :
    Even (strandClasses A (fun l => T (β₀ l) l) + strandClasses A (fun l => T (β₁ l) l) +
      strandClasses A (fun l => T (β₂ l) l) + strandClasses A (fun l => T (β₃ l) l)) := by
  classical
  let out : ∀ b l, Fin (T b l).numCrossings × Fin 4 → Bool := fun b l y =>
    ![false, (T b l).isPositive y.1, true, !(T b l).isPositive y.1] y.2
  have hout : ∀ b l y, out b l (oppositeSlot y) = !out b l y := by
    rintro b l ⟨q, u⟩
    simp only [out, oppositeSlot]
    generalize (T b l).isPositive q = p
    revert p u
    decide
  let col : GluePlace k 0 (PairSlots T) → Bool :=
    Sum.elim (fun x => Sum.elim (fun y => out y.1 x.1 y.2) (T false x.1).isInward x.2)
      (Sum.elim (fun y => !(T false y.1).isInward y.2) t)
  have hmap : ∀ b l z, col (inl ⟨l, Sum.map (Sigma.mk b) id z⟩) =
      Sum.elim (out b l) (T b l).isInward z := by
    rintro b l (y | j)
    exacts [rfl, (congrFun (hin b l) j).symm]
  have hsc : ∀ x, col (pairStep T x) = !col x := by
    rintro (⟨l, ⟨b, y⟩ | j⟩ | ⟨l, j⟩ | o)
    exacts [hout b l y, rfl, (Bool.not_not _).symm, o.elim0]
  have hac : ∀ β x, col (choiceArc A T β x) = !col x := by
    rintro β (⟨l, z⟩ | x)
    · show col (inl ⟨l, choiceEdge T (β l) l z⟩) = _
      rcases z with ⟨b, y⟩ | j
      · by_cases hb : b = β l
        · rw [show choiceEdge T (β l) l (inl ⟨b, y⟩) = _ from if_pos hb, hmap]
          exact (T b l).edge_outgoing (inl y)
        · rw [show choiceEdge T (β l) l (inl ⟨b, y⟩) = _ from if_neg hb]
          exact hout b l y
      · refine (hmap _ l _).trans (((T (β l) l).edge_outgoing (inr j)).trans ?_)
        exact congrArg (fun f => !f) (congrFun (hin _ l) j)
    · exact hdir x
  have hs := pairStep_involutive (T := T)
  have hπ : ∀ β x, col ((hs.toPerm _ * (choiceArc_involutive A β).toPerm (choiceArc A T β)) x) =
      true ↔ col x = true := fun β x => by
    show col (pairStep T (choiceArc A T β x)) = true ↔ _
    rw [hsc, hac, Bool.not_not]
  let π : (Fin d → Bool) → Equiv.Perm {x // col x = true} := fun β =>
    (hs.toPerm _ * (choiceArc_involutive A β).toPerm (choiceArc A T β)).subtypePerm (hπ β)
  have hsign : ∀ β, (-1 : ℤˣ) ^ strandClasses A (fun l => T (β l) l) =
      (-1) ^ Fintype.card {x // col x = true} * Equiv.Perm.sign (π β) := fun β =>
    (neg_one_pow_strandClasses A β).trans (neg_one_pow_numClassesUnder
      (choiceArc_involutive A β) hs col (hac β) hsc (hπ β))
  -- the change from the first choice to the second is that from the third to the fourth
  have hswap : (π β₀)⁻¹ * π β₁ = (π β₂)⁻¹ * π β₃ := by
    refine Equiv.ext fun x => Subtype.ext ?_
    show choiceArc A T β₀ (pairStep T (pairStep T (choiceArc A T β₁ x))) =
      choiceArc A T β₂ (pairStep T (pairStep T (choiceArc A T β₃ x)))
    rw [hs, hs]
    rcases x.1 with ⟨l, z⟩ | y
    · refine congrArg
        (fun z : PairSlots T l ⊕ Fin (k l) => (inl ⟨l, z⟩ : GluePlace k 0 (PairSlots T))) ?_
      show choiceEdge T (β₀ l) l (choiceEdge T (β₁ l) l z) =
        choiceEdge T (β₂ l) l (choiceEdge T (β₃ l) l z)
      rcases hβ l with ⟨e, e'⟩ | ⟨e, e'⟩
      · rw [e, e', choiceEdge_involutive, choiceEdge_involutive]
      · rw [e, e']
    · rfl
  have h := congrArg Equiv.Perm.sign hswap
  rw [map_mul, map_mul, map_inv, map_inv, Int.units_inv_eq_self, Int.units_inv_eq_self] at h
  refine (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).1 ?_
  rw [pow_add, pow_add, pow_add, hsign, hsign, hsign, hsign, mul_assoc (_ * _),
    mul_mul_mul_comm _ (Equiv.Perm.sign (π β₀)), mul_mul_mul_comm _ (Equiv.Perm.sign (π β₂)),
    Int.units_mul_self, one_mul, one_mul, h, Int.units_mul_self]

end Pieces

namespace DiscCut

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D₀ D₁ D₂ D₃ : LinkDiagram}
  {C₀ : DiscCut A D₀} {C₁ : DiscCut A D₁} {C₂ : DiscCut A D₂} {C₃ : DiscCut A D₃}
  {i : Fin (1 + N)}

/-- In a square of cut diagrams that differ over the disc and at one hole, opposite changes of the
parity of the resolutions are the same. -/
theorem resolutionParity_sub_square (hi : i ≠ Fin.castAdd N 0) (h01 : C₀.SharesPieces C₁)
    (o02 : C₀.SharesPiecesOff C₂ i) (h23 : C₂.SharesPieces C₃)
    (o13 : C₁.SharesPiecesOff C₃ i) :
    resolutionParity D₃ - resolutionParity D₂ = resolutionParity D₁ - resolutionParity D₀ := by
  let T : Bool → ∀ l, VirtualTangleDiagram (k l) := fun b =>
    if b then C₃.tangle else C₀.tangle
  let β₁ : Fin (1 + N) → Bool := fun l => decide (l = Fin.castAdd N 0)
  let β₂ : Fin (1 + N) → Bool := fun l => decide (l = i)
  let β₃ : Fin (1 + N) → Bool := fun l => β₁ l || β₂ l
  have e₁ : C₁.tangle = fun l => T (β₁ l) l := funext fun l => by
    by_cases hl : l = Fin.castAdd N 0
    · subst hl
      simp [T, β₁, o13.1 _ hi.symm]
    · simp [T, β₁, hl, h01.tangle_eq hl]
  have e₂ : C₂.tangle = fun l => T (β₂ l) l := funext fun l => by
    by_cases hl : l = i
    · subst hl
      simp [T, β₂, h23.tangle_eq hi]
    · simp [T, β₂, hl, o02.1 l hl]
  have e₃ : C₃.tangle = fun l => T (β₃ l) l := funext fun l => by
    by_cases hl : l = Fin.castAdd N 0
    · simp [T, β₃, β₁, hl]
    by_cases hl' : l = i
    · simp [T, β₃, β₂, hl']
    · simp [T, β₃, β₁, β₂, hl, hl', o13.1 l hl', h01.tangle_eq hl]
  have hβ : ∀ l, (false = β₁ l ∧ β₂ l = β₃ l) ∨ (false = β₂ l ∧ β₁ l = β₃ l) := by
    intro l
    by_cases hl : l = Fin.castAdd N 0
    · subst hl
      exact .inr ⟨by simp [β₂, hi.symm], by simp [β₃, β₂, hi.symm]⟩
    · exact .inl ⟨by simp [β₁, hl], by simp [β₃, β₁, hl]⟩
  have hin : ∀ b l, (T b l).isInward = (T false l).isInward := by
    rintro (_ | _) l
    · rfl
    · exact (o13.isInward_tangle_eq l).trans (h01.isInward_tangle_eq l)
  obtain ⟨r, hr⟩ := even_strandClasses_square (β₀ := fun _ => false) hin C₀.isDirected hβ
  rw [resolutionParity_eq_of_cut A C₀.cut, resolutionParity_eq_of_cut A C₁.cut,
    resolutionParity_eq_of_cut A C₂.cut, resolutionParity_eq_of_cut A C₃.cut, e₁, e₂, e₃]
  have hsum : ∀ l, ((T (β₃ l) l).numCrossings + (T (β₃ l) l).numFreeCircles : ZMod 2) -
      ((T (β₂ l) l).numCrossings + (T (β₂ l) l).numFreeCircles) =
      ((T (β₁ l) l).numCrossings + (T (β₁ l) l).numFreeCircles) -
        ((T false l).numCrossings + (T false l).numFreeCircles) := by
    intro l
    rcases hβ l with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [← e, e', sub_self, sub_self]
    · rw [← e, e']
  have hs := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun l _ => hsum l
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
  have hr' : (strandClasses A (fun l => T false l) + strandClasses A (fun l => T (β₁ l) l) +
      strandClasses A (fun l => T (β₂ l) l) + strandClasses A (fun l => T (β₃ l) l) : ZMod 2) =
      0 := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, hr]
    push_cast
    exact CharTwo.add_self_eq_zero _
  have e₀ : C₀.tangle = fun l => T false l := rfl
  rw [e₀]
  push_cast
  linear_combination hs + hr' - (strandClasses A (fun l => T (β₂ l) l) +
    strandClasses A (fun l => T (β₁ l) l) : ZMod 2) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

end DiscCut

end Canon.LinkHomology.KhovanovRozansky

end
