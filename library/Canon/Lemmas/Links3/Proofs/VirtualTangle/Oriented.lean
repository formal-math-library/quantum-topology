/-
Oriented virtual tangle diagrams and their codes.
-/
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Published3.VirtualTangle.Oriented

/-!
# Oriented virtual tangle diagrams and their codes

In a code `Canon.VirtualTangleDiagram b` of an oriented virtual tangle diagram the lower strand of
every crossing runs from the slot `0` to the slot `2`, and the upper strand runs from `3` to `1` or
from `1` to `3` as the crossing is positive or negative.  A record
`Published3.OrientedVirtualTangleDiagram b` joins the same points in pairs and has the directions of
the strands and the upper strands as data of their own.

## Main results

* `range_ofOrientedCode`: the codes are the records in which the lower strand of every crossing
  runs from the dart `0` to the dart `2`.
* `sign_ofOrientedCode`: the crossings have the same signs.
* `isIso_ofOrientedCode_iff`: two codes are codes of one diagram exactly when the two records are
  records of one diagram.
* `exists_isIso_ofOrientedCode`: every diagram has a code.
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan BarNatan.TangleDiagram

variable {b : ℕ}

/-- Whether the strand of a code is directed away from a slot or an end. -/
def outgoing (D : Canon.VirtualTangleDiagram b) : (Fin D.numCrossings × Fin 4) ⊕ Fin b → Bool :=
  Sum.elim (fun y => ![false, D.isPositive y.1, true, !D.isPositive y.1] y.2) D.isInward

/-- The record that belongs to an oriented code. -/
def ofOrientedCode (D : Canon.VirtualTangleDiagram b) : OrientedVirtualTangleDiagram b where
  toVirtualTangleDiagram := ofCode D.toUnorientedVirtualTangleDiagram
  start x := outgoing D ((slotEquiv _ b).symm x)
  start_pair x := by
    change outgoing D ((slotEquiv _ b).symm (slotEquiv _ b (D.edge ((slotEquiv _ b).symm x)))) = _
    rw [Equiv.symm_apply_apply]
    exact D.edge_outgoing _
  start_opp c p := by
    change ![false, D.isPositive c, true, !D.isPositive c] (p + 2) =
      !(![false, D.isPositive c, true, !D.isPositive c] p)
    fin_cases p <;> simp

/-- The directions of the record of a code are those of the code. -/
theorem start_slotEquiv (D : Canon.VirtualTangleDiagram b)
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    (ofOrientedCode D).start (slotEquiv _ b x) = outgoing D x :=
  congrArg (outgoing D) ((slotEquiv _ b).symm_apply_apply x)

theorem ofOrientedCode_injective : Function.Injective (ofOrientedCode (b := b)) := by
  rintro ⟨D, p, q, _⟩ ⟨D', p', q', _⟩ H
  obtain rfl : D = D' := ofCode_injective (congrArg (·.toVirtualTangleDiagram) H)
  have hs := eq_of_heq (OrientedVirtualTangleDiagram.mk.inj H).2
  obtain rfl : p = p' := funext fun c => congrFun hs (slotEquiv _ b (.inl (c, 1)))
  obtain rfl : q = q' := funext fun i => congrFun hs (slotEquiv _ b (.inr i))
  rfl

/-- **The oriented codes** are the records in which the lower strand of every crossing runs from the
dart `0` to the dart `2`. -/
theorem range_ofOrientedCode : Set.range (ofOrientedCode (b := b)) =
    {X | ∀ c, X.oddOver c = true ∧ X.start (Sum.inr ⟨c, 2⟩) = true} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨D, rfl⟩ c
    exact ⟨rfl, rfl⟩
  · rintro ⟨X, s, hs, ho⟩ hX
    obtain ⟨D, rfl⟩ : X ∈ Set.range ofCode := by
      rw [range_ofCode]
      exact fun c => (hX c).1
    have h2 (c : Fin D.numCrossings) : s (Sum.inr ⟨c, 2⟩) = true := (hX c).2
    have h0 (c : Fin D.numCrossings) : s (Sum.inr ⟨c, 0⟩) = false := by
      simpa using (ho c 0).symm.trans (h2 c)
    have h3 (c : Fin D.numCrossings) : s (Sum.inr ⟨c, 3⟩) = !s (Sum.inr ⟨c, 1⟩) := ho c 1
    have hout (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
        Sum.elim (fun y => ![false, s (Sum.inr ⟨y.1, 1⟩), true, !s (Sum.inr ⟨y.1, 1⟩)] y.2)
          (fun i => s (Sum.inl i)) x = s (slotEquiv _ b x) := by
      rcases x with ⟨c, i⟩ | i
      · fin_cases i
        exacts [(h0 c).symm, rfl, (h2 c).symm, (h3 c).symm]
      · rfl
    refine ⟨⟨D, fun c => s (Sum.inr ⟨c, 1⟩), fun i => s (Sum.inl i), fun x => ?_⟩, ?_⟩
    · exact (hout _).trans (((congrArg s (pair_slotEquiv D x)).symm.trans (hs _)).trans
        (congrArg (!·) (hout x).symm))
    · have hs' : (fun x => s (slotEquiv _ b ((slotEquiv _ b).symm x))) = s :=
        funext fun x => congrArg s ((slotEquiv _ b).apply_symm_apply x)
      refine OrientedVirtualTangleDiagram.mk.injEq .. ▸ ⟨rfl, heq_of_eq ?_⟩
      exact (funext fun x => hout _).trans hs'

/-- **The signs of the crossings** are the same. -/
theorem sign_ofOrientedCode (D : Canon.VirtualTangleDiagram b) (c : Fin D.numCrossings) :
    (ofOrientedCode D).sign c = D.sign c := by
  change (if (false == D.isPositive c) != true then (1 : ℤ) else -1) =
    if D.isPositive c then 1 else -1
  cases D.isPositive c <;> rfl

/-- **Two codes of one diagram.** Two codes are the same oriented virtual tangle diagram exactly
when their records are records of one oriented virtual tangle diagram. -/
theorem isIso_ofOrientedCode_iff {D D' : Canon.VirtualTangleDiagram b} :
    (ofOrientedCode D).IsIso (ofOrientedCode D') ↔ D.IsIso D' := by
  have key (e : Fin D.numCrossings ≃ Fin D'.numCrossings) :
      (∀ x, (ofOrientedCode D').arcs.pair (relabel e (fun _ => 0) x) =
          relabel e (fun _ => 0) ((ofOrientedCode D).arcs.pair x)) ↔
        ∀ x, Sum.map (Prod.map e id) id (D.edge x) = D'.edge (Sum.map (Prod.map e id) id x) := by
    refine (slotEquiv D.numCrossings b).forall_congr_right.symm.trans (forall_congr' fun x => ?_)
    have hm (y : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
        slotEquiv D'.numCrossings b (Sum.map (Prod.map e id) id y) =
          relabel e (fun _ => 0) (slotEquiv D.numCrossings b y) := by
      rw [← slotEquiv_map]
      rcases y with ⟨c, i⟩ | i <;> simp
    have h := congrArg (ofOrientedCode D').arcs.pair (hm x)
    have h' := congrArg (relabel e fun _ => 0) (pair_slotEquiv D.toUnorientedVirtualTangleDiagram x)
    exact (Eq.congr (h.symm.trans (pair_slotEquiv D'.toUnorientedVirtualTangleDiagram _))
      (h'.trans (hm _).symm)).trans ((slotEquiv _ b).apply_eq_iff_eq.trans eq_comm)
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨e, r, h, ho, hs⟩
    obtain rfl : r = fun _ => 0 := by
      funext c
      have h1 : true = (true != decide (r c = 1 ∨ r c = 3)) := ho c
      have h2 : ![false, D'.isPositive (e c), true, !D'.isPositive (e c)] (2 + r c) = true :=
        hs (Sum.inr ⟨c, 2⟩)
      revert h1 h2
      generalize r c = i, D'.isPositive (e c) = a
      revert i a
      decide
    refine ⟨funext fun i => (hs (Sum.inl i)).symm, e, fun c => hs (Sum.inr ⟨c, 1⟩), (key e).1 h⟩
  · rintro ⟨hi, e, hp, h⟩
    refine ⟨e, fun _ => 0, (key e).2 h, fun c => rfl, ?_⟩
    rintro (i | ⟨c, i⟩)
    · exact (congrFun hi i).symm
    · have hi' : ∀ a a' : Bool, a = a' → ∀ i : Fin 4,
          ![false, a, true, !a] (i + 0) = ![false, a', true, !a'] i := by
        decide
      exact hi' _ _ (hp c) i

/-- **Every oriented diagram has a code.** -/
theorem exists_isIso_ofOrientedCode (X : OrientedVirtualTangleDiagram b) :
    ∃ D : Canon.VirtualTangleDiagram b, (ofOrientedCode D).IsIso X := by
  let r : Fin X.numCrossings → Fin 4 := fun c =>
    if X.oddOver c then if X.start (Sum.inr ⟨c, 2⟩) then 0 else 2
    else if X.start (Sum.inr ⟨c, 3⟩) then 1 else 3
  let ρ : Equiv.Perm (ArcEnd (Fin X.numCrossings) (fun _ => 4) b) :=
    ⟨relabel (Equiv.refl _) r, relabel (Equiv.refl _) fun c => -r c,
      relabel_symm_relabel (Equiv.refl _) r, relabel_relabel_symm (Equiv.refl _) r⟩
  let Y : OrientedVirtualTangleDiagram b :=
    { numCrossings := X.numCrossings
      arcs :=
        { pair := fun x => ρ.symm (X.arcs.pair (ρ x))
          pair_pair := fun x => by
            rw [Equiv.apply_symm_apply, X.arcs.pair_pair, Equiv.symm_apply_apply]
          pair_ne := fun x hx => X.arcs.pair_ne _ ((Equiv.symm_apply_eq _).1 hx)
          loops := X.arcs.loops }
      oddOver := fun _ => true
      start := fun x => X.start (ρ x)
      start_pair := fun x => by rw [Equiv.apply_symm_apply, X.start_pair]
      start_opp := fun c p => by
        have h := X.start_opp c (p + r c)
        rwa [add_right_comm] at h }
  have hY : ∀ c, X.start (Sum.inr ⟨c, 2 + r c⟩) = true := fun c => by
    have h0 : X.start (Sum.inr ⟨c, 2⟩) = !X.start (Sum.inr ⟨c, 0⟩) := X.start_opp c 0
    have h1 : X.start (Sum.inr ⟨c, 3⟩) = !X.start (Sum.inr ⟨c, 1⟩) := X.start_opp c 1
    change X.start (Sum.inr ⟨c, 2 + if X.oddOver c then if X.start (Sum.inr ⟨c, 2⟩) then 0 else 2
      else if X.start (Sum.inr ⟨c, 3⟩) then 1 else 3⟩) = true
    split_ifs with ha hb hb
    · exact hb
    · simpa [h0] using hb
    · exact hb
    · simpa [h1] using hb
  obtain ⟨D, hD⟩ : Y ∈ Set.range ofOrientedCode := by
    rw [range_ofOrientedCode]
    exact fun c => ⟨rfl, hY c⟩
  refine ⟨D, hD ▸ ⟨rfl, Equiv.refl _, r, fun x => ?_, fun c => ?_, fun x => rfl⟩⟩
  · exact (ρ.apply_symm_apply _).symm
  · have key : ∀ a a' a'' : Bool, a = (true != decide
        ((if a then if a' then (0 : Fin 4) else 2 else if a'' then 1 else 3) = 1 ∨
          (if a then if a' then (0 : Fin 4) else 2 else if a'' then 1 else 3) = 3)) := by
      decide
    exact key _ _ _

end Published3.Links.VirtualTangleCode
