import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Diagram.SlotMatch
import Canon.Lemmas.Virtual.StateBands
import Canon.Other.Proofs.Lemmas.Knot.BlockBigon
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SmoothingSum.Basic
import Canon.Virtual.KauffmanBracket

/-!
# The sum over smoothings and the three-variable bracket of a virtual link diagram

A code `Canon.UnorientedDiagram` keeps the classical crossings of a virtual link diagram and the way
in which the strands join them; the virtual crossings are erased. The sum over its states
`Canon.UnorientedDiagram.smoothingSum a b d` is `d` times the bracket `[D](a, b, d)` of the virtual
link diagram.

## Main results

* `Published3.Links.IsClassicalCode`: a code of the classical crossings of a virtual link diagram.
* `Published3.Links.exists_isClassicalCode`: every virtual link diagram has one.
* `Published3.Links.isClassicalCode_ofUnoriented`: planar codes come from classical diagrams.
* `Published3.Links.smoothingSum_eq_bracketABd`: the two state sums.
-/

namespace Published3.Links

open Diagram

/-- `D` is the code of the classical crossings of the virtual link diagram `V`: it is left of the
code `U` of the picture when the virtual crossings are erased, the strands running straight through
them. -/
def IsClassicalCode (V : Virtual.LinkDiagram) (D : Canon.UnorientedDiagram) : Prop :=
  ∃ (U : Canon.UnorientedDiagram) (M : PD.SlotMatch U V.code)
    (e : Fin D.numCrossings → Fin U.numCrossings),
    U.IsErasure (Finset.univ.filter fun c => V.isVirtual (M.crossing c) = true) D e

/-- Every virtual link diagram has a code of its classical crossings. -/
theorem exists_isClassicalCode (V : Virtual.LinkDiagram) : ∃ D, IsClassicalCode V D := by
  let M : PD.SlotMatch V.code.toUnoriented V.code :=
    { dart := V.code.slotMap
      dart_edge := V.code.slotMap_edge_toUnoriented
      dart_turn := fun x => Prod.ext rfl (add_right_comm _ _ _)
      isOver_one := fun c => (V.code.isOver_slotMap (c, 1)).trans rfl
      loops_eq := rfl }
  obtain ⟨D, e, h⟩ := V.code.toUnoriented.exists_isErasure
    (Finset.univ.filter fun c => V.isVirtual (M.crossing c) = true)
  exact ⟨D, _, M, e, h⟩

/-- A planar code is the code of the classical crossings of a diagram without virtual crossings. -/
theorem isClassicalCode_ofUnoriented (D : Canon.UnorientedDiagram) (hD : D.IsPlanar) :
    IsClassicalCode ⟨PD.ofUnoriented D hD, fun _ => false, fun _ h => absurd h Bool.false_ne_true⟩
      D := by
  let M : PD.SlotMatch D (PD.ofUnoriented D hD) :=
    { dart := Equiv.refl _
      dart_edge := fun _ => rfl
      dart_turn := fun _ => rfl
      isOver_one := fun _ => rfl
      loops_eq := rfl }
  refine ⟨D, M, id, ?_⟩
  rw [Finset.filter_false_of_mem fun _ _ => Bool.false_ne_true]
  exact D.isErasure_empty

section

variable {V : Virtual.LinkDiagram} {U D : Canon.UnorientedDiagram} (M : PD.SlotMatch U V.code)
  {S : Finset (Fin U.numCrossings)} {e : Fin D.numCrossings → Fin U.numCrossings}

/-- The closed curves of a state of the virtual link diagram, on the slots of the code of the
picture. -/
theorem numCircles_eq_numClassesUnder {s : V.State}
    {g : Fin U.numCrossings × Fin 4 → Fin U.numCrossings × Fin 4}
    (hg : ∀ x, M.dart (g x) = V.smooth s (M.dart x)) :
    V.numCircles s = Canon.numClassesUnder U.edge g + U.numFreeCircles := by
  have hinj : Function.Injective g := fun x y hxy => M.dart.injective
    ((V.smooth_involutive s).injective ((hg x).symm.trans ((congrArg M.dart hxy).trans (hg y))))
  rw [V.numCircles_eq, M.loops_eq, Canon.numClassesUnder_eq_card_quotient U.edge.injective hinj,
    StateCircles.numCircles]
  congr 1
  refine (Nat.card_congr (Quotient.congr M.dart fun a b => ?_)).symm
  constructor
  · intro h
    induction h with
    | rel x y h =>
      refine Relation.EqvGen.rel _ _ (h.imp ?_ ?_) <;> rintro rfl
      · exact M.dart_edge x
      · exact hg x
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ i1 i2 => exact i1.trans _ _ _ i2
  · intro h
    have key : ∀ u v, StateCircles.circleSetoid V.code.edge (V.smooth s) u v →
        Canon.generatedSetoid U.edge g (M.dart.symm u) (M.dart.symm v) := by
      intro u v h
      induction h with
      | rel x y h =>
        obtain ⟨x, rfl⟩ := M.dart.surjective x
        refine Relation.EqvGen.rel _ _ (h.imp ?_ ?_) <;> rintro rfl
        · rw [← M.dart_edge]; simp
        · rw [← hg]; simp
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    simpa using key _ _ h

/-- Corresponding states of a virtual link diagram and of the code of its classical crossings have
as many closed curves. -/
theorem numCircles_eq_stateCircles (hS : ∀ c, c ∈ S ↔ V.isVirtual (M.crossing c) = true)
    (h : U.IsErasure S D e) (B : Finset (Fin D.numCrossings)) (s : V.State)
    (hs : ∀ c (hc : V.isVirtual (M.crossing (e c)) = false), s ⟨_, hc⟩ = decide (c ∈ B)) :
    V.numCircles s = D.stateCircles B := by
  classical
  let g : Fin U.numCrossings × Fin 4 → Fin U.numCrossings × Fin 4 := fun x =>
    if x.1 ∈ S then U.opposite x else U.smoothPartner (B.image e) x
  have hg : ∀ x, M.dart (g x) = V.smooth s (M.dart x) := fun x => by
    by_cases hx : x.1 ∈ S
    · have hv : ¬V.isVirtual (M.dart x).1 = false := by
        rw [M.dart_fst, (hS _).1 hx]
        simp
      rw [show g x = U.opposite x from if_pos hx, M.dart_opposite, Virtual.LinkDiagram.smooth,
        dif_neg hv]
    · have hv : V.isVirtual (M.dart x).1 = false := by
        rw [M.dart_fst]
        exact eq_false_of_ne_true fun h => hx ((hS _).2 h)
      obtain ⟨c, hc⟩ := (h.mem_range x.1).2 hx
      rw [show g x = U.smoothPartner (B.image e) x from if_neg hx, M.dart_smoothPartner,
        Virtual.LinkDiagram.smooth, dif_pos hv, PD.smooth, PD.smooth]
      have hst : M.state (B.image e) (M.dart x).1 = s ⟨(M.dart x).1, hv⟩ := by
        have hx1 : (M.dart x).1 = M.crossing (e c) := by rw [M.dart_fst, hc]
        have hv' := hv
        rw [hx1] at hv'
        rw [show s ⟨(M.dart x).1, hv⟩ = s ⟨M.crossing (e c), hv'⟩ from
          congrArg s (Subtype.ext hx1), hs c hv', hx1, M.state_crossing]
        simp [h.injective.eq_iff]
      rw [hst]
  have hginv : g.Involutive := fun x => M.dart.injective (by
    rw [hg, hg, V.smooth_involutive s])
  rw [numCircles_eq_numClassesUnder M hg]
  refine h.numClassesUnder_eq hginv (fun x hx => V.smooth_ne s (M.dart x) (by rw [← hg, hx]))
    (D.smoothPartner_involutive B).injective (k := U.passThrough S) ⟨fun y => ?_, fun x hx => ?_,
      fun y => ?_⟩ rfl fun y => ?_
  · exact if_neg (h.apply_not_mem y.1)
  · have hx' : x.1 ∈ S := not_not.1 (mt (h.mem_range_map x).2 hx)
    exact (if_pos hx').trans (if_pos hx').symm
  · refine (h.mem_range_map _).2 ?_
    rw [show g (Prod.map e id y) = U.smoothPartner (B.image e) (Prod.map e id y) from
      if_neg (h.apply_not_mem y.1)]
    exact h.apply_not_mem y.1
  · rw [show g (Prod.map e id y) = U.smoothPartner (B.image e) (Prod.map e id y) from
      if_neg (h.apply_not_mem y.1)]
    refine Prod.ext rfl ?_
    show (if y.1 ∈ B then _ else _) = if e y.1 ∈ B.image e then _ else _
    simp [h.injective.eq_iff]

end

/-- The sum over the smoothings of the code of a virtual link diagram is `d` times its bracket
`[D](a, b, d)`. The exponent of `d` in the bracket is the number of closed curves less one, hence
never below `-1`. -/
theorem smoothingSum_eq_bracketABd {V : Virtual.LinkDiagram} {D : Canon.UnorientedDiagram}
    (h : IsClassicalCode V D) {R : Type*} [CommRing R] (a b d : R) :
    D.smoothingSum a b d = V.bracketABd.coeff.sum fun t m =>
      (m : R) * (a ^ t.1.1 * b ^ t.1.2 * d ^ (t.2 + 1).toNat) := by
  classical
  obtain ⟨U, M, e, h⟩ := h
  have hS : ∀ c, c ∈ (Finset.univ.filter fun c => V.isVirtual (M.crossing c) = true) ↔
      V.isVirtual (M.crossing c) = true := fun c => by simp
  have hcl : ∀ c, V.isVirtual (M.crossing (e c)) = false := fun c =>
    eq_false_of_ne_true fun hc => h.apply_not_mem c ((hS _).2 hc)
  let E : Fin D.numCrossings ≃ V.ClassicalCrossing :=
    Equiv.ofBijective (fun c => ⟨M.crossing (e c), hcl c⟩)
      ⟨fun c c' hc => h.injective (M.crossing_bijective.1 (congrArg Subtype.val hc)), fun c => by
        obtain ⟨u, hu⟩ := M.crossing_bijective.2 c.1
        obtain ⟨x, rfl⟩ := (h.mem_range u).2 fun hmem => by
          rw [hS, hu, c.2] at hmem
          exact Bool.false_ne_true hmem
        exact ⟨x, Subtype.ext hu⟩⟩
  let F : Finset (Fin D.numCrossings) ≃ V.State :=
    { toFun := fun B c => decide (E.symm c ∈ B)
      invFun := fun s => Finset.univ.filter fun c => s (E c) = true
      left_inv := fun B => by ext; simp
      right_inv := fun s => by funext c; simp }
  rw [Virtual.LinkDiagram.bracketABd, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (by simp) (by intros; push_cast; ring),
    Canon.UnorientedDiagram.smoothingSum]
  refine Fintype.sum_equiv F _ _ fun B => ?_
  have hcirc : V.numCircles (F B) = D.stateCircles B :=
    numCircles_eq_stateCircles M hS h B (F B) fun c hc =>
      congrArg (fun x => decide (x ∈ B)) (E.symm_apply_apply c)
  have hB : (Finset.univ.filter fun c => F B c = true).card = B.card := by
    rw [← Finset.card_map E.toEmbedding]
    congr 1
    ext c
    simp [F, Finset.mem_map_equiv]
  have hA : (Finset.univ.filter fun c => F B c = false).card = D.numCrossings - B.card := by
    have hc := Finset.card_compl B
    rw [Fintype.card_fin] at hc
    rw [← hc, ← Finset.card_map E.toEmbedding]
    congr 1
    ext c
    simp [F, Finset.mem_map_equiv]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), hcirc, hA, hB, Int.cast_one,
    one_mul, sub_add_cancel, Int.toNat_natCast]

end Published3.Links
