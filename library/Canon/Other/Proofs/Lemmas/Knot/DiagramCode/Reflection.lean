import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Turning a diagram over

Reflecting the picture in the plane and switching all crossings, which is what turning the link
over in space does, keeps the signs of the crossings and both smoothings. On codes it reverses
the cyclic order of the slots at each crossing and exchanges the two strands.
-/

namespace Canon

open Finset

section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Replacing injective maps by others that generate the same equivalence keeps the classes. -/
theorem numClassesUnder_congr_generated {f g f' g' : α → α} (hf : f.Injective) (hg : g.Injective)
    (hf' : f'.Injective) (hg' : g'.Injective)
    (h : ∀ x y, generatedSetoid f g x y ↔ generatedSetoid f' g' x y) :
    numClassesUnder f g = numClassesUnder f' g' := by
  unfold numClassesUnder
  refine congrArg _ (image_congr fun x _ => ?_)
  ext y
  rw [mem_closureUnder_iff hf hg, mem_closureUnder_iff hf' hg', h]

/-- A map and its inverse generate the same classes. -/
theorem numClassesUnder_symm (e : α ≃ α) : numClassesUnder e id = numClassesUnder e.symm id := by
  have key : ∀ (e : α ≃ α) {x y : α}, generatedSetoid e id x y → generatedSetoid e.symm id x y := by
    intro e x y h
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact .symm _ _ (.rel _ _ (Or.inl (e.symm_apply_apply a)))
      · exact .refl _
    | refl a => exact .refl a
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  exact numClassesUnder_congr_generated e.injective Function.injective_id e.symm.injective
    Function.injective_id fun x y => ⟨key e, fun h => e.symm_symm ▸ key e.symm h⟩

end

namespace UnorientedDiagram

variable (D : UnorientedDiagram) (p : Fin D.numCrossings → Bool)

/-- The reversal of the slots at each crossing that exchanges the strands: `s ↦ 3 - s` where `p`
holds and `s ↦ 1 - s` elsewhere. -/
def reflectSlots : Equiv.Perm (Fin D.numCrossings × Fin 4) :=
  Function.Involutive.toPerm (fun x => (x.1, (if p x.1 then 3 else 1) - x.2))
    fun x => Prod.ext rfl (by simp)

theorem reflectSlots_apply (x : Fin D.numCrossings × Fin 4) :
    D.reflectSlots p x = (x.1, (if p x.1 then 3 else 1) - x.2) := rfl

theorem reflectSlots_reflectSlots (x : Fin D.numCrossings × Fin 4) :
    D.reflectSlots p (D.reflectSlots p x) = x :=
  (D.reflectSlots p).symm_apply_apply x

/-- The diagram turned over. -/
def turnedOver : UnorientedDiagram where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles
  edge := (D.reflectSlots p).trans (D.edge.trans (D.reflectSlots p))
  edge_edge x := by simp [reflectSlots_reflectSlots, D.edge_edge]
  edge_ne x h := D.edge_ne (D.reflectSlots p x)
    ((D.reflectSlots p).injective (by rw [reflectSlots_reflectSlots]; exact h))

theorem reflectSlots_edge (x : Fin D.numCrossings × Fin 4) :
    D.reflectSlots p (D.edge x) = (D.turnedOver p).edge (D.reflectSlots p x) :=
  congrArg (fun y => D.reflectSlots p (D.edge y)) (D.reflectSlots_reflectSlots p x).symm

theorem reflectSlots_smoothPartner (B : Finset (Fin D.numCrossings))
    (x : Fin D.numCrossings × Fin 4) :
    D.reflectSlots p (D.smoothPartner B x) =
      (D.turnedOver p).smoothPartner B (D.reflectSlots p x) := by
  obtain ⟨c, s⟩ := x
  refine Prod.ext rfl ?_
  show (if p c then (3 : Fin 4) else 1) - (if c ∈ B then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s) =
    if c ∈ B then ![3, 2, 1, 0] ((if p c then 3 else 1) - s)
      else ![1, 0, 3, 2] ((if p c then 3 else 1) - s)
  have key : ∀ (q b : Bool) (s : Fin 4),
      (if q then (3 : Fin 4) else 1) - (if b then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s) =
        if b then ![3, 2, 1, 0] ((if q then 3 else 1) - s)
          else ![1, 0, 3, 2] ((if q then 3 else 1) - s) := by decide
  simpa using key (p c) (decide (c ∈ B)) s

/-- Turning over keeps the diagram planar. -/
theorem IsPlanar.turnedOver (hD : D.IsPlanar) : (D.turnedOver p).IsPlanar := by
  have hturn : ∀ x : Fin D.numCrossings × Fin 4,
      D.reflectSlots p (D.turn x) = (x.1, (D.reflectSlots p x).2 - 1) := fun x =>
    Prod.ext rfl (sub_add_eq_sub_sub _ _ _)
  have hinj : D.turn.Injective := fun x y h =>
    Prod.ext (congrArg Prod.fst h :) (add_right_cancel (congrArg Prod.snd h :))
  let back : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun x => (x.1, x.2 - 1)
  have hback : ∀ x, D.turn (back x) = x ∧ back (D.turn x) = x := fun x =>
    ⟨Prod.ext rfl (sub_add_cancel _ _), Prod.ext rfl (add_sub_cancel_right _ _)⟩
  have hbinj : back.Injective := fun x y h => by
    have := congrArg D.turn h
    rwa [(hback x).1, (hback y).1] at this
  have hconj : ∀ x, D.reflectSlots p (back x) = (D.turnedOver p).turn (D.reflectSlots p x) := fun x =>
    Prod.ext rfl (sub_sub_eq_add_sub _ _ _ |>.trans (add_sub_right_comm _ _ _))
  have hP : numClassesUnder (D.turnedOver p).edge (D.turnedOver p).turn =
      numClassesUnder D.edge D.turn := by
    refine (numClassesUnder_congr (α := Fin D.numCrossings × Fin 4) (D.reflectSlots p)
      (D.reflectSlots_edge p) hconj).symm.trans ?_
    refine numClassesUnder_congr_generated D.edge.injective hbinj D.edge.injective hinj
      fun x y => ⟨fun h => ?_, fun h => ?_⟩
    all_goals
      induction h with
      | rel a b h =>
        rcases h with rfl | rfl
        · exact .rel _ _ (Or.inl rfl)
        · refine .symm _ _ (.rel _ _ (Or.inr ?_))
          first | exact (hback a).1 | exact (hback a).2
      | refl a => exact .refl a
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hF : (D.turnedOver p).numFaces = D.numFaces := by
    let e : Equiv.Perm (Fin D.numCrossings × Fin 4) :=
      D.edge.trans ⟨back, D.turn, fun x => (hback x).1, fun x => (hback x).2⟩
    refine (numClassesUnder_congr (α := Fin D.numCrossings × Fin 4) (f := e) (g := id)
      (D.reflectSlots p) (fun x => ?_) fun _ => rfl).symm.trans ?_
    · exact (hconj _).trans (congrArg _ (D.reflectSlots_edge p x))
    rw [numClassesUnder_symm]
    refine numClassesUnder_congr D.edge (fun x => ?_) fun _ => rfl
    show D.edge (D.edge.symm (D.turn x)) = D.turn (D.edge (D.edge x))
    rw [Equiv.apply_symm_apply, D.edge_edge]
  show (D.turnedOver p).numFaces = D.numCrossings + 2 * _
  rw [hF, hP]
  exact hD

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The oriented diagram turned over, with the signs and the directions unchanged. -/
def turnedOver : LinkDiagram where
  toUnorientedDiagram := D.toUnorientedDiagram.turnedOver D.isPositive
  isPositive := D.isPositive
  edge_outgoing x := by
    obtain ⟨c, s⟩ := x
    have h := D.edge_outgoing (c, (if D.isPositive c then 3 else 1) - s)
    show (![false, D.isPositive (D.edge (D.reflectSlots D.isPositive (c, s))).1, true,
      !D.isPositive (D.edge (D.reflectSlots D.isPositive (c, s))).1]
      ((D.reflectSlots D.isPositive (D.edge (D.reflectSlots D.isPositive (c, s)))).2)) = _
    simp only [UnorientedDiagram.reflectSlots_apply] at h ⊢
    generalize D.edge (c, (if D.isPositive c then 3 else 1) - s) = y at h ⊢
    obtain ⟨c', s'⟩ := y
    simp only at h ⊢
    generalize D.isPositive c = p at h ⊢
    generalize D.isPositive c' = p' at h ⊢
    revert h
    revert s s' p p'
    decide

end LinkDiagram

end Canon
