import Canon.Lemmas.StringNet.FaceDuality
import Canon.Lemmas.TuraevViro.SmallManifolds

/-!
# The double of a ball

A cell decomposition of the sphere bounds a ball, and two such balls with mirror boundaries glue
to the 3-sphere. The tetrahedron gives the smallest triangulated examples.

## Main definitions

* `TuraevViro.doubleBall`: the 3-sphere glued from a ball and its mirror image.

## Main results

* `TuraevViro.doubleBall_twiceVertexNumber`, `TuraevViro.freeBall_twiceVertexNumber`.
-/

namespace TuraevViro

open CombinatorialMapB

/-- The tetrahedron has genus zero. -/
theorem hasGenus_tetrahedron : tetrahedron.HasGenus 0 :=
  ⟨⟨0⟩, tetrahedron_connected, by simp⟩

section Double

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (hN : N.HasGenus 0)

/-- The cells of the double of a ball: two 3-cells bounded by `N` and by its mirror image, with
each 2-cell glued to its image. -/
@[reducible]
def doubleBallCells : CellGluing where
  Cell := Bool
  Dart _ := D
  Vertex _ := V
  Edge _ := E
  Face _ := F
  sphere p := cond p N N.mirror
  hasGenus_sphere p := by cases p <;> [exact hN.mirror; exact hN]
  glue :=
    { toFun := fun x => ⟨!x.1, N.flip x.2⟩
      invFun := fun x => ⟨!x.1, N.flip x.2⟩
      left_inv := fun x => Sigma.ext (Bool.not_not x.1) (heq_of_eq (N.flip_flip x.2))
      right_inv := fun x => Sigma.ext (Bool.not_not x.1) (heq_of_eq (N.flip_flip x.2)) }
  glue_glue x := Sigma.ext (Bool.not_not x.1) (heq_of_eq (N.flip_flip x.2))
  glue_next_eq_iff x := by
    refine iff_of_false (fun h => ?_) fun h => ?_ <;>
      exact Bool.not_ne_self _ (congrArg Sigma.fst h)
  next_glue_next := by
    rintro ⟨p, d⟩ -
    cases p
    · refine Sigma.ext rfl (heq_of_eq ?_)
      change N.rot⁻¹ (N.flip (N.flip (N.rot⁻¹⁻¹ (N.flip d)))) = N.flip d
      rw [N.flip_flip, inv_inv, Equiv.Perm.inv_eq_iff_eq]
    · refine Sigma.ext rfl (heq_of_eq ?_)
      change N.rot⁻¹⁻¹ (N.flip (N.flip (N.rot⁻¹ (N.flip d)))) = N.flip d
      rw [N.flip_flip, inv_inv]
      exact N.rot.apply_symm_apply _
  face_glue_ne x _ h := Bool.not_ne_self _ (congrArg Sigma.fst h)

/-- Nothing is free in the double of a ball. -/
theorem doubleBallCells_isInterior (d : Σ _ : Bool, D) :
    (doubleBallCells N hN).IsInterior d := fun h => Bool.not_ne_self _ (congrArg Sigma.fst h)

/-- In the double of a ball, a vertex of one sphere is the same as its image alone. -/
theorem doubleBallCells_vertex (w w' : Σ _ : Bool, V) :
    Quot.mk (doubleBallCells N hN).SameVertex w = Quot.mk (doubleBallCells N hN).SameVertex w' ↔
      w.2 = w'.2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · replace h := Quot.eqvGen_exact h
    induction h with
    | rel x y h =>
      obtain ⟨⟨p, d⟩, -, rfl, rfl⟩ := h
      cases p <;> exact congrArg N.vert (N.flip_flip d).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · obtain ⟨p, a⟩ := w
    obtain ⟨q, c⟩ := w'
    obtain rfl : a = c := h
    rcases Bool.eq_or_eq_not q p with rfl | rfl
    · rfl
    · obtain ⟨d, rfl⟩ := N.vert_surjective a
      refine Quot.sound ⟨⟨p, d⟩, doubleBallCells_isInterior N hN _, ?_, ?_⟩
      · cases p <;> rfl
      · cases p <;> exact Sigma.ext rfl (heq_of_eq (congrArg N.vert (N.flip_flip d).symm))

/-- In the double of a ball, an oriented edge of one sphere is the same as its image alone. -/
theorem doubleBallCells_direction (x y : Σ _ : Bool, D) :
    Quot.mk (doubleBallCells N hN).SameDirection x =
      Quot.mk (doubleBallCells N hN).SameDirection y ↔ x.2 = y.2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · replace h := Quot.eqvGen_exact h
    induction h with
    | rel x y h =>
      obtain ⟨p, d⟩ := x
      rw [h.2]
      cases p <;> exact (N.flip_flip d).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · obtain ⟨p, a⟩ := x
    obtain ⟨q, c⟩ := y
    obtain rfl : a = c := h
    rcases Bool.eq_or_eq_not q p with rfl | rfl
    · rfl
    · exact Quot.sound ⟨doubleBallCells_isInterior N hN _,
        by cases p <;> exact Sigma.ext rfl (heq_of_eq (N.flip_flip a).symm)⟩

/-- The double of the ball bounded by a cell decomposition `N` of the sphere: the 3-sphere. -/
@[reducible]
def doubleBall : CombinatorialThreeManifold where
  toCellGluing := doubleBallCells N hN
  twiceLinkEulerChar_eq v := by
    have hint := doubleBallCells_isInterior N hN
    refine ⟨fun ⟨d, hd, _⟩ => absurd (hint d) hd, fun _ => ?_⟩
    induction v using Quot.ind with
    | mk w =>
      obtain ⟨p, a⟩ := w
      let S := {d : D | N.vert d = a}
      have hvert : ∀ x : Σ _ : Bool, D, ((doubleBallCells N hN).sphere x.1).vert x.2 = N.vert x.2 := by
        rintro ⟨q, d⟩
        cases q <;> rfl
      have hat : ∀ x, (doubleBallCells N hN).vertexOf x = Quot.mk _ ⟨p, a⟩ ↔ N.vert x.2 = a :=
        fun x => (doubleBallCells_vertex N hN _ _).trans (by rw [hvert])
      have e1 : {d | (doubleBallCells N hN).vertexOf d = Quot.mk _ ⟨p, a⟩} =
          (fun x : Σ _ : Bool, D => x.2) ⁻¹' S := Set.ext hat
      have e2 : {d | (doubleBallCells N hN).vertexOf d = Quot.mk _ ⟨p, a⟩ ∧
          (doubleBallCells N hN).IsInterior d} = (fun x : Σ _ : Bool, D => x.2) ⁻¹' S :=
        Set.ext fun d => ⟨fun h => (hat d).1 h.1, fun h => ⟨(hat d).2 h, hint d⟩⟩
      have e3 : {d | (doubleBallCells N hN).vertexOf d = Quot.mk _ ⟨p, a⟩ ∧
          ¬ (doubleBallCells N hN).IsInterior d} = ∅ :=
        Set.eq_empty_of_forall_notMem fun d h => h.2 (hint d)
      have e4 : {w | Quot.mk (doubleBallCells N hN).SameVertex w = Quot.mk _ ⟨p, a⟩} =
          {(⟨true, a⟩ : Σ _ : Bool, V), ⟨false, a⟩} := by
        ext ⟨q, c⟩
        rw [Set.mem_setOf_eq, doubleBallCells_vertex]
        cases q <;> simp [Sigma.ext_iff]
      have hdir : (Quot.mk (doubleBallCells N hN).SameDirection ''
          ((fun x : Σ _ : Bool, D => x.2) ⁻¹' S)).ncard = S.ncard := by
        rw [show Quot.mk (doubleBallCells N hN).SameDirection ''
            ((fun x : Σ _ : Bool, D => x.2) ⁻¹' S) =
          (fun d => Quot.mk (doubleBallCells N hN).SameDirection ⟨true, d⟩) '' S from ?_,
          Set.ncard_image_of_injective _ fun d d' h => (doubleBallCells_direction N hN _ _).1 h]
        ext z
        constructor
        · rintro ⟨⟨q, d⟩, hd, rfl⟩
          exact ⟨d, hd, (doubleBallCells_direction N hN _ _).2 rfl⟩
        · rintro ⟨d, hd, rfl⟩
          exact ⟨⟨true, d⟩, hd, rfl⟩
      have hpre : ((fun x : Σ _ : Bool, D => x.2) ⁻¹' S).ncard = 2 * S.ncard := by
        rw [show (fun x : Σ _ : Bool, D => x.2) ⁻¹' S =
          (fun x : Bool × D => (⟨x.1, x.2⟩ : Σ _ : Bool, D)) '' (Set.univ ×ˢ S) from ?_,
          Set.ncard_image_of_injective _ (fun x y h => by cases x; cases y; cases h; rfl),
          Set.ncard_prod]
        · simp
        · ext ⟨q, d⟩
          cases q <;> simp
      unfold CellGluing.twiceLinkEulerChar
      rw [e1, e2, e3, e4, hdir, hpre, Set.ncard_pair (by simp)]
      simp

/-- The double of a ball has an interior vertex for every vertex of its sphere. -/
theorem doubleBall_twiceVertexNumber : (doubleBall N hN).twiceVertexNumber = 2 * Nat.card V := by
  have hb : ∀ v : (doubleBall N hN).toCellGluing.MVertex,
      ¬ (doubleBall N hN).toCellGluing.IsBoundaryVertex v :=
    fun v ⟨d, hd, _⟩ => hd (doubleBallCells_isInterior N hN d)
  have e1 : {v : (doubleBall N hN).toCellGluing.MVertex |
      ¬ (doubleBall N hN).toCellGluing.IsBoundaryVertex v} = Set.univ := Set.eq_univ_of_forall hb
  have e2 : {v : (doubleBall N hN).toCellGluing.MVertex |
      (doubleBall N hN).toCellGluing.IsBoundaryVertex v} = ∅ := Set.eq_empty_of_forall_notMem hb
  have hbij : Function.Bijective
      (fun a : V => Quot.mk (doubleBallCells N hN).SameVertex ⟨true, a⟩) :=
    ⟨fun a c h => (doubleBallCells_vertex N hN _ _).1 h, fun v => by
      induction v using Quot.ind with
      | mk w => exact ⟨w.2, (doubleBallCells_vertex N hN _ _).2 rfl⟩⟩
  rw [CombinatorialThreeManifold.twiceVertexNumber, e1, e2, Set.ncard_univ, Set.ncard_empty,
    Nat.add_zero]
  exact congrArg (2 * ·) (Nat.card_eq_of_bijective _ hbij).symm

end Double

/-- The ball bounded by a cell decomposition of the sphere has a boundary vertex for every vertex
of the sphere. -/
theorem freeBall_twiceVertexNumber {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F)
    (hN : N.HasGenus 0) : (freeBall N hN).twiceVertexNumber = Nat.card V := by
  have hb : ∀ v : (freeBall N hN).toCellGluing.MVertex,
      (freeBall N hN).toCellGluing.IsBoundaryVertex v := fun v => by
    induction v using Quot.ind with
    | mk w =>
      obtain ⟨d, hd⟩ := N.vert_surjective w.2
      exact ⟨⟨(), d⟩, fun h => h rfl, congrArg (Quot.mk _) (congrArg (Sigma.mk ()) hd)⟩
  have e1 : {v : (freeBall N hN).toCellGluing.MVertex |
      ¬ (freeBall N hN).toCellGluing.IsBoundaryVertex v} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v h => h (hb v)
  have e2 : {v : (freeBall N hN).toCellGluing.MVertex |
      (freeBall N hN).toCellGluing.IsBoundaryVertex v} = Set.univ := Set.eq_univ_of_forall hb
  have hbij : Function.Bijective
      (fun a : V => Quot.mk (freeBallCells N hN).SameVertex ⟨(), a⟩) := by
    refine ⟨fun a c h => ?_, fun v => ?_⟩
    · have key : ∀ x y : Σ _ : Unit, V,
          Relation.EqvGen (freeBallCells N hN).SameVertex x y → x = y := fun x y h => by
        induction h with
        | rel x y h => exact absurd rfl h.choose_spec.1
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      exact congrArg Sigma.snd (key _ _ (Quot.eqvGen_exact h))
    · induction v using Quot.ind with
      | mk w => exact ⟨w.2, rfl⟩
  rw [CombinatorialThreeManifold.twiceVertexNumber, e1, e2, Set.ncard_univ, Set.ncard_empty,
    Nat.mul_zero, Nat.zero_add]
  exact (Nat.card_eq_of_bijective _ hbij).symm

end TuraevViro
