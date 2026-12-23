import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.StringNet.Walk
import Canon.TuraevViro.CombinatorialManifold

/-!
# Small combinatorial 3-manifolds

The ball bounded by any cell decomposition of the sphere, in particular by a loop, and the
3-sphere glued from two balls bounded by loops.

## Main definitions

* `TuraevViro.freeBall`: the ball with one 3-cell, whose 2-cells are all free.
* `TuraevViro.loopBall`: the ball with one edge, one vertex and two free 2-cells.
* `TuraevViro.twoBalls`: the 3-sphere with two 3-cells, two 2-cells, one edge and one vertex.
-/

namespace TuraevViro

open CombinatorialMapB

/-- The loop on the sphere has genus zero. -/
theorem hasGenus_loopSphere : loopSphere.HasGenus 0 := by
  refine ⟨⟨0⟩, fun d d' => ?_, by simp⟩
  refine ⟨if d = d' then 1 else loopSphere.flip, ?_, ?_⟩
  · split
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Or.inr rfl)
  · split
    · assumption
    · revert d d'; decide

/-- The figure eight on the sphere has genus zero. -/
theorem hasGenus_figureEightSphere : figureEightSphere.HasGenus 0 := by
  refine ⟨⟨0⟩, fun d d' => ⟨figureEightSphere.rot ^ (d'.val + 4 - d.val), ?_, ?_⟩, by simp⟩
  · exact pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _
  · revert d d'
    decide

/-- The cells of a ball: one 3-cell bounded by `N`, its 2-cells free. -/
@[reducible]
def freeBallCells {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (hN : N.HasGenus 0) :
    CellGluing where
  Cell := Unit
  Dart _ := D
  Vertex _ := V
  Edge _ := E
  Face _ := F
  sphere _ := N
  hasGenus_sphere _ := hN
  glue := 1
  glue_glue _ := rfl
  glue_next_eq_iff _ := iff_of_true rfl rfl
  next_glue_next _ h := absurd rfl h
  face_glue_ne _ h := absurd rfl h

/-- Nothing is identified in a ball with free 2-cells. -/
theorem eqvGen_freeBallCells {D V E F : Type} [Finite D] {N : CombinatorialMapB D V E F}
    {hN : N.HasGenus 0}
    {x y : Σ _ : Unit, D} (h : Relation.EqvGen (freeBallCells N hN).SameDirection x y) : x = y := by
  induction h with
  | rel x y h => exact absurd rfl h.1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The ball bounded by a cell decomposition `N` of the sphere, with all 2-cells free. -/
@[reducible]
def freeBall {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (hN : N.HasGenus 0) :
    CombinatorialThreeManifold where
  toCellGluing := freeBallCells N hN
  twiceLinkEulerChar_eq v := by
    have hf : ∀ d : Σ p, (freeBallCells N hN).Dart p, ¬ (freeBallCells N hN).IsInterior d :=
      fun d h => h rfl
    have hv : ∀ w w', Quot.mk (freeBallCells N hN).SameVertex w =
        Quot.mk (freeBallCells N hN).SameVertex w' ↔ w = w' := fun w w' => ⟨fun h => by
      replace h := Quot.eqvGen_exact h
      induction h with
      | rel x y h => exact absurd h.choose_spec.1 (hf _)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih', congrArg _⟩
    induction v using Quot.ind with
    | mk w =>
      have hb : (freeBallCells N hN).IsBoundaryVertex (Quot.mk _ w) := by
        obtain ⟨d, hd⟩ := N.vert_surjective w.2
        exact ⟨⟨(), d⟩, hf _, congrArg (Quot.mk _) (congrArg (Sigma.mk ()) hd)⟩
      refine ⟨fun _ => ?_, fun h => absurd hb h⟩
      have hinj : Function.Injective (Quot.mk (freeBallCells N hN).SameDirection) := fun x y h =>
        eqvGen_freeBallCells (Quot.eqvGen_exact h)
      have e2 : {d | (freeBallCells N hN).vertexOf d = Quot.mk _ w ∧
          (freeBallCells N hN).IsInterior d} = ∅ :=
        Set.eq_empty_of_forall_notMem fun d h => hf d h.2
      have e3 : {d | (freeBallCells N hN).vertexOf d = Quot.mk _ w ∧
          ¬ (freeBallCells N hN).IsInterior d} = {d | (freeBallCells N hN).vertexOf d = Quot.mk _ w} :=
        Set.ext fun d => ⟨And.left, fun h => ⟨h, hf d⟩⟩
      have e4 : {w' | Quot.mk (freeBallCells N hN).SameVertex w' = Quot.mk _ w} = {w} :=
        Set.ext fun w' => hv w' w
      unfold CellGluing.twiceLinkEulerChar
      rw [e2, e3, e4, Set.ncard_image_of_injective _ hinj]
      simp

/-- The cells of the ball: one 3-cell, its 2-cells free. -/
abbrev loopBallCells : CellGluing :=
  freeBallCells loopSphere hasGenus_loopSphere

/-- The cells of the 3-sphere: two 3-cells whose 2-cells are glued in pairs. -/
@[reducible]
def twoBallsCells : CellGluing where
  Cell := Bool
  Dart _ := Fin 2
  Vertex _ := Fin 1
  Edge _ := Fin 1
  Face _ := Fin 2
  sphere _ := loopSphere
  glue :=
    { toFun := fun x => ⟨!x.1, loopSphere.flip x.2⟩
      invFun := fun x => ⟨!x.1, loopSphere.flip x.2⟩
      left_inv := by decide
      right_inv := by decide }
  hasGenus_sphere _ := hasGenus_loopSphere
  glue_glue := by decide
  glue_next_eq_iff := by decide
  next_glue_next := by decide
  face_glue_ne := by decide

/-- The ball whose boundary sphere is cut by one loop into two free 2-cells. -/
abbrev loopBall : CombinatorialThreeManifold :=
  freeBall loopSphere hasGenus_loopSphere

/-- The 3-sphere glued from two balls. -/
@[reducible]
def twoBalls : CombinatorialThreeManifold where
  toCellGluing := twoBallsCells
  twiceLinkEulerChar_eq v := by
    have hint : ∀ d : Σ p, twoBallsCells.Dart p, twoBallsCells.IsInterior d := by
      unfold CellGluing.IsInterior; decide
    have hb : ¬ twoBallsCells.IsBoundaryVertex v := fun ⟨d, hd, _⟩ => hd (hint d)
    refine ⟨fun h => absurd h hb, fun _ => ?_⟩
    have hone : ∀ w w' : Σ p, twoBallsCells.Vertex p,
        Quot.mk twoBallsCells.SameVertex w = Quot.mk twoBallsCells.SameVertex w' := by
      have hs : ∀ (p : Bool) (a c : Fin 1), Quot.mk twoBallsCells.SameVertex ⟨p, a⟩ =
          Quot.mk twoBallsCells.SameVertex ⟨!p, c⟩ := fun p a c =>
        Quot.sound ⟨⟨p, 0⟩, hint _, Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)),
          Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))⟩
      rintro ⟨p, a⟩ ⟨q, c⟩
      rcases Bool.eq_or_eq_not q p with rfl | rfl
      · exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))
      · exact hs p a c
    have hall : ∀ d, twoBallsCells.vertexOf d = v := fun d => by
      induction v using Quot.ind with
      | mk w => exact hone _ w
    have hw : ∀ w, Quot.mk twoBallsCells.SameVertex w = v := fun w => by
      induction v using Quot.ind with
      | mk w' => exact hone w w'
    have himg : (Quot.mk twoBallsCells.SameDirection '' Set.univ).ncard = 2 := by
      rw [show Quot.mk twoBallsCells.SameDirection '' Set.univ =
        {Quot.mk _ ⟨true, 0⟩, Quot.mk _ ⟨true, 1⟩} from ?_, Set.ncard_pair ?_]
      · intro h
        have key : ∀ x y, Relation.EqvGen twoBallsCells.SameDirection x y → x.2 = y.2 := by
          intro x y h
          induction h with
          | rel x y h =>
            rw [h.2]
            exact (loopSphere.flip_flip x.2).symm
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
        exact absurd (key _ _ (Quot.eqvGen_exact h)) (by decide)
      · refine Set.eq_of_subset_of_subset ?_ (fun x hx => ?_)
        · rintro _ ⟨⟨p, d⟩, -, rfl⟩
          have hd : Quot.mk twoBallsCells.SameDirection ⟨p, d⟩ =
              Quot.mk twoBallsCells.SameDirection ⟨true, d⟩ := by
            cases p
            · exact Quot.sound ⟨hint _, Sigma.ext rfl (heq_of_eq (loopSphere.flip_flip d).symm)⟩
            · rfl
          rw [hd]
          fin_cases d <;> simp
        · obtain rfl | rfl := hx <;> exact ⟨_, trivial, rfl⟩
    have e1 : {d | twoBallsCells.vertexOf d = v} = Set.univ := Set.eq_univ_of_forall hall
    have e2 : {d | twoBallsCells.vertexOf d = v ∧ twoBallsCells.IsInterior d} = Set.univ :=
      Set.eq_univ_of_forall fun d => ⟨hall d, hint d⟩
    have e3 : {d | twoBallsCells.vertexOf d = v ∧ ¬ twoBallsCells.IsInterior d} = ∅ :=
      Set.eq_empty_of_forall_notMem fun d h => h.2 (hint d)
    have e4 : {w | Quot.mk twoBallsCells.SameVertex w = v} = Set.univ := Set.eq_univ_of_forall hw
    rw [CellGluing.twiceLinkEulerChar, e1, e2, e3, e4, himg]
    simp

/-- In the sphere from two balls nothing is free. -/
theorem twoBalls_isInterior : ∀ d, twoBalls.toCellGluing.IsInterior d := by
  change ∀ d, twoBallsCells.IsInterior d
  unfold CellGluing.IsInterior
  decide

/-- The sphere from two balls has one edge. -/
theorem twoBalls_edge : ∀ e e' : twoBalls.toCellGluing.MEdge, e = e' := by
  have h : ∀ w, Quot.mk twoBallsCells.SameEdge w =
      Quot.mk twoBallsCells.SameEdge ⟨true, (0 : Fin 1)⟩ := by
    rintro ⟨p, a⟩
    cases p
    · exact Quot.sound ⟨⟨false, (0 : Fin 2)⟩, twoBalls_isInterior _,
        Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _)),
        Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _))⟩
    · exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _)))
  intro e e'
  induction e using Quot.ind with
  | mk w => induction e' using Quot.ind with
    | mk w' => exact (h w).trans (h w').symm

/-- The sphere from two balls has one vertex, an interior one. -/
theorem twoBalls_twiceVertexNumber : twoBalls.twiceVertexNumber = 2 := by
  have hi : ∀ v : twoBalls.toCellGluing.MVertex, ¬ twoBalls.toCellGluing.IsBoundaryVertex v :=
    fun v ⟨d, hd, _⟩ => hd (twoBalls_isInterior d)
  have e1 : {v : twoBalls.toCellGluing.MVertex | ¬ twoBalls.toCellGluing.IsBoundaryVertex v} =
      {Quot.mk _ ⟨true, (0 : Fin 1)⟩} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hi _, fun v _ => ?_⟩
    induction v using Quot.ind with
    | mk w =>
      obtain ⟨p, a⟩ := w
      cases p
      · exact Quot.sound ⟨⟨false, (0 : Fin 2)⟩, twoBalls_isInterior _,
          Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _)),
          Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _))⟩
      · exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _)))
  have e2 : {v : twoBalls.toCellGluing.MVertex | twoBalls.toCellGluing.IsBoundaryVertex v} = ∅ :=
    Set.eq_empty_of_forall_notMem hi
  rw [CombinatorialThreeManifold.twiceVertexNumber, e1, e2]
  simp
  exact ⟨_, rfl⟩

/-- The empty boundary of the sphere from two balls. -/
instance : IsEmpty twoBalls.BoundaryFace :=
  ⟨fun t => by
    obtain ⟨x, hx⟩ := (twoBalls.sphere t.1.1).face_surjective t.1.2
    refine t.2 ⟨t.1.1, x⟩ (congrArg (Sigma.mk t.1.1) hx) ?_
    exact (show ∀ d, twoBallsCells.IsInterior d by unfold CellGluing.IsInterior; decide) _⟩

/-- The empty boundary of the sphere from two balls has no edge. -/
instance : IsEmpty twoBalls.BoundaryEdge :=
  ⟨fun e => by
    obtain ⟨d, hd, -⟩ := e.2
    exact hd ((show ∀ d, twoBallsCells.IsInterior d by unfold CellGluing.IsInterior; decide) d)⟩

end TuraevViro
