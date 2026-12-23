import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.TuraevViro.EdgeClasses
import Canon.TuraevViro.Cobordism

/-!
# The cylinder over a loop on the sphere

A loop at one vertex decomposes the sphere into two faces, each with one side. The cylinder over
this surface has two 3-cells, one over each face, glued along the face over the loop. It is a
cobordism from the loop to itself. Each edge of its boundary has its two sides in different 3-cells.

## Main definitions

* `TuraevViro.dumbbellSphere`: the boundary of either 3-cell.
* `TuraevViro.loopCylinderManifold`: the cylinder as a manifold glued from 3-cells.
* `TuraevViro.loopCylinder`: the cylinder as a cobordism.

## Main results

* `TuraevViro.loopCylinder_side_flip_ne`: reversing an edge of the boundary on the surface never
  agrees with reversing it within a 3-cell.
* `TuraevViro.loopCylinder_vertical`: each dart of one end lies over the same dart of the other.
-/

namespace TuraevViro

open CombinatorialMapB

/-- Two loops on the sphere joined by an edge: two faces with one side and one face with four. -/
def dumbbellSphere : CombinatorialMapB (Fin 6) (Fin 2) (Fin 3) (Fin 3) :=
  ofTables ⟨![1, 4, 3, 5, 0, 2], ![4, 0, 5, 2, 1, 3], by decide, by decide⟩
    ⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩
    ![0, 0, 1, 1, 0, 1] ![0, 0, 1, 1, 2, 2] ![0, 2, 1, 2, 2, 2] 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem hasGenus_dumbbellSphere : dumbbellSphere.HasGenus 0 :=
  ⟨⟨0⟩, connected_of_parent dumbbellSphere 0 ![0, 0, 5, 2, 1, 4] ![0, 1, 4, 5, 2, 3] (by decide),
    by simp⟩

/-- The cells of the cylinder over a loop on the sphere: over each of the two faces a 3-cell bounded
by two loops joined by an edge. The faces with four sides are glued. -/
@[reducible]
def loopCylinderCells : CellGluing where
  Cell := Bool
  Dart _ := Fin 6
  Vertex _ := Fin 2
  Edge _ := Fin 3
  Face _ := Fin 3
  sphere _ := dumbbellSphere
  hasGenus_sphere _ := hasGenus_dumbbellSphere
  glue :=
    { toFun := fun x => ⟨xor (![false, true, false, true, true, true] x.2) x.1,
        ![0, 1, 2, 3, 5, 4] x.2⟩
      invFun := fun x => ⟨xor (![false, true, false, true, true, true] x.2) x.1,
        ![0, 1, 2, 3, 5, 4] x.2⟩
      left_inv := by decide
      right_inv := by decide }
  glue_glue := by decide
  glue_next_eq_iff := by decide
  next_glue_next := by decide
  face_glue_ne := by decide

/-- The oriented edges of the cylinder over a loop, two for each loop and two for the vertical
edge. -/
def loopCylinderEdge (x : Σ _ : Bool, Fin 6) : Bool × Fin 3 :=
  ![(x.1, 0), (!x.1, 0), (x.1, 1), (!x.1, 1), (false, 2), (true, 2)] x.2

/-- The darts of the cylinder over a loop that run along the same oriented edge. -/
theorem loopCylinderCells_direction {x y : Σ _ : Bool, Fin 6} :
    Quot.mk loopCylinderCells.SameDirection x = Quot.mk loopCylinderCells.SameDirection y ↔
      loopCylinderEdge x = loopCylinderEdge y := by
  let rep (b : Bool × Fin 3) : Σ _ : Bool, Fin 6 := ![⟨b.1, 0⟩, ⟨b.1, 2⟩, ⟨false, cond b.1 5 4⟩] b.2
  have h₁ : ∀ a b, loopCylinderCells.SameDirection a b →
      loopCylinderEdge a = loopCylinderEdge b := by
    rintro a _ ⟨h, rfl⟩
    unfold CellGluing.IsInterior at h
    revert a
    decide
  have h₃ (a : Σ _ : Bool, Fin 6) : Quot.mk loopCylinderCells.SameDirection a =
      Quot.mk _ (rep (loopCylinderEdge a)) := by
    have h : ∀ a, rep (loopCylinderEdge a) = a ∨ (loopCylinderCells.glue a ≠ a ∧
        rep (loopCylinderEdge a) = loopCylinderCells.flip (loopCylinderCells.glue a)) := by
      decide
    obtain h | h := h a
    · rw [h]
    · exact Quot.sound h
  exact ⟨fun h => congrArg (Quot.lift loopCylinderEdge h₁) h, fun h => (h₃ x).trans
    ((congrArg (fun b => Quot.mk _ (rep b)) h).trans (h₃ y).symm)⟩

/-- In the cylinder over a loop the vertices of the two 3-cells are identified. -/
theorem loopCylinderCells_vertex {x y : Σ _ : Bool, Fin 2} :
    Quot.mk loopCylinderCells.SameVertex x = Quot.mk loopCylinderCells.SameVertex y ↔
      x.2 = y.2 := by
  have h₁ : ∀ a b, loopCylinderCells.SameVertex a b → a.2 = b.2 := by
    rintro _ _ ⟨d, h, rfl, rfl⟩
    unfold CellGluing.IsInterior at h
    revert d
    decide
  have h₃ (a : Σ _ : Bool, Fin 2) :
      Quot.mk loopCylinderCells.SameVertex a = Quot.mk _ (⟨false, a.2⟩ : Σ _ : Bool, Fin 2) := by
    have h : ∀ a : Σ _ : Bool, Fin 2, a = ⟨false, a.2⟩ ∨ ∃ d : Σ _ : Bool, Fin 6,
        loopCylinderCells.glue d ≠ d ∧ a = ⟨d.1, dumbbellSphere.vert d.2⟩ ∧
          ⟨false, a.2⟩ = (⟨(loopCylinderCells.flip (loopCylinderCells.glue d)).1,
            dumbbellSphere.vert (loopCylinderCells.flip (loopCylinderCells.glue d)).2⟩ :
              Σ _ : Bool, Fin 2) := by
      decide
    obtain h | h := h a
    · exact congrArg _ h
    · exact Quot.sound h
  exact ⟨fun h => congrArg (Quot.lift (·.2) h₁) h, fun h => (h₃ x).trans
    ((congrArg (fun b => Quot.mk _ (⟨false, b⟩ : Σ _ : Bool, Fin 2)) h).trans (h₃ y).symm)⟩

/-- The cylinder over a loop on the sphere. -/
@[reducible]
def loopCylinderManifold : CombinatorialThreeManifold where
  toCellGluing := loopCylinderCells
  twiceLinkEulerChar_eq v := by
    induction v using Quot.ind with
    | mk w =>
      have h₀ : ∀ a : Fin 2, loopCylinderCells.glue ⟨false, ![0, 2] a⟩ = ⟨false, ![0, 2] a⟩ ∧
          dumbbellSphere.vert (![0, 2] a) = a := by decide
      have hb : loopCylinderCells.IsBoundaryVertex (Quot.mk _ w) :=
        ⟨⟨false, ![0, 2] w.2⟩, fun h => h (h₀ w.2).1, loopCylinderCells_vertex.2 (h₀ w.2).2⟩
      refine ⟨fun _ => ?_, fun h => absurd hb h⟩
      let f : Quot loopCylinderCells.SameDirection → Bool × Fin 3 := Quot.lift loopCylinderEdge
        fun _ _ h => loopCylinderCells_direction.1 (Quot.sound h)
      have hf : Function.Injective f := by
        rintro ⟨x⟩ ⟨y⟩ h
        exact loopCylinderCells_direction.2 h
      have e₁ (s : Finset (Σ _ : Bool, Fin 6)) :
          (Quot.mk loopCylinderCells.SameDirection '' s).ncard =
            (s.image loopCylinderEdge).card := by
        refine (Set.ncard_image_of_injective _ hf).symm.trans ?_
        rw [Set.image_image, ← Set.ncard_coe_finset, Finset.coe_image]
      have hv (d : Σ _ : Bool, Fin 6) : loopCylinderCells.vertexOf d = Quot.mk _ w ↔
          dumbbellSphere.vert d.2 = w.2 := loopCylinderCells_vertex
      have e₂ : {d | loopCylinderCells.vertexOf d = Quot.mk _ w} =
          ↑({d | dumbbellSphere.vert d.2 = w.2} : Finset (Σ _ : Bool, Fin 6)) := by
        ext d
        simp [hv]
      have e₃ : {d | loopCylinderCells.vertexOf d = Quot.mk _ w ∧ loopCylinderCells.IsInterior d} =
          ↑({d | dumbbellSphere.vert d.2 = w.2 ∧ loopCylinderCells.glue d ≠ d} :
            Finset (Σ _ : Bool, Fin 6)) := by
        ext d
        simp [hv, CellGluing.IsInterior]
      have e₄ : {d | loopCylinderCells.vertexOf d = Quot.mk _ w ∧
          ¬ loopCylinderCells.IsInterior d} =
          ↑({d | dumbbellSphere.vert d.2 = w.2 ∧ ¬ loopCylinderCells.glue d ≠ d} :
            Finset (Σ _ : Bool, Fin 6)) := by
        ext d
        simp [hv, CellGluing.IsInterior]
      have e₅ : {x : Σ p, loopCylinderCells.Vertex p | Quot.mk loopCylinderCells.SameVertex x =
          Quot.mk _ w} = ↑({x | x.2 = w.2} : Finset (Σ _ : Bool, Fin 2)) := by
        ext x
        simpa using loopCylinderCells_vertex
      have h : ∀ a : Fin 2, 2 * (((({d | dumbbellSphere.vert d.2 = a} : Finset
            (Σ _ : Bool, Fin 6)).image loopCylinderEdge).card : ℕ) : ℤ) -
          (({d | dumbbellSphere.vert d.2 = a ∧ loopCylinderCells.glue d ≠ d} : Finset
            (Σ _ : Bool, Fin 6)).card : ℤ) - 2 * (({d | dumbbellSphere.vert d.2 = a ∧
              ¬ loopCylinderCells.glue d ≠ d} : Finset (Σ _ : Bool, Fin 6)).card : ℤ) +
          2 * (({x | x.2 = a} : Finset (Σ _ : Bool, Fin 2)).card : ℤ) = 2 := by decide
      unfold CellGluing.twiceLinkEulerChar
      rw [e₂, e₃, e₄, e₅, e₁, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact h w.2

/-- The free side of the cylinder over a loop on which a dart of one of its two ends lies. The first
end is seen from the other side, so there a dart lies in the 3-cell over the other face. -/
def loopCylinderSide : Fin 2 ⊕ Fin 2 → Σ _ : Bool, Fin 6 :=
  Sum.elim ![⟨true, 0⟩, ⟨false, 0⟩] ![⟨false, 2⟩, ⟨true, 2⟩]

/-- The cylinder over a loop on the sphere, as a cobordism from the loop to itself. -/
@[reducible]
def loopCylinder : CombinatorialCobordism loopSphere loopSphere where
  manifold := loopCylinderManifold
  side :=
    { toFun := fun x => ⟨loopCylinderSide x, not_not.2 (by revert x; decide)⟩
      invFun := fun x => cond (x.1.2 == 0) (.inl (cond x.1.1 0 1)) (.inr (cond x.1.1 1 0))
      left_inv := by decide
      right_inv := fun x => Subtype.ext <| by
        have h : ∀ d : Σ _ : Bool, Fin 6, loopCylinderCells.glue d = d → loopCylinderSide
            (cond (d.2 == 0) (.inl (cond d.1 0 1)) (.inr (cond d.1 1 0))) = d := by decide
        exact h x.1 (not_not.1 x.2) }
  step_inl := by decide
  step_inr := by decide
  flip_class x := Quot.eqvGen_exact (loopCylinderCells_direction.2 (by revert x; decide))

/-- In the cylinder over a loop the two sides of an edge of the boundary lie in different 3-cells,
so reversing the edge on the surface does not reverse the side within its 3-cell. -/
theorem loopCylinder_side_flip_ne (x : Fin 2 ⊕ Fin 2) :
    (loopCylinder.side (Sum.map loopSphere.flip loopSphere.flip x)).1 ≠
      loopCylinderCells.flip (loopCylinder.side x).1 := by
  revert x
  decide

/-- The side of the vertical 2-cell that runs backwards along a dart at the first end runs forwards
along the same dart at the second end. -/
theorem loopCylinder_vertical (d : Fin 2) :
    Quot.mk loopCylinderCells.SameDirection (loopCylinderCells.step (loopCylinderCells.step
      (loopCylinderCells.flip (loopCylinder.side (.inl d)).1))) =
      Quot.mk _ (loopCylinder.side (.inr d)).1 :=
  loopCylinderCells_direction.2 (by revert d; decide)

end TuraevViro
