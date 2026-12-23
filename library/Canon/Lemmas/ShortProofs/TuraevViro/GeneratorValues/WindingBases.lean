/-
The first sides for the two erasures on the tube with two edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.RebaseState
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingMap
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeInsertion
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# Winding the edge of a tube

On the tube with the edge `e` and the edge `e'` wound once more around it, first sides are chosen
so that both edges may be erased, and so that the sides read from them start at the erased edge.

## Main definitions

* `windColours`: the colours of the 2-cells of the tube with two edges.
* `windBase₁`, `windBase₂`, `tubeBase'`: the first sides.

## Main results

* `eraseCompatible_windMap`, `eraseCompatible_windMap_inclusion`: the two erasures.
* `walk_windBase₁_left`, `walk_windBase₂_left`, `walk_tubeBase'`: the sides from the new first sides.
-/

universe w v u t

open CategoryTheory MonoidalCategory StringNet TensorCat

namespace ShortProofs.TuraevViroExtended

open CombinatorialMapB Equiv Function

section Walk

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The walk from a side that begins the second part of a walk is the rotated walk. -/
theorem walk_of_eq_append {d d' : D} {L₁ L₂ : List D} (h : walk M d = L₁ ++ d' :: L₂) :
    walk M d' = d' :: L₂ ++ L₁ := by
  have hlt : L₁.length < minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := by
    have := congrArg List.length h
    simp only [walk, List.length_iterate, List.length_append, List.length_cons] at this
    omega
  have hd : (⇑(M.rot⁻¹ * M.flip))^[L₁.length] d = d' := by
    have h1 : (walk M d)[L₁.length]'(by
        simp only [walk, List.length_iterate]; omega) = d' := by
      simp [h]
    simpa only [walk, List.getElem_iterate] using h1
  have hp : minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d' = minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := by
    rw [← hd]
    exact minimalPeriod_apply_iterate ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d) _
  calc
    walk M d' = (walk M d).rotate L₁.length := by
      dsimp only [walk]
      rw [hp, ← hd, iterate_iterate_minimalPeriod]
    _ = _ := by rw [h, List.rotate_append_length_eq]

/-- Turning a vertex from the first part of a walk to the second, by the two parts. -/
theorem turnWalk_eq_turnList {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] (A : D → C) {d d' : D}
    (hf : M.face d = M.face d') {L₁ L₂ : List D} (h : walk M d = L₁ ++ d' :: L₂) :
    turnWalk M A hf = turnList A L₁ (d' :: L₂) h (walk_of_eq_append h) := by
  have hlen := congrArg List.length h
  simp only [walk, List.length_iterate, List.length_append, List.length_cons] at hlen
  have hd : (⇑(M.rot⁻¹ * M.flip))^[L₁.length] d = d' := by
    have h1 : (walk M d)[L₁.length]'(by
        simp only [walk, List.length_iterate]; omega) = d' := by
      simp [h]
    simpa only [walk, List.getElem_iterate] using h1
  have h12 : List.iterate (⇑(M.rot⁻¹ * M.flip)) d L₁.length = L₁ ∧
      List.iterate (⇑(M.rot⁻¹ * M.flip)) d' (L₂.length + 1) = d' :: L₂ := by
    have h1 : List.iterate (⇑(M.rot⁻¹ * M.flip)) d (L₁.length + (L₂.length + 1)) =
        L₁ ++ d' :: L₂ := by
      rw [← hlen]
      exact h
    rw [List.iterate_add, hd] at h1
    exact List.append_inj h1 (by simp)
  exact turnWalk_eq A hf (n := L₁.length + (L₂.length + 1)) hlen (by omega) hd h12.1
    (by rw [Nat.add_sub_cancel_left]; exact h12.2) h (walk_of_eq_append h)

end Walk

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {f g : F} (h : f ≠ g)

/-- The colours of the 2-cells of the tube with two edges: both parts of the tube are ordinary. -/
noncomputable def windColours {C : Type u} [Category.{v} C] [MonoidalCategory C] (f g : F)
    (Y : F → Option (Center C)) (a : F) : Option (Center C) :=
  open Classical in if a = f ∨ a = g then none else Y a

/-- The first sides with the second edge first. -/
noncomputable def windBase₁ :
    {b : F → (D ⊕ Bool) ⊕ Bool // ∀ a, (windMap M base h).face (b a) = a} :=
  open Classical in
  ⟨fun a => if a = f then Sum.inr false else if a = g then Sum.inr true
      else Sum.inl (Sum.inl (base.1 a)), fun a => by
    show windFace M f g _ = a
    dsimp only
    split_ifs with h1 h2
    · exact h1.symm
    · exact h2.symm
    · exact base.2 a⟩

/-- The first sides with the first edge first. -/
noncomputable def windBase₂ :
    {b : F → (D ⊕ Bool) ⊕ Bool // ∀ a, (windMap M base h).face (b a) = a} :=
  open Classical in
  ⟨fun a => if a = f then Sum.inl (Sum.inr true) else if a = g then Sum.inl (Sum.inr false)
      else Sum.inl (Sum.inl (base.1 a)), fun a => by
    show windFace M f g _ = a
    dsimp only
    split_ifs with h1 h2
    · exact h1.symm
    · exact h2.symm
    · exact base.2 a⟩

/-- The first sides of the tube with the edge, backwards, first. -/
noncomputable def tubeBase' :
    {b : {a : F // a ≠ g} → D ⊕ Bool // ∀ a, (tubeMap M base h).face (b a) = a} :=
  open Classical in
  ⟨fun a => if a.1 = f then Sum.inr true else Sum.inl (base.1 a.1), fun a => Subtype.ext <| by
    classical
    change (tubeFace M h _ : F) = a.1
    dsimp only
    split_ifs with h1
    · rw [coe_tubeFace]
      simp [h, h1]
    · rw [coe_tubeFace]
      simp [base.2, a.2]⟩

/-- The sides of the first 2-cell from the second edge. -/
theorem walk_windBase₁_left :
    walk (windMap M base h) (Sum.inr false) =
      Sum.inr false :: Sum.inl (Sum.inr true) ::
        (walk M (base.1 f)).map (Sum.inl ∘ Sum.inl) :=
  walk_of_eq_append (walk_windMap_left M base h)

/-- The sides of the second 2-cell from the second edge. -/
theorem walk_windBase₁_right :
    walk (windMap M base h) (Sum.inr true) =
      Sum.inr true :: Sum.inl (Sum.inr false) ::
        (walk M (base.1 g)).map (Sum.inl ∘ Sum.inl) :=
  walk_of_eq_append (walk_windMap_right M base h)

/-- The sides of the first 2-cell from the first edge. -/
theorem walk_windBase₂_left :
    walk (windMap M base h) (Sum.inl (Sum.inr true)) =
      Sum.inl (Sum.inr true) ::
        ((walk M (base.1 f)).map (Sum.inl ∘ Sum.inl) ++ [Sum.inr false]) :=
  (walk_of_eq_append (L₁ := (walk M (base.1 f)).map (Sum.inl ∘ Sum.inl) ++ [Sum.inr false])
    (L₂ := []) ((walk_windMap_left M base h).trans (by simp))).trans (by simp)

/-- The sides of the second 2-cell from the first edge. -/
theorem walk_windBase₂_right :
    walk (windMap M base h) (Sum.inl (Sum.inr false)) =
      Sum.inl (Sum.inr false) ::
        ((walk M (base.1 g)).map (Sum.inl ∘ Sum.inl) ++ [Sum.inr true]) :=
  (walk_of_eq_append (L₁ := (walk M (base.1 g)).map (Sum.inl ∘ Sum.inl) ++ [Sum.inr true])
    (L₂ := []) ((walk_windMap_right M base h).trans (by simp))).trans (by simp)

/-- The sides of the tube from the edge, backwards. -/
theorem walk_tubeBase' :
    walk (tubeMap M base h) (Sum.inr true) =
      Sum.inr true :: ((walk M (base.1 f)).map Sum.inl ++
        Sum.inr false :: (walk M (base.1 g)).map Sum.inl) :=
  (walk_of_eq_append (L₁ := (walk M (base.1 f)).map Sum.inl ++
      Sum.inr false :: (walk M (base.1 g)).map Sum.inl) (L₂ := [])
    ((walk_tubeMap M base h).trans (by simp))).trans (by simp)

section Erasure

variable {M} (o : StringNet.Orientation M) (hv : M.vert (base.1 f) ≠ M.vert (base.1 g))
include hv

/-- The erasure of the second edge. -/
theorem eraseCompatible_windMap :
    EraseCompatible (windMap M base h) (tubeMap M base h) Sum.inl (Sum.inr false)
      (windOrientation base h o) (tubeOrientation base o h) (windBase₁ M base h).1
      (tubeBase' M base h).1 := by
  classical
  refine ⟨windMap_isEdgeErasure M base h hv, fun _ => rfl, if_pos rfl,
    (if_neg h.symm).trans (if_pos rfl), (tubeBase' M base h).2, fun a => ?_⟩
  by_cases ha : a.1 = f
  · refine Or.inl ?_
    rw [windMap_step, windStep_inr_false]
    exact congrArg Sum.inl (if_pos ha)
  · refine Or.inr ?_
    simp only [tubeBase', if_neg ha]
    show (windBase₁ M base h).1 (M.face (base.1 a.1)) = _
    rw [base.2]
    exact (if_neg ha).trans (if_neg a.2)

/-- The erasure of the first edge. -/
theorem eraseCompatible_windMap_inclusion :
    EraseCompatible (windMap M base h) (tubeMap M base h) windInclusion (Sum.inl (Sum.inr true))
      (windOrientation base h o) (tubeOrientation base o h) (windBase₂ M base h).1
      (tubeBase M base h).1 := by
  classical
  refine ⟨windMap_isEdgeErasure_inclusion M base h hv, ?_, if_pos rfl,
    (if_neg h.symm).trans (if_pos rfl), (tubeBase M base h).2, fun a => ?_⟩
  · rintro (x | (_ | _)) <;> rfl
  · by_cases ha : a.1 = f
    · refine Or.inl ?_
      rw [windMap_step, windStep_inl_inr_true]
      simp [tubeBase, windInclusion, ha]
    · refine Or.inr ?_
      show (windBase₂ M base h).1 (M.face (base.1 a.1)) = _
      rw [base.2]
      exact (if_neg ha).trans (if_neg a.2)

/-- The 2-cell of the tube that a 2-cell becomes when the second edge is erased. -/
theorem coe_faceMap_windMap [DecidableEq F] (a : F) :
    ((windMap_isEdgeErasure M base h hv).faceMap a : F) = if a = g then f else a := by
  have h1 := (windMap_isEdgeErasure M base h hv).faceMap_face (Sum.inl (base.1 a))
  change (windMap_isEdgeErasure M base h hv).faceMap (M.face (base.1 a)) =
    tubeFace M h (Sum.inl (base.1 a)) at h1
  rw [base.2] at h1
  rw [h1, coe_tubeFace]
  simp [base.2]

/-- The 2-cell of the tube that a 2-cell becomes when the first edge is erased. -/
theorem coe_faceMap_windMap_inclusion [DecidableEq F] (a : F) :
    ((windMap_isEdgeErasure_inclusion M base h hv).faceMap a : F) = if a = g then f else a := by
  have h1 := (windMap_isEdgeErasure_inclusion M base h hv).faceMap_face (Sum.inl (base.1 a))
  change (windMap_isEdgeErasure_inclusion M base h hv).faceMap (M.face (base.1 a)) =
    tubeFace M h (Sum.inl (base.1 a)) at h1
  rw [base.2] at h1
  rw [h1, coe_tubeFace]
  simp [base.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y : F → Option (Center C))

/-- The colours pulled back along the erasure of the second edge. -/
theorem tubeColours_faceMap (a : F) :
    tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap a) = windColours f g Y a := by
  classical
  simp only [tubeColours, windColours, coe_faceMap_windMap base h hv]
  by_cases hg : a = g <;> by_cases hf : a = f <;> simp_all

/-- The colours pulled back along the erasure of the first edge. -/
theorem tubeColours_faceMap_inclusion (a : F) :
    tubeColours f g Y ((windMap_isEdgeErasure_inclusion M base h hv).faceMap a) =
      windColours f g Y a := by
  classical
  simp only [tubeColours, windColours, coe_faceMap_windMap_inclusion base h hv]
  by_cases hg : a = g <;> by_cases hf : a = f <;> simp_all

/-- The tube is ordinary after erasing the second edge. -/
theorem tubeColours_faceMap_face :
    tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap
      ((windMap M base h).face (Sum.inr false))) = none := by
  classical
  exact (tubeColours_faceMap base h hv Y f).trans (if_pos (Or.inl rfl))

/-- The tube is ordinary after erasing the first edge. -/
theorem tubeColours_faceMap_inclusion_face :
    tubeColours f g Y ((windMap_isEdgeErasure_inclusion M base h hv).faceMap
      ((windMap M base h).face (Sum.inl (Sum.inr true)))) = none := by
  classical
  exact (tubeColours_faceMap_inclusion base h hv Y f).trans (if_pos (Or.inl rfl))

end Erasure

end ShortProofs.TuraevViroExtended
