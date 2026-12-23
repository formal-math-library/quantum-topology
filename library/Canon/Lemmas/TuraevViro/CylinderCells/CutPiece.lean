/-
An edge is drawn on the boundary of a combinatorial 3-manifold.
-/
import Canon.Lemmas.CombinatorialMap.ErasureCorner
import Canon.Lemmas.TuraevViro.BoundaryPiece
import Canon.Lemmas.TuraevViro.CylinderCells.CutFace

/-!
# Drawing an edge on the boundary

When a part of the boundary of a combinatorial 3-manifold is drawn with one more edge, the free
2-cell of the 3-manifold below is cut.

## Main definitions

* `TuraevViro.BoundaryPiece.cutManifold`: the manifold with the new edge.
* `TuraevViro.BoundaryPiece.cut`: the finer surface as a part of its boundary.
* `TuraevViro.BoundaryPiece.keep`: another part of the boundary, which stays the same.
-/

namespace TuraevViro.BoundaryPiece

open Equiv CombinatorialMapB Function

variable {M : CombinatorialThreeManifold} {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
  {N : CombinatorialMapB D V E F} {N' : CombinatorialMapB D' V' E' F'} {ι : D → D'} {d : D'}
  (P : BoundaryPiece M N) (h : N'.IsEdgeErasure N ι d)

/-- The 3-cell below the face that is cut. -/
noncomputable def cutCell : M.Cell :=
  (P.side h.corner).1.1

/-- The first corner of the cut. -/
noncomputable def cutLeft : M.Dart (P.cutCell h) :=
  (P.side h.corner).1.2

include h in
/-- Both corners of the cut lie on one 2-cell. -/
theorem faceOf_corner : M.toCellGluing.faceOf (P.side h.corner).1 =
    M.toCellGluing.faceOf (P.side h.flip.corner).1 :=
  (P.faceOf_eq_iff _ _).2 h.face_corner

/-- The second corner lies on the same 3-cell. -/
theorem exists_cutRight : ∃ y : M.Dart (P.cutCell h),
    (P.side h.flip.corner).1 = ⟨P.cutCell h, y⟩ := by
  have h₁ := congrArg Sigma.fst (P.faceOf_corner h)
  change (P.side h.corner).1.1 = (P.side h.flip.corner).1.1 at h₁
  exact ⟨cast (congrArg M.Dart h₁.symm) (P.side h.flip.corner).1.2,
    Sigma.ext h₁.symm (cast_heq _ _).symm⟩

/-- The second corner of the cut. -/
noncomputable def cutRight : M.Dart (P.cutCell h) :=
  (P.exists_cutRight h).choose

/-- The side of the second corner. -/
theorem side_flip_corner : (P.side h.flip.corner).1 = ⟨P.cutCell h, P.cutRight h⟩ :=
  (P.exists_cutRight h).choose_spec

/-- The corner of the cut is free. -/
theorem not_isInterior_cutLeft : ¬ M.toCellGluing.IsInterior ⟨P.cutCell h, P.cutLeft h⟩ :=
  (P.side h.corner).2

/-- The cut stays in one 2-cell. -/
theorem face_cutLeft : (M.sphere (P.cutCell h)).face (P.cutLeft h) =
    (M.sphere (P.cutCell h)).face (P.cutRight h) := by
  have h₁ := P.faceOf_corner h
  rw [P.side_flip_corner h] at h₁
  exact eq_of_heq (Sigma.mk.inj h₁).2

variable (hP : ∀ a b, M.toCellGluing.vertexOf (P.side a).1 = M.toCellGluing.vertexOf (P.side b).1 →
  N.vert a = N.vert b)

include hP in
/-- The cut joins two vertices of the sphere. -/
theorem vert_cutLeft_ne : (M.sphere (P.cutCell h)).vert (P.cutLeft h) ≠
    (M.sphere (P.cutCell h)).vert (P.cutRight h) := fun e =>
  h.vert_corner_ne (hP _ _ (by
    rw [P.side_flip_corner h]
    exact congrArg (fun v => Quot.mk M.toCellGluing.SameVertex ⟨P.cutCell h, v⟩) e))

/-- The manifold with the new edge on its boundary. -/
noncomputable def cutManifold : CombinatorialThreeManifold :=
  M.cutFace (P.cutCell h) (P.not_isInterior_cutLeft h) (P.face_cutLeft h) (P.vert_cutLeft_ne h hP)

/-- The free sides of the manifold with the new edge. -/
noncomputable def cutFree : M.FreeDart ⊕ Bool ≃ (P.cutManifold h hP).FreeDart :=
  Equiv.ofBijective (Sum.elim
    (fun e => ⟨M.cutDart (P.cutCell h) (Sum.inl e.1), not_not.2
      ((M.cutGlue_inl_eq_iff _ _).2 (not_not.1 e.2))⟩)
    fun b => ⟨M.cutDart (P.cutCell h) (Sum.inr b), not_not.2 (M.cutGlue_inr _ b)⟩) <| by
    constructor
    · rintro (x | x) (y | y) hxy
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective
          ((M.cutDart _).injective (congrArg Subtype.val hxy))))
      · exact absurd ((M.cutDart _).injective (congrArg Subtype.val hxy)) Sum.inl_ne_inr
      · exact absurd ((M.cutDart _).injective (congrArg Subtype.val hxy)) Sum.inr_ne_inl
      · exact congrArg Sum.inr (Sum.inr_injective
          ((M.cutDart _).injective (congrArg Subtype.val hxy)))
    · rintro ⟨e, he⟩
      obtain ⟨e | b, rfl⟩ := (M.cutDart (P.cutCell h)).surjective e
      · exact ⟨Sum.inl ⟨e, not_not.2 ((M.cutGlue_inl_eq_iff _ _).1 (not_not.1 he))⟩, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩

/-- A side of the old surface on the manifold with the new edge. -/
theorem cutFree_inl (e : M.FreeDart) :
    (P.cutFree h hP (Sum.inl e)).1 = M.cutDart (P.cutCell h) (Sum.inl e.1) :=
  rfl

/-- Oriented edges of the manifold are oriented edges after the cut. -/
theorem eqvGen_cutDart {e e' : Σ q, M.Dart q}
    (he : Relation.EqvGen M.toCellGluing.SameDirection e e') :
    Relation.EqvGen (P.cutManifold h hP).toCellGluing.SameDirection
      (M.cutDart (P.cutCell h) (Sum.inl e)) (M.cutDart (P.cutCell h) (Sum.inl e')) := by
  induction he with
  | rel e e' he =>
    obtain ⟨he, rfl⟩ := he
    exact .rel _ _ ⟨(M.isInterior_cutDart_inl _ (P.not_isInterior_cutLeft h) (P.face_cutLeft h)
      (P.vert_cutLeft_ne h hP) e).2 he, (M.flip_glue_cutDart _ (P.not_isInterior_cutLeft h)
        (P.face_cutLeft h) (P.vert_cutLeft_ne h hP) e).symm⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The next side on the manifold with the new edge. -/
theorem step_cutDart (z : (Σ q, M.Dart q) ⊕ Bool) :
    (P.cutManifold h hP).toCellGluing.step (M.cutDart (P.cutCell h) z) =
      M.cutDart (P.cutCell h) (M.cutNext (P.cutCell h) (P.cutLeft h) (P.cutRight h) z) :=
  M.cutStep_cutDart _ (fun e => P.vert_cutLeft_ne h hP (congrArg _ e)) z

/-- The other end of an edge on the manifold with the new edge. -/
theorem flip_cutDart (z : (Σ q, M.Dart q) ⊕ Bool) :
    (P.cutManifold h hP).toCellGluing.flip (M.cutDart (P.cutCell h) z) =
      M.cutDart (P.cutCell h) (Sum.map M.toCellGluing.flip not z) :=
  M.cutFlip_cutDart _ _ _ z

/-- Steps along the finer surface are steps on the manifold with the new edge. -/
theorem cutNext_side (z : D ⊕ Bool) :
    M.cutNext (P.cutCell h) (P.cutLeft h) (P.cutRight h)
      (Sum.map (fun a => (P.side a).1) id z) = Sum.map (fun a => (P.side a).1) id (h.next z) := by
  have hx (a : D) : (P.side a).1 = ⟨P.cutCell h, P.cutLeft h⟩ ↔ a = h.corner :=
    ⟨fun e => P.injective (Subtype.ext e), fun e => e ▸ rfl⟩
  have hy (a : D) : (P.side a).1 = ⟨P.cutCell h, P.cutRight h⟩ ↔ a = h.flip.corner := by
    rw [← P.side_flip_corner h]
    exact ⟨fun e => P.injective (Subtype.ext e), fun e => e ▸ rfl⟩
  rcases z with a | (_ | _)
  · rw [Sum.map_inl, CombinatorialThreeManifold.cutNext, IsEdgeErasure.next, ← P.step]
    by_cases h₁ : (N.rot⁻¹ * N.flip) a = h.corner
    · rw [if_pos ((hx _).2 h₁), if_pos h₁]
      rfl
    by_cases h₂ : (N.rot⁻¹ * N.flip) a = h.flip.corner
    · rw [if_neg (mt (hx _).1 h₁), if_neg h₁, if_pos ((hy _).2 h₂), if_pos h₂]
      rfl
    · rw [if_neg (mt (hx _).1 h₁), if_neg h₁, if_neg (mt (hy _).1 h₂), if_neg h₂]
      rfl
  · exact congrArg Sum.inl (P.side_flip_corner h).symm
  · rfl

/-- The free side on which a dart of the finer surface lies. -/
noncomputable def cutSide (e : D') : (P.cutManifold h hP).FreeDart :=
  P.cutFree h hP (Sum.map P.side id (h.dartEquiv.symm e))

/-- The side of a dart of the finer surface, for old and new darts. -/
theorem cutSide_dartEquiv (z : D ⊕ Bool) : (P.cutSide h hP (h.dartEquiv z)).1 =
    M.cutDart (P.cutCell h) (Sum.map (fun a => (P.side a).1) id z) := by
  rw [cutSide, Equiv.symm_apply_apply]
  cases z <;> rfl

/-- The finer surface as a part of the boundary of the manifold with the new edge. -/
noncomputable def cut : BoundaryPiece (P.cutManifold h hP) N' :=
  ⟨P.cutSide h hP, (P.cutFree h hP).injective.comp <|
      (Sum.map_injective.2 ⟨P.injective, injective_id⟩).comp h.dartEquiv.symm.injective,
    fun e => by
    obtain ⟨z, rfl⟩ := h.dartEquiv.surjective e
    rw [h.faceStep_dartEquiv, cutSide_dartEquiv, cutSide_dartEquiv, step_cutDart, cutNext_side],
    fun e => by
    obtain ⟨z, rfl⟩ := h.dartEquiv.surjective e
    rw [h.flip_dartEquiv, cutSide_dartEquiv, cutSide_dartEquiv, flip_cutDart]
    rcases z with a | b
    · exact P.eqvGen_cutDart h hP (P.flip_class a)
    · exact .refl _⟩

/-- Another part of the boundary stays the same. -/
noncomputable def keep {D₂ V₂ E₂ F₂ : Type} [Finite D₂] {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
    (Q : BoundaryPiece M N₂) (hQ : ∀ a b, P.side a ≠ Q.side b) :
    BoundaryPiece (P.cutManifold h hP) N₂ :=
  ⟨fun e => P.cutFree h hP (Sum.inl (Q.side e)),
    (P.cutFree h hP).injective.comp (Sum.inl_injective.comp Q.injective), fun e => by
    rw [cutFree_inl, cutFree_inl, step_cutDart, Q.step, CombinatorialThreeManifold.cutNext,
      if_neg, if_neg]
    · rw [← P.side_flip_corner h, ← Q.step]
      exact fun e => hQ _ _ (Subtype.ext e.symm)
    · rw [← Q.step]
      exact fun e => hQ h.corner _ (Subtype.ext e.symm), fun e => by
    rw [cutFree_inl, cutFree_inl, flip_cutDart]
    exact P.eqvGen_cutDart h hP (Q.flip_class e)⟩

end TuraevViro.BoundaryPiece
