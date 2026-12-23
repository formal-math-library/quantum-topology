/-
A free 2-cell of a combinatorial 3-manifold is cut in two.
-/
import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.CombinatorialMap.FaceSetInvariance
import Canon.Lemmas.CombinatorialMap.SurfaceMoves
import Canon.Lemmas.TuraevViro.GluedFaces

/-!
# Cutting a free 2-cell

An edge is drawn across a free 2-cell of a combinatorial 3-manifold. The 3-cells stay the same; on
the boundary sphere of one of them there are two more darts, which are free.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.cutDart`: the darts after the cut.
* `TuraevViro.CombinatorialThreeManifold.cutSphere`: the boundary spheres after the cut.
* `TuraevViro.CombinatorialThreeManifold.cutGluing`: the gluing of the 3-cells after the cut.
-/

namespace TuraevViro.CombinatorialThreeManifold

open Equiv CombinatorialMapB Function

variable (M : CombinatorialThreeManifold) (p : M.Cell)

/-- The darts on the boundary of a 3-cell when two are added at the cell `p`, which is counted
last. -/
abbrev CutDart : {q // q ≠ p} ⊕ Unit → Type :=
  Sum.elim (fun q => M.Dart q.1) fun _ => M.Dart p ⊕ Bool

/-- A 3-cell has finitely many darts after the cut. -/
instance (q : {q // q ≠ p} ⊕ Unit) : Finite (M.CutDart p q) :=
  match q with
  | Sum.inl q => inferInstanceAs (Finite (M.Dart q.1))
  | Sum.inr _ => inferInstanceAs (Finite (M.Dart p ⊕ Bool))

open Classical in
/-- All darts after the cut: the old ones and the two new ones. -/
noncomputable def cutDart : (Σ q, M.Dart q) ⊕ Bool ≃ Σ q, M.CutDart p q where
  toFun := Sum.elim
    (fun d => if h : d.1 = p then ⟨Sum.inr (), Sum.inl (h ▸ d.2)⟩ else ⟨Sum.inl ⟨d.1, h⟩, d.2⟩)
    fun b => ⟨Sum.inr (), Sum.inr b⟩
  invFun d := match d with
    | ⟨Sum.inl q, x⟩ => Sum.inl ⟨q.1, x⟩
    | ⟨Sum.inr _, Sum.inl x⟩ => Sum.inl ⟨p, x⟩
    | ⟨Sum.inr _, Sum.inr b⟩ => Sum.inr b
  left_inv := by
    rintro (⟨q, x⟩ | b)
    · by_cases h : q = p
      · subst h
        simp
      · simp [h]
    · rfl
  right_inv := by
    rintro ⟨⟨q, hq⟩ | _, x⟩
    · simp [hq]
    · rcases x with x | b
      · simp
      · rfl

/-- An old dart of the cell `p`. -/
theorem cutDart_inl (d : M.Dart p) :
    M.cutDart p (Sum.inl ⟨p, d⟩) = ⟨Sum.inr (), Sum.inl d⟩ := by
  simp [cutDart]

/-- A dart of another cell. -/
theorem cutDart_of_ne (q : {q // q ≠ p}) (d : M.Dart q.1) :
    M.cutDart p (Sum.inl ⟨q.1, d⟩) = ⟨Sum.inl q, d⟩ := by
  simp [cutDart, q.2]

variable (x y : M.Dart p)

open Classical in
/-- The boundary of a 3-cell after the cut. -/
noncomputable def cutSphere : ∀ q : {q // q ≠ p} ⊕ Unit, CombinatorialMapB (M.CutDart p q)
    (Sum.elim (fun q => M.Vertex q.1)
      (fun _ => Quotient (Perm.SameCycle.setoid (chordRot (M.sphere p) x y))) q)
    (Sum.elim (fun q => M.Edge q.1)
      (fun _ => Quotient (Perm.SameCycle.setoid (Perm.sumCongr (M.sphere p).flip boolNot))) q)
    (Sum.elim (fun q => M.Face q.1)
      (fun _ => Quotient (Perm.SameCycle.setoid
        ((chordRot (M.sphere p) x y)⁻¹ * Perm.sumCongr (M.sphere p).flip boolNot))) q)
  | Sum.inl q => M.sphere q.1
  | Sum.inr _ => chordMap (M.sphere p) x y

/-- The other end of an edge after the cut. -/
noncomputable def cutFlip : Perm (Σ q, M.CutDart p q) :=
  Equiv.sigmaCongrRight fun q => (M.cutSphere p x y q).flip

/-- The next side after the cut. -/
noncomputable def cutStep : Perm (Σ q, M.CutDart p q) :=
  Equiv.sigmaCongrRight fun q => (M.cutSphere p x y q).rot⁻¹ * (M.cutSphere p x y q).flip

/-- The other end of an edge after the cut, on old and new darts. -/
theorem cutFlip_cutDart (z : (Σ q, M.Dart q) ⊕ Bool) :
    M.cutFlip p x y (M.cutDart p z) =
      M.cutDart p (Sum.map M.toCellGluing.flip not z) := by
  rcases z with ⟨q, d⟩ | b
  · by_cases h : q = p
    · subst h
      exact (congrArg _ (M.cutDart_inl q d)).trans (M.cutDart_inl q ((M.sphere q).flip d)).symm
    · exact (congrArg _ (M.cutDart_of_ne p ⟨q, h⟩ d)).trans
        (M.cutDart_of_ne p ⟨q, h⟩ ((M.sphere q).flip d)).symm
  · rfl

open Classical in
/-- The next side after the cut, on the level of all darts. -/
noncomputable def cutNext : (Σ q, M.Dart q) ⊕ Bool → (Σ q, M.Dart q) ⊕ Bool
  | Sum.inl d =>
    if M.toCellGluing.step d = ⟨p, x⟩ then Sum.inr false
    else if M.toCellGluing.step d = ⟨p, y⟩ then Sum.inr true
    else Sum.inl (M.toCellGluing.step d)
  | Sum.inr false => Sum.inl ⟨p, y⟩
  | Sum.inr true => Sum.inl ⟨p, x⟩

variable {x y}

/-- The next side after the cut, on old and new darts. -/
theorem cutStep_cutDart (h : x ≠ y) (z : (Σ q, M.Dart q) ⊕ Bool) :
    M.cutStep p x y (M.cutDart p z) = M.cutDart p (M.cutNext p x y z) := by
  classical
  rcases z with ⟨q, d⟩ | b
  · by_cases hq : q = p
    · subst hq
      have hs : M.toCellGluing.step ⟨q, d⟩ =
        ⟨q, ((M.sphere q).rot⁻¹ * (M.sphere q).flip) d⟩ := rfl
      refine (congrArg _ (M.cutDart_inl q d)).trans ?_
      refine Eq.trans (congrArg (Sigma.mk _) (chordMap_faceStep_inl (M.sphere q) h d)) ?_
      rw [cutNext, hs]
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      split_ifs
      · rfl
      · rfl
      · exact (M.cutDart_inl q _).symm
    · have hs : M.toCellGluing.step ⟨q, d⟩ =
        ⟨q, ((M.sphere q).rot⁻¹ * (M.sphere q).flip) d⟩ := rfl
      rw [cutNext, hs, if_neg fun e => hq (congrArg Sigma.fst e),
        if_neg fun e => hq (congrArg Sigma.fst e)]
      exact (congrArg _ (M.cutDart_of_ne p ⟨q, hq⟩ d)).trans (M.cutDart_of_ne p ⟨q, hq⟩ _).symm
  · cases b
    · exact (congrArg (Sigma.mk (β := M.CutDart p) (Sum.inr ()))
        (chordMap_faceStep_inr_false (M.sphere p))).trans
        (M.cutDart_inl p y).symm
    · exact (congrArg (Sigma.mk (β := M.CutDart p) (Sum.inr ()))
        (chordMap_faceStep_inr_true (M.sphere p) h)).trans
        (M.cutDart_inl p x).symm

/-- Old darts of one face after the cut have one old face. -/
theorem faceOf_eq_of_cutSphere (hf : (M.sphere p).face x = (M.sphere p).face y)
    (hv : (M.sphere p).vert x ≠ (M.sphere p).vert y) {d d' : Σ q, M.Dart q}
    (h : Sigma.map id (fun q => (M.cutSphere p x y q).face) (M.cutDart p (Sum.inl d)) =
      Sigma.map id (fun q => (M.cutSphere p x y q).face) (M.cutDart p (Sum.inl d'))) :
    M.toCellGluing.faceOf d = M.toCellGluing.faceOf d' := by
  classical
  obtain ⟨q, d⟩ := d
  obtain ⟨q', d'⟩ := d'
  by_cases hq : q = p <;> by_cases hq' : q' = p
  · subst hq
    subst hq'
    have h' := ((congrArg _ (M.cutDart_inl _ d)).symm.trans h).trans
      (congrArg _ (M.cutDart_inl _ d'))
    refine congrArg (Sigma.mk _) (((chordMap_isEdgeErasure _ hf hv).face_eq_iff _ _).2 (Or.inl ?_))
    exact eq_of_heq (Sigma.mk.inj h').2
  · subst hq
    have h' := ((congrArg _ (M.cutDart_inl _ d)).symm.trans h).trans
      (congrArg _ (M.cutDart_of_ne q ⟨q', hq'⟩ d'))
    exact absurd (congrArg Sigma.fst h') Sum.inr_ne_inl
  · subst hq'
    have h' := ((congrArg _ (M.cutDart_of_ne q' ⟨q, hq⟩ d)).symm.trans h).trans
      (congrArg _ (M.cutDart_inl _ d'))
    exact absurd (congrArg Sigma.fst h') Sum.inl_ne_inr
  · have h' := ((congrArg _ (M.cutDart_of_ne p ⟨q, hq⟩ d)).symm.trans h).trans
      (congrArg _ (M.cutDart_of_ne p ⟨q', hq'⟩ d'))
    have h₁ : q = q' := congrArg Subtype.val (Sum.inl_injective (congrArg Sigma.fst h'))
    subst h₁
    exact congrArg (Sigma.mk q) (eq_of_heq (Sigma.mk.inj h').2)

/-- The gluing after the cut, with the new darts free. -/
noncomputable def cutGlue : Perm (Σ q, M.CutDart p q) :=
  (M.cutDart p).permCongr (Perm.sumCongr M.glue 1)

/-- Old darts are glued as before. -/
theorem cutGlue_inl (d : Σ q, M.Dart q) :
    M.cutGlue p (M.cutDart p (Sum.inl d)) = M.cutDart p (Sum.inl (M.glue d)) := by
  simp [cutGlue]

/-- The new darts are free. -/
theorem cutGlue_inr (b : Bool) :
    M.cutGlue p (M.cutDart p (Sum.inr b)) = M.cutDart p (Sum.inr b) := by
  simp [cutGlue]

/-- An old dart is free after the cut when it was free. -/
theorem cutGlue_inl_eq_iff (d : Σ q, M.Dart q) :
    M.cutGlue p (M.cutDart p (Sum.inl d)) = M.cutDart p (Sum.inl d) ↔ M.glue d = d := by
  rw [cutGlue_inl, (M.cutDart p).injective.eq_iff, Sum.inl_injective.eq_iff]

/-- Corners of one 2-cell are both interior or both free. -/
theorem isInterior_corner (hf : (M.sphere p).face x = (M.sphere p).face y) :
    M.toCellGluing.IsInterior ⟨p, x⟩ ↔ M.toCellGluing.IsInterior ⟨p, y⟩ :=
  M.isInterior_congr (d := ⟨p, x⟩) (d' := ⟨p, y⟩) (congrArg (Sigma.mk p) hf)

/-- Steps from and to interior darts are as before. -/
theorem cutNext_of_isInterior (hx : ¬ M.toCellGluing.IsInterior ⟨p, x⟩)
    (hy : ¬ M.toCellGluing.IsInterior ⟨p, y⟩) {d : Σ q, M.Dart q}
    (hd : M.toCellGluing.IsInterior d) :
    M.cutNext p x y (Sum.inl d) = Sum.inl (M.toCellGluing.step d) := by
  have h := (M.isInterior_step d).2 hd
  rw [cutNext, if_neg fun e => hx (e.subst (motive := M.toCellGluing.IsInterior) h),
    if_neg fun e => hy (e.subst (motive := M.toCellGluing.IsInterior) h)]

/-- The sphere with a chord is a sphere. -/
theorem hasGenus_cutSphere (hf : (M.sphere p).face x = (M.sphere p).face y)
    (hv : (M.sphere p).vert x ≠ (M.sphere p).vert y) (q : {q // q ≠ p} ⊕ Unit) :
    (M.cutSphere p x y q).HasGenus 0 := by
  classical
  rcases q with q | _
  · exact M.hasGenus_sphere q.1
  · have h := chordMap_isEdgeErasure _ hf hv
    obtain ⟨σ, hσ⟩ := h.exists_componentEquiv
    obtain ⟨h₀, h₁, h₂⟩ := M.hasGenus_sphere p
    obtain ⟨h₃, h₄⟩ := (connected_iff_of_component _ _ _ σ hσ).2 ⟨h₀, h₁⟩
    exact ⟨h₃, h₄, h.card_sub_card_add_card.symm.trans h₂⟩

/-- The gluing of cells after a free 2-cell of the cell `p` was cut from the corner of `x` to the
corner of `y`. -/
noncomputable def cutGluing (hx : ¬ M.toCellGluing.IsInterior ⟨p, x⟩)
    (hf : (M.sphere p).face x = (M.sphere p).face y)
    (hv : (M.sphere p).vert x ≠ (M.sphere p).vert y) : CellGluing where
  Cell := {q // q ≠ p} ⊕ Unit
  Dart := M.CutDart p
  Vertex := _
  Edge := _
  Face := _
  sphere := M.cutSphere p x y
  hasGenus_sphere := M.hasGenus_cutSphere p hf hv
  glue := M.cutGlue p
  glue_glue d := by
    obtain ⟨d | b, rfl⟩ := (M.cutDart p).surjective d
    · rw [cutGlue_inl, cutGlue_inl, M.glue_glue]
    · rw [cutGlue_inr, cutGlue_inr]
  glue_next_eq_iff d := by
    obtain ⟨z, rfl⟩ := (M.cutDart p).surjective d
    have hxy : x ≠ y := fun e => hv (congrArg _ e)
    have hy : ¬ M.toCellGluing.IsInterior ⟨p, y⟩ :=
      mt (M.isInterior_corner p hf).2 hx
    change M.cutGlue p (M.cutStep p x y (M.cutDart p z)) = M.cutStep p x y (M.cutDart p z) ↔ _
    rw [M.cutStep_cutDart p hxy]
    rcases z with d | b
    · rw [cutGlue_inl_eq_iff, cutNext]
      have h := not_iff_not.1 (M.isInterior_step d)
      split_ifs with h₁ h₂
      · simp only [cutGlue_inr, true_iff]
        rw [h₁] at h
        exact h.1 (not_not.1 hx)
      · simp only [cutGlue_inr, true_iff]
        rw [h₂] at h
        exact h.1 (not_not.1 hy)
      · rw [cutGlue_inl_eq_iff]
        exact h
    · rw [cutGlue_inr]
      cases b
      · exact iff_of_true ((M.cutGlue_inl_eq_iff p _).2 (not_not.1 hy)) rfl
      · exact iff_of_true ((M.cutGlue_inl_eq_iff p _).2 (not_not.1 hx)) rfl
  next_glue_next d hd := by
    obtain ⟨d | b, rfl⟩ := (M.cutDart p).surjective d
    · have hxy : x ≠ y := fun e => hv (congrArg _ e)
      have hy : ¬ M.toCellGluing.IsInterior ⟨p, y⟩ :=
        mt (M.isInterior_corner p hf).2 hx
      have hd' : M.toCellGluing.IsInterior d := mt (M.cutGlue_inl_eq_iff p d).2 hd
      change M.cutStep p x y (M.cutGlue p (M.cutStep p x y (M.cutDart p (Sum.inl d)))) = _
      rw [M.cutStep_cutDart p hxy, M.cutNext_of_isInterior p hx hy hd', cutGlue_inl,
        M.cutStep_cutDart p hxy, M.cutNext_of_isInterior p hx hy fun h => ?_, cutGlue_inl,
        M.step_glue_step d hd']
      rw [M.glue_glue] at h
      exact (M.isInterior_step d).2 hd' h.symm
    · exact absurd (M.cutGlue_inr p b) hd
  face_glue_ne d hd := by
    obtain ⟨d | b, rfl⟩ := (M.cutDart p).surjective d
    · have hd' : M.toCellGluing.IsInterior d := mt (M.cutGlue_inl_eq_iff p d).2 hd
      rw [cutGlue_inl]
      exact fun h => M.faceOf_glue_ne d hd' (M.faceOf_eq_of_cutSphere p hf hv h)
    · exact absurd (M.cutGlue_inr p b) hd

end TuraevViro.CombinatorialThreeManifold
