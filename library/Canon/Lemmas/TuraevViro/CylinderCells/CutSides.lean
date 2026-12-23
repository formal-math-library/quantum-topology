/-
The sides and 2-cells of a combinatorial 3-manifold after a free 2-cell is cut.
-/
import Canon.Lemmas.CombinatorialMap.ErasureCorner
import Canon.Lemmas.TuraevViro.CylinderCells.CutFace
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.IsOperator

/-!
# Sides and 2-cells after a cut

When a free 2-cell of a combinatorial 3-manifold is cut in two, the other 2-cells and their sides
stay the same. Choices on the manifold extend to the manifold with the cut 2-cell.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.oldSide`, `newSide`: the sides after the cut.
* `TuraevViro.CombinatorialThreeManifold.cutFaceMap`: the 2-cell from which a 2-cell comes.
* `TuraevViro.CombinatorialThreeManifold.CutChoices`: the choices after the cut extend those before.

## Main results

* `TuraevViro.CombinatorialThreeManifold.exists_cutChoices`: extended choices.
-/


namespace TuraevViro.CombinatorialThreeManifold

open CombinatorialMapB

variable (M : CombinatorialThreeManifold) (p : M.Cell) {x y : M.Dart p}
  (hx : ¬ M.toCellGluing.IsInterior ⟨p, x⟩) (hf : (M.sphere p).face x = (M.sphere p).face y)
  (hv : (M.sphere p).vert x ≠ (M.sphere p).vert y)

include hf hv in
/-- The boundary sphere of the cell `p` is the new one with the new edge erased. -/
theorem isEdgeErasure_cutSphere : (M.cutSphere p x y (Sum.inr ())).IsEdgeErasure (M.sphere p)
    Sum.inl (Sum.inr false) := by
  classical exact chordMap_isEdgeErasure _ hf hv

include hv in
/-- The cut ends at the corner of `y`. -/
theorem flip_corner_cutSphere : (M.isEdgeErasure_cutSphere p hf hv).flip.corner = y := by
  classical
  exact ((M.isEdgeErasure_cutSphere p hf hv).flip.eq_corner
    (chordRot_inl_right (M.sphere p))).symm

/-- The 3-cell with the cut 2-cell. -/
def newCell : (M.cutFace p hx hf hv).Cell :=
  Sum.inr ()

/-- The boundary sphere of the cell `p` is that of the new cell with the new edge erased. -/
theorem isEdgeErasure_newCell :
    ((M.cutFace p hx hf hv).sphere (M.newCell p hx hf hv)).IsEdgeErasure (M.sphere p) Sum.inl
      (Sum.inr false) :=
  M.isEdgeErasure_cutSphere p hf hv

/-- An old side on the manifold with the cut 2-cell. -/
noncomputable def oldSide (d : Σ q, M.Dart q) : Σ q, (M.cutFace p hx hf hv).Dart q :=
  M.cutDart p (Sum.inl d)

/-- A side along the new edge. -/
noncomputable def newSide (i : Bool) : Σ q, (M.cutFace p hx hf hv).Dart q :=
  M.cutDart p (Sum.inr i)

/-- Every side is old or new. -/
theorem exists_side (e : Σ q, (M.cutFace p hx hf hv).Dart q) :
    (∃ d, M.oldSide p hx hf hv d = e) ∨ ∃ i, M.newSide p hx hf hv i = e := by
  obtain ⟨d | i, h⟩ := (M.cutDart p).surjective e
  · exact Or.inl ⟨d, h⟩
  · exact Or.inr ⟨i, h⟩

/-- Old sides are glued as before the cut. -/
theorem glue_oldSide (d : Σ q, M.Dart q) :
    (M.cutFace p hx hf hv).glue (M.oldSide p hx hf hv d) = M.oldSide p hx hf hv (M.glue d) :=
  M.cutGlue_inl p d

/-- The new sides are free. -/
theorem glue_newSide (i : Bool) :
    (M.cutFace p hx hf hv).glue (M.newSide p hx hf hv i) = M.newSide p hx hf hv i :=
  M.cutGlue_inr p i

/-- An old side is interior after the cut when it was interior. -/
theorem isInterior_oldSide (d : Σ q, M.Dart q) :
    (M.cutFace p hx hf hv).toCellGluing.IsInterior (M.oldSide p hx hf hv d) ↔
      M.toCellGluing.IsInterior d :=
  not_congr (M.cutGlue_inl_eq_iff p d)

/-- A step from an interior side is as before the cut. -/
theorem step_oldSide {d : Σ q, M.Dart q} (hd : M.toCellGluing.IsInterior d) :
    (M.cutFace p hx hf hv).toCellGluing.step (M.oldSide p hx hf hv d) =
      M.oldSide p hx hf hv (M.toCellGluing.step d) := by
  refine (M.cutStep_cutDart p (fun e => hv (congrArg _ e)) _).trans ?_
  rw [M.cutNext_of_isInterior p hx (mt (M.isInterior_corner p hf).2 hx) hd]
  rfl

/-- After a new side comes a corner of the cut. -/
theorem step_newSide (i : Bool) :
    (M.cutFace p hx hf hv).toCellGluing.step (M.newSide p hx hf hv i) =
      M.oldSide p hx hf hv ⟨p, bif i then x else y⟩ := by
  refine (M.cutStep_cutDart p (fun e => hv (congrArg _ e)) _).trans ?_
  cases i <;> rfl

/-- The 2-cell to which a 2-cell belonged before the cut. -/
noncomputable def cutFaceMap : (Σ q, (M.cutFace p hx hf hv).Face q) → Σ q, M.Face q
  | ⟨Sum.inl q, f⟩ => ⟨q.1, f⟩
  | ⟨Sum.inr _, g⟩ => ⟨p, (M.isEdgeErasure_cutSphere p hf hv).faceMap g⟩

/-- The 2-cell of an old side before the cut. -/
theorem cutFaceMap_faceOf (d : Σ q, M.Dart q) :
    M.cutFaceMap p hx hf hv ((M.cutFace p hx hf hv).toCellGluing.faceOf (M.oldSide p hx hf hv d)) =
      M.toCellGluing.faceOf d := by
  obtain ⟨q, d⟩ := d
  by_cases hq : q = p
  · subst hq
    rw [oldSide, M.cutDart_inl]
    exact congrArg (Sigma.mk q) ((M.isEdgeErasure_cutSphere q hf hv).faceMap_face d)
  · rw [oldSide, M.cutDart_of_ne p ⟨q, hq⟩]
    rfl

/-- Every 2-cell has an old side. -/
theorem exists_faceOf_oldSide (i : Σ q, (M.cutFace p hx hf hv).Face q) :
    ∃ d, (M.cutFace p hx hf hv).toCellGluing.faceOf (M.oldSide p hx hf hv d) = i := by
  obtain ⟨q, g⟩ := i
  obtain ⟨e, rfl⟩ := ((M.cutFace p hx hf hv).sphere q).face_surjective g
  obtain ⟨d, hd⟩ | ⟨i, hd⟩ := M.exists_side p hx hf hv ⟨q, e⟩
  · exact ⟨d, congrArg (M.cutFace p hx hf hv).toCellGluing.faceOf hd⟩
  · refine ⟨⟨p, bif i then x else y⟩, Eq.trans ?_
      (congrArg (M.cutFace p hx hf hv).toCellGluing.faceOf hd)⟩
    rw [← (M.cutFace p hx hf hv).faceOf_step (M.newSide p hx hf hv i), step_newSide]

variable {b : M.FirstSides} (b' : (M.cutFace p hx hf hv).FirstSides)

/-- The partners of 2-cells are as before the cut. -/
theorem cutFaceMap_partner (b : M.FirstSides) (i : Σ q, (M.cutFace p hx hf hv).Face q) :
    M.cutFaceMap p hx hf hv ((M.cutFace p hx hf hv).partner b' i) =
      M.partner b (M.cutFaceMap p hx hf hv i) := by
  obtain ⟨d, rfl⟩ := M.exists_faceOf_oldSide p hx hf hv i
  rw [(M.cutFace p hx hf hv).partner_faceOf, glue_oldSide, cutFaceMap_faceOf, cutFaceMap_faceOf,
    M.partner_faceOf]

/-- A 2-cell is free after the cut when it was free. -/
theorem partner_eq_of_cutFaceMap (b : M.FirstSides) (i : Σ q, (M.cutFace p hx hf hv).Face q)
    (h : M.partner b (M.cutFaceMap p hx hf hv i) = M.cutFaceMap p hx hf hv i) :
    (M.cutFace p hx hf hv).partner b' i = i := by
  obtain ⟨d, rfl⟩ := M.exists_faceOf_oldSide p hx hf hv i
  rw [cutFaceMap_faceOf] at h
  have hd := not_not.1 ((M.partner_eq_self_iff b _).1 h d rfl)
  rw [(M.cutFace p hx hf hv).partner_faceOf, glue_oldSide, hd]

/-- The new 2-cells come from the cut one. -/
theorem cutFaceMap_newSide (i : Bool) : M.cutFaceMap p hx hf hv
    ((M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv i)) =
      M.toCellGluing.faceOf ⟨p, x⟩ := by
  rw [← (M.cutFace p hx hf hv).faceOf_step, step_newSide, cutFaceMap_faceOf]
  cases i
  · exact congrArg (Sigma.mk p) hf.symm
  · rfl

/-- Two different 2-cells come from one exactly when they are the new ones. -/
theorem eq_or_of_cutFaceMap_eq {i j : Σ q, (M.cutFace p hx hf hv).Face q}
    (h : M.cutFaceMap p hx hf hv i = M.cutFaceMap p hx hf hv j) :
    i = j ∨ ∃ s, i = (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv s) := by
  obtain ⟨q | _, f⟩ := i <;> obtain ⟨q' | _, g⟩ := j
  · obtain rfl : q = q' := Subtype.ext (congrArg Sigma.fst h)
    exact Or.inl (congrArg (Sigma.mk (β := (M.cutFace p hx hf hv).Face) (Sum.inl q))
      (eq_of_heq (Sigma.mk.inj h).2))
  · exact absurd (congrArg Sigma.fst h) q.2
  · exact absurd (congrArg Sigma.fst h).symm q'.2
  · rcases ((M.isEdgeErasure_cutSphere p hf hv).faceMap_eq_iff _ _).1
      (eq_of_heq (Sigma.mk.inj h).2) with h | ⟨h | h, -⟩
    · exact Or.inl (congrArg (Sigma.mk (β := (M.cutFace p hx hf hv).Face) (Sum.inr ())) h)
    · exact Or.inr ⟨false,
        congrArg (Sigma.mk (β := (M.cutFace p hx hf hv).Face) (Sum.inr ())) h⟩
    · exact Or.inr ⟨true,
        congrArg (Sigma.mk (β := (M.cutFace p hx hf hv).Face) (Sum.inr ())) h⟩

/-- Only the new 2-cells come from the cut one. -/
theorem exists_eq_newSide {i : Σ q, (M.cutFace p hx hf hv).Face q}
    (h : M.cutFaceMap p hx hf hv i = M.toCellGluing.faceOf ⟨p, x⟩) :
    ∃ s, i = (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv s) :=
  (M.eq_or_of_cutFaceMap_eq p hx hf hv
    (h.trans (M.cutFaceMap_newSide p hx hf hv false).symm)).elim (fun h => ⟨false, h⟩) id

/-- The two new 2-cells are different. -/
theorem newSide_injective {s s' : Bool}
    (h : (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv s) =
      (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv s')) : s = s' := by
  have h' := eq_of_heq (Sigma.mk.inj h).2
  cases s <;> cases s'
  · rfl
  · exact absurd h' (M.isEdgeErasure_cutSphere p hf hv).face_ne
  · exact absurd h'.symm (M.isEdgeErasure_cutSphere p hf hv).face_ne
  · rfl

/-- Interior 2-cells do not come from the cut one. -/
theorem cutFaceMap_ne {i : Σ q, (M.cutFace p hx hf hv).Face q}
    (hi : (M.cutFace p hx hf hv).partner b' i ≠ i) :
    M.cutFaceMap p hx hf hv i ≠ M.toCellGluing.faceOf ⟨p, x⟩ := fun h => by
  obtain ⟨s, rfl⟩ := M.exists_eq_newSide p hx hf hv h
  rw [(M.cutFace p hx hf hv).partner_faceOf, glue_newSide] at hi
  exact hi rfl

/-- Interior 2-cells stay different. -/
theorem cutFaceMap_injective (i j : Σ q, (M.cutFace p hx hf hv).Face q)
    (hi : (M.cutFace p hx hf hv).partner b' i ≠ i)
    (h : M.cutFaceMap p hx hf hv i = M.cutFaceMap p hx hf hv j) : i = j := by
  refine (M.eq_or_of_cutFaceMap_eq p hx hf hv h).resolve_right ?_
  rintro ⟨s, rfl⟩
  exact M.cutFaceMap_ne p hx hf hv b' hi (M.cutFaceMap_newSide p hx hf hv s)

/-- Old sides stay different. -/
theorem injective_oldSide : Function.Injective (M.oldSide p hx hf hv) :=
  (M.cutDart p).injective.comp Sum.inl_injective

/-- Steps from an interior side are as before the cut. -/
theorem step_iterate_oldSide (n : ℕ) {d : Σ q, M.Dart q} (hd : M.toCellGluing.IsInterior d) :
    (⇑(M.cutFace p hx hf hv).toCellGluing.step)^[n] (M.oldSide p hx hf hv d) =
      M.oldSide p hx hf hv ((⇑M.toCellGluing.step)^[n] d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      M.step_oldSide p hx hf hv ((M.isInterior_congr (M.faceOf_step_iterate n d)).2 hd)]

/-- The sides of an interior 2-cell are as before the cut. -/
theorem sides_cutFace {i : Σ q, (M.cutFace p hx hf hv).Face q}
    (hi : (M.cutFace p hx hf hv).partner b' i ≠ i)
    (hb : (M.cutFace p hx hf hv).firstSide b' i =
      M.oldSide p hx hf hv (M.firstSide b (M.cutFaceMap p hx hf hv i))) :
    (M.cutFace p hx hf hv).sides b' i =
      (M.sides b (M.cutFaceMap p hx hf hv i)).map (M.oldSide p hx hf hv) := by
  have hd := M.isInterior_firstSide b (mt (M.partner_eq_of_cutFaceMap p hx hf hv b' b i) hi)
  unfold sides
  rw [hb]
  have hp : Function.minimalPeriod (⇑(M.cutFace p hx hf hv).toCellGluing.step)
      (M.oldSide p hx hf hv (M.firstSide b (M.cutFaceMap p hx hf hv i))) =
      Function.minimalPeriod (⇑M.toCellGluing.step) (M.firstSide b (M.cutFaceMap p hx hf hv i)) :=
    Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.IsPeriodicPt, Function.IsFixedPt,
        M.step_iterate_oldSide p hx hf hv n hd, (M.injective_oldSide p hx hf hv).eq_iff]
  rw [hp]
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp [M.step_iterate_oldSide p hx hf hv j hd]

/-- Only the new 2-cells of the new cell come from the cut one. -/
theorem faceMap_newCell_ne {f : (M.cutFace p hx hf hv).Face (M.newCell p hx hf hv)}
    (h₁ : f ≠ ((M.cutFace p hx hf hv).sphere (M.newCell p hx hf hv)).face (Sum.inr false))
    (h₂ : f ≠ ((M.cutFace p hx hf hv).sphere (M.newCell p hx hf hv)).face
      (((M.cutFace p hx hf hv).sphere (M.newCell p hx hf hv)).flip (Sum.inr false))) :
    (M.isEdgeErasure_newCell p hx hf hv).faceMap f ≠ (M.sphere p).face x := fun e => by
  obtain ⟨s, hs⟩ := M.exists_eq_newSide p hx hf hv (i := ⟨M.newCell p hx hf hv, f⟩)
    (congrArg (Sigma.mk p) e)
  cases s
  · exact h₁ (eq_of_heq (Sigma.mk.inj hs).2)
  · exact h₂ (eq_of_heq (Sigma.mk.inj hs).2)

/-- The choices on the manifold with the cut 2-cell extend those before the cut, where the cut
2-cell begins at the second corner of the cut. -/
structure CutChoices (o : M.EdgeOrientation) (b : M.FirstSides)
    (o' : (M.cutFace p hx hf hv).EdgeOrientation) (b' : (M.cutFace p hx hf hv).FirstSides) :
    Prop where
  orientation_eq : ∀ d, o'.1 (M.oldSide p hx hf hv d) = o.1 d
  firstSide_eq : ∀ i, M.cutFaceMap p hx hf hv i ≠ M.toCellGluing.faceOf ⟨p, x⟩ →
    (M.cutFace p hx hf hv).firstSide b' i =
      M.oldSide p hx hf hv (M.firstSide b (M.cutFaceMap p hx hf hv i))
  firstSide_cut : M.firstSide b (M.toCellGluing.faceOf ⟨p, x⟩) = ⟨p, y⟩

section Cell

variable {o : M.EdgeOrientation} {b : M.FirstSides} {o' : (M.cutFace p hx hf hv).EdgeOrientation}
  {b' : (M.cutFace p hx hf hv).FirstSides} {p hx hf hv} (H : M.CutChoices p hx hf hv o b o' b')
include H

namespace CutChoices

/-- The old edges of the new cell have their old orientations. -/
theorem onCell_inl (z : M.Dart p) :
    (o.onCell p).1 z = (o'.onCell (M.newCell p hx hf hv)).1 (Sum.inl z) :=
  ((congrArg o'.1 (M.cutDart_inl p z)).symm.trans (H.orientation_eq ⟨p, z⟩)).symm

/-- The cut 2-cell begins at the second corner. -/
theorem base_corner :
    (b.1 p).1 ((M.sphere p).face (M.isEdgeErasure_newCell p hx hf hv).flip.corner) =
      (M.isEdgeErasure_newCell p hx hf hv).flip.corner := by
  have hc : (M.isEdgeErasure_newCell p hx hf hv).flip.corner = y :=
    M.flip_corner_cutSphere p hf hv
  refine (congrArg (b.1 p).1 ((congrArg _ hc).trans hf.symm)).trans (Eq.trans ?_ hc.symm)
  exact eq_of_heq (Sigma.mk.inj H.firstSide_cut).2

/-- The first sides of the old 2-cells of the new cell. -/
theorem base_newCell {f : (M.cutFace p hx hf hv).Face (M.newCell p hx hf hv)}
    (h₁ : f ≠ ((M.cutFace p hx hf hv).sphere (M.newCell p hx hf hv)).face (Sum.inr false))
    (h₂ : f ≠ ((M.cutFace p hx hf hv).sphere (M.newCell p hx hf hv)).face
      (((M.cutFace p hx hf hv).sphere (M.newCell p hx hf hv)).flip (Sum.inr false))) :
    (b'.1 (M.newCell p hx hf hv)).1 f =
      Sum.inl ((b.1 p).1 ((M.isEdgeErasure_newCell p hx hf hv).faceMap f)) :=
  eq_of_heq (Sigma.mk.inj ((H.firstSide_eq ⟨M.newCell p hx hf hv, f⟩ fun e =>
    M.faceMap_newCell_ne p hx hf hv h₁ h₂ (eq_of_heq (Sigma.mk.inj e).2)).trans
      (M.cutDart_inl p _))).2

end CutChoices

end Cell

/-- An orientation of the edges extends to the new edge. -/
theorem exists_cutOrientation (o : M.EdgeOrientation) (s : Bool) :
    ∃ o' : (M.cutFace p hx hf hv).EdgeOrientation,
      (∀ d, o'.1 (M.oldSide p hx hf hv d) = o.1 d) ∧ o'.1 (M.newSide p hx hf hv false) = s := by
  let c (z : (Σ q, M.Dart q) ⊕ Bool) : Σ q, (M.cutFace p hx hf hv).Dart q := M.cutDart p z
  let f (e : Σ q, (M.cutFace p hx hf hv).Dart q) : Bool :=
    Sum.elim o.1 (fun i => bif i then !s else s) ((M.cutDart p).symm e)
  have h (z) : f (c z) = Sum.elim o.1 (fun i => bif i then !s else s) z :=
    congrArg _ ((M.cutDart p).symm_apply_apply z)
  refine ⟨⟨f, fun e => ?_, fun e he => ?_⟩, fun d => h (Sum.inl d), h (Sum.inr false)⟩
  · obtain ⟨z, rfl⟩ : ∃ z, c z = e := (M.cutDart p).surjective e
    have hz : (M.cutFace p hx hf hv).toCellGluing.flip (c z) =
        c (Sum.map M.toCellGluing.flip not z) := M.cutFlip_cutDart p x y z
    rw [hz, h, h]
    rcases z with d | (_ | _)
    · exact o.2.1 d
    · rfl
    · exact (Bool.not_not s).symm
  · obtain ⟨d, rfl⟩ | ⟨i, rfl⟩ := M.exists_side p hx hf hv e
    · rw [glue_oldSide]
      exact (h (Sum.inl _)).trans ((o.2.2 d ((M.isInterior_oldSide p hx hf hv d).1 he)).trans
        (congrArg not (h (Sum.inl d)).symm))
    · exact absurd (M.glue_newSide p hx hf hv i) he

/-- First sides extend to the new 2-cells. -/
theorem exists_cutFirstSides (b : M.FirstSides)
    (t : Bool → (M.cutFace p hx hf hv).Dart (M.newCell p hx hf hv))
    (ht : ∀ i, (M.cutFace p hx hf hv).toCellGluing.faceOf ⟨_, t i⟩ =
      (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv i)) :
    ∃ b' : (M.cutFace p hx hf hv).FirstSides,
      (∀ i, M.cutFaceMap p hx hf hv i ≠ M.toCellGluing.faceOf ⟨p, x⟩ →
        (M.cutFace p hx hf hv).firstSide b' i =
          M.oldSide p hx hf hv (M.firstSide b (M.cutFaceMap p hx hf hv i))) ∧
      ∀ i, (M.cutFace p hx hf hv).firstSide b'
        ((M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv i)) = ⟨_, t i⟩ := by
  have hcut {e : Σ q, M.Dart q} (he : M.toCellGluing.IsInterior e) :
      M.toCellGluing.faceOf e ≠ M.toCellGluing.faceOf ⟨p, x⟩ := fun h =>
    hx ((M.isInterior_congr h).1 he)
  have hB : ∀ i : Σ q, (M.cutFace p hx hf hv).Face q, ∃ d : (M.cutFace p hx hf hv).Dart i.1,
      ((M.cutFace p hx hf hv).sphere i.1).face d = i.2 ∧
      (M.cutFaceMap p hx hf hv i ≠ M.toCellGluing.faceOf ⟨p, x⟩ →
        (⟨i.1, d⟩ : Σ q, (M.cutFace p hx hf hv).Dart q) =
          M.oldSide p hx hf hv (M.firstSide b (M.cutFaceMap p hx hf hv i))) ∧
      ∀ s, i = (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv s) →
        (⟨i.1, d⟩ : Σ q, (M.cutFace p hx hf hv).Dart q) = ⟨_, t s⟩ := by
    intro i
    by_cases hi : M.cutFaceMap p hx hf hv i = M.toCellGluing.faceOf ⟨p, x⟩
    · obtain ⟨s, rfl⟩ := M.exists_eq_newSide p hx hf hv hi
      refine ⟨t s, eq_of_heq (Sigma.mk.inj (ht s)).2, fun h => absurd hi h, fun s' h => ?_⟩
      rw [M.newSide_injective p hx hf hv h]
      rfl
    · have he : (M.cutFace p hx hf hv).toCellGluing.faceOf (M.oldSide p hx hf hv
          (M.firstSide b (M.cutFaceMap p hx hf hv i))) = i := by
        refine ((M.eq_or_of_cutFaceMap_eq p hx hf hv ?_).resolve_right ?_).symm
        · rw [cutFaceMap_faceOf, M.faceOf_firstSide]
        · rintro ⟨s, rfl⟩
          exact hi (M.cutFaceMap_newSide p hx hf hv s)
      obtain ⟨⟨q, d⟩, hd⟩ : ∃ e, M.oldSide p hx hf hv
        (M.firstSide b (M.cutFaceMap p hx hf hv i)) = e := ⟨_, rfl⟩
      rw [hd] at he
      subst he
      refine ⟨d, rfl, fun _ => hd.symm, fun s h => ?_⟩
      rw [h] at hi
      exact absurd (M.cutFaceMap_newSide p hx hf hv s) hi
  choose B hB₁ hB₂ hB₃ using hB
  refine ⟨⟨fun q => ⟨fun f => B ⟨q, f⟩, fun f => hB₁ ⟨q, f⟩⟩, fun q f q' d hd h => ?_⟩, hB₂,
    fun s => hB₃ _ s rfl⟩
  replace hd : (M.cutFace p hx hf hv).toCellGluing.IsInterior ⟨q, B ⟨q, f⟩⟩ := hd
  replace h : (M.cutFace p hx hf hv).glue ((M.cutFace p hx hf hv).toCellGluing.step.symm
    ⟨q, B ⟨q, f⟩⟩) = ⟨q', d⟩ := h
  obtain ⟨e, he⟩ | ⟨s, he⟩ := M.exists_side p hx hf hv ⟨q, B ⟨q, f⟩⟩
  · rw [← he] at hd h
    have hd' := (M.isInterior_oldSide p hx hf hv e).1 hd
    have hf' : (M.cutFace p hx hf hv).toCellGluing.faceOf (M.oldSide p hx hf hv e) = ⟨q, f⟩ := by
      rw [he]
      exact congrArg (Sigma.mk q) (hB₁ ⟨q, f⟩)
    have hb : M.firstSide b (M.toCellGluing.faceOf e) = e := by
      refine M.injective_oldSide p hx hf hv ?_
      rw [he, hB₂ ⟨q, f⟩ (by rw [← hf', cutFaceMap_faceOf]; exact hcut hd'), ← hf',
        cutFaceMap_faceOf]
    have hs : (M.cutFace p hx hf hv).toCellGluing.step.symm (M.oldSide p hx hf hv e) =
        M.oldSide p hx hf hv (M.toCellGluing.step.symm e) := by
      rw [Equiv.symm_apply_eq, M.step_oldSide p hx hf hv (M.isInterior_step_symm.2 hd'),
        Equiv.apply_symm_apply]
    rw [hs, glue_oldSide] at h
    have hg := M.firstSide_glue b hd' hb
    have hi : M.toCellGluing.IsInterior (M.glue (M.toCellGluing.step.symm e)) := fun h' =>
      M.isInterior_step_symm.2 hd' (M.glue.injective h')
    have hj := hB₂ ((M.cutFace p hx hf hv).toCellGluing.faceOf ⟨q', d⟩) (by
      rw [← h, cutFaceMap_faceOf]
      exact hcut hi)
    rw [← h, cutFaceMap_faceOf, hg, h] at hj
    exact eq_of_heq (Sigma.mk.inj hj).2
  · rw [← he] at hd
    exact absurd (M.glue_newSide p hx hf hv s) hd

/-- **Choices extend to the manifold with the cut 2-cell**, for any direction of the new edge and
any first sides of the new 2-cells. -/
theorem exists_cutChoices (o : M.EdgeOrientation) {b : M.FirstSides}
    (hb : M.firstSide b (M.toCellGluing.faceOf ⟨p, x⟩) = ⟨p, y⟩) (s : Bool)
    (t : Bool → (M.cutFace p hx hf hv).Dart (M.newCell p hx hf hv))
    (ht : ∀ i, (M.cutFace p hx hf hv).toCellGluing.faceOf ⟨_, t i⟩ =
      (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv i)) :
    ∃ o' b', M.CutChoices p hx hf hv o b o' b' ∧ o'.1 (M.newSide p hx hf hv false) = s ∧
      ∀ i, (M.cutFace p hx hf hv).firstSide b'
        ((M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv i)) = ⟨_, t i⟩ := by
  obtain ⟨o', h₁, h₂⟩ := M.exists_cutOrientation p hx hf hv o s
  obtain ⟨b', h₃, h₄⟩ := M.exists_cutFirstSides p hx hf hv b t ht
  exact ⟨o', b', ⟨h₁, h₃, hb⟩, h₂, h₄⟩

end TuraevViro.CombinatorialThreeManifold

