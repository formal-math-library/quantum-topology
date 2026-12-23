/-
An edge of a combinatorial 3-manifold is cut in two by a new vertex.
-/
import Canon.Lemmas.CombinatorialMap.EdgeSubdivision
import Canon.Lemmas.TuraevViro.Choices
import Canon.Lemmas.TuraevViro.GluedPairing

/-!
# A new vertex on an edge

An edge of a combinatorial 3-manifold is cut in two by a new vertex. On the boundary spheres of the
3-cells every edge that belongs to it has a new vertex, and the 2-cells are glued as before.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.subdivideDart`: the darts after the cut.
* `TuraevViro.CombinatorialThreeManifold.subdivideGluing`: the gluing of the 3-cells after the cut.
-/

namespace TuraevViro.CombinatorialThreeManifold

open Equiv CombinatorialMapB Function

variable (M : CombinatorialThreeManifold) (e : M.toCellGluing.MEdge)

/-- The edges on the boundary of a 3-cell that belong to the edge `e` of the manifold. -/
def edgesAlong (p : M.Cell) : Set (M.Edge p) :=
  {x | Quot.mk M.toCellGluing.SameEdge ⟨p, x⟩ = e}

/-- The darts that run along the edge `e` of the manifold. -/
abbrev DartAlong : Type :=
  {d // M.toCellGluing.edgeOf d = e}

/-- All darts after the cut: the old ones and one new dart for every dart along the edge. -/
def subdivideDart : (Σ p, M.Dart p) ⊕ M.DartAlong e ≃
    Σ p, M.Dart p ⊕ {d // (M.sphere p).edge d ∈ M.edgesAlong e p} where
  toFun := Sum.elim (fun d => ⟨d.1, Sum.inl d.2⟩) fun d => ⟨d.1.1, Sum.inr ⟨d.1.2, d.2⟩⟩
  invFun d := match d with
    | ⟨p, Sum.inl d⟩ => Sum.inl ⟨p, d⟩
    | ⟨p, Sum.inr d⟩ => Sum.inr ⟨⟨p, d.1⟩, d.2⟩
  left_inv := by rintro (d | d) <;> rfl
  right_inv := by rintro ⟨p, d | d⟩ <;> rfl

variable {M e}

/-- The other dart of an edge of a sphere, along the edge `e`. -/
def DartAlong.flip (d : M.DartAlong e) : M.DartAlong e :=
  ⟨M.toCellGluing.flip d.1, (M.edgeOf_flip d.1).trans d.2⟩

/-- The dart glued to an interior dart, along the edge `e`. -/
def DartAlong.glue (d : M.DartAlong e) (hd : M.toCellGluing.IsInterior d.1) : M.DartAlong e :=
  ⟨M.glue d.1, (M.edgeOf_glue hd).trans d.2⟩

variable (M e)

open Classical in
/-- The gluing after the cut, on old and new darts. -/
noncomputable def glueAlong : (Σ p, M.Dart p) ⊕ M.DartAlong e → (Σ p, M.Dart p) ⊕ M.DartAlong e
  | Sum.inl d => if h : M.toCellGluing.edgeOf d = e ∧ M.toCellGluing.IsInterior d then
      Sum.inr (DartAlong.glue ⟨d, h.1⟩ h.2).flip else Sum.inl (M.glue d)
  | Sum.inr d => if M.toCellGluing.IsInterior d.flip.1 then Sum.inl (M.glue d.flip.1)
      else Sum.inr d

open Classical in
/-- The other end of an edge after the cut, on old and new darts. -/
noncomputable def flipAlong : (Σ p, M.Dart p) ⊕ M.DartAlong e → (Σ p, M.Dart p) ⊕ M.DartAlong e
  | Sum.inl d => if h : M.toCellGluing.edgeOf d = e then Sum.inr ⟨d, h⟩
      else Sum.inl (M.toCellGluing.flip d)
  | Sum.inr d => Sum.inl d.1

open Classical in
/-- The next side after the cut, on old and new darts. -/
noncomputable def stepAlong : (Σ p, M.Dart p) ⊕ M.DartAlong e → (Σ p, M.Dart p) ⊕ M.DartAlong e
  | Sum.inl d => if h : M.toCellGluing.edgeOf d = e then Sum.inr (DartAlong.flip ⟨d, h⟩)
      else Sum.inl (M.toCellGluing.step d)
  | Sum.inr d => Sum.inl (M.toCellGluing.step d.flip.1)

variable {M e}

/-- The first half of an interior side along the edge is glued to a second half. -/
theorem glueAlong_inl_of_eq (d : M.DartAlong e) (hd : M.toCellGluing.IsInterior d.1) :
    M.glueAlong e (Sum.inl d.1) = Sum.inr (d.glue hd).flip :=
  dif_pos ⟨d.2, hd⟩

/-- Free sides stay free. -/
theorem glueAlong_inl_of_not {d : Σ p, M.Dart p} (hd : ¬ M.toCellGluing.IsInterior d) :
    M.glueAlong e (Sum.inl d) = Sum.inl d :=
  (dif_neg fun h => hd h.2).trans (congrArg Sum.inl (not_not.1 hd))

/-- Sides along other edges are glued as before. -/
theorem glueAlong_inl_of_ne {d : Σ p, M.Dart p} (hd : M.toCellGluing.edgeOf d ≠ e) :
    M.glueAlong e (Sum.inl d) = Sum.inl (M.glue d) :=
  dif_neg fun h => hd h.1

/-- The second half of an interior side is glued to a first half. -/
theorem glueAlong_inr {d : M.DartAlong e} (hd : M.toCellGluing.IsInterior d.flip.1) :
    M.glueAlong e (Sum.inr d) = Sum.inl (M.glue d.flip.1) :=
  if_pos hd

/-- The second half of a free side is free. -/
theorem glueAlong_inr_of_not {d : M.DartAlong e} (hd : ¬ M.toCellGluing.IsInterior d.flip.1) :
    M.glueAlong e (Sum.inr d) = Sum.inr d :=
  if_neg hd

/-- The other end of the other end. -/
theorem DartAlong.flip_flip (d : M.DartAlong e) : d.flip.flip = d :=
  Subtype.ext (M.flip_flip' d.1)

/-- The gluing after the cut is an involution. -/
theorem glueAlong_glueAlong (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    M.glueAlong e (M.glueAlong e z) = z := by
  have hi {d : Σ p, M.Dart p} (hd : M.toCellGluing.IsInterior d) :
      M.toCellGluing.IsInterior (M.glue d) := by
    rw [CellGluing.IsInterior, M.glue_glue]
    exact Ne.symm hd
  rcases z with d | d
  · by_cases hd : M.toCellGluing.IsInterior d
    · by_cases he : M.toCellGluing.edgeOf d = e
      · rw [glueAlong_inl_of_eq ⟨d, he⟩ hd, glueAlong_inr, DartAlong.flip_flip]
        · exact congrArg Sum.inl (M.glue_glue d)
        · rw [DartAlong.flip_flip]
          exact hi hd
      · rw [glueAlong_inl_of_ne he, glueAlong_inl_of_ne, M.glue_glue]
        rwa [M.edgeOf_glue hd]
    · rw [glueAlong_inl_of_not hd, glueAlong_inl_of_not hd]
  · by_cases hd : M.toCellGluing.IsInterior d.flip.1
    · rw [glueAlong_inr hd]
      refine (glueAlong_inl_of_eq (d.flip.glue hd) (hi hd)).trans (congrArg Sum.inr ?_)
      refine Eq.trans (congrArg DartAlong.flip ?_) d.flip_flip
      exact Subtype.ext (M.glue_glue _)
    · rw [glueAlong_inr_of_not hd, glueAlong_inr_of_not hd]

/-- An old dart is free when it was. -/
theorem glueAlong_inl_eq_iff (d : Σ p, M.Dart p) :
    M.glueAlong e (Sum.inl d) = Sum.inl d ↔ M.glue d = d := by
  refine ⟨fun h => ?_, fun h => glueAlong_inl_of_not (not_not.2 h)⟩
  by_contra hd
  by_cases he : M.toCellGluing.edgeOf d = e
  · exact Sum.inr_ne_inl ((glueAlong_inl_of_eq ⟨d, he⟩ hd).symm.trans h)
  · exact hd (Sum.inl_injective ((glueAlong_inl_of_ne he).symm.trans h))

/-- A new dart is free when the other end of its old dart was. -/
theorem glueAlong_inr_eq_iff (d : M.DartAlong e) :
    M.glueAlong e (Sum.inr d) = Sum.inr d ↔ M.glue d.flip.1 = d.flip.1 := by
  refine ⟨fun h => ?_, fun h => glueAlong_inr_of_not (not_not.2 h)⟩
  by_contra hd
  exact Sum.inl_ne_inr ((glueAlong_inr hd).symm.trans h)

/-- The other end of a cut edge. -/
theorem flipAlong_inl_of_eq (d : M.DartAlong e) : M.flipAlong e (Sum.inl d.1) = Sum.inr d :=
  dif_pos d.2

/-- The other end of an edge that is not cut. -/
theorem flipAlong_inl_of_ne {d : Σ p, M.Dart p} (hd : M.toCellGluing.edgeOf d ≠ e) :
    M.flipAlong e (Sum.inl d) = Sum.inl (M.toCellGluing.flip d) :=
  dif_neg hd

/-- The side after the first half of a side along the edge. -/
theorem stepAlong_inl_of_eq (d : M.DartAlong e) :
    M.stepAlong e (Sum.inl d.1) = Sum.inr d.flip :=
  dif_pos d.2

/-- The side after a side along another edge. -/
theorem stepAlong_inl_of_ne {d : Σ p, M.Dart p} (hd : M.toCellGluing.edgeOf d ≠ e) :
    M.stepAlong e (Sum.inl d) = Sum.inl (M.toCellGluing.step d) :=
  dif_neg hd

/-- Sides that follow each other are both interior or both free. -/
theorem glueAlong_stepAlong_eq_iff (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    M.glueAlong e (M.stepAlong e z) = M.stepAlong e z ↔ M.glueAlong e z = z := by
  rcases z with d | d
  · by_cases he : M.toCellGluing.edgeOf d = e
    · rw [stepAlong_inl_of_eq ⟨d, he⟩, glueAlong_inr_eq_iff, DartAlong.flip_flip,
        glueAlong_inl_eq_iff]
    · rw [stepAlong_inl_of_ne he, glueAlong_inl_eq_iff, glueAlong_inl_eq_iff]
      exact not_iff_not.1 (M.isInterior_step d)
  · rw [stepAlong, glueAlong_inl_eq_iff, glueAlong_inr_eq_iff]
    exact not_iff_not.1 (M.isInterior_step d.flip.1)

/-- The gluing reverses the order of the sides. -/
theorem stepAlong_glueAlong_stepAlong (z : (Σ p, M.Dart p) ⊕ M.DartAlong e)
    (hz : M.glueAlong e z ≠ z) :
    M.stepAlong e (M.glueAlong e (M.stepAlong e z)) = M.glueAlong e z := by
  have key {d : Σ p, M.Dart p} (hd : M.toCellGluing.IsInterior d) :
      M.stepAlong e (M.glueAlong e (Sum.inl (M.toCellGluing.step d))) = Sum.inl (M.glue d) := by
    have hs := (M.isInterior_step d).2 hd
    by_cases he : M.toCellGluing.edgeOf (M.toCellGluing.step d) = e
    · rw [glueAlong_inl_of_eq ⟨_, he⟩ hs, stepAlong, DartAlong.flip_flip]
      exact congrArg Sum.inl (M.step_glue_step d hd)
    · rw [glueAlong_inl_of_ne he, stepAlong_inl_of_ne (by rwa [M.edgeOf_glue hs]),
        M.step_glue_step d hd]
  rcases z with d | d
  · have hd : M.toCellGluing.IsInterior d := mt (glueAlong_inl_eq_iff d).2 hz
    by_cases he : M.toCellGluing.edgeOf d = e
    · rw [stepAlong_inl_of_eq ⟨d, he⟩, glueAlong_inr (by rwa [DartAlong.flip_flip]),
        DartAlong.flip_flip]
      exact (stepAlong_inl_of_eq (DartAlong.glue ⟨d, he⟩ hd)).trans
        (glueAlong_inl_of_eq ⟨d, he⟩ hd).symm
    · rw [stepAlong_inl_of_ne he, key hd, glueAlong_inl_of_ne he]
  · have hd : M.toCellGluing.IsInterior d.flip.1 := mt (glueAlong_inr_eq_iff d).2 hz
    rw [stepAlong, key hd, glueAlong_inr hd]

/-- The 2-cell on which a dart lies after the cut. -/
def faceAlong : (Σ p, M.Dart p) ⊕ M.DartAlong e → Σ p, M.Face p :=
  Sum.elim M.toCellGluing.faceOf fun d => M.toCellGluing.faceOf d.flip.1

/-- No 2-cell is glued to itself. -/
theorem faceAlong_glueAlong_ne (z : (Σ p, M.Dart p) ⊕ M.DartAlong e)
    (hz : M.glueAlong e z ≠ z) : faceAlong (M.glueAlong e z) ≠ faceAlong z := by
  rcases z with d | d
  · have hd : M.toCellGluing.IsInterior d := mt (glueAlong_inl_eq_iff d).2 hz
    by_cases he : M.toCellGluing.edgeOf d = e
    · rw [glueAlong_inl_of_eq ⟨d, he⟩ hd, faceAlong, Sum.elim_inr, DartAlong.flip_flip]
      exact M.faceOf_glue_ne d hd
    · rw [glueAlong_inl_of_ne he]
      exact M.faceOf_glue_ne d hd
  · have hd : M.toCellGluing.IsInterior d.flip.1 := mt (glueAlong_inr_eq_iff d).2 hz
    rw [glueAlong_inr hd]
    exact M.faceOf_glue_ne _ hd

variable (M e)

/-- The boundary of a 3-cell after the cut. -/
noncomputable def subdivideSphere (p : M.Cell) :=
  (M.sphere p).subdivide (M.edgesAlong e p)

/-- The other end of an edge after the cut, on all darts. -/
theorem sigmaMap_flip_subdivideDart (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    Sigma.map id (fun p => (M.subdivideSphere e p).flip) (M.subdivideDart e z) =
      M.subdivideDart e (M.flipAlong e z) := by
  rcases z with ⟨p, d⟩ | d
  · by_cases he : M.toCellGluing.edgeOf ⟨p, d⟩ = e
    · rw [flipAlong_inl_of_eq ⟨⟨p, d⟩, he⟩]
      exact congrArg (Sigma.mk p) (subdivideFlip_inl_of_mem he)
    · rw [flipAlong_inl_of_ne he]
      exact congrArg (Sigma.mk p) (subdivideFlip_inl_of_notMem he)
  · rfl

/-- The next side after the cut, on all darts. -/
theorem sigmaMap_step_subdivideDart (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    Sigma.map id (fun p => ⇑((M.subdivideSphere e p).rot⁻¹ * (M.subdivideSphere e p).flip))
      (M.subdivideDart e z) = M.subdivideDart e (M.stepAlong e z) := by
  rcases z with ⟨p, d⟩ | d
  · by_cases he : M.toCellGluing.edgeOf ⟨p, d⟩ = e
    · rw [stepAlong_inl_of_eq ⟨⟨p, d⟩, he⟩]
      exact congrArg (Sigma.mk p) (subdivideStep_inl_of_mem he)
    · rw [stepAlong_inl_of_ne he]
      exact congrArg (Sigma.mk p) (subdivideStep_inl_of_notMem he)
  · exact congrArg (Sigma.mk d.1.1) (subdivideStep_inr _)

/-- The gluing of the darts after the cut. -/
noncomputable def subdivideGlue :
    Perm (Σ p, M.Dart p ⊕ {d // (M.sphere p).edge d ∈ M.edgesAlong e p}) :=
  (M.subdivideDart e).permCongr (Involutive.toPerm _ glueAlong_glueAlong)

/-- The gluing of the darts after the cut, on old and new darts. -/
theorem subdivideGlue_subdivideDart (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
    M.subdivideGlue e (M.subdivideDart e z) = M.subdivideDart e (M.glueAlong e z) := by
  rw [subdivideGlue, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- The gluing of the 3-cells after the edge `e` was cut in two by a new vertex. -/
noncomputable def subdivideGluing : CellGluing where
  Cell := M.Cell
  Dart p := M.Dart p ⊕ {d // (M.sphere p).edge d ∈ M.edgesAlong e p}
  Vertex p := M.Vertex p ⊕ M.edgesAlong e p
  Edge := _
  Face := M.Face
  sphere := M.subdivideSphere e
  hasGenus_sphere p := (M.hasGenus_sphere p).subdivide _ _
  glue := M.subdivideGlue e
  glue_glue d := by
    obtain ⟨z, rfl⟩ := (M.subdivideDart e).surjective d
    rw [subdivideGlue_subdivideDart, subdivideGlue_subdivideDart, glueAlong_glueAlong]
  glue_next_eq_iff d := by
    obtain ⟨z, rfl⟩ := (M.subdivideDart e).surjective d
    have h := M.sigmaMap_step_subdivideDart e z
    refine (congrArg₂ (· = ·) (congrArg (M.subdivideGlue e) h) h).to_iff.trans ?_
    rw [subdivideGlue_subdivideDart, subdivideGlue_subdivideDart,
      (M.subdivideDart e).injective.eq_iff, (M.subdivideDart e).injective.eq_iff]
    exact glueAlong_stepAlong_eq_iff z
  next_glue_next d hd := by
    obtain ⟨z, rfl⟩ := (M.subdivideDart e).surjective d
    rw [subdivideGlue_subdivideDart, (M.subdivideDart e).injective.ne_iff] at hd
    rw [subdivideGlue_subdivideDart, ← stepAlong_glueAlong_stepAlong z hd,
      ← M.sigmaMap_step_subdivideDart, ← subdivideGlue_subdivideDart,
      ← M.sigmaMap_step_subdivideDart]
    rfl
  face_glue_ne d hd := by
    obtain ⟨z, rfl⟩ := (M.subdivideDart e).surjective d
    rw [subdivideGlue_subdivideDart, (M.subdivideDart e).injective.ne_iff] at hd
    have hf (z : (Σ p, M.Dart p) ⊕ M.DartAlong e) :
        Sigma.map id (fun p => (M.subdivideSphere e p).face) (M.subdivideDart e z) =
          faceAlong z := by
      cases z <;> rfl
    rw [subdivideGlue_subdivideDart]
    exact fun h => faceAlong_glueAlong_ne z hd ((hf _).symm.trans (h.trans (hf z)))

end TuraevViro.CombinatorialThreeManifold
