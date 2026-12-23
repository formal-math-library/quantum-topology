/-
The 2-cells of a combinatorial 3-manifold after an edge is removed.
-/
import Canon.Lemmas.StringNet.SphereCoarsening
import Canon.Lemmas.TuraevViro.CylinderCells.EdgeErasure.Basic
import Canon.Lemmas.TuraevViro.CylinderCells.ExtendChoices

/-!
# The 2-cells after the removal of an edge

First sides of the 2-cells are chosen so that the removed edge is a joint: on the boundary of a
3-cell it comes last in the one 2-cell and first in the other.  Then the first sides that are kept
are first sides of the 2-cells of the new manifold, and make these 2-cells correspond to 2-cells of
the old one.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.IsJoint`: a side is the last one of its 2-cell, and the
  other dart of its edge is the first side of its own 2-cell.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsEdgeErasure.exists_firstSides`: the correspondence.
* `TuraevViro.CombinatorialThreeManifold.IsEdgeErasure.notMem_range_face_iff`: the 2-cells of the
  old manifold that are missing.
* `TuraevViro.CombinatorialThreeManifold.IsEdgeErasure.face_partner`: the other side of a 2-cell.
-/

namespace TuraevViro.CombinatorialThreeManifold

open Function

/-- The side `y` is the last one of its 2-cell, and the other dart of its edge is the first side of
its own 2-cell. -/
def IsJoint (M : CombinatorialThreeManifold) (b : M.FirstSides) (y : Σ p, M.Dart p) : Prop :=
  M.firstSide b (M.toCellGluing.faceOf y) = M.toCellGluing.step y ∧
    M.firstSide b (M.toCellGluing.faceOf (M.toCellGluing.flip y)) = M.toCellGluing.flip y

/-- A joint on the boundary of a 3-cell. -/
theorem isJoint_mk_iff {M : CombinatorialThreeManifold} {b : M.FirstSides} {p : M.Cell}
    {y : M.Dart p} : M.IsJoint b ⟨p, y⟩ ↔ StringNet.IsJoint (M.sphere p) (b.1 p).1 y :=
  and_congr sigma_mk_injective.eq_iff sigma_mk_injective.eq_iff

namespace IsEdgeErasure

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} {d : Σ p, M.Dart p} (h : M.IsEdgeErasure M' σ ι d)
include h

/-- No two removed sides lie on one 2-cell of the boundary of a 3-cell. -/
theorem faceOf_injOn : Set.InjOn M.toCellGluing.faceOf (Set.range (Sigma.map σ ι))ᶜ := by
  rintro ⟨q, y⟩ hy ⟨q', z⟩ hz e
  obtain rfl : q = q' := congrArg Sigma.fst e
  obtain ⟨p, rfl⟩ := σ.surjective q
  exact congrArg (Sigma.mk _) ((h.sphere p).face_injOn (mt IsSubdivision.mem_range_iff.2 hy)
    (mt IsSubdivision.mem_range_iff.2 hz) (M.faceOf_mk_eq_iff.1 e))

/-- Two sides have one 2-cell when they had one, or two 2-cells at the removed edge. -/
theorem faceOf_eq_iff (x y : Σ p, M'.Dart p) :
    M'.toCellGluing.faceOf x = M'.toCellGluing.faceOf y ↔
      M.toCellGluing.faceOf (Sigma.map σ ι x) = M.toCellGluing.faceOf (Sigma.map σ ι y) ∨
        ∃ z ∉ Set.range (Sigma.map σ ι),
          M.toCellGluing.faceOf z = M.toCellGluing.faceOf (Sigma.map σ ι x) ∧
          M.toCellGluing.faceOf (M.toCellGluing.flip z) =
            M.toCellGluing.faceOf (Sigma.map σ ι y) := by
  obtain ⟨p, x⟩ := x
  obtain ⟨q, y⟩ := y
  constructor
  · intro e
    obtain rfl : p = q := congrArg Sigma.fst e
    refine (((h.sphere p).face_eq_iff x y).1 (M'.faceOf_mk_eq_iff.1 e)).imp M.faceOf_mk_eq_iff.2 ?_
    rintro ⟨z, hz, e, e'⟩
    exact ⟨⟨σ p, z⟩, mt IsSubdivision.mem_range_iff.1 hz, M.faceOf_mk_eq_iff.2 e,
      M.faceOf_mk_eq_iff.2 e'⟩
  · rintro (e | ⟨⟨r, z⟩, hz, e, e'⟩)
    · obtain rfl : p = q := σ.injective (congrArg Sigma.fst e)
      exact M'.faceOf_mk_eq_iff.2 (((h.sphere p).face_eq_iff x y).2 (.inl (M.faceOf_mk_eq_iff.1 e)))
    · obtain rfl : r = σ p := congrArg Sigma.fst e
      obtain rfl : p = q := σ.injective (congrArg Sigma.fst e')
      exact M'.faceOf_mk_eq_iff.2 (((h.sphere p).face_eq_iff x y).2 (.inr ⟨z,
        mt IsSubdivision.mem_range_iff.2 hz, M.faceOf_mk_eq_iff.1 e, M.faceOf_mk_eq_iff.1 e'⟩))

/-- A side is followed by the next one that is not removed. -/
theorem step_apply {x : Σ p, M'.Dart p}
    (hx : M.toCellGluing.step (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι)) :
    Sigma.map σ ι (M'.toCellGluing.step x) = M.toCellGluing.step (Sigma.map σ ι x) :=
  congrArg (Sigma.mk (σ x.1)) ((h.sphere x.1).faceStep_apply (IsSubdivision.mem_range_iff.1 hx))

/-- At the removed edge the sides of the other 2-cell follow. -/
theorem step_apply_of_notMem {x : Σ p, M'.Dart p}
    (hx : M.toCellGluing.step (Sigma.map σ ι x) ∉ Set.range (Sigma.map σ ι)) :
    Sigma.map σ ι (M'.toCellGluing.step x) =
      M.toCellGluing.step (M.toCellGluing.flip (M.toCellGluing.step (Sigma.map σ ι x))) :=
  congrArg (Sigma.mk (σ x.1))
    ((h.sphere x.1).faceStep_apply_of_notMem (mt IsSubdivision.mem_range_iff.2 hx))

/-- No two removed sides follow each other. -/
theorem step_mem_range {y : Σ p, M.Dart p} (hy : y ∉ Set.range (Sigma.map σ ι)) :
    M.toCellGluing.step y ∈ Set.range (Sigma.map σ ι) := by
  obtain ⟨q, y⟩ := y
  obtain ⟨p, rfl⟩ := σ.surjective q
  exact IsSubdivision.mem_range_iff.2 ((h.sphere p).mirror.rot_mem
    ((h.sphere p).flip_notMem (mt IsSubdivision.mem_range_iff.2 hy)))

variable {b : M.FirstSides} (hd : M.IsJoint b d)
include hd

/-- The edge has a joint on the other 3-cell, too. -/
theorem isJoint_flip_glue : M.IsJoint b (M.toCellGluing.flip (M.glue d)) := by
  obtain ⟨h₁, h₂⟩ := hd
  constructor
  · have h' := M.firstSide_faceOf_glue b (i := M.toCellGluing.faceOf (M.toCellGluing.flip d))
    rw [h₂, M.glue_step_symm h.isInterior_flip, h.glue_flip] at h'
    exact h' h.isInterior_flip
  · have h' := M.firstSide_faceOf_glue b (i := M.toCellGluing.faceOf d)
    rw [h₁, M.faceOf_glue_congr (M.faceOf_step d), Equiv.symm_apply_apply] at h'
    rw [M.flip_flip']
    exact h' ((M.isInterior_step d).2 h.isInterior)

/-- Every removed side or the other dart of its edge is a joint. -/
theorem isJoint_or {y : Σ p, M.Dart p} (hy : y ∉ Set.range (Sigma.map σ ι)) :
    M.IsJoint b y ∨ M.IsJoint b (M.toCellGluing.flip y) := by
  obtain rfl | rfl | rfl | rfl := (h.notMem_range_iff y).1 hy
  · exact .inl hd
  · exact .inr ((M.flip_flip' d).symm ▸ hd)
  · exact .inr (h.isJoint_flip_glue hd)
  · exact .inl (h.isJoint_flip_glue hd)

/-- At the removed edge one of the two first sides is removed. -/
theorem firstSide_eq_or {z : Σ p, M.Dart p} (hz : z ∉ Set.range (Sigma.map σ ι)) :
    M.firstSide b (M.toCellGluing.faceOf (M.toCellGluing.flip z)) = M.toCellGluing.flip z ∨
      M.firstSide b (M.toCellGluing.faceOf z) = z := by
  refine (h.isJoint_or hd hz).imp And.right fun h => ?_
  have h' := h.2
  rwa [M.flip_flip'] at h'

/-- A 2-cell of `M'` has one side that is a first side in `M`. -/
theorem eq_of_faceOf_eq {x y : Σ p, M'.Dart p}
    (hx : M.firstSide b (M.toCellGluing.faceOf (Sigma.map σ ι x)) = Sigma.map σ ι x)
    (hy : M.firstSide b (M.toCellGluing.faceOf (Sigma.map σ ι y)) = Sigma.map σ ι y)
    (e : M'.toCellGluing.faceOf x = M'.toCellGluing.faceOf y) : x = y := by
  rcases (h.faceOf_eq_iff x y).1 e with e | ⟨z, hz, e, e'⟩
  · exact h.injective (hx.symm.trans ((congrArg _ e).trans hy))
  · rcases h.firstSide_eq_or hd hz with h' | h'
    · exact absurd ⟨y, hy.symm.trans ((congrArg _ e'.symm).trans h')⟩ (mt h.flip_mem_range_iff.1 hz)
    · exact absurd ⟨x, hx.symm.trans ((congrArg _ e.symm).trans h')⟩ hz

/-- The first sides of the 2-cells of `M` that are kept make first sides of those of `M'`. -/
theorem exists_firstSides : ∃ (b' : M'.FirstSides) (π : (Σ p, M'.Face p) → Σ p, M.Face p),
    ∀ i, M.firstSide b (π i) = Sigma.map σ ι (M'.firstSide b' i) := by
  let Q (x : Σ p, M'.Dart p) : Prop :=
    M.firstSide b (M.toCellGluing.faceOf (Sigma.map σ ι x)) = Sigma.map σ ι x
  have hex (i : Σ p, M'.Face p) : ∃ x, M'.toCellGluing.faceOf x = i ∧ Q x := by
    obtain ⟨b₀⟩ := M'.nonempty_firstSides
    obtain ⟨x, rfl⟩ : ∃ x, M'.toCellGluing.faceOf x = i := ⟨_, M'.faceOf_firstSide b₀ i⟩
    obtain ⟨z, hz⟩ : ∃ z, M.firstSide b (M.toCellGluing.faceOf (Sigma.map σ ι x)) = z := ⟨_, rfl⟩
    have e : M.toCellGluing.faceOf z = M.toCellGluing.faceOf (Sigma.map σ ι x) := by
      rw [← hz, M.faceOf_firstSide]
    by_cases hf : z ∈ Set.range (Sigma.map σ ι)
    · obtain ⟨y, rfl⟩ := hf
      exact ⟨y, (h.faceOf_eq_iff y x).2 (.inl e), (congrArg _ e).trans hz⟩
    · rcases h.isJoint_or hd hf with h' | h'
      · exact absurd (h'.1.symm.trans ((congrArg _ e).trans hz) ▸ h.step_mem_range hf) hf
      · obtain ⟨y, hy⟩ := h.step_mem_range (mt h.flip_mem_range_iff.1 hf)
        have e' : M.toCellGluing.faceOf (Sigma.map σ ι y) =
            M.toCellGluing.faceOf (M.toCellGluing.flip z) := by rw [hy, M.faceOf_step]
        refine ⟨y, (h.faceOf_eq_iff y x).2 (.inr ⟨_, mt h.flip_mem_range_iff.1 hf, e'.symm, ?_⟩),
          (congrArg _ e').trans (h'.1.trans hy.symm)⟩
        rw [M.flip_flip', e]
  have hglue {x} (hx : Q x) (hi : M'.toCellGluing.IsInterior x) :
      Q (M'.glue (M'.toCellGluing.step.symm x)) := by
    obtain ⟨w, rfl⟩ := M'.toCellGluing.step.surjective x
    rw [Equiv.symm_apply_apply]
    have key {y : Σ p, M.Dart p} (hy : M.firstSide b (M.toCellGluing.faceOf y) = y)
        (hi : M.toCellGluing.IsInterior y) (hw : M.toCellGluing.step (Sigma.map σ ι w) = y) :
        Q (M'.glue w) := by
      have h' := M.firstSide_faceOf_glue b (i := M.toCellGluing.faceOf y)
      rw [hy, ← hw, Equiv.symm_apply_apply, M.faceOf_glue_congr (M.faceOf_step _),
        ← h.glue_apply] at h'
      exact h' (hw ▸ hi)
    by_cases hw : M.toCellGluing.step (Sigma.map σ ι w) ∈ Set.range (Sigma.map σ ι)
    · exact key (h.step_apply hw ▸ hx) (h.step_apply hw ▸ h.isInterior_apply_iff.2 hi) rfl
    · refine key ((h.firstSide_eq_or hd hw).resolve_left fun h' => hw ?_)
        (h.isInterior_of_notMem hw) rfl
      rw [← h.flip_mem_range_iff, ← h', ← M.faceOf_step, ← h.step_apply_of_notMem hw, hx]
      exact ⟨_, rfl⟩
  choose c hc hcQ using hex
  obtain ⟨b', hb'⟩ := M'.exists_firstSides c hc fun i hi =>
    h.eq_of_faceOf_eq hd (hcQ _) (hglue (hcQ i) hi) <| by
    rw [hc]
    refine M'.faceOf_glue_congr ?_
    rw [← M'.faceOf_step (M'.toCellGluing.step.symm _), Equiv.apply_symm_apply]
  exact ⟨b', fun i => M.toCellGluing.faceOf (Sigma.map σ ι (c i)), fun i => by
    rw [hb']
    exact hcQ i⟩

variable {b' : M'.FirstSides} {π : (Σ p, M'.Face p) → Σ p, M.Face p}
  (hπ : ∀ i, M.firstSide b (π i) = Sigma.map σ ι (M'.firstSide b' i))
include hπ

omit hd in
/-- Different 2-cells have different first sides. -/
theorem injective_face : Injective π := fun i j e => by
  have h' := h.injective ((hπ i).symm.trans ((congrArg _ e).trans (hπ j)))
  rw [← M'.faceOf_firstSide b' i, h', M'.faceOf_firstSide]

omit h hd in
theorem faceOf_apply_firstSide (i : Σ p, M'.Face p) :
    M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' i)) = π i := by
  rw [← hπ, M.faceOf_firstSide]

/-- The 2-cells of `M` whose first side is removed. -/
theorem notMem_range_face_iff (i : Σ p, M.Face p) : i ∉ Set.range π ↔
    i = M.toCellGluing.faceOf (M.toCellGluing.flip d) ∨ i = M.toCellGluing.faceOf (M.glue d) := by
  have hi : i ∈ Set.range π ↔ M.firstSide b i ∈ Set.range (Sigma.map σ ι) := by
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, (hπ j).symm⟩
    · rintro ⟨x, hx⟩
      have hx' : M.toCellGluing.faceOf (Sigma.map σ ι x) = i := by rw [hx, M.faceOf_firstSide]
      have e := h.eq_of_faceOf_eq hd (by rw [faceOf_apply_firstSide hπ, hπ]) (by rw [hx', hx])
        (M'.faceOf_firstSide b' (M'.toCellGluing.faceOf x))
      exact ⟨_, by rw [← faceOf_apply_firstSide hπ, e, hx']⟩
  have hd' := h.isJoint_flip_glue hd
  rw [IsJoint, M.flip_flip'] at hd'
  rw [hi]
  constructor
  · intro hi
    have hf := M.faceOf_firstSide b i
    rcases (h.notMem_range_iff _).1 hi with e | e | e | e
    · rw [e] at hf hi
      exact absurd (hd.1.symm.trans ((congrArg _ hf).trans e) ▸ h.step_mem_range hi) hi
    · exact .inl (by rw [← e, hf])
    · exact .inr (by rw [← e, hf])
    · rw [e] at hf hi
      exact absurd (hd'.1.symm.trans ((congrArg _ hf).trans e) ▸ h.step_mem_range hi) hi
  · rintro (rfl | rfl)
    · rw [hd.2, h.notMem_range_iff]
      exact .inr (.inl rfl)
    · rw [hd'.2, h.notMem_range_iff]
      exact .inr (.inr (.inl rfl))

omit hd in
/-- The other side of a 2-cell. -/
theorem face_partner (i : Σ p, M'.Face p) : π (M'.partner b' i) = M.partner b (π i) ∨
    ∃ z ∉ Set.range (Sigma.map σ ι), M.toCellGluing.faceOf z = π (M'.partner b' i) ∧
      M.toCellGluing.faceOf (M.toCellGluing.flip z) = M.partner b (π i) := by
  have e := M'.faceOf_firstSide b' (M'.partner b' i)
  rw [partner, h.faceOf_eq_iff, h.glue_apply, faceOf_apply_firstSide hπ, ← M.partner_faceOf b,
    faceOf_apply_firstSide hπ] at e
  exact e

end IsEdgeErasure

end TuraevViro.CombinatorialThreeManifold
