import Canon.Lemmas.CombinatorialMap.Subdivision
import Canon.Lemmas.TuraevViro.Choices

/-!
# Combinatorial 3-manifolds with cut edges

A combinatorial 3-manifold is a subdivision of another one when some of the edges of the latter are
cut in two by a new vertex.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.IsSubdivision`: the relation between the two manifolds.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.exists_edgeOrientation`,
  `TuraevViro.CombinatorialThreeManifold.IsSubdivision.exists_firstSides`: choices on the manifold
  give choices on the subdivision.
-/

namespace TuraevViro.CombinatorialThreeManifold

open Function

/-- The manifold `M` is the manifold `M'` with some edges cut in two by a new vertex, at most one on
an edge. The 3-cells correspond by `σ`, and the darts of `M'` are by `ι` those of `M` that do not
start at a new vertex. -/
structure IsSubdivision (M M' : CombinatorialThreeManifold) (σ : M'.Cell ≃ M.Cell)
    (ι : ∀ p, M'.Dart p → M.Dart (σ p)) : Prop where
  sphere : ∀ p, (M.sphere (σ p)).IsSubdivision (M'.sphere p) (ι p)
  isInterior_iff : ∀ x, M.toCellGluing.IsInterior (Sigma.map σ ι x) ↔ M'.toCellGluing.IsInterior x
  glue_flip : ∀ x, M'.toCellGluing.IsInterior x →
    M.glue (M.toCellGluing.flip (Sigma.map σ ι (M'.toCellGluing.flip x))) =
      Sigma.map σ ι (M'.glue x)

namespace IsSubdivision

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)}

/-- The dart `y` of a 3-cell starts at an old vertex. -/
theorem mem_range_iff {p : M'.Cell} {y : M.Dart (σ p)} :
    (⟨σ p, y⟩ : Σ p, M.Dart p) ∈ Set.range (Sigma.map σ ι) ↔ y ∈ Set.range (ι p) := by
  constructor
  · rintro ⟨⟨q, x⟩, hx⟩
    obtain rfl : q = p := σ.injective (congrArg Sigma.fst hx)
    exact ⟨x, eq_of_heq (Sigma.mk.inj hx).2⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨p, x⟩, rfl⟩

variable (h : M.IsSubdivision M' σ ι)
include h

/-- Darts of `M'` are different in `M`. -/
theorem injective : Injective (Sigma.map σ ι) :=
  σ.injective.sigma_map fun p => (h.sphere p).injective

/-- The side before a side that starts at an old vertex. -/
theorem step_symm_apply_step (x : Σ p, M'.Dart p) :
    M.toCellGluing.step.symm (Sigma.map σ ι (M'.toCellGluing.step x)) =
      M.toCellGluing.flip (Sigma.map σ ι (M'.toCellGluing.flip x)) := by
  obtain ⟨p, x⟩ := x
  refine (Equiv.symm_apply_eq _).2 (congrArg (Sigma.mk (σ p)) ?_)
  refine ((h.sphere p).rot_symm_apply _).trans (congrArg (M.sphere (σ p)).rot.symm ?_)
  exact ((M.sphere (σ p)).flip_flip _).symm

/-- The side to which an interior side that starts at an old vertex is glued. -/
theorem glue_apply {x : Σ p, M'.Dart p} (hx : M'.toCellGluing.IsInterior x) :
    M.glue (Sigma.map σ ι x) =
      M.toCellGluing.flip (Sigma.map σ ι (M'.toCellGluing.flip (M'.glue x))) := by
  have hx' : M'.toCellGluing.IsInterior (M'.glue x) := by
    rw [CellGluing.IsInterior, M'.glue_glue]
    exact Ne.symm hx
  have h' := h.glue_flip _ hx'
  rw [M'.glue_glue] at h'
  rw [← h', M.glue_glue]

/-- Sides of one 2-cell are sides of one 2-cell. -/
theorem faceOf_eq_iff (x y : Σ p, M'.Dart p) : M.toCellGluing.faceOf (Sigma.map σ ι x) =
      M.toCellGluing.faceOf (Sigma.map σ ι y) ↔
    M'.toCellGluing.faceOf x = M'.toCellGluing.faceOf y := by
  obtain ⟨p, x⟩ := x
  obtain ⟨q, y⟩ := y
  constructor
  · intro h'
    obtain rfl : p = q := σ.injective (congrArg Sigma.fst h')
    exact congrArg (Sigma.mk p) (((h.sphere p).face_eq_iff x y).2 (eq_of_heq (Sigma.mk.inj h').2))
  · intro h'
    obtain rfl : p = q := congrArg Sigma.fst h'
    exact congrArg (Sigma.mk (σ p))
      (((h.sphere p).face_eq_iff x y).1 (eq_of_heq (Sigma.mk.inj h').2))

/-- Every 2-cell has a side that starts at an old vertex. -/
theorem exists_faceOf_eq (i : Σ p, M.Face p) :
    ∃ x, M.toCellGluing.faceOf (Sigma.map σ ι x) = i := by
  obtain ⟨p, f⟩ := i
  obtain ⟨p, rfl⟩ := σ.surjective p
  obtain ⟨x, rfl⟩ := (h.sphere p).exists_face_eq f
  exact ⟨⟨p, x⟩, rfl⟩

/-- The other dart of the edge of a dart that starts at a new vertex starts at an old one. -/
theorem flip_mem {y : Σ p, M.Dart p} (hy : y ∉ Set.range (Sigma.map σ ι)) :
    M.toCellGluing.flip y ∈ Set.range (Sigma.map σ ι) := by
  obtain ⟨p, y⟩ := y
  obtain ⟨p, rfl⟩ := σ.surjective p
  exact mem_range_iff.2 ((h.sphere p).flip_mem y (mt mem_range_iff.2 hy))

/-- Along an edge that is not cut, the other dart is the same. -/
theorem flip_apply {x : Σ p, M'.Dart p}
    (hx : M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι)) :
    M.toCellGluing.flip (Sigma.map σ ι x) = Sigma.map σ ι (M'.toCellGluing.flip x) :=
  congrArg (Sigma.mk (σ x.1)) ((h.sphere x.1).flip_apply x.2 (mem_range_iff.1 hx)).symm

/-- An interior dart that starts at a new vertex is the other dart of the edge of a dart that starts
at an old one, and it is glued to a dart that starts at an old vertex. -/
theorem exists_eq_flip {y : Σ p, M.Dart p} (hy : y ∉ Set.range (Sigma.map σ ι))
    (hi : M.toCellGluing.IsInterior y) :
    ∃ x, M'.toCellGluing.IsInterior x ∧
      y = M.toCellGluing.flip (Sigma.map σ ι (M'.toCellGluing.flip x)) := by
  obtain ⟨z, hz⟩ := h.flip_mem hy
  have hx : y = M.toCellGluing.flip (Sigma.map σ ι (M'.toCellGluing.flip
      (M'.toCellGluing.flip z))) := by
    rw [M'.flip_flip', hz, M.flip_flip']
  refine ⟨M'.toCellGluing.flip z, ?_, hx⟩
  rw [← M'.isInterior_step, ← h.isInterior_iff, ← M.isInterior_step_symm, h.step_symm_apply_step,
    ← hx]
  exact hi

/-- An orientation of the edges of `M'` gives one of the edges of `M`. -/
theorem exists_edgeOrientation (o' : M'.EdgeOrientation) :
    ∃ o : M.EdgeOrientation, ∀ x, o.1 (Sigma.map σ ι x) = o'.1 x := by
  classical
  let o : (Σ p, M.Dart p) → Bool := fun y =>
    if hy : y ∈ Set.range (Sigma.map σ ι) then o'.1 hy.choose else !o'.1 (h.flip_mem hy).choose
  have h₁ : ∀ x, o (Sigma.map σ ι x) = o'.1 x := fun x => by
    have hx : Sigma.map σ ι x ∈ Set.range (Sigma.map σ ι) := ⟨x, rfl⟩
    simp only [o, hx, dite_true, h.injective hx.choose_spec]
  have h₂ : ∀ {y x}, y ∉ Set.range (Sigma.map σ ι) → M.toCellGluing.flip y = Sigma.map σ ι x →
      o y = !o'.1 x := fun {y x} hy hx => by
    simp only [o, hy, dite_false, h.injective ((h.flip_mem hy).choose_spec.trans hx)]
  have h₃ : ∀ x, o (M.toCellGluing.flip (Sigma.map σ ι x)) = !o'.1 x := fun x => by
    by_cases hx : M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι)
    · rw [h.flip_apply hx, h₁, o'.2.1]
    · exact h₂ hx (M.flip_flip' _)
  refine ⟨⟨o, fun y => ?_, fun y hy => ?_⟩, h₁⟩
  · by_cases hy : y ∈ Set.range (Sigma.map σ ι)
    · obtain ⟨x, rfl⟩ := hy
      rw [h₃, h₁]
    · obtain ⟨x, hx⟩ := h.flip_mem hy
      rw [h₂ hy hx.symm, ← hx, h₁, Bool.not_not]
  · by_cases hy' : y ∈ Set.range (Sigma.map σ ι)
    · obtain ⟨x, rfl⟩ := hy'
      have hx := (h.isInterior_iff x).1 hy
      rw [h.glue_apply hx, h₃, h₁, o'.2.1, o'.2.2 x hx, Bool.not_not]
    · obtain ⟨x, hx, rfl⟩ := h.exists_eq_flip hy' hy
      rw [h.glue_flip x hx, h₁, h₃, o'.2.1, o'.2.2 x hx, Bool.not_not]

/-- First sides of the 2-cells of `M'` give first sides of those of `M`. -/
theorem exists_firstSides (b' : M'.FirstSides) : ∃ b : M.FirstSides,
    ∀ i, M.firstSide b (M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' i))) =
      Sigma.map σ ι (M'.firstSide b' i) := by
  have hex : ∀ p (f : M.Face p), ∃ d, (M.sphere p).face d = f ∧
      ∃ i, (⟨p, d⟩ : Σ p, M.Dart p) = Sigma.map σ ι (M'.firstSide b' i) := fun p f => by
    obtain ⟨x, hx⟩ := h.exists_faceOf_eq ⟨p, f⟩
    have hx' := (h.faceOf_eq_iff _ _).2 (M'.faceOf_firstSide b' (M'.toCellGluing.faceOf x))
    have h' := hx'.trans hx
    generalize hd : Sigma.map σ ι (M'.firstSide b' (M'.toCellGluing.faceOf x)) = d at h'
    obtain ⟨q, d⟩ := d
    obtain rfl : q = p := congrArg Sigma.fst h'
    exact ⟨d, eq_of_heq (Sigma.mk.inj h').2, _, hd.symm⟩
  choose b hb i hi using hex
  have hb' : ∀ j, (⟨_, b _ (M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' j))).2⟩ :
      Σ p, M.Dart p) = Sigma.map σ ι (M'.firstSide b' j) := fun j => by
    have h₁ := hi _ (M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' j))).2
    have h₂ : M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' (i _
        (M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' j))).2))) =
          M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' j)) := by
      rw [← h₁]
      exact congrArg (Sigma.mk _) (hb _ _)
    rw [h.faceOf_eq_iff, M'.faceOf_firstSide, M'.faceOf_firstSide] at h₂
    rw [h₁, h₂]
  refine ⟨⟨fun p => ⟨b p, hb p⟩, fun p f q d hp hd => ?_⟩, hb'⟩
  change M.toCellGluing.IsInterior ⟨p, b p f⟩ at hp
  change M.glue (M.toCellGluing.step.symm ⟨p, b p f⟩) = _ at hd
  rw [hi, h.isInterior_iff] at hp
  have hne : M'.partner b' (i p f) ≠ i p f := fun h' =>
    (M'.partner_eq_self_iff b' _).1 h' _ (M'.faceOf_firstSide b' _) hp
  obtain ⟨z, hz⟩ := M'.toCellGluing.step.surjective (M'.firstSide b' (i p f))
  have hzi : M'.toCellGluing.IsInterior z := by rwa [← hz, M'.isInterior_step] at hp
  have hj := M'.firstSide_partner b' hne
  rw [← hz, Equiv.symm_apply_apply] at hj
  rw [hi, ← hz, h.step_symm_apply_step, h.glue_flip z hzi, ← hj] at hd
  have h' := hb' (M'.partner b' (i p f))
  rw [hd] at h'
  exact eq_of_heq (Sigma.mk.inj h').2

end IsSubdivision

end TuraevViro.CombinatorialThreeManifold
