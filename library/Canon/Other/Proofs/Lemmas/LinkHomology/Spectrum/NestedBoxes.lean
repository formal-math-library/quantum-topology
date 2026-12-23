import Canon.Other.Proofs.LinkHomology.Spectrum.Realization

/-!
# Refinements by nested boxes

Give every generator of a cube functor a box, so that a span leads from a box into smaller ones
and two span elements with one source end in disjoint boxes. Reading the box of the target of a
span in the coordinates of the box of its source gives a spatial refinement whose families are
constant, and in the common coordinates its box maps only forget points.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set

namespace Box

variable {k : ℕ}

/-- A box in the standard coordinates of another. -/
def inside (B C : Box k) : Box k where
  lower := B.normalize C.lower
  upper := B.normalize C.upper
  lower_lt_upper i := by
    have := sub_pos.2 (B.lower_lt_upper i)
    exact div_lt_div_of_pos_right (by linarith [C.lower_lt_upper i]) this

/-- Relative boxes compose as the nesting does. -/
theorem inside_comp (B C D : Box k) : (B.inside C).comp (C.inside D) = B.inside D := by
  have hB := fun i => (sub_pos.2 (B.lower_lt_upper i)).ne'
  have hC := fun i => (sub_pos.2 (C.lower_lt_upper i)).ne'
  refine Box.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [comp, inside, normalize] <;> field_simp [hB i, hC i] <;> ring

/-- Normalising twice is normalising by the inner box. -/
theorem normalize_inside (B C : Box k) (p : Fin k → ℝ) :
    (B.inside C).normalize (B.normalize p) = C.normalize p := by
  funext i
  have hB := (sub_pos.2 (B.lower_lt_upper i)).ne'
  simp only [inside, normalize]
  rw [div_sub_div_same, div_sub_div_same, div_div_div_cancel_right₀ hB]
  ring_nf

/-- A point lies in a relative box when it lies in the inner box. -/
theorem normalize_mem_inside {B C : Box k} {p : Fin k → ℝ} :
    B.normalize p ∈ (B.inside C).toSet ↔ p ∈ C.toSet := by
  refine forall_congr' fun i => ?_
  have hB := sub_pos.2 (B.lower_lt_upper i)
  simp only [inside, normalize, div_le_div_iff_of_pos_right hB, sub_le_sub_iff_right]

/-- The same for the open boxes. -/
theorem normalize_mem_inside_openSet {B C : Box k} {p : Fin k → ℝ} :
    B.normalize p ∈ (B.inside C).openSet ↔ p ∈ C.openSet := by
  refine forall_congr' fun i => ?_
  have hB := sub_pos.2 (B.lower_lt_upper i)
  simp only [inside, normalize, div_lt_div_iff_of_pos_right hB, sub_lt_sub_iff_right]

/-- A box inside another is relatively inside the unit box. -/
theorem inside_subset_unit {B C : Box k} (h : C.toSet ⊆ B.toSet) :
    (B.inside C).toSet ⊆ (Box.unit k).toSet := by
  refine (toSet_subset_unit_iff _).2 fun i => ?_
  have hB := sub_pos.2 (B.lower_lt_upper i)
  simp only [inside, normalize]
  exact ⟨div_nonneg (by linarith [(h C.lower_mem i).1]) hB.le,
    (div_le_one hB).2 (by linarith [(h C.upper_mem i).2])⟩

/-- Disjoint boxes stay disjoint relative to a box around them. -/
theorem disjoint_inside {B C D : Box k} (h : Disjoint C.toSet D.toSet) :
    Disjoint (B.inside C).toSet (B.inside D).toSet := by
  refine disjoint_left.2 fun q hC hD => ?_
  obtain ⟨p, rfl⟩ : ∃ p, B.normalize p = q :=
    ⟨fun i => B.lower i + (B.upper i - B.lower i) * q i, funext fun i => by
      have hB := (sub_pos.2 (B.lower_lt_upper i)).ne'
      simp only [normalize]
      field_simp
      ring⟩
  exact disjoint_left.1 h (normalize_mem_inside.1 hC) (normalize_mem_inside.1 hD)

/-- A point of a box normalises into the unit interval. -/
theorem normalize_mem_unit {B : Box k} {p : Fin k → ℝ} (h : p ∈ B.toSet) (i : Fin k) :
    B.normalize p i ∈ Icc (0 : ℝ) 1 := by
  have hB := sub_pos.2 (B.lower_lt_upper i)
  exact ⟨div_nonneg (by linarith [(h i).1]) hB.le, (div_le_one hB).2 (by linarith [(h i).2])⟩

end Box

namespace BurnsideCubeFunctor

variable {n : ℕ}

/-- A box for every generator of a cube functor: along a span the boxes shrink, and different
span elements with one source end in disjoint boxes. -/
structure NestedBoxes (F : BurnsideCubeFunctor n) (k : ℕ) where
  /-- The box of a generator. -/
  box : ∀ {v : CubeVertex n}, F.obj v → Box k
  nested : ∀ {u v : CubeVertex n} {h : v < u} (a : F.hom u v h),
    (box (F.tgt a)).toSet ⊆ (box (F.src a)).toSet
  disjoint : ∀ {u v : CubeVertex n} {h : v < u} (a a' : F.hom u v h), a ≠ a' →
    F.src a = F.src a' → Disjoint (box (F.tgt a)).toSet (box (F.tgt a')).toSet

namespace NestedBoxes

variable {F : BurnsideCubeFunctor n} {k : ℕ} (N : F.NestedBoxes k)

/-- The boxes of a span. -/
def boxes {u v : CubeVertex n} (h : v < u) : BoxSpace k (F.src : F.hom u v h → F.obj u) :=
  ⟨fun a => (N.box (F.src a)).inside (N.box (F.tgt a)),
    fun a => Box.inside_subset_unit (N.nested a), fun a a' hne hs => by
      dsimp only
      rw [← hs]
      exact Box.disjoint_inside (N.disjoint a a' hne hs)⟩

/-- The box of an edge is the target's box seen in the source's box. -/
theorem box_boxes {u v : CubeVertex n} (h : v < u) (a : F.hom u v h) :
    (N.boxes h).box a = (N.box (F.src a)).inside (N.box (F.tgt a)) :=
  rfl

/-- The refinement whose families are constantly the boxes of the spans. -/
def refinement : SpatialRefinement F k where
  boxes hc := ContinuousMap.const _ (N.boxes hc.1)
  boxes_one _ _ _ _ _ := rfl
  boxes_zero hc i _ _ a b hab := by
    simp only [ContinuousMap.const_apply, box_boxes, F.src_comp, F.tgt_comp, hab]
    exact (Box.inside_comp _ _ _).symm

/-- A point of the sphere of a generator in the common coordinates. -/
def point {v : CubeVertex n} (x : F.obj v) (p : Fin k → ℝ) : SphereWedge k (F.obj v) :=
  SphereWedge.mk x fun i => projIcc 0 1 zero_le_one ((N.box x).normalize p i)

/-- The wedge point of an element depends continuously on the coordinates. -/
theorem continuous_point {v : CubeVertex n} (x : F.obj v) : Continuous (N.point x) :=
  (SphereWedge.continuous_mk x).comp (continuous_pi fun i => continuous_projIcc.comp
    (((continuous_apply i).sub continuous_const).div_const _))

/-- The wall of a box goes to the base point. -/
theorem point_of_eq {v : CubeVertex n} {x : F.obj v} {p : Fin k → ℝ} {i : Fin k}
    (h : p i = (N.box x).lower i ∨ p i = (N.box x).upper i) : N.point x p = SphereWedge.base := by
  refine SphereWedge.mk_eq_base ⟨i, ?_⟩
  have hB := (sub_pos.2 ((N.box x).lower_lt_upper i)).ne'
  rcases h with h | h
  · exact .inl (projIcc_of_le_left _ (by simp [Box.normalize, h]))
  · exact .inr (projIcc_of_right_le _ (by simp [Box.normalize, h, hB]))

/-- A box map sends a point of the box of a span's target to the same point. -/
theorem boxMap_point {u v : CubeVertex n} (h : v < u) (a : F.hom u v h) {p : Fin k → ℝ}
    (hp : p ∈ (N.box (F.tgt a)).toSet) :
    SphereWedge.boxMap F.tgt (N.boxes h) (N.point (F.src a) p) = N.point (F.tgt a) p := by
  have hsrc := N.nested a hp
  have e : (fun i => ((projIcc 0 1 zero_le_one ((N.box (F.src a)).normalize p i) : I) : ℝ)) =
      (N.box (F.src a)).normalize p :=
    funext fun i => by rw [projIcc_of_mem _ (Box.normalize_mem_unit hsrc i)]
  rw [point, SphereWedge.boxMap_mk, SphereWedge.boxMapAux_of_mem (a := a) _ _ rfl
    (by rw [e, box_boxes]; exact Box.normalize_mem_inside.2 hp), point]
  refine congrArg (SphereWedge.mk _) (funext fun i => ?_)
  rw [e, box_boxes, Box.normalize_inside]

/-- A box map collapses the points outside the open boxes of the targets. -/
theorem boxMap_point_of_notMem {u v : CubeVertex n} (h : v < u) {x : F.obj u} {p : Fin k → ℝ}
    (hx : p ∈ (N.box x).toSet)
    (hp : ∀ a : F.hom u v h, F.src a = x → p ∉ (N.box (F.tgt a)).openSet) :
    SphereWedge.boxMap F.tgt (N.boxes h) (N.point x p) = SphereWedge.base := by
  rw [point, SphereWedge.boxMap_mk, SphereWedge.boxMapAux, dif_neg]
  rintro ⟨a, rfl, ha⟩
  have e : (fun i => ((projIcc 0 1 zero_le_one ((N.box (F.src a)).normalize p i) : I) : ℝ)) =
      (N.box (F.src a)).normalize p :=
    funext fun i => by rw [projIcc_of_mem _ (Box.normalize_mem_unit hx i)]
  rw [e, box_boxes, Box.normalize_mem_inside_openSet] at ha
  exact hp a rfl ha

end NestedBoxes

end BurnsideCubeFunctor

end Canon.LinkHomology

end
