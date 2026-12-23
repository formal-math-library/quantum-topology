import Canon.Lemmas.StatementNotions.PLManifold.Interval
import Canon.Lemmas.StatementNotions.PLPolytope.Cone

/-!
# The halves of the square

The lines `x + y = 2 t` meet the square in segments, which are points for `t = 0` and for `t = 1`.
Their upper halves and their lower halves form two copies of the square, which meet in the diagonal.

## Main results

* `PLBlob.square.isCover_half`: the square is covered by the two copies.
-/

open Set Function
open DefectTQFT (IsPiecewiseAffine)

noncomputable section

namespace PLBlob

/-- The square. -/
abbrev square : Manifold 2 := ⟨2, cube 2, isCompact_Icc, fun _ _ => isLocallyCube_cube⟩

namespace square

/-- The level of a point: the lines `x + y = 2 t` have level `t`. -/
def level (x : Fin 2 → ℝ) : ℝ := (x 0 + x 1) / 2

/-- The point with level `t` and height `v`. -/
def point (t v : ℝ) : Fin 2 → ℝ := ![2 * t - v, v]

/-- The least and the greatest height of the points of level `t` in the square. -/
def height : Bool → ℝ → ℝ
  | false, t => max (2 * t - 1) 0
  | true, t => min (2 * t) 1

theorem level_point (t v : ℝ) : level (point t v) = t := by
  show (2 * t - v + v) / 2 = t
  ring

theorem point_level (x : Fin 2 → ℝ) : point (level x) (x 1) = x :=
  funext (Fin.forall_fin_two.2 ⟨show 2 * ((x 0 + x 1) / 2) - x 1 = x 0 by ring, rfl⟩)

theorem point_mem {t v : ℝ} : point t v ∈ cube 2 ↔ v ∈ Icc (height false t) (height true t) := by
  simp only [cube, mem_Icc, Pi.le_def, Fin.forall_fin_two, point, height, max_le_iff, le_min_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Pi.one_apply]
  constructor <;>
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, h2⟩, by linarith, h4⟩

theorem apply_mem (x : square) : x.1 1 ∈ Icc (height false (level x.1)) (height true (level x.1)) :=
  point_mem.1 ((point_level x.1).symm ▸ x.2)

theorem isPiecewiseAffine_level : IsPiecewiseAffine level :=
  ((IsPiecewiseAffine.id.apply 0).add (IsPiecewiseAffine.id.apply 1)).mul_const 2⁻¹

theorem isPiecewiseAffine_height (b : Bool) : IsPiecewiseAffine (height b) := by
  have h := (IsPiecewiseAffine.id (E := ℝ)).const_mul 2
  cases b
  exacts [(h.sub (.const 1)).max (.const 0), h.min (.const 1)]

theorem isPiecewiseAffine_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {t v : V → ℝ}
    (ht : IsPiecewiseAffine t) (hv : IsPiecewiseAffine v) :
    IsPiecewiseAffine fun p => point (t p) (v p) :=
  .pi (Fin.forall_fin_two.2 ⟨(ht.const_mul 2).sub hv, hv⟩)

/-- The projection of the square along the lines of constant level. -/
def proj (x : square) : interval :=
  interval.mk (level x.1) ⟨div_nonneg (add_nonneg (x.2.1 0) (x.2.1 1)) zero_le_two,
    div_le_one_of_le₀ ((add_le_add (x.2.2 0) (x.2.2 1)).trans_eq one_add_one_eq_two) zero_le_two⟩

theorem ext {x y : square} (h : proj x = proj y) (h' : x.1 1 = y.1 1) : x = y := by
  have h : level x.1 = level y.1 := congrArg interval.coord h
  exact Subtype.ext (by rw [← point_level x.1, ← point_level y.1, h, h'])

theorem height_mem (b : Bool) (t : interval) : height b (interval.coord t) ∈
    Icc (height false (interval.coord t)) (height true (interval.coord t)) := by
  obtain ⟨h0, h1⟩ := interval.coord_mem t
  have h : height false (interval.coord t) ≤ height true (interval.coord t) :=
    max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)
  cases b
  exacts [⟨le_rfl, h⟩, ⟨h, le_rfl⟩]

/-- The boundary points are the ends of the segments of constant level. -/
theorem mem_range_incl_iff (x : square) :
    x ∈ range square.incl ↔ ∃ b, x.1 1 = height b (level x.1) := by
  have h (i : Fin 2) : 0 ≤ x.1 i := x.2.1 i
  have h' (i : Fin 2) : x.1 i ≤ 1 := x.2.2 i
  refine (Manifold.mem_range_incl_iff.trans (mem_boundarySet_iff (P := cube 2) x).symm).trans
    ((mem_boundarySet_Icc_iff (fun _ => zero_lt_one) x.2).trans ?_)
  rw [Fin.exists_fin_two, Bool.exists_bool, height, height,
    show 2 * level x.1 = x.1 0 + x.1 1 from mul_div_cancel₀ _ two_ne_zero]
  constructor
  · rintro ((h0 | h0) | h1 | h1)
    · exact .inr (by rw [h0, zero_add, min_eq_left (h' 1)])
    · exact .inl (by rw [h0, add_sub_cancel_left, max_eq_left (h 1)])
    · exact .inl (by rw [h1, add_zero, max_eq_right (sub_nonpos.2 (h' 0))])
    · exact .inr (by rw [h1, min_eq_right (le_add_of_nonneg_left (h 0))])
  · rintro (h0 | h0)
    · rcases max_choice (x.1 0 + x.1 1 - 1) 0 with h1 | h1 <;> rw [h1] at h0
      exacts [.inl (.inr (by linarith)), .inr (.inl h0)]
    · rcases min_choice (x.1 0 + x.1 1) 1 with h1 | h1 <;> rw [h1] at h0
      exacts [.inl (.inl (by linarith)), .inr (.inr h0)]

/-- The ends of the segments of constant level: the lower and the right side of the square, or the
left and the upper side. -/
def side (b : Bool) (t : interval) : square.boundary :=
  ⟨point (interval.coord t) (height b (interval.coord t)), by
    obtain ⟨y, hy⟩ := (mem_range_incl_iff ⟨_, point_mem.2 (height_mem b t)⟩).2
      ⟨b, congrArg (height b) (level_point _ _).symm⟩
    exact (congrArg Subtype.val hy).subst (motive := (· ∈ square.boundary.carrier)) y.2⟩

theorem proj_side (b : Bool) (t : interval) : proj (square.incl (side b t)) = t :=
  interval.ext (level_point _ _)

theorem eq_side {b : Bool} {x : square} (h : x.1 1 = height b (level x.1)) :
    x = square.incl (side b (proj x)) :=
  ext (proj_side _ _).symm h

theorem isPL_side (b : Bool) : IsPL (side b) :=
  have h := IsPiecewiseAffine.id.apply (0 : Fin 1)
  isPL_of_isPiecewiseAffine (isPiecewiseAffine_point h ((isPiecewiseAffine_height b).comp h))
    fun t ht => (side b ⟨t, ht⟩).2

theorem side_injective (b : Bool) : Injective (side b) :=
  LeftInverse.injective (g := proj ∘ square.incl) (proj_side b)

/-- The map that takes every segment of constant level to its lower or to its upper half. -/
def half (b : Bool) (x : square) : square :=
  ⟨point (level x.1) ((x.1 1 + height b (level x.1)) / 2), point_mem.2 <| by
    obtain ⟨h0, h1⟩ : height b (level x.1) ∈
      Icc (height false (level x.1)) (height true (level x.1)) := height_mem b (proj x)
    obtain ⟨h2, h3⟩ := apply_mem x
    constructor <;> linarith⟩

theorem proj_half (b : Bool) (x : square) : proj (half b x) = proj x :=
  interval.ext (level_point _ _)

theorem isPL_half (b : Bool) : IsPL (half b) :=
  isPL_of_isPiecewiseAffine (isPiecewiseAffine_point isPiecewiseAffine_level
    (((IsPiecewiseAffine.id.apply 1).add ((isPiecewiseAffine_height b).comp
      isPiecewiseAffine_level)).mul_const 2⁻¹)) fun x hx => (half b ⟨x, hx⟩).2

theorem half_injective (b : Bool) : Injective (half b) := fun x y h => by
  have h1 : proj x = proj y := by rw [← proj_half b x, h, proj_half]
  have h2 : (x.1 1 + height b (level x.1)) / 2 = (y.1 1 + height b (level y.1)) / 2 :=
    congrArg (fun x : square => x.1 1) h
  rw [show level x.1 = level y.1 from congrArg interval.coord h1] at h2
  exact ext h1 (by linarith)

theorem mem_range_half {b : Bool} {x : square} (h : 2 * x.1 1 - height b (level x.1) ∈
    Icc (height false (level x.1)) (height true (level x.1))) : x ∈ range (half b) := by
  refine ⟨⟨point _ _, point_mem.2 h⟩,
    ext ((proj_half _ _).trans (interval.ext (level_point _ _))) ?_⟩
  show (2 * x.1 1 - height b (level x.1) + height b (level (point _ _))) / 2 = x.1 1
  rw [level_point]
  ring

/-- The upper half contains the left and the upper side. -/
theorem half_true_incl {x : square} (h : x.1 1 = height true (level x.1)) : half true x = x := by
  refine ext (proj_half _ _) ?_
  show (x.1 1 + height true (level x.1)) / 2 = x.1 1
  rw [← h, add_self_div_two]

/-- The square is covered by its two halves. -/
theorem isCover_half : PLTopology.IsCover (half true) (half false) (side false) (side true) where
  isPL_left := isPL_half _
  isPL_right := isPL_half _
  injective_left := half_injective _
  injective_right := half_injective _
  mem_or_mem x := by
    obtain ⟨h, h'⟩ := apply_mem x
    refine (le_total (height false (level x.1) + height true (level x.1)) (2 * x.1 1)).imp
      (fun h1 => mem_range_half ⟨?_, ?_⟩) fun h1 => mem_range_half ⟨?_, ?_⟩ <;> linarith
  isPL_seam_left := isPL_side _
  isPL_seam_right := isPL_side _
  seam_left_injective := side_injective _
  seam_right_injective := side_injective _
  eq_iff x y := by
    constructor
    · intro h
      have h1 : proj x = proj y := by rw [← proj_half true x, h, proj_half]
      have h2 : (x.1 1 + height true (level x.1)) / 2 = (y.1 1 + height false (level y.1)) / 2 :=
        congrArg (fun x : square => x.1 1) h
      have h3 : level x.1 = level y.1 := congrArg interval.coord h1
      have h4 := (apply_mem x).1
      have h5 := (apply_mem y).2
      rw [h3] at h2 h4
      exact ⟨proj x, eq_side (by rw [h3]; linarith), h1 ▸ eq_side (by linarith)⟩
    · rintro ⟨t, rfl, rfl⟩
      refine ext (by simp only [proj_half, proj_side]) ?_
      show (height false _ + height true (level (point _ _))) / 2 =
        (height true _ + height false (level (point _ _))) / 2
      rw [level_point, level_point, add_comm]

end square

end PLBlob

end
