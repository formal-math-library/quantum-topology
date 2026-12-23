import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.MooreSpaceCohomology

/-!
# Coordinates of a Moore space

A proof of the library builds the Moore space of a cyclic group from the closed disc, by identifying
the points of its boundary with the same `m`-th power. The radius of a point, the point multiplied
by its distance from the boundary and its `m`-th power embed the quotient in a vector space, so that
maps to it can be checked to be continuous by formulas.
-/

noncomputable section

open Canon Canon.LinkHomology Canon.ModTwoCochain Metric Set Topology

namespace Published3.Links.MooreSpace

variable (m : ℕ)

/-- The radius of a point of the disc, the point multiplied by its distance from the circle and the
power of the point: they only depend on the class in the Moore space. -/
def coordinates : C(mooreSpace m, ℝ × ℂ × ℂ) where
  toFun := Quot.lift (fun z => (‖(z : ℂ)‖, (1 - ‖(z : ℂ)‖ : ℝ) * (z : ℂ), (z : ℂ) ^ m)) (by
    rintro z w ⟨hz, hw, h⟩
    simp [hz, hw, h])
  continuous_toFun := continuous_quot_lift _ (by fun_prop)

/-- The class of a complex number of norm at most one, and of its direction otherwise. -/
def point (z : ℂ) : mooreSpace m :=
  Quot.mk _ ⟨z / (max 1 ‖z‖ : ℝ), by
    have h : (0 : ℝ) < max 1 ‖z‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg h.le,
      div_le_one h]
    exact le_max_right _ _⟩

variable {m}

/-- The coordinates of the class of a point of the closed disc. -/
theorem coordinates_point {z : ℂ} (hz : ‖z‖ ≤ 1) :
    coordinates m (point m z) = (‖z‖, (1 - ‖z‖ : ℝ) * z, z ^ m) := by
  have h : z / (max 1 ‖z‖ : ℝ) = z := by rw [max_eq_left hz]; simp
  show (‖z / (max 1 ‖z‖ : ℝ)‖, (1 - ‖z / (max 1 ‖z‖ : ℝ)‖ : ℝ) * (z / (max 1 ‖z‖ : ℝ)),
    (z / (max 1 ‖z‖ : ℝ)) ^ m) = _
  rw [h]

/-- Every point of the Moore space is the class of a point of the closed disc. -/
theorem exists_point_eq (x : mooreSpace m) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ point m z = x := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Quot.exists_rep x
  have hz' := mem_closedBall_zero_iff.1 hz
  refine ⟨z, hz', congrArg (Quot.mk _) (Subtype.ext ?_)⟩
  show z / (max 1 ‖z‖ : ℝ) = z
  rw [max_eq_left hz']
  simp

/-- The coordinates tell the points of the Moore space apart. -/
theorem coordinates_injective : Function.Injective (coordinates m) := by
  intro x y h
  obtain ⟨⟨z, hz⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quot.exists_rep y
  have h1 : ‖z‖ = ‖w‖ := congrArg Prod.fst h
  have h2 : ((1 - ‖z‖ : ℝ) : ℂ) * z = ((1 - ‖w‖ : ℝ) : ℂ) * w := congrArg (fun t => t.2.1) h
  have h3 : z ^ m = w ^ m := congrArg (fun t => t.2.2) h
  refine (mooreProj_eq_iff m).2 ?_
  by_cases hn : ‖z‖ = 1
  · exact .inr ⟨hn, h1 ▸ hn, h3⟩
  · refine .inl (Subtype.ext ?_)
    rw [← h1] at h2
    refine mul_left_cancel₀ ?_ h2
    exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm hn))

instance : CompactSpace (mooreSpace m) := inferInstanceAs (CompactSpace (Quot _))

instance : T2Space (mooreSpace m) :=
  .of_injective_continuous coordinates_injective (coordinates m).continuous

/-- The coordinates embed the Moore space. -/
theorem isClosedEmbedding_coordinates : IsClosedEmbedding (coordinates m) :=
  (coordinates m).continuous.isClosedEmbedding coordinates_injective

/-- Continuity into a Moore space is that of the coordinates. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Y → mooreSpace m} :
    Continuous f ↔ Continuous fun y => coordinates m (f y) :=
  isClosedEmbedding_coordinates.isInducing.continuous_iff

/-- A point of the closed disc in the class. -/
def rep (x : mooreSpace m) : ℂ := (exists_point_eq x).choose

/-- The chosen point lies in the closed disc. -/
theorem norm_rep_le (x : mooreSpace m) : ‖rep x‖ ≤ 1 := (exists_point_eq x).choose_spec.1

/-- The chosen point lies in the class. -/
theorem point_rep (x : mooreSpace m) : point m (rep x) = x := (exists_point_eq x).choose_spec.2

/-- The coordinates of a class, by the chosen point. -/
theorem coordinates_eq_rep (x : mooreSpace m) :
    coordinates m x = (‖rep x‖, (1 - ‖rep x‖ : ℝ) * rep x, rep x ^ m) := by
  conv_lhs => rw [← point_rep x, coordinates_point (norm_rep_le x)]

/-- The radius is continuous. -/
theorem continuous_norm_rep : Continuous fun x : mooreSpace m => ‖rep x‖ :=
  ((coordinates m).continuous.fst).congr fun x => by rw [coordinates_eq_rep]

/-- The point multiplied by its distance from the circle is continuous. -/
theorem continuous_core : Continuous fun x : mooreSpace m => ((1 - ‖rep x‖ : ℝ) : ℂ) * rep x :=
  ((coordinates m).continuous.snd.fst).congr fun x => by rw [coordinates_eq_rep]

/-- The power of the point is continuous. -/
theorem continuous_rep_pow : Continuous fun x : mooreSpace m => rep x ^ m :=
  ((coordinates m).continuous.snd.snd).congr fun x => by rw [coordinates_eq_rep]

/-- Radial changes of the points of a Moore space are continuous when the distances from the circle
change by a continuous factor. -/
theorem continuous_point_mul_rep {Y : Type*} [TopologicalSpace Y] {x : Y → mooreSpace m}
    {a b : Y → ℝ} (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (ha0 : ∀ y, 0 ≤ a y)
    (ha1 : ∀ y, a y * ‖rep (x y)‖ ≤ 1)
    (hab : ∀ y, 1 - a y * ‖rep (x y)‖ = b y * (1 - ‖rep (x y)‖)) :
    Continuous fun y => point m (a y * rep (x y)) := by
  have hn : ∀ y, ‖(a y : ℂ) * rep (x y)‖ = a y * ‖rep (x y)‖ := fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha0 y)]
  have h : ∀ y, coordinates m (point m (a y * rep (x y))) =
      (a y * ‖rep (x y)‖, (b y * a y : ℝ) * (((1 - ‖rep (x y)‖ : ℝ) : ℂ) * rep (x y)),
        (a y : ℂ) ^ m * rep (x y) ^ m) := fun y => by
    rw [coordinates_point (by rw [hn]; exact ha1 y), hn, hab, mul_pow]
    refine congrArg (Prod.mk _) (congrArg (Prod.mk · _) ?_)
    push_cast
    ring
  rw [continuous_iff]
  simp only [h]
  exact (ha.mul (continuous_norm_rep.comp hx)).prodMk
    (((Complex.continuous_ofReal.comp (hb.mul ha)).mul (continuous_core.comp hx)).prodMk
      (((Complex.continuous_ofReal.comp ha).pow m).mul (continuous_rep_pow.comp hx)))

variable (m)

/-- The points off the centre. -/
def offCentre : Set (mooreSpace m) := {x | 0 < ‖rep x‖}

/-- The points off the circle. -/
def offCircle : Set (mooreSpace m) := {x | ‖rep x‖ < 1}

/-- The points off the centre form an open set. -/
theorem isOpen_offCentre : IsOpen (offCentre m) := isOpen_lt continuous_const continuous_norm_rep

/-- The points off the circle form an open set. -/
theorem isOpen_offCircle : IsOpen (offCircle m) := isOpen_lt continuous_norm_rep continuous_const

/-- The two open sets cover the Moore space. -/
theorem union_eq_univ : interior (offCentre m) ∪ interior (offCircle m) = univ := by
  rw [(isOpen_offCentre m).interior_eq, (isOpen_offCircle m).interior_eq]
  refine eq_univ_of_forall fun x => ?_
  rcases (norm_nonneg (rep x)).eq_or_lt with h | h
  · exact .inr (show ‖rep x‖ < 1 by rw [← h]; exact one_pos)
  · exact .inl h

variable {m}

/-- The radius of the class of a point of the closed disc. -/
theorem norm_rep_point {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖rep (point m z)‖ = ‖z‖ := by
  have h := (coordinates_eq_rep (point m z)).symm.trans (coordinates_point hz)
  exact congrArg Prod.fst h

/-- The power of the class of a point of the closed disc. -/
theorem rep_point_pow {z : ℂ} (hz : ‖z‖ ≤ 1) : rep (point m z) ^ m = z ^ m := by
  have h := (coordinates_eq_rep (point m z)).symm.trans (coordinates_point hz)
  exact congrArg (fun t => t.2.2) h

/-- The class of a point of the open disc has no other point. -/
theorem rep_point {z : ℂ} (hz : ‖z‖ < 1) : rep (point m z) = z := by
  have h := (coordinates_eq_rep (point m z)).symm.trans (coordinates_point hz.le)
  have h2 : ((1 - ‖rep (point m z)‖ : ℝ) : ℂ) * rep (point m z) = ((1 - ‖z‖ : ℝ) : ℂ) * z :=
    congrArg (fun t => t.2.1) h
  rw [norm_rep_point hz.le] at h2
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (sub_pos.2 hz).ne') h2

/-- Two points of the circle are the same in the Moore space if their powers agree. -/
theorem point_eq_point {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : z ^ m = w ^ m) :
    point m z = point m w :=
  coordinates_injective (by
    rw [coordinates_point hz.le, coordinates_point hw.le, hz, hw, h]
    simp)

variable (m)

/-- The class of a complex number depends continuously on it. -/
theorem continuous_point : Continuous (point m) := by
  refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
  exact continuous_id.div₀ (by fun_prop) fun z =>
    Complex.ofReal_ne_zero.2 (lt_max_of_lt_left one_pos).ne'

/-- Off the circle the chosen point is continuous. -/
theorem continuous_rep_offCircle : Continuous fun x : offCircle m => rep x.1 := by
  have h : ∀ x : offCircle m, ((1 - ‖rep x.1‖ : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (sub_pos.2 x.2).ne'
  exact ((continuous_core.comp continuous_subtype_val).div₀ (Complex.continuous_ofReal.comp
    (continuous_const.sub (continuous_norm_rep.comp continuous_subtype_val))) h).congr fun x =>
      mul_div_cancel_left₀ _ (h x)

/-- The classes of the points of the open disc lie off the circle. -/
theorem point_mem_offCircle {z : ℂ} (hz : ‖z‖ < 1) : point m z ∈ offCircle m := by
  show ‖rep _‖ < 1
  rwa [norm_rep_point hz.le]

/-- The classes of the other points of the disc lie off the centre. -/
theorem point_mem_offCentre {z : ℂ} (hz : ‖z‖ ≤ 1) (h0 : 0 < ‖z‖) : point m z ∈ offCentre m := by
  show 0 < ‖rep _‖
  rwa [norm_rep_point hz]

/-- The points off the circle are the open disc. -/
def offCircleHomeomorph : offCircle m ≃ₜ ball (0 : ℂ) 1 where
  toFun x := ⟨rep x.1, mem_ball_zero_iff.2 x.2⟩
  invFun z := ⟨point m z, point_mem_offCircle m (mem_ball_zero_iff.1 z.2)⟩
  left_inv x := Subtype.ext (point_rep x.1)
  right_inv z := Subtype.ext (rep_point (mem_ball_zero_iff.1 z.2))
  continuous_toFun := (continuous_rep_offCircle m).subtype_mk _
  continuous_invFun := ((continuous_point m).comp continuous_subtype_val).subtype_mk _

instance : ContractibleSpace (offCircle m) :=
  have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  (offCircleHomeomorph m).contractibleSpace

end Published3.Links.MooreSpace
