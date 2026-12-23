import Canon.Lemmas.Skein.Stated.Square

/-!
# Contracting one side of the square to a corner

`collapse` contracts the bottom side of the square `[-1,1]²` to the corner `(-1,-1)` and is a
homeomorphism elsewhere; `edgeMap` runs along the other three sides.
-/

noncomputable section

open Set Topology Function unitInterval ThickenedOrientation
open scoped Manifold ContDiff

namespace CornerBlowUp

open SquareEdgeChart (Square coe_clamp mem_boundary mirror mirror_mirror)

/-- The puncture `(-1, -1)`. -/
def corner : Square := (clamp (-1), clamp (-1))

/-- The unmarked bottom side. -/
def bottom : Set Square := {w | (w.2 : ℝ) = -1}

/-- `d = x (1 + y) / 2`. -/
def halfDiff (x y : ℝ) : ℝ := x * (1 + y) / 2

/-- `Q = √(d² + 2 (1 - y))`. -/
def halfSum (x y : ℝ) : ℝ := Real.sqrt (halfDiff x y ^ 2 + 2 * (1 - y))

/-- The contraction of the bottom side to the corner. -/
def collapse : C(Square, Square) :=
  ⟨fun w => (clamp (1 - halfSum w.1 w.2 + halfDiff w.1 w.2),
    clamp (1 - halfSum w.1 w.2 - halfDiff w.1 w.2)), by
    unfold halfSum halfDiff
    exact (continuous_clamp.comp (by fun_prop)).prodMk (continuous_clamp.comp (by fun_prop))⟩

/-- The inverse of `collapse` off the corner. -/
def expand (z : Square) : Square :=
  (clamp (2 * ((z.1 : ℝ) - z.2) / (4 - (1 - (z.1 : ℝ)) * (1 - z.2))),
    clamp (1 - (1 - (z.1 : ℝ)) * (1 - z.2) / 2))

/-- The square root lies between `|d|` and `2 - |d|`. -/
theorem halfSum_bounds (w : Square) :
    |halfDiff w.1 w.2| ≤ halfSum w.1 w.2 ∧ halfSum w.1 w.2 ≤ 2 - |halfDiff w.1 w.2| := by
  have hx : |(w.1 : ℝ)| ≤ 1 := abs_le.2 w.1.2
  have hy := w.2.2.1
  have hy' := w.2.2.2
  have h4 : |halfDiff w.1 w.2| ≤ (1 + (w.2 : ℝ)) / 2 := by
    rw [halfDiff, abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 + (w.2 : ℝ) by linarith),
      abs_two]
    nlinarith
  constructor
  · refine Real.abs_le_sqrt ?_
    nlinarith
  · refine (Real.sqrt_le_left (by linarith)).2 ?_
    rw [← sq_abs (halfDiff _ _)]
    nlinarith [abs_nonneg (halfDiff w.1 w.2)]

/-- The two coordinates of `collapse`. -/
theorem coe_collapse (w : Square) :
    ((collapse w).1 : ℝ) = 1 - halfSum w.1 w.2 + halfDiff w.1 w.2 ∧
      ((collapse w).2 : ℝ) = 1 - halfSum w.1 w.2 - halfDiff w.1 w.2 := by
  obtain ⟨h1, h2⟩ := halfSum_bounds w
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  have h5 := le_abs_self (halfDiff w.1 w.2)
  have h6 := neg_abs_le (halfDiff w.1 w.2)
  exact ⟨coe_clamp ⟨by linarith, by linarith⟩, coe_clamp ⟨by linarith, by linarith⟩⟩

/-- The product of the two distances to the upper and right sides. -/
theorem collapse_mul (w : Square) :
    (1 - ((collapse w).1 : ℝ)) * (1 - (collapse w).2) = 2 * (1 - (w.2 : ℝ)) := by
  obtain ⟨h1, h2⟩ := coe_collapse w
  have hQ : halfSum w.1 w.2 ^ 2 = halfDiff w.1 w.2 ^ 2 + 2 * (1 - (w.2 : ℝ)) :=
    Real.sq_sqrt (by nlinarith [w.2.2.2, sq_nonneg (halfDiff w.1 w.2)])
  rw [h1, h2]
  linear_combination hQ

/-- A point of the square is the corner exactly when the two distances have product `4`. -/
theorem eq_corner_iff (z : Square) : z = corner ↔ (1 - (z.1 : ℝ)) * (1 - z.2) = 4 := by
  constructor
  · rintro rfl
    simp only [corner, coe_clamp (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)]
    norm_num
  · intro h
    have h1 := z.1.2.1
    have h2 := z.2.2.1
    have h3 := z.1.2.2
    have h4 := z.2.2.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
      simp only [corner, coe_clamp (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)] <;> nlinarith

/-- Exactly the bottom side goes to the corner. -/
theorem collapse_eq_corner_iff (w : Square) : collapse w = corner ↔ w ∈ bottom := by
  rw [eq_corner_iff, collapse_mul]
  show _ ↔ (w.2 : ℝ) = -1
  constructor <;> intro h <;> linarith

/-- `expand` inverts `collapse` off the bottom side. -/
theorem expand_collapse {w : Square} (hw : w ∉ bottom) : expand (collapse w) = w := by
  obtain ⟨h1, h2⟩ := coe_collapse w
  have hy : (0 : ℝ) < 1 + (w.2 : ℝ) := by
    have : (-1 : ℝ) < (w.2 : ℝ) := w.2.2.1.lt_of_ne (Ne.symm hw)
    linarith
  have e1 : 2 * (((collapse w).1 : ℝ) - (collapse w).2) /
      (4 - (1 - ((collapse w).1 : ℝ)) * (1 - (collapse w).2)) = w.1 := by
    rw [collapse_mul, h1, h2, div_eq_iff (by linarith), halfDiff]
    ring
  have e2 : 1 - (1 - ((collapse w).1 : ℝ)) * (1 - (collapse w).2) / 2 = w.2 := by
    rw [collapse_mul]
    ring
  exact Prod.ext (Subtype.ext ((congrArg (fun a => (clamp a : ℝ)) e1).trans (coe_clamp w.1.2)))
    (Subtype.ext ((congrArg (fun a => (clamp a : ℝ)) e2).trans (coe_clamp w.2.2)))

/-- The two coordinates of `expand` off the corner. -/
theorem coe_expand {z : Square} (hz : z ≠ corner) :
    ((expand z).1 : ℝ) = 2 * ((z.1 : ℝ) - z.2) / (4 - (1 - (z.1 : ℝ)) * (1 - z.2)) ∧
      ((expand z).2 : ℝ) = 1 - (1 - (z.1 : ℝ)) * (1 - z.2) / 2 ∧
      (0 : ℝ) < 4 - (1 - (z.1 : ℝ)) * (1 - z.2) := by
  have h1 := z.1.2.1
  have h2 := z.2.2.1
  have h3 := z.1.2.2
  have h4 := z.2.2.2
  have hle : (1 - (z.1 : ℝ)) * (1 - z.2) ≤ 4 := by nlinarith
  have hpos : (0 : ℝ) < 4 - (1 - (z.1 : ℝ)) * (1 - z.2) := by
    have := hle.lt_of_ne fun h => hz ((eq_corner_iff z).2 h)
    linarith
  refine ⟨coe_clamp ⟨?_, ?_⟩, coe_clamp ⟨?_, ?_⟩, hpos⟩
  · rw [le_div_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)]

/-- `expand` is a right inverse of `collapse` off the corner, avoiding the bottom side. -/
theorem collapse_expand {z : Square} (hz : z ≠ corner) :
    collapse (expand z) = z ∧ expand z ∉ bottom := by
  obtain ⟨h1, h2, hpos⟩ := coe_expand hz
  obtain ⟨g1, g2⟩ := coe_collapse (expand z)
  have hd : halfDiff (expand z).1 (expand z).2 = ((z.1 : ℝ) - z.2) / 2 := by
    rw [halfDiff, h1, h2]
    field_simp
    ring
  have hQ : halfSum (expand z).1 (expand z).2 = (2 - (z.1 : ℝ) - z.2) / 2 := by
    rw [halfSum, hd, h2, show (((z.1 : ℝ) - z.2) / 2) ^ 2 +
      2 * (1 - (1 - (1 - (z.1 : ℝ)) * (1 - z.2) / 2)) = ((2 - (z.1 : ℝ) - z.2) / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith [z.1.2.2, z.2.2.2])
  refine ⟨Prod.ext (Subtype.ext ?_) (Subtype.ext ?_), fun h => ?_⟩
  · rw [g1, hd, hQ]
    ring
  · rw [g2, hd, hQ]
    ring
  · have h' : ((expand z).2 : ℝ) = -1 := h
    linarith

/-- `collapse` is surjective. -/
theorem surjective_collapse : Surjective collapse := fun z => by
  by_cases hz : z = corner
  · refine ⟨(clamp 0, clamp (-1)), ?_⟩
    rw [hz, collapse_eq_corner_iff]
    exact coe_clamp (by norm_num)
  · exact ⟨_, (collapse_expand hz).1⟩

/-- The preimage of the corner is the bottom side. -/
theorem preimage_corner : collapse ⁻¹' {corner} = bottom :=
  Set.ext collapse_eq_corner_iff

/-- `collapse` is injective off the bottom side. -/
theorem injOn_collapse : InjOn collapse bottomᶜ := fun v hv w hw h => by
  rw [← expand_collapse hv, h, expand_collapse hw]

/-- `expand` is continuous off the corner. -/
theorem continuousOn_expand : ContinuousOn expand {corner}ᶜ := by
  unfold expand
  refine ContinuousOn.prodMk (continuous_clamp.comp_continuousOn ?_)
    (continuous_clamp.comp (by fun_prop)).continuousOn
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => (coe_expand hz).2.2.ne'

/-- `collapse` is open off the bottom side. -/
theorem isOpenMap_collapse : IsOpenMap (bottomᶜ.domRestrict collapse) := by
  rintro V ⟨W, hW, rfl⟩
  have h : bottomᶜ.domRestrict collapse '' (Subtype.val ⁻¹' W) = {corner}ᶜ ∩ expand ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨⟨w, hw⟩, hwW, rfl⟩
      exact ⟨fun h => hw ((collapse_eq_corner_iff w).1 h),
        show expand (collapse w) ∈ W from (expand_collapse hw).symm ▸ hwW⟩
    · rintro ⟨hz, hzW⟩
      exact ⟨⟨expand z, (collapse_expand hz).2⟩, hzW, (collapse_expand hz).1⟩
  rw [h]
  exact continuousOn_expand.isOpen_inter_preimage isOpen_compl_singleton hW

/-- The edge: up the right side, along the top from right to left and down the left side. -/
def edgeMap : C(I, Square) :=
  ⟨fun t => (clamp (3 / 2 - 3 * (t : ℝ)), clamp (min (12 * (t : ℝ) - 1) (11 - 12 * (t : ℝ)))),
    (continuous_clamp.comp (by fun_prop)).prodMk (continuous_clamp.comp (by fun_prop))⟩

/-- The coordinates of the edge on its three sides. -/
theorem edgeMap_cases (t : I) :
    ((t : ℝ) ≤ 1 / 6 ∧ ((edgeMap t).1 : ℝ) = 1 ∧ ((edgeMap t).2 : ℝ) = 12 * t - 1) ∨
    ((1 / 6 < (t : ℝ) ∧ (t : ℝ) < 5 / 6) ∧
      ((edgeMap t).1 : ℝ) = 3 / 2 - 3 * t ∧ ((edgeMap t).2 : ℝ) = 1) ∨
    (5 / 6 ≤ (t : ℝ) ∧ ((edgeMap t).1 : ℝ) = -1 ∧ ((edgeMap t).2 : ℝ) = 11 - 12 * t) := by
  have h0 := t.2.1
  have h1 := t.2.2
  rcases le_or_gt (t : ℝ) (1 / 6) with ha | ha
  · refine Or.inl ⟨ha, ?_, ?_⟩ <;>
      simp only [edgeMap, ContinuousMap.coe_mk, clamp, coe_projIcc]
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · rw [min_eq_left (a := 12 * (t : ℝ) - 1) (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)]
  rcases le_or_gt (5 / 6 : ℝ) t with hb | hb
  · refine Or.inr (Or.inr ⟨hb, ?_, ?_⟩) <;>
      simp only [edgeMap, ContinuousMap.coe_mk, clamp, coe_projIcc]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_right (a := 12 * (t : ℝ) - 1) (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)]
  · refine Or.inr (Or.inl ⟨⟨ha, hb⟩, coe_clamp ⟨by linarith, by linarith⟩, ?_⟩)
    simp only [edgeMap, ContinuousMap.coe_mk, clamp, coe_projIcc]
    rw [min_eq_left (a := (1 : ℝ)) (le_min (by linarith) (by linarith)),
      max_eq_right (by norm_num)]

/-- The edge is injective. -/
theorem injective_edgeMap : Injective edgeMap := fun s t h => by
  have h1 : ((edgeMap s).1 : ℝ) = (edgeMap t).1 := by rw [h]
  have h2 : ((edgeMap s).2 : ℝ) = (edgeMap t).2 := by rw [h]
  apply Subtype.ext
  rcases edgeMap_cases s with ⟨a, b, c⟩ | ⟨⟨a, a'⟩, b, c⟩ | ⟨a, b, c⟩ <;>
    rcases edgeMap_cases t with ⟨a₂, b₂, c₂⟩ | ⟨⟨a₂, a₂'⟩, b₂, c₂⟩ | ⟨a₂, b₂, c₂⟩ <;>
    rw [b, b₂] at h1 <;> rw [c, c₂] at h2 <;> linarith

/-- The edge covers the three sides other than the bottom one. -/
theorem mem_range_edgeMap_iff (w : Square) :
    w ∈ range edgeMap ↔ (w.1 : ℝ) = 1 ∨ (w.1 : ℝ) = -1 ∨ (w.2 : ℝ) = 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    rcases edgeMap_cases t with ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
  · have ha := w.1.2.1
    have hb := w.1.2.2
    have hc := w.2.2.1
    have hd := w.2.2.2
    intro h
    have key : ∀ (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1),
        max (-1) (min 1 (3 / 2 - 3 * a)) = (w.1 : ℝ) →
          max (-1) (min 1 (min (12 * a - 1) (11 - 12 * a))) = (w.2 : ℝ) → w ∈ range edgeMap :=
      fun a h0 h1 e1 e2 => ⟨⟨a, h0, h1⟩, Prod.ext (Subtype.ext e1) (Subtype.ext e2)⟩
    rcases h with h | h | h
    · refine key (((w.2 : ℝ) + 1) / 12) (by linarith) (by linarith) ?_ ?_
      · rw [h, min_eq_left (by linarith), max_eq_right (by norm_num)]
      · rw [min_eq_left (a := 12 * _ - 1) (by linarith), min_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
    · refine key ((11 - (w.2 : ℝ)) / 12) (by linarith) (by linarith) ?_ ?_
      · rw [h, min_eq_right (by linarith), max_eq_left (by linarith)]
      · rw [min_eq_right (a := 12 * _ - 1) (by linarith), min_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
    · refine key ((3 / 2 - (w.1 : ℝ)) / 3) (by linarith) (by linarith) ?_ ?_
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [h, min_eq_left (a := (1 : ℝ)) (le_min (by linarith) (by linarith)),
          max_eq_right (by norm_num)]

/-- The closure of the unmarked boundary is the bottom side. -/
theorem closure_unmarked :
    closure (SquareEdgeChart.model.boundary Square \ ⋃ _ : Unit, range edgeMap) =
      bottom := by
  have hclosed : IsClosed bottom :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const
  have hU : (⋃ _ : Unit, range edgeMap) = range edgeMap :=
    Set.ext fun w => ⟨fun h => (mem_iUnion.1 h).choose_spec, fun h => mem_iUnion.2 ⟨(), h⟩⟩
  rw [hU]
  refine Subset.antisymm (closure_minimal ?_ hclosed) fun w hw => ?_
  · rintro w ⟨hw, hne⟩
    rw [mem_boundary] at hw
    rw [mem_range_edgeMap_iff] at hne
    show (w.2 : ℝ) = -1
    tauto
  · let c : ℝ → Square := fun s => (clamp (s * (w.1 : ℝ)), w.2)
    have hc : Continuous c :=
      (continuous_clamp.comp (continuous_id.mul continuous_const)).prodMk continuous_const
    have h1 : c 1 = w := Prod.ext (Subtype.ext ((congrArg (fun a => (clamp a : ℝ))
      (one_mul _)).trans (coe_clamp w.1.2))) rfl
    have hs : c '' Ioo 0 1 ⊆
        SquareEdgeChart.model.boundary Square \ range edgeMap := by
      rintro _ ⟨s, ⟨h0, h1⟩, rfl⟩
      have ha := w.1.2.1
      have hb := w.1.2.2
      have hlt : |s * (w.1 : ℝ)| < 1 := by
        rw [abs_mul, abs_of_pos h0]
        nlinarith [abs_le.2 w.1.2, abs_nonneg (w.1 : ℝ)]
      rw [abs_lt] at hlt
      have e : ((c s).1 : ℝ) = s * (w.1 : ℝ) := coe_clamp ⟨hlt.1.le, hlt.2.le⟩
      refine ⟨(mem_boundary _).2 (Or.inl (Or.inl hw)), fun h => ?_⟩
      rw [mem_range_edgeMap_iff, e] at h
      have hw' : ((c s).2 : ℝ) = -1 := hw
      rcases h with h | h | h <;> linarith
    rw [← h1]
    exact closure_mono hs (image_closure_subset_closure_image hc
      ⟨1, by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; norm_num, rfl⟩)

/-- The bottom side is connected. -/
theorem isConnected_bottom : IsConnected bottom := by
  have h : bottom = (fun a : Icc (-1 : ℝ) 1 => ((a, clamp (-1)) : Square)) '' univ := by
    ext w
    constructor
    · intro hw
      exact ⟨w.1, mem_univ _, Prod.ext rfl (Subtype.ext ((coe_clamp (by norm_num)).trans
        (Eq.symm hw)))⟩
    · rintro ⟨a, -, rfl⟩
      exact coe_clamp (by norm_num)
  rw [h]
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact ⟨⟨_, mem_image_of_mem _ (mem_univ (clamp 0))⟩,
    isPreconnected_univ.image _ (continuous_id.prodMk continuous_const).continuousOn⟩

/-- Every boundary point lies in the boundary component of the corner. -/
theorem corner_mem_connectedComponentIn {x : Square}
    (hx : x ∈ SquareEdgeChart.model.boundary Square) :
    corner ∈ connectedComponentIn (SquareEdgeChart.model.boundary Square) x := by
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  let H : Icc (-1 : ℝ) 1 → Set Square := fun c => range fun a => (a, c)
  let V : Icc (-1 : ℝ) 1 → Set Square := fun c => range fun a => (c, a)
  have hH : ∀ c, IsPreconnected (H c) := fun c =>
    isPreconnected_range (continuous_id.prodMk continuous_const)
  have hV : ∀ c, IsPreconnected (V c) := fun c =>
    isPreconnected_range (continuous_const.prodMk continuous_id)
  have hHb : ∀ c : Icc (-1 : ℝ) 1, ((c : ℝ) = -1 ∨ (c : ℝ) = 1) →
      H c ⊆ SquareEdgeChart.model.boundary Square := by
    rintro c hc _ ⟨a, rfl⟩
    exact (mem_boundary _).2 (Or.inl hc)
  have hVb : ∀ c : Icc (-1 : ℝ) 1, ((c : ℝ) = -1 ∨ (c : ℝ) = 1) →
      V c ⊆ SquareEdgeChart.model.boundary Square := by
    rintro c hc _ ⟨a, rfl⟩
    exact (mem_boundary _).2 (Or.inr hc)
  obtain ⟨x₁, x₂⟩ := x
  rcases (mem_boundary _).1 hx with h | h
  · refine IsPreconnected.subset_connectedComponentIn (s := H x₂ ∪ V (clamp (-1))) ?_ ?_ ?_
      (Or.inr ⟨clamp (-1), rfl⟩)
    · exact (hH x₂).union (clamp (-1), x₂) ⟨_, rfl⟩ ⟨_, rfl⟩ (hV _)
    · exact Or.inl ⟨x₁, rfl⟩
    · exact union_subset (hHb x₂ h) (hVb _ (Or.inl (coe_clamp (by norm_num))))
  · refine IsPreconnected.subset_connectedComponentIn (s := V x₁ ∪ H (clamp (-1))) ?_ ?_ ?_
      (Or.inr ⟨clamp (-1), rfl⟩)
    · exact (hV x₁).union (x₁, clamp (-1)) ⟨_, rfl⟩ ⟨_, rfl⟩ (hH _)
    · exact Or.inl ⟨x₂, rfl⟩
    · exact union_subset (hVb x₁ h) (hHb _ (Or.inl (coe_clamp (by norm_num))))

/-- Contracting after a mirror image still sends exactly the bottom side to the corner, and is
surjective, injective and open elsewhere: only the orientation is wrong. -/
theorem collapse_mirror_topology :
    Surjective (collapse.comp mirror) ∧ collapse.comp mirror ⁻¹' {corner} = bottom ∧
      InjOn (collapse.comp mirror) bottomᶜ ∧
      IsOpenMap (bottomᶜ.domRestrict (collapse.comp mirror)) := by
  have hm : ∀ w, w ∈ bottom ↔ mirror w ∈ bottom := fun w => Iff.rfl
  refine ⟨surjective_collapse.comp fun w => ⟨_, SquareEdgeChart.mirror_mirror w⟩, ?_, ?_, ?_⟩
  · ext w
    exact (collapse_eq_corner_iff (mirror w)).trans (hm w).symm
  · intro v hv w hw h
    rw [← SquareEdgeChart.mirror_mirror v, ← SquareEdgeChart.mirror_mirror w,
      injOn_collapse (fun h' => hv ((hm v).2 h')) (fun h' => hw ((hm w).2 h')) h]
  · let M : ↥bottomᶜ ≃ₜ ↥bottomᶜ :=
      { toFun := fun w => ⟨mirror w, fun h => w.2 ((hm w).2 h)⟩
        invFun := fun w => ⟨mirror w, fun h => w.2 ((hm w).2 h)⟩
        left_inv := fun w => Subtype.ext (SquareEdgeChart.mirror_mirror w)
        right_inv := fun w => Subtype.ext (SquareEdgeChart.mirror_mirror w)
        continuous_toFun := (mirror.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (mirror.continuous.comp continuous_subtype_val).subtype_mk _ }
    have e : bottomᶜ.domRestrict (collapse.comp mirror) = bottomᶜ.domRestrict collapse ∘ M :=
      funext fun w => ContinuousMap.comp_apply collapse mirror w.1
    rw [e]
    exact isOpenMap_collapse.comp M.isOpenMap

end CornerBlowUp
