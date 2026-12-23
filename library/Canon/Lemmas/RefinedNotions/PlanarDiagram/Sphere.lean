/-
The planar diagram of a sphere over the plane.
-/
import Canon.Geometry.Manifold.Bordism.PlanarDiagram
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.MorseForm
import Canon.Lemmas.Geometry.Manifold.PlanarDiagramExamples

/-!
# The planar diagram of a sphere over the plane

The projection of the unit sphere to the plane folds along the unit circle, whose highest and lowest
points are 2D Morse points. The plane is covered by four charts: the upper and the lower half plane,
and the right and the left part of a strip about the horizontal axis. There are two sheets over the
inside of the circle and none over its outside, so the unbounded chamber, which lies in no chart,
carries no sheets.

## Main definitions

* `RefinedNotions.SphereDiagram.graphic`: the circle as a graphic in the plane.
* `RefinedNotions.SphereDiagram.sheetData2D`: the sheet data for the four charts.
* `RefinedNotions.SphereDiagram.diagram`: the planar diagram, without a chambering graph.

## Main result

* `RefinedNotions.SphereDiagram.card_sheets`: the numbers of sheets inside and outside the circle.
-/

open Set Filter GenericMap GenericMap.FoldLine ComplementaryLemmas
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SphereDiagram

/-! ### The circle -/

/-- The sign of a side: `1` for the right and the upper side, `-1` for the left and the lower. -/
def sgn (b : Bool) : ℝ := cond b 1 (-1)

/-- The sign as a unit, with the opposite value: the index of a fold arc and of a 2D Morse point. -/
def index (b : Bool) : ℤˣ := cond b (-1) 1

theorem index_cast (b : Bool) : ((index b : ℤ) : ℝ) = -sgn b := by
  cases b <;> simp [index, sgn]

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by
  cases b <;> norm_num [sgn]

/-- The square of the distance from the origin. -/
def radius (y : Fin 2 → ℝ) : ℝ := y 0 ^ 2 + y 1 ^ 2

theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

/-- The right arc (`true`) and the left arc (`false`) of the circle, without the two poles. -/
def arc (b : Bool) : Set (Fin 2 → ℝ) := {y | radius y = 1 ∧ 0 < sgn b * y 0}

/-- The highest point `(0, 1)` (`true`) and the lowest point `(0, -1)` (`false`) of the circle. -/
def pole (b : Bool) : Fin 2 → ℝ := ![0, sgn b]

theorem radius_pole (b : Bool) : radius (pole b) = 1 := by
  simp [radius, pole, sgn_sq]

/-- The arcs are disjoint. -/
theorem disjoint_arc {b b' : Bool} (h : b ≠ b') : Disjoint (arc b) (arc b') := by
  refine disjoint_left.2 fun y hy hy' => ?_
  have h1 := hy.2
  have h2 := hy'.2
  cases b <;> cases b' <;> simp [sgn] at h h1 h2 <;> linarith

theorem pole_notMem_arc (b c : Bool) : pole c ∉ arc b := fun h => by
  have := h.2
  simp [pole] at this

/-- A point of the circle is on an arc or a pole. -/
theorem mem_arc_or_eq_pole {y : Fin 2 → ℝ} (h : radius y = 1) :
    (∃ b, y ∈ arc b) ∨ ∃ b, y = pole b := by
  rcases lt_trichotomy (y 0) 0 with h0 | h0 | h0
  · exact Or.inl ⟨false, h, by simpa [sgn] using h0⟩
  · right
    have h1 : (y 1 - 1) * (y 1 + 1) = 0 := by
      unfold radius at h
      rw [h0] at h
      linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · refine ⟨true, ?_⟩
      ext i
      fin_cases i
      · exact h0
      · exact sub_eq_zero.1 h2
    · refine ⟨false, ?_⟩
      ext i
      fin_cases i
      · exact h0
      · exact eq_neg_of_add_eq_zero_left h2
  · exact Or.inl ⟨true, h, by simpa [sgn] using h0⟩

/-- The arcs and the poles make up the circle. -/
theorem iUnion_arc_union_pole : (⋃ b, arc b) ∪ {pole true, pole false} = {y | radius y = 1} := by
  ext y
  simp only [mem_union, mem_iUnion, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro (⟨b, hb⟩ | rfl | rfl)
    exacts [hb.1, radius_pole _, radius_pole _]
  · intro h
    rcases mem_arc_or_eq_pole h with h | ⟨b, rfl⟩
    · exact Or.inl h
    · cases b
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)

/-- The abscissa of the point at the height `t` of an arc. -/
def abscissa (b : Bool) (t : ℝ) : ℝ := sgn b * √(1 - t ^ 2)

theorem mem_arc_iff {b : Bool} {y : Fin 2 → ℝ} :
    y ∈ arc b ↔ y 0 = abscissa b (y 1) ∧ y 1 ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : y 0 ^ 2 + y 1 ^ 2 = 1 := h1
    have h3 : 1 - y 1 ^ 2 = (sgn b * y 0) ^ 2 := by
      rw [mul_pow, sgn_sq]
      linarith
    have h4 : 0 < (sgn b * y 0) ^ 2 := by positivity
    refine ⟨?_, abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by linarith))⟩
    rw [abscissa, h3, Real.sqrt_sq h2.le, ← mul_assoc, ← sq, sgn_sq, one_mul]
  · rintro ⟨h1, h2⟩
    have h3 : 0 < 1 - y 1 ^ 2 := by
      have := (sq_lt_one_iff_abs_lt_one (y 1)).2 (abs_lt.2 h2)
      linarith
    refine ⟨?_, ?_⟩
    · show y 0 ^ 2 + y 1 ^ 2 = 1
      rw [h1, abscissa, mul_pow, sgn_sq, Real.sq_sqrt h3.le]
      ring
    · rw [h1, abscissa, ← mul_assoc, ← sq, sgn_sq, one_mul]
      exact Real.sqrt_pos.2 h3

theorem contDiffAt_abscissa (b : Bool) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (abscissa b) t := by
  have h := (sq_lt_one_iff_abs_lt_one t).2 (abs_lt.2 ht)
  exact contDiffAt_const.mul (ContDiffAt.sqrt (by fun_prop) (by linarith))

theorem continuous_abscissa (b : Bool) : Continuous (abscissa b) := by
  unfold abscissa
  fun_prop

/-- The part of an arc between two heights is connected. -/
theorem isPreconnected_arc_inter (b : Bool) {I : Set ℝ} (hI : OrdConnected I) :
    IsPreconnected (arc b ∩ {y | y 1 ∈ I}) := by
  have h : arc b ∩ {y | y 1 ∈ I} = (fun t => ![abscissa b t, t]) '' (Ioo (-1 : ℝ) 1 ∩ I) := by
    ext y
    rw [mem_inter_iff, mem_arc_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨y 1, ⟨h2, h3⟩, ?_⟩
      ext i
      fin_cases i
      · exact h1.symm
      · rfl
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨rfl, ht.1⟩, ht.2⟩
  rw [h]
  refine IsPreconnected.image ?_ _ (Continuous.continuousOn ?_)
  · exact (ordConnected_Ioo.inter hI).isPreconnected
  · exact continuous_pi fun i => by
      fin_cases i
      · exact continuous_abscissa b
      · exact continuous_id

theorem isPreconnected_arc (b : Bool) : IsPreconnected (arc b) := by
  have := isPreconnected_arc_inter b ordConnected_univ
  rwa [show {y : Fin 2 → ℝ | y 1 ∈ (univ : Set ℝ)} = univ from eq_univ_of_forall fun _ =>
    mem_univ _, inter_univ] at this

/-- The closure of an arm adds at most the poles. -/
theorem closure_arc_subset (b : Bool) : closure (arc b) ⊆ arc b ∪ {pole true, pole false} := by
  intro y hy
  have hcl : closure (arc b) ⊆ {y | radius y = 1} ∩ {y | 0 ≤ sgn b * y 0} :=
    closure_minimal (fun y hy => ⟨hy.1, hy.2.le⟩)
      ((isClosed_eq continuous_radius continuous_const).inter
        (isClosed_le continuous_const (by fun_prop)))
  obtain ⟨h1, h2⟩ := hcl hy
  rcases mem_arc_or_eq_pole h1 with ⟨b', hb'⟩ | ⟨c, rfl⟩
  · left
    have h3 := hb'.2
    have h2' : 0 ≤ sgn b * y 0 := h2
    refine ⟨h1, lt_of_le_of_ne h2' fun h => ?_⟩
    rcases mul_eq_zero.1 h.symm with h | h
    · exact sgn_ne_zero b h
    · rw [h, mul_zero] at h3
      exact lt_irrefl _ h3
  · right
    cases c
    · exact Or.inr rfl
    · exact Or.inl rfl

/-! ### The charts at the poles -/

/-- The coordinates `(y₀, ±(y₁² - 1), y₂)` around a pole. -/
def poleChart (b : Bool) (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![y 0, sgn b * (y 1 ^ 2 - 1), y 2]

/-- The scaling of the coordinate `y₁` by two. -/
def scale : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i => ContinuousLinearEquiv.unitsEquivAut ℝ
    (![1, Units.mk0 2 (by norm_num), 1] i : ℝˣ)

theorem contDiff_poleChart (b : Bool) : ContDiff ℝ ∞ (poleChart b) :=
  contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_const.mul (((contDiff_apply ℝ ℝ 1).pow 2).sub contDiff_const)
    · exact contDiff_apply ℝ ℝ 2

theorem hasFDerivAt_poleChart (b : Bool) :
    HasFDerivAt (poleChart b) (scale : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) ![0, sgn b, 0] := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (hasFDerivAt_apply (0 : Fin 3) _).congr_fderiv ?_
    ext v
    simp [scale]
  · have h := (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3)
      (![0, sgn b, 0] : Fin 3 → ℝ)).pow 2).sub_const 1).const_mul (sgn b)
    refine h.congr_fderiv ?_
    ext v
    have := sgn_sq b
    simp [scale]
    linear_combination (2 * v 1) * this
  · refine (hasFDerivAt_apply (2 : Fin 3) _).congr_fderiv ?_
    ext v
    simp [scale]

theorem isFlagChartAt_poleChart (b : Bool) : IsFlagChartAt (poleChart b) ![0, sgn b, 0] where
  contDiffOn := ⟨univ, univ_mem, (contDiff_poleChart b).contDiffOn⟩
  hasFDerivAt := ⟨scale, hasFDerivAt_poleChart b⟩
  comp_two y y' h := h
  comp_one y y' h _ := by
    show sgn b * (y 1 ^ 2 - 1) = sgn b * (y' 1 ^ 2 - 1)
    rw [h]
  pos i := by
    rw [(hasFDerivAt_poleChart b).fderiv]
    fin_cases i <;> simp [scale]

theorem poleChart_pole (b : Bool) : poleChart b ![0, sgn b, 0] = 0 := by
  ext i
  fin_cases i
  · rfl
  · show sgn b * (sgn b ^ 2 - 1) = 0
    rw [sgn_sq, sub_self, mul_zero]
  · rfl

theorem normalForm_pole (b : Bool) : SingularityType.morse2D.normalForm (index b, index b) =
    MorseForm.morseF (-sgn b) (-sgn b) := by
  rw [MorseForm.normalForm_morse2D, index_cast]

/-- In the chart at a pole the graphic of the normal form is the circle. -/
theorem poleChart_mem_graphic_iff (b : Bool) (y : Fin 3 → ℝ) :
    poleChart b y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (MorseForm.morseF (-sgn b) (-sgn b)) ↔ radius ![y 0, y 1] = 1 := by
  rw [MorseForm.graphic_morseF (neg_ne_zero.2 (sgn_ne_zero b))]
  show sgn b * (y 1 ^ 2 - 1) = -sgn b * y 0 ^ 2 ↔ y 0 ^ 2 + y 1 ^ 2 = 1
  constructor
  · intro h
    have h1 : sgn b * (y 0 ^ 2 + y 1 ^ 2 - 1) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left (sgn_ne_zero b)
    linarith
  · intro h
    linear_combination sgn b * h

/-- In the chart at a pole the fold graphic of index `ε` of the normal form is the arc of index
`ε`. -/
theorem poleChart_mem_foldGraphic_iff (b : Bool) (ε : ℤˣ) (y : Fin 3 → ℝ) :
    poleChart b y ∈ foldGraphic (MorseForm.morseF (-sgn b) (-sgn b)) ε ↔
      radius ![y 0, y 1] = 1 ∧ ((ε : ℤ) : ℝ) * y 0 < 0 := by
  have hb : -sgn b ≠ 0 := neg_ne_zero.2 (sgn_ne_zero b)
  rw [← poleChart_mem_graphic_iff b, MorseForm.graphic_morseF hb,
    MorseForm.foldGraphic_morseF hb hb]
  refine and_congr_right fun _ => ?_
  show 0 < -(((ε : ℤ) : ℝ) * -sgn b * -sgn b * y 0) ↔ _
  rw [show -(((ε : ℤ) : ℝ) * -sgn b * -sgn b * y 0) = -(sgn b ^ 2 * (((ε : ℤ) : ℝ) * y 0)) by ring,
    sgn_sq, one_mul, Left.neg_pos_iff]

/-! ### The graphic -/

/-- The arcs of index `ε`, cut out by equations. -/
theorem mem_iUnion_arc_iff (ε : ℤˣ) (y : Fin 2 → ℝ) :
    y ∈ (⋃ (b) (_ : index b = ε), arc b) ↔ radius y = 1 ∧ ((ε : ℤ) : ℝ) * y 0 < 0 := by
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨b, rfl, h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [index_cast, neg_mul]
    exact neg_neg_of_pos h2
  · rintro ⟨h1, h2⟩
    obtain ⟨b, rfl⟩ : ∃ b, index b = ε := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    refine ⟨b, rfl, h1, ?_⟩
    rw [index_cast, neg_mul] at h2
    exact neg_lt_zero.1 h2

/-- The side of a pole: upper or lower. -/
theorem decide_pole (b : Bool) : decide (0 < pole b 1) = b := by
  cases b <;> simp [pole, sgn]

/-- The graphic of the sphere: a circle, whose highest and lowest points are 2D Morse points. -/
def graphic : Graphic2D (univ : Set (Fin 2 → ℝ)) where
  Curve := Bool
  curve := arc
  foldIndex := index
  morse := {pole true, pole false}
  morseIndex := fun p => ((index (decide (0 < p.1 1)), index (decide (0 < p.1 1))) : ℤˣ × ℤˣ)
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := subset_univ _
  isPreconnected := isPreconnected_arc
  isLocalGraph := fun b p hp => by
    refine ⟨abscissa b, contDiffAt_abscissa b (mem_arc_iff.1 hp).2, {q | 0 < sgn b * q 0},
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp.2, ?_⟩
    ext q
    rw [inter_univ]
    constructor
    · exact fun h => ⟨(mem_arc_iff.1 h.1).1, h.2⟩
    · rintro ⟨h1, h2⟩
      have h1' : q 0 = abscissa b (q 1) := h1
      have h2' : 0 < sgn b * q 0 := h2
      refine ⟨⟨?_, h2⟩, h2⟩
      have h3 : 0 < √(1 - q 1 ^ 2) := by
        rw [h1', abscissa, ← mul_assoc, ← sq, sgn_sq, one_mul] at h2'
        exact h2'
      show q 0 ^ 2 + q 1 ^ 2 = 1
      rw [h1', abscissa, mul_pow, sgn_sq, Real.sq_sqrt (Real.sqrt_pos.1 h3).le]
      ring
  closure_subset := fun b => by
    rw [inter_univ, Finset.coe_empty, union_empty, Finset.coe_pair]
    exact closure_arc_subset b
  disjoint := fun b => by
    rw [Finset.coe_empty, union_empty, Finset.coe_pair]
    refine disjoint_left.2 fun y hy hy' => ?_
    rcases hy' with rfl | rfl
    exacts [pole_notMem_arc _ _ hy, pole_notMem_arc _ _ hy]
  disjoint_morse_cusp := by simp
  transverse := fun c c' h p hp => (disjoint_left.1 (disjoint_arc h) hp.1 hp.2).elim
  no_triple := fun c p _ => by
    have := Fintype.card_le_of_embedding c
    simp at this
  morse_model := fun p => by
    obtain ⟨b, hb⟩ : ∃ b, p.1 = pole b := by
      rcases Finset.mem_insert.1 p.2 with h | h
      exacts [⟨true, h⟩, ⟨false, Finset.mem_singleton.1 h⟩]
    have hc : (![p.1 0, p.1 1, 0] : Fin 3 → ℝ) = ![0, sgn b, 0] := by
      rw [hb]
      rfl
    rw [hc, hb, decide_pole, normalForm_pole]
    refine ⟨poleChart b, isFlagChartAt_poleChart b, poleChart_pole b, univ, univ_mem, ?_,
      fun ε => ?_⟩
    · rw [Finset.coe_empty, union_empty, Finset.coe_pair, iUnion_arc_union_pole]
      ext y
      simp only [inter_univ, mem_inter_iff, mem_preimage, poleChart_mem_graphic_iff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mem_univ _⟩, h.2⟩⟩
    · ext y
      simp only [inter_univ, mem_inter_iff, mem_preimage, poleChart_mem_foldGraphic_iff]
      exact ⟨fun h => ⟨(mem_iUnion_arc_iff ε _).1 h.1.1, h.2⟩,
        fun h => ⟨⟨(mem_iUnion_arc_iff ε _).2 h.1, mem_univ _⟩, h.2⟩⟩
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-- The locus of the graphic is the circle. -/
theorem graphic_locus : graphic.locus = {y | radius y = 1} := by
  rw [← iUnion_arc_union_pole]
  show (⋃ b, arc b) ∪ ↑({pole true, pole false} : Finset (Fin 2 → ℝ)) ∪
    ↑(∅ : Finset (Fin 2 → ℝ)) = _
  rw [Finset.coe_pair, Finset.coe_empty, union_empty]

theorem mem_graphic_foldLocus_iff (ε : ℤˣ) (y : Fin 2 → ℝ) :
    y ∈ graphic.foldLocus ε ↔ radius y = 1 ∧ ((ε : ℤ) : ℝ) * y 0 < 0 :=
  mem_iUnion_arc_iff ε y

/-- The smooth part of an arc is the arc. -/
theorem graphic_smoothFold (c : Bool) : graphic.smoothFold c = arc c := by
  show arc c \ (⋃ (c') (_ : c' ≠ c), arc c') = arc c
  refine sdiff_eq_left.2 ?_
  simp only [disjoint_iUnion_right]
  exact fun c' h => disjoint_arc (Ne.symm h)

/-- A set that meets the circle is a chart of fold type of the graphic. -/
theorem graphic_kindIn {V : Set (Fin 2 → ℝ)} (h : ∃ y ∈ V, radius y = 1) :
    graphic.kindIn V = .folds 1 := by
  classical
  unfold Graphic2D.kindIn
  rw [if_neg, if_neg, if_pos]
  · obtain ⟨y, hy, h⟩ := h
    exact ⟨y, hy, graphic_locus.symm.subset h⟩
  · rintro ⟨c, c', h, y, -, hy⟩
    exact disjoint_left.1 (disjoint_arc h) hy.1 hy.2
  · simp [graphic]

/-! ### The four charts -/

/-- The four charts: the upper and the lower half plane, each with one pole, and the right and the
left part of the strip between the heights `-1/2` and `1/2`, each with a piece of one arc. -/
def chart : Bool ⊕ Bool → Set (Fin 2 → ℝ)
  | .inl b => {y | 0 < sgn b * y 1}
  | .inr b => {y | (-1 / 2 < y 1 ∧ y 1 < 1 / 2) ∧ -1 / 2 < sgn b * y 0}

theorem isOpen_chart (i : Bool ⊕ Bool) : IsOpen (chart i) := by
  rcases i with b | b
  · exact isOpen_lt continuous_const (by fun_prop)
  · exact ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) continuous_const)).inter
      (isOpen_lt continuous_const (continuous_const.mul (continuous_apply 0)))

theorem convex_chart (i : Bool ⊕ Bool) : Convex ℝ (chart i) := by
  have h (b : Bool) (k : Fin 2) : IsLinearMap ℝ fun y : Fin 2 → ℝ => sgn b * y k :=
    ⟨fun _ _ => mul_add _ _ _, fun _ _ => mul_left_comm _ _ _⟩
  have h' : IsLinearMap ℝ fun y : Fin 2 → ℝ => y 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rcases i with b | b
  · exact convex_halfSpace_gt (h b 1) 0
  · exact ((convex_halfSpace_gt h' _).inter (convex_halfSpace_lt h' _)).inter
      (convex_halfSpace_gt (h b 0) _)

theorem iUnion_chart : ⋃ i, chart i = univ := by
  refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
  rcases lt_trichotomy (y 1) 0 with h | h | h
  · exact ⟨.inl false, show 0 < -1 * y 1 by linarith⟩
  · rcases le_total (y 0) 0 with h' | h'
    · exact ⟨.inr false, ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩,
        show -1 / 2 < -1 * y 0 by linarith⟩
    · exact ⟨.inr true, ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩,
        show -1 / 2 < 1 * y 0 by linarith⟩
  · exact ⟨.inl true, show 0 < 1 * y 1 by linarith⟩

/-- A pole lies in one chart only. -/
theorem eq_of_pole_mem_chart {c : Bool} {i : Bool ⊕ Bool} (h : pole c ∈ chart i) : i = .inl c := by
  rcases i with b | b
  · have h' : 0 < sgn b * sgn c := h
    cases b <;> cases c <;> simp [sgn] at h' ⊢
    all_goals linarith
  · have h' : -1 / 2 < sgn c ∧ sgn c < 1 / 2 := h.1
    cases c <;> norm_num [sgn] at h'

/-- A point of the circle in a part of the strip is on the arc of that part. -/
theorem mem_arc_of_mem_chart {b : Bool} {y : Fin 2 → ℝ} (hy : y ∈ chart (.inr b))
    (h : 1 ≤ radius y) : 0 < sgn b * y 0 := by
  have h1 : 1 ≤ y 0 ^ 2 + y 1 ^ 2 := h
  obtain ⟨⟨h2, h3⟩, h4⟩ := hy
  have h5 : y 0 ^ 2 = (sgn b * y 0) ^ 2 := by rw [mul_pow, sgn_sq, one_mul]
  rw [h5] at h1
  by_contra h6
  nlinarith

/-- A base point of each chart inside (`true`) and outside (`false`) the circle. -/
def basePoint (c : Bool) : Bool ⊕ Bool → Fin 2 → ℝ
  | .inl b => ![0, sgn b * cond c (1 / 2) 2]
  | .inr b => ![sgn b * cond c (1 / 2) 2, 0]

theorem basePoint_mem_chart (c : Bool) (i : Bool ⊕ Bool) : basePoint c i ∈ chart i := by
  rcases i with b | b
  · show 0 < sgn b * (sgn b * cond c (1 / 2) 2)
    rw [← mul_assoc, ← sq, sgn_sq]
    cases c <;> norm_num
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · show -1 / 2 < (0 : ℝ)
      norm_num
    · show (0 : ℝ) < 1 / 2
      norm_num
    · show -1 / 2 < sgn b * (sgn b * cond c (1 / 2) 2)
      rw [← mul_assoc, ← sq, sgn_sq]
      cases c <;> norm_num

theorem radius_basePoint (c : Bool) (i : Bool ⊕ Bool) :
    radius (basePoint c i) = cond c (1 / 4) 4 := by
  rcases i with b | b <;> simp [radius, basePoint, mul_pow, sgn_sq] <;> cases c <;> norm_num

/-- The part of a chart inside (`true`) or outside (`false`) the circle. -/
def part (i : Bool ⊕ Bool) (c : Bool) : Set (Fin 2 → ℝ) :=
  chart i ∩ cond c {y | radius y < 1} {y | 1 < radius y}

theorem basePoint_mem_part (i : Bool ⊕ Bool) (c : Bool) : basePoint c i ∈ part i c := by
  refine ⟨basePoint_mem_chart c i, ?_⟩
  have := radius_basePoint c i
  cases c
  · show 1 < radius _
    rw [this]
    norm_num
  · show radius _ < 1
    rw [this]
    norm_num

/-- The disc is convex. -/
theorem convex_disc : Convex ℝ {y : Fin 2 → ℝ | radius y < 1} := by
  intro x hx y hy a b ha hb hab
  have hx' : radius x < 1 := hx
  have hy' : radius y < 1 := hy
  show radius (a • x + b • y) < 1
  have h1 : radius (a • x + b • y) = a * radius x + b * radius y - a * b * radius (x - y) := by
    obtain rfl : b = 1 - a := by linarith
    simp only [radius, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h2 : 0 ≤ a * b * radius (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    linarith
  · have h3 := mul_lt_mul_of_pos_left hx' ha'
    have h4 := mul_le_mul_of_nonneg_left hy'.le hb
    linarith

/-- The outer part of a chart is connected, if it lies on one side of a coordinate axis. -/
theorem isPreconnected_outside {V : Set (Fin 2 → ℝ)} (hV : Convex ℝ V) (k l : Fin 2) (hkl : k ≠ l)
    (b : Bool) (h1 : ∀ y ∈ V, 1 < radius y → 0 < sgn b * y k)
    (h2 : ∀ y ∈ V, 1 < radius y → Function.update y k (2 * sgn b) ∈ V)
    (h3 : (Pi.single k (2 * sgn b) : Fin 2 → ℝ) ∈ V) :
    IsPreconnected (V ∩ {y | 1 < radius y}) := by
  have hr : ∀ y : Fin 2 → ℝ, radius y = (sgn b * y k) ^ 2 + y l ^ 2 := fun y => by
    rw [mul_pow, sgn_sq, one_mul, radius]
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · rfl
    · exact add_comm _ _
    · exact absurd rfl hkl
  refine isPreconnected_of_forall (Pi.single k (2 * sgn b)) fun y hy => ?_
  have hy1 : 1 < radius y := hy.2
  have hyk := h1 y hy.1 hy1
  have hyV := h2 y hy.1 hy1
  refine ⟨segment ℝ (Pi.single k (2 * sgn b)) (Function.update y k (2 * sgn b)) ∪
    segment ℝ (Function.update y k (2 * sgn b)) y, ?_,
      Or.inl (left_mem_segment ℝ _ _), Or.inr (right_mem_segment ℝ _ _),
      (convex_segment _ _).isPreconnected.union (Function.update y k (2 * sgn b))
        (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected⟩
  have hs : sgn b * (2 * sgn b) = 2 := by linear_combination 2 * sgn_sq b
  refine union_subset (fun z hz => ⟨hV.segment_subset h3 hyV hz, ?_⟩) fun z hz =>
    ⟨hV.segment_subset hyV hy.1 hz, ?_⟩
  · obtain ⟨a, c, ha, hc, hac, rfl⟩ := hz
    show 1 < radius _
    rw [hr]
    have e : sgn b * (a • Pi.single k (2 * sgn b) + c • Function.update y k (2 * sgn b) :
        Fin 2 → ℝ) k = 2 := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Function.update_self, smul_eq_mul]
      rw [← add_mul, hac, one_mul, hs]
    rw [e]
    nlinarith [sq_nonneg ((a • Pi.single k (2 * sgn b) + c • Function.update y k (2 * sgn b) :
        Fin 2 → ℝ) l)]
  · obtain ⟨a, c, ha, hc, hac, rfl⟩ := hz
    show 1 < radius _
    rw [hr]
    have e1 : sgn b * (a • Function.update y k (2 * sgn b) + c • y : Fin 2 → ℝ) k =
        a * 2 + c * (sgn b * y k) := by
      simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
      linear_combination a * hs
    have e2 : (a • Function.update y k (2 * sgn b) + c • y : Fin 2 → ℝ) l = y l := by
      simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hkl.symm, smul_eq_mul]
      rw [← add_mul, hac, one_mul]
    rw [e1, e2]
    rw [hr] at hy1
    rcases le_total (sgn b * y k) 2 with h | h
    · have h4 : sgn b * y k ≤ a * 2 + c * (sgn b * y k) := by
        have := mul_le_mul_of_nonneg_left h ha
        obtain rfl : c = 1 - a := by linarith
        linarith
      have h5 := pow_le_pow_left₀ hyk.le h4 2
      linarith
    · have h4 : 2 ≤ a * 2 + c * (sgn b * y k) := by
        have := mul_le_mul_of_nonneg_left h hc
        obtain rfl : c = 1 - a := by linarith
        linarith
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h4 2
      nlinarith [sq_nonneg (y l)]

/-- The two parts of a chart are connected. -/
theorem isPreconnected_part (i : Bool ⊕ Bool) (c : Bool) : IsPreconnected (part i c) := by
  cases c
  · rcases i with b | b
    · refine isPreconnected_outside (convex_chart _) 1 0 (by decide) b (fun y hy _ => hy)
        (fun y hy _ => ?_) ?_
      · show 0 < sgn b * Function.update y 1 (2 * sgn b) 1
        rw [Function.update_self]
        nlinarith [sgn_sq b]
      · show 0 < sgn b * (Pi.single 1 (2 * sgn b) : Fin 2 → ℝ) 1
        rw [Pi.single_eq_same]
        nlinarith [sgn_sq b]
    · refine isPreconnected_outside (convex_chart _) 0 1 (by decide) b
        (fun y hy h => mem_arc_of_mem_chart hy h.le) (fun y hy _ => ⟨?_, ?_⟩) ⟨?_, ?_⟩
      · exact hy.1
      · show -1 / 2 < sgn b * Function.update y 0 (2 * sgn b) 0
        rw [Function.update_self]
        nlinarith [sgn_sq b]
      · show -1 / 2 < (0 : ℝ) ∧ (0 : ℝ) < 1 / 2
        norm_num
      · show -1 / 2 < sgn b * (Pi.single 0 (2 * sgn b) : Fin 2 → ℝ) 0
        rw [Pi.single_eq_same]
        nlinarith [sgn_sq b]
  · exact ((convex_chart i).inter convex_disc).isPreconnected

/-! ### The inside and the outside of the circle -/

variable {V : Set (Fin 2 → ℝ)}

/-- Whether a point off the circle is inside it. -/
def isInside (q : ↥(V \ graphic.locus)) : Bool := decide (radius q.1 < 1)

theorem radius_ne (q : ↥(V \ graphic.locus)) : radius q.1 ≠ 1 := fun h =>
  q.2.2 (graphic_locus.symm.subset h)

theorem continuous_isInside : Continuous (isInside (V := V)) := by
  have hc : Continuous fun q : ↥(V \ graphic.locus) => radius q.1 :=
    continuous_radius.comp continuous_subtype_val
  refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
  · have h : isInside ⁻¹' {true} = {q : ↥(V \ graphic.locus) | radius q.1 ≤ 1} := by
      ext q
      simp only [isInside, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (radius_ne q)⟩
    rw [h]
    exact isClosed_le hc continuous_const
  · have h : isInside ⁻¹' {true} = {q : ↥(V \ graphic.locus) | radius q.1 < 1} := by
      ext q
      simp [isInside]
    rw [h]
    exact isOpen_lt hc continuous_const

/-- Whether a component off the circle is inside it. -/
def insideOf : ConnectedComponents ↥(V \ graphic.locus) → Bool :=
  continuous_isInside.connectedComponentsLift

theorem part_subset (i : Bool ⊕ Bool) (c : Bool) : part i c ⊆ chart i \ graphic.locus := by
  rw [graphic_locus]
  rintro q ⟨hq, hc⟩
  refine ⟨hq, fun hl => ?_⟩
  have hl' : radius q = 1 := hl
  cases c
  · exact absurd (show 1 < radius q from hc) (by rw [hl']; exact lt_irrefl _)
  · exact absurd (show radius q < 1 from hc) (by rw [hl']; exact lt_irrefl _)

theorem mem_part_isInside {i : Bool ⊕ Bool} (q : ↥(chart i \ graphic.locus)) :
    q.1 ∈ part i (isInside q) := by
  refine ⟨q.2.1, ?_⟩
  by_cases h : radius q.1 < 1
  · rw [isInside, decide_eq_true h]
    exact h
  · rw [isInside, decide_eq_false h]
    exact lt_of_le_of_ne (not_lt.1 h) (radius_ne q).symm

/-- The two components of a chart without the circle. -/
def sideEquiv (i : Bool ⊕ Bool) :
    ConnectedComponents ↥(chart i \ graphic.locus) ≃ (Fin 1 → Bool) where
  toFun := fun C _ => insideOf C
  invFun := fun r => .mk ⟨basePoint (r 0) i, part_subset i _ (basePoint_mem_part i _)⟩
  left_inv := fun C => by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
    exact mk_eq_mk_of_mem (isPreconnected_part i (isInside q)) (part_subset i _)
      (basePoint_mem_part i _) (mem_part_isInside q)
  right_inv := fun r => by
    funext k
    rw [Subsingleton.elim k 0]
    show decide (radius (basePoint (r 0) i) < 1) = r 0
    rw [radius_basePoint]
    cases r 0 <;> norm_num

/-- The component next to a point of an arc on the side `σ` is inside the circle exactly when `σ` is
the index of the arc. -/
theorem insideOf_of_isSideAt {C : ConnectedComponents ↥(V \ graphic.locus)} {a : Bool}
    {p : Fin 2 → ℝ} (hp : p ∈ arc a) {σ : ℤˣ} (hC : IsSideAt C p σ) :
    insideOf C = decide (σ = index a) := by
  obtain ⟨s, ⟨⟨h, rfl⟩, hs⟩, hs'⟩ :=
    ((hC.and self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp.2))).exists
  have hs0 : (0 : ℝ) < s := hs
  have hs1 : s < sgn a * p 0 := hs'
  have hp1 : p 0 ^ 2 + p 1 ^ 2 = 1 := hp.1
  have e0 : (p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 0 =
      p 0 + ((σ : ℤ) : ℝ) * s := by simp
  have e1 : (p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 1 = p 1 := by simp
  refine decide_eq_decide.2 ?_
  show (p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 0 ^ 2 +
    (p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 1 ^ 2 < 1 ↔ _
  rw [e0, e1]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> cases a <;> simp [sgn, index] at hs1 ⊢ <;>
    nlinarith

/-! ### The sheets -/

theorem kindIn_chart (i : Bool ⊕ Bool) : graphic.kindIn (chart i) = .folds 1 := by
  refine graphic_kindIn ?_
  rcases i with b | b
  · refine ⟨pole b, ?_, radius_pole b⟩
    show 0 < sgn b * sgn b
    rw [← sq, sgn_sq]
    exact one_pos
  · refine ⟨![sgn b, 0], ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show -1 / 2 < (0 : ℝ)
      norm_num
    · show (0 : ℝ) < 1 / 2
      norm_num
    · show -1 / 2 < sgn b * sgn b
      rw [← sq, sgn_sq]
      norm_num
    · simp [radius, sgn_sq]

/-- The regions of two charts that contain a component of their overlap are both inside the circle
or both outside it. -/
theorem sideEquiv_componentsIncl {i : Bool ⊕ Bool} (h : V \ graphic.locus ⊆ chart i \ graphic.locus)
    (C : ConnectedComponents ↥(V \ graphic.locus)) :
    sideEquiv i (componentsIncl h C) = fun _ => insideOf C := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
  rfl

/-- The sheets of the sphere: two inside the circle and none outside it. -/
def sheetData : SheetData graphic.locus graphic.kindIn chart where
  loc := fun _ => .folds (foldSheets Empty)
  kind_loc := fun i => (kindIn_chart i).symm
  region := sideEquiv
  glue := fun _ _ C => Equiv.cast (congrArg (foldSheets Empty).Region
    ((sideEquiv_componentsIncl _ C).trans (sideEquiv_componentsIncl _ C).symm))
  cocycle := fun _ _ _ _ _ => Equiv.ext fun _ => rfl

/-- There are no sheets outside the circle. -/
theorem isEmpty_region {r : Fin 1 → Bool} (h : r 0 = false) :
    IsEmpty ((foldSheets Empty).Region r) := by
  refine ⟨?_⟩
  rintro (s | ⟨⟨k, hk⟩, t⟩)
  · exact s.elim
  · exact absurd (h.symm.trans (Subsingleton.elim k 0 ▸ hk)) Bool.false_ne_true

/-- There are two sheets inside the circle. -/
def regionEquiv : (foldSheets Empty).Region (fun _ => true) ≃ Bool where
  toFun := Sum.elim Empty.elim fun t => t.2
  invFun := fun t => .inr ⟨⟨0, rfl⟩, t⟩
  left_inv := by
    rintro (s | ⟨⟨k, hk⟩, t⟩)
    · exact s.elim
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      rfl
  right_inv := fun _ => rfl

/-- The arcs of the charts: each goes to the one wall of its chart. -/
def arcData : sheetData.ArcData graphic.smoothFold graphic.foldIndex where
  wall := fun _ _ _ => ⟨0, fun _ => false, rfl⟩
  lower_side := fun _ a p hp C hC => by
    have hpl : p ∈ arc a := graphic_smoothFold a ▸ hp.2
    show (fun _ => insideOf C) = fun _ => false
    rw [insideOf_of_isSideAt hpl hC]
    funext _
    refine decide_eq_false ?_
    show ¬ -index a = index a
    cases a <;> decide
  upper_side := fun _ a p hp C hC => by
    have hpl : p ∈ arc a := graphic_smoothFold a ▸ hp.2
    show (fun _ => insideOf C) = fun k => false || decide (k = 0)
    rw [insideOf_of_isSideAt hpl hC]
    funext k
    rw [Subsingleton.elim k 0]
    exact decide_eq_true rfl
  glue_incl := fun _ _ _ _ _ _ _ _ _ _ _ _ he _ s =>
    ((isEmpty_region (congrFun he.1 0).symm).false s).elim
  wall_injOn := fun _ x hx => hx.elim

/-! ### The charts are normal coordinate neighbourhoods -/

theorem isModelNbhd_inl (b : Bool) :
    IsModelNbhd (prism graphic.locus univ) (fun ε => prism (graphic.foldLocus ε) univ)
      (prism (chart (.inl b)) univ)
      [SingularityType.morse2D.normalForm (index b, index b)] := by
  refine ⟨![0, sgn b, 0], ⟨?_, mem_univ _⟩, poleChart b, isFlagChartAt_poleChart b,
    poleChart_pole b, (contDiff_poleChart b).contDiffOn, ?_, ?_, fun ε => ?_⟩
  · show 0 < sgn b * sgn b
    rw [← sq, sgn_sq]
    exact one_pos
  · rintro y ⟨hy, -⟩ y' ⟨hy', -⟩ h
    have h0 : y 0 = y' 0 := congrFun h 0
    have h1 : sgn b * (y 1 ^ 2 - 1) = sgn b * (y' 1 ^ 2 - 1) := congrFun h 1
    have h2 : y 2 = y' 2 := congrFun h 2
    have h3 : 0 < sgn b * y 1 := hy
    have h4 : 0 < sgn b * y' 1 := hy'
    have h5 : (y 1 - y' 1) * (sgn b * y 1 + sgn b * y' 1) = 0 := by linear_combination h1
    have h6 := (mul_eq_zero.1 h5).resolve_right (by positivity)
    ext i
    fin_cases i
    exacts [h0, sub_eq_zero.1 h6, h2]
  · rw [iUnion_mem_singleton, normalForm_pole]
    ext z
    constructor
    · rintro ⟨y, ⟨hyL, hyV⟩, rfl⟩
      have h : ![y 0, y 1] ∈ graphic.locus := hyL.1
      rw [graphic_locus] at h
      exact ⟨(poleChart_mem_graphic_iff b y).2 h, y, hyV, rfl⟩
    · rintro ⟨hz, y, hyV, rfl⟩
      refine ⟨y, ⟨⟨?_, mem_univ _⟩, hyV⟩, rfl⟩
      rw [graphic_locus]
      exact (poleChart_mem_graphic_iff b y).1 hz
  · beta_reduce
    rw [iUnion_mem_singleton, normalForm_pole]
    ext z
    constructor
    · rintro ⟨y, ⟨hyL, hyV⟩, rfl⟩
      exact ⟨(poleChart_mem_foldGraphic_iff b ε y).2 ((mem_graphic_foldLocus_iff ε _).1 hyL.1), y,
        hyV, rfl⟩
    · rintro ⟨hz, y, hyV, rfl⟩
      exact ⟨y, ⟨⟨(mem_graphic_foldLocus_iff ε _).2 ((poleChart_mem_foldGraphic_iff b ε y).1 hz),
        mem_univ _⟩, hyV⟩, rfl⟩

/-- The coordinates `(y₀ - x(y₁), y₁, y₂)` around an arc `y₀ = x(y₁)`. -/
def arcChart (b : Bool) (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![y 0 - abscissa b (y 1), y 1, y 2]

theorem hasDerivAt_abscissa (b : Bool) : HasDerivAt (abscissa b) 0 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_sub 1).sqrt (by norm_num)).const_mul (sgn b)
  refine h.congr_deriv ?_
  simp

theorem hasFDerivAt_arcChart (b : Bool) :
    HasFDerivAt (arcChart b) (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) ![sgn b, 0, 0] := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have h := HasDerivAt.comp_hasFDerivAt (f := fun y : Fin 3 → ℝ => y 1) ![sgn b, 0, 0]
      (hasDerivAt_abscissa b) (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) (![sgn b, 0, 0] : Fin 3 → ℝ))
    refine ((hasFDerivAt_apply (0 : Fin 3) _).sub h).congr_fderiv ?_
    ext v
    simp
  · exact hasFDerivAt_apply (1 : Fin 3) _
  · exact hasFDerivAt_apply (2 : Fin 3) _

theorem contDiffOn_arcChart (b : Bool) :
    ContDiffOn ℝ ∞ (arcChart b) {y | -1 < y 1 ∧ y 1 < 1} :=
  contDiffOn_pi.2 fun i => by
    fin_cases i
    · exact (contDiff_apply ℝ ℝ (0 : Fin 3)).contDiffOn.sub fun y hy =>
        (ContDiffAt.comp (f := fun y : Fin 3 → ℝ => y 1) y (contDiffAt_abscissa b hy)
          (contDiff_apply ℝ ℝ (1 : Fin 3)).contDiffAt).contDiffWithinAt
    · exact (contDiff_apply ℝ ℝ (1 : Fin 3)).contDiffOn
    · exact (contDiff_apply ℝ ℝ (2 : Fin 3)).contDiffOn

theorem isFlagChartAt_arcChart (b : Bool) : IsFlagChartAt (arcChart b) ![sgn b, 0, 0] where
  contDiffOn := ⟨_, ((isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt (continuous_apply 1) continuous_const)).mem_nhds
      ⟨show -1 < (0 : ℝ) by norm_num, show (0 : ℝ) < 1 by norm_num⟩, contDiffOn_arcChart b⟩
  hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_arcChart b⟩
  comp_two y y' h := h
  comp_one y y' h _ := h
  pos i := by
    rw [(hasFDerivAt_arcChart b).fderiv]
    simp

/-- In a part of the strip the circle is the arc of that part. -/
theorem mem_locus_iff {b : Bool} {y : Fin 2 → ℝ} (hy : y ∈ chart (.inr b)) :
    radius y = 1 ↔ y 0 = abscissa b (y 1) := by
  constructor
  · exact fun h => (mem_arc_iff.1 ⟨h, mem_arc_of_mem_chart hy h.ge⟩).1
  · intro h
    have hy1 : y 1 ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_trans (by norm_num) hy.1.1, lt_trans hy.1.2 (by norm_num)⟩
    exact (mem_arc_iff.2 ⟨h, hy1⟩).1

theorem isModelNbhd_inr (b : Bool) :
    IsModelNbhd (prism graphic.locus univ) (fun ε => prism (graphic.foldLocus ε) univ)
      (prism (chart (.inr b)) univ) [SingularityType.fold.normalForm (index b)] := by
  have hσ : ((index b : ℤ) : ℝ) ≠ 0 := by
    rw [index_cast]
    exact neg_ne_zero.2 (sgn_ne_zero b)
  refine ⟨![sgn b, 0, 0], ⟨⟨⟨?_, ?_⟩, ?_⟩, mem_univ _⟩, arcChart b, isFlagChartAt_arcChart b, ?_,
    (contDiffOn_arcChart b).mono ?_, ?_, ?_, fun ε => ?_⟩
  · show -1 / 2 < (0 : ℝ)
    norm_num
  · show (0 : ℝ) < 1 / 2
    norm_num
  · show -1 / 2 < sgn b * sgn b
    rw [← sq, sgn_sq]
    norm_num
  · ext i
    fin_cases i
    · show sgn b - sgn b * √(1 - 0 ^ 2) = 0
      simp
    · rfl
    · rfl
  · rintro y ⟨hy, -⟩
    have h1 : -1 / 2 < y 1 := hy.1.1
    have h2 : y 1 < 1 / 2 := hy.1.2
    exact ⟨by linarith, by linarith⟩
  · rintro y - y' - h
    have h0 : y 0 - abscissa b (y 1) = y' 0 - abscissa b (y' 1) := congrFun h 0
    have h1 : y 1 = y' 1 := congrFun h 1
    have h2 : y 2 = y' 2 := congrFun h 2
    rw [h1] at h0
    ext i
    fin_cases i
    exacts [sub_left_injective h0, h1, h2]
  · rw [iUnion_mem_singleton, normalForm_fold, graphic_foldF hσ]
    ext z
    constructor
    · rintro ⟨y, ⟨hyL, hyV⟩, rfl⟩
      have h : ![y 0, y 1] ∈ graphic.locus := hyL.1
      rw [graphic_locus] at h
      exact ⟨sub_eq_zero.2 ((mem_locus_iff hyV.1).1 h), y, hyV, rfl⟩
    · rintro ⟨hz, y, hyV, rfl⟩
      refine ⟨y, ⟨⟨?_, mem_univ _⟩, hyV⟩, rfl⟩
      rw [graphic_locus]
      exact (mem_locus_iff hyV.1).2 (sub_eq_zero.1 hz)
  · beta_reduce
    rw [iUnion_mem_singleton, normalForm_fold, foldGraphic_foldF hσ]
    have hε : ∀ y ∈ chart (.inr b), radius y = 1 →
        (((ε : ℤ) : ℝ) * y 0 < 0 ↔ 0 < ((ε : ℤ) : ℝ) * ((index b : ℤ) : ℝ)) := fun y hy h => by
      rw [index_cast, ← neg_pos, show -(((ε : ℤ) : ℝ) * y 0) =
        ((ε : ℤ) : ℝ) * -sgn b * (sgn b * y 0) by linear_combination ((ε : ℤ) : ℝ) * y 0 * sgn_sq b,
        mul_pos_iff_of_pos_right (mem_arc_of_mem_chart hy h.ge)]
    ext z
    constructor
    · rintro ⟨y, ⟨hyL, hyV⟩, rfl⟩
      have h := (mem_graphic_foldLocus_iff ε _).1 hyL.1
      exact ⟨⟨sub_eq_zero.2 ((mem_locus_iff hyV.1).1 h.1), (hε _ hyV.1 h.1).1 h.2⟩, y, hyV, rfl⟩
    · rintro ⟨⟨hz, hε'⟩, y, hyV, rfl⟩
      have h := (mem_locus_iff hyV.1).2 (sub_eq_zero.1 hz)
      exact ⟨y, ⟨⟨(mem_graphic_foldLocus_iff ε _).2 ⟨h, (hε _ hyV.1 h).2 hε'⟩, mem_univ _⟩, hyV⟩,
        rfl⟩

/-! ### The overlaps of the charts -/

/-- Two charts meet the circle together in a piece of one arc, or not at all. -/
theorem isPreconnected_overlap {i j : Bool ⊕ Bool} (hij : i ≠ j) :
    IsPreconnected (chart i ∩ chart j ∩ graphic.locus) := by
  have key (b c : Bool) : IsPreconnected (chart (.inl b) ∩ chart (.inr c) ∩ graphic.locus) := by
    have h : chart (.inl b) ∩ chart (.inr c) ∩ graphic.locus =
        arc c ∩ {y | y 1 ∈ {t : ℝ | 0 < sgn b * t} ∩ Ioo (-1 / 2) (1 / 2)} := by
      rw [graphic_locus]
      ext y
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h3, mem_arc_of_mem_chart h2 (le_of_eq (Eq.symm h3))⟩, h1, h2.1⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h2, h3, lt_trans (by norm_num) h1.2⟩, h1.1⟩
    rw [h]
    refine isPreconnected_arc_inter c (OrdConnected.inter ?_ ordConnected_Ioo)
    have hl : IsLinearMap ℝ fun t : ℝ => sgn b * t :=
      ⟨fun _ _ => mul_add _ _ _, fun _ _ => mul_left_comm _ _ _⟩
    exact (convex_halfSpace_gt hl 0).ordConnected
  rcases i with b | b <;> rcases j with c | c
  · have h : chart (.inl b) ∩ chart (.inl c) = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h1 : 0 < sgn b * y 1 := hy.1
      have h2 : 0 < sgn c * y 1 := hy.2
      cases b <;> cases c <;> simp [sgn] at hij h1 h2 <;> linarith
    rw [h, empty_inter]
    exact isPreconnected_empty
  · exact key b c
  · rw [inter_comm (chart (.inr b))]
    exact key c b
  · have h : chart (.inr b) ∩ chart (.inr c) ∩ graphic.locus = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h3 : radius y = 1 := graphic_locus.subset hy.2
      have h1 := mem_arc_of_mem_chart hy.1.1 h3.ge
      have h2 := mem_arc_of_mem_chart hy.1.2 h3.ge
      cases b <;> cases c <;> simp [sgn] at hij h1 h2 <;> linarith
    rw [h]
    exact isPreconnected_empty

/-- The sheet data of the sphere. -/
def sheetData2D : SheetData2D graphic chart :=
  { toSheetData := sheetData
    isOpen := fun i => ⟨chart i, isOpen_chart i, (inter_univ _).symm⟩
    iUnion_eq := iUnion_chart
    no_quadruple := fun e => by
      have he : Function.Surjective e :=
        ((Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, rfl⟩).2
      obtain ⟨k, hk⟩ := he (.inl true)
      obtain ⟨l, hl⟩ := he (.inl false)
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h1 : y ∈ chart (.inl true) := hk ▸ mem_iInter.1 hy k
      have h2 : y ∈ chart (.inl false) := hl ▸ mem_iInter.1 hy l
      have h1' : 0 < 1 * y 1 := h1
      have h2' : 0 < -1 * y 1 := h2
      linarith
    triple := fun e => by
      rw [show (graphic.morse : Set (Fin 2 → ℝ)) = {pole true, pole false} from Finset.coe_pair,
        show (graphic.cusp : Set (Fin 2 → ℝ)) = ∅ from Finset.coe_empty, union_empty]
      refine disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨c, rfl⟩ : ∃ c, y = pole c := by
        rcases hy' with h | h
        exacts [⟨true, h⟩, ⟨false, h⟩]
      have h := (eq_of_pole_mem_chart (mem_iInter.1 hy 0)).trans
        (eq_of_pole_mem_chart (mem_iInter.1 hy 1)).symm
      exact absurd (e.injective h) (by decide)
    double := fun i j hij => by
      refine ⟨?_, isPreconnected_overlap hij, fun c c' h => ?_⟩
      · rw [show (graphic.morse : Set (Fin 2 → ℝ)) = {pole true, pole false} from Finset.coe_pair,
          show (graphic.cusp : Set (Fin 2 → ℝ)) = ∅ from Finset.coe_empty, union_empty]
        refine disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨c, rfl⟩ : ∃ c, y = pole c := by
          rcases hy' with h | h
          exacts [⟨true, h⟩, ⟨false, h⟩]
        exact hij ((eq_of_pole_mem_chart hy.1).trans (eq_of_pole_mem_chart hy.2).symm)
      · exact disjoint_left.2 fun y _ hy => disjoint_left.1 (disjoint_arc h) hy.1 hy.2
    contractible := fun i => (convex_chart i).contractibleSpace ⟨_, basePoint_mem_chart true i⟩
    model := fun i => by
      rw [kindIn_chart]
      rcases i with b | b
      · exact ⟨_, Or.inr ⟨((index b, index b) : ℤˣ × ℤˣ), rfl⟩, isModelNbhd_inl b⟩
      · exact ⟨_, Or.inl ⟨index b, rfl⟩, isModelNbhd_inr b⟩
    arcs := arcData }

/-! ### The planar diagram -/

/-- Off the circle a connected set is inside it or outside it. -/
theorem isInside_eq {C : Set (Fin 2 → ℝ)} (hC : IsPreconnected C) (h : C ⊆ univ \ graphic.locus)
    {x y : Fin 2 → ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    decide (radius x < 1) = decide (radius y < 1) :=
  congrArg insideOf (mk_eq_mk_of_mem (x := ⟨x, h hx⟩) (y := ⟨y, h hy⟩) hC h hx hy)

/-- The planar diagram of a sphere over the plane: the circle with two 2D Morse points, no
chambering graph, two sheets inside the circle and none outside it. -/
def diagram : PlanarDiagram (univ : Set (Fin 2 → ℝ)) where
  graphic := graphic
  chambering := emptyChambering graphic
  ι := Bool ⊕ Bool
  cover := chart
  sheetData := sheetData2D
  isConstantOn := by
    rintro C ⟨x, hx, rfl⟩
    have hC : connectedComponentIn (univ \ ((emptyChambering graphic).skeleton 1 ∪
        (⋃ c, graphic.curve c) ∪ ↑graphic.morse ∪ ↑graphic.cusp)) x ⊆ univ \ graphic.locus := by
      refine (connectedComponentIn_subset _ _).trans fun y hy => ⟨mem_univ _, fun h => hy.2 ?_⟩
      rcases h with (h | h) | h
      exacts [.inl (.inl (.inr h)), .inl (.inr h), .inr h]
    have hx' := mem_connectedComponentIn hx
    have e : ∀ i (c : ConnectedComponents ↥(connectedComponentIn (univ \
        ((emptyChambering graphic).skeleton 1 ∪ (⋃ c, graphic.curve c) ∪ ↑graphic.morse ∪
          ↑graphic.cusp)) x ∩ chart i)), (fun _ : Fin 1 => decide (radius x < 1)) =
        sideEquiv i (componentsIncl (fun y hy => ⟨hy.2, (hC hy.1).2⟩) c) := fun i c => by
      obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
      exact funext fun _ => isInside_eq isPreconnected_connectedComponentIn hC hx' q.2.1
    exact ⟨fun i y hy => ⟨hy.2, (hC hy.1).2⟩,
      (foldSheets Empty).Region fun _ => decide (radius x < 1),
      fun i c => Equiv.cast (congrArg (foldSheets Empty).Region (e i c)),
      fun i j y hi hj => (Equiv.cast_trans _ _).symm⟩
  isBounded := by
    rw [graphic_locus]
    refine (Metric.isBounded_Icc (-1 : Fin 2 → ℝ) 1).subset fun y hy => ?_
    have hy' : y 0 ^ 2 + y 1 ^ 2 = 1 := hy
    have h (k : Fin 2) : -1 ≤ y k ∧ y k ≤ 1 := by
      refine abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ?_)
      fin_cases k
      · show y 0 ^ 2 ≤ 1
        nlinarith [sq_nonneg (y 1)]
      · show y 1 ^ 2 ≤ 1
        nlinarith [sq_nonneg (y 0)]
    exact ⟨fun k => (h k).1, fun k => (h k).2⟩

/-- There are two sheets over the inside of the circle and none over its outside. -/
theorem card_sheets (i : Bool ⊕ Bool) (y : Fin 2 → ℝ)
    (hy : y ∈ diagram.cover i \ diagram.graphic.locus) :
    Nat.card ((diagram.sheetData.loc i).Sheets (diagram.sheetData.region i (.mk ⟨y, hy⟩))) =
      if y 0 ^ 2 + y 1 ^ 2 < 1 then 2 else 0 := by
  show Nat.card ((foldSheets Empty).Region fun _ => decide (radius y < 1)) =
    if radius y < 1 then 2 else 0
  by_cases h : radius y < 1
  · rw [if_pos h, decide_eq_true h]
    exact (Nat.card_congr regionEquiv).trans (by simp)
  · rw [if_neg h, decide_eq_false h]
    have := isEmpty_region (r := fun _ => false) rfl
    exact Nat.card_of_isEmpty

end RefinedNotions.SphereDiagram
