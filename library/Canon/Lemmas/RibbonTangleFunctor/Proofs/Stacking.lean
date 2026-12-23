/-
Pictures of stacked ribbon tangles.
-/
import Canon.Lemmas.Export.Skein.DeformedStack
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.RibbonTangleFunctor.PictureMap
import Canon.Lemmas.RibbonTangleFunctor.Proofs.StackEdges
import Canon.Lemmas.RibbonTangleFunctor.ReadAs
import Canon.Lemmas.RibbonTangleFunctor.RowChart

/-!
# Pictures of stacked ribbon tangles

The product of two ribbon tangles has a picture that is a stack of pictures of the two factors.

## Main results

* `RibbonTangle.exists_isStack`: a stack of ribbon tangles has a picture that is a stack.
* `IsReadAs.stackTangle`: a stack of ribbon tangles is read as a composite.
-/

open Set Topology RibbonGraphB RibbonDiagramB TangleStacking CategoryTheory MonoidalCategory
open scoped ContDiff

noncomputable section

universe v u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

section Chart

variable {V : Type u} {X Y Z : FreeMonoidalCategory (V × Bool)} {v w t : ℝ → ℝ}

/-- The chart of a stack: that from `v` to `w`, and above it that from `w` to `t`. -/
def stackChart (v w t : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - smoothStep (1 / 3) (2 / 3) (2 * p.2 - 1)) * rowChart v w (p.1, 2 * p.2) +
    smoothStep (1 / 3) (2 / 3) (2 * p.2 - 1) * t p.1

/-- In the lower part of a stack its chart is that from `v` to `w`. -/
theorem stackChart_of_le {p : ℝ × ℝ} (h : p.2 ≤ 2 / 3) :
    stackChart v w t p = rowChart v w (p.1, 2 * p.2) := by
  rw [stackChart, smoothStep_of_le (by norm_num) (by linarith)]
  ring

/-- In the upper part of a stack its chart is that from `w` to `t`. -/
theorem stackChart_of_ge {p : ℝ × ℝ} (h : 1 / 3 ≤ p.2) :
    stackChart v w t p = rowChart w t (p.1, 2 * p.2 - 1) := by
  rw [stackChart, rowChart_of_ge (by simp only; linarith), rowChart]

/-- The maps of three rows give a chart for a stack from the first row to the last one. -/
theorem isChart_stackChart (hv : IsRowMap X v) (hw : IsRowMap Y w) (ht : IsRowMap Z t) :
    IsChart (word X) (word Z) (boundary X) (boundary Z) (stackChart v w t) where
  toIsIncreasing := ((hv.isChart hw).comp_height (by fun_prop)).blend_level ht.isIncreasing
    (c := fun z => smoothStep (1 / 3) (2 / 3) (2 * z - 1))
    ((contDiff_smoothStep _ _).comp (by fun_prop))
    fun _ => ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  bottom := hv.isLevelChart <| by
    filter_upwards [gt_mem_nhds (show level false < 1 / 6 by norm_num [level])] with z hz x
    rw [stackChart_of_le (by simp only; linarith), rowChart_of_le (by simp only; linarith)]
  top := ht.isLevelChart <| by
    filter_upwards [lt_mem_nhds (show 5 / 6 < level true by norm_num [level])] with z hz x
    rw [stackChart_of_ge (by simp only; linarith), rowChart_of_ge (by simp only; linarith)]

end Chart

section Field

variable {V : Type u} {K L : RibbonTangle V} {h : K.target = L.source}
  {N N' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The normal field of a stack: `N` in the lower half and `N'` in the upper half of the slab. -/
def stackField (N N' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  squeezeL (N (unsqueeze false p) + N' (unsqueeze true p) - (0, -1, 0))

/-- In the lower half of a stack the normal field is that of the lower tangle. -/
theorem stackField_squeeze_false (hN : L.IsNormalField N') {p : ℝ × ℝ × ℝ} (hp : p.2.2 ≤ 1) :
    stackField N N' (squeeze false p) = squeezeL (N p) := by
  obtain ⟨ε, hε, h⟩ := hN.levels
  rw [stackField, unsqueeze_squeeze, h (unsqueeze true (squeeze false p)) (Or.inl ?_),
    add_sub_cancel_right]
  simp only [unsqueeze, squeeze, level]
  norm_num
  linarith

/-- In the upper half of a stack the normal field is that of the upper tangle. -/
theorem stackField_squeeze_true (hN : K.IsNormalField N) {p : ℝ × ℝ × ℝ} (hp : 0 ≤ p.2.2) :
    stackField N N' (squeeze true p) = squeezeL (N' p) := by
  obtain ⟨ε, hε, h⟩ := hN.levels
  rw [stackField, unsqueeze_squeeze, h (unsqueeze false (squeeze true p)) (Or.inr ?_),
    add_sub_cancel_left]
  simp only [unsqueeze, squeeze, level]
  norm_num
  linarith

/-- The normal fields of two tangles form a normal field of their stack. -/
theorem isNormalField_stackField (hN : K.IsNormalField N) (hN' : L.IsNormalField N') :
    (stackTangle K L h).IsNormalField (stackField N N') where
  contDiff := squeezeL.contDiff.comp (((hN.contDiff.comp (contDiff_unsqueeze _)).add
    (hN'.contDiff.comp (contDiff_unsqueeze _))).sub contDiff_const)
  det_neg z hz := by
    have h1 : 0 < det3 (squeezeL (1, 0, 0)) (squeezeL (0, 1, 0)) (squeezeL (0, 0, 1)) := by
      simp [det3, squeezeL_apply]
    rw [edgeFigure_stackTangle] at hz
    rcases hz with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · simp only [mapPoint, fderiv_squeeze]
      rw [stackField_squeeze_false hN' (K.height_mem_of_mem_edgeFigure hz).2, det3_map]
      exact mul_neg_of_pos_of_neg h1 (hN.det_neg z hz)
    · simp only [mapPoint, fderiv_squeeze]
      rw [stackField_squeeze_true hN (L.height_mem_of_mem_edgeFigure hz).1, det3_map]
      exact mul_neg_of_pos_of_neg h1 (hN'.det_neg z hz)
  levels := by
    obtain ⟨ε, hε, h⟩ := hN.levels
    obtain ⟨ε', hε', h'⟩ := hN'.levels
    refine ⟨min (ε / 2) (ε' / 2), by positivity, fun p hp => ?_⟩
    have h1 := min_le_left (ε / 2) (ε' / 2)
    have h2 := min_le_right (ε / 2) (ε' / 2)
    rw [stackField, h (unsqueeze false p) ?_, h' (unsqueeze true p) ?_]
    · simp [squeezeL_apply]
    all_goals
      simp only [unsqueeze, level]
      norm_num
      rcases hp with hp | hp
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

end Field

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y Z : FreeMonoidalCategory (V × Bool)} {K L : RibbonTangle V}

/-- **A stack of ribbon tangles has a picture that is a stack of pictures.** -/
theorem exists_isStack (h : K.target = L.source) (hX : K.source = word X) (hY : K.target = word Y)
    (hZ : L.target = word Z) : ∃ (D : Diagram (boundary X) (boundary Y))
      (D' : Diagram (boundary Y) (boundary Z)) (D'' : Diagram (boundary X) (boundary Z)),
      K.IsPicture D ∧ L.IsPicture D' ∧ (stackTangle K L h).IsPicture D'' ∧ D.IsStack D' D'' := by
  obtain ⟨v, hv⟩ := exists_isRowMap X
  obtain ⟨w, hw⟩ := exists_isRowMap Y
  obtain ⟨t, ht⟩ := exists_isRowMap Z
  obtain ⟨N, hN⟩ := K.exists_isNormalField
  obtain ⟨N', hN'⟩ := L.exists_isNormalField
  have h1 : IsChart K.source K.target (boundary X) (boundary Y) (rowChart v w) := by
    rw [hX, hY]
    exact hv.isChart hw
  have h2 : IsChart L.source L.target (boundary Y) (boundary Z) (rowChart w t) := by
    rw [← h, hY, hZ]
    exact hw.isChart ht
  have h3 : IsChart (stackTangle K L h).source (stackTangle K L h).target (boundary X) (boundary Z)
      (stackChart v w t) := by
    show IsChart K.source L.target _ _ _
    rw [hX, hZ]
    exact isChart_stackChart hv hw ht
  have hN'' := isNormalField_stackField (h := h) hN hN'
  refine ⟨K.diagram h1 hN.isFramedStrands, L.diagram h2 hN'.isFramedStrands,
    (stackTangle K L h).diagram h3 hN''.isFramedStrands, ⟨_, _, h1, hN, figure_diagram h1 hN⟩,
    ⟨_, _, h2, hN', figure_diagram h2 hN'⟩, ⟨_, _, h3, hN'', figure_diagram h3 hN''⟩, ?_⟩
  have hd : ∀ top, Differentiable ℝ (squeeze top) := fun top =>
    (contDiff_squeeze top).differentiable (by simp)
  have hh : ∀ q : ℝ × ℝ × ℝ, Filter.Tendsto (fun p : ℝ × ℝ × ℝ => p.2.2) (𝓝 q) (𝓝 q.2.2) :=
    (continuous_snd.comp continuous_snd).tendsto
  have e1 : slabFigure (stackChart v w t) (stackField N N') (mapPoint (squeeze false) ''
      K.edgeFigure) = mapPoint (squeeze false) '' slabFigure (rowChart v w) N K.edgeFigure := by
    refine slabFigure_map h1.contDiff h3.contDiff (hd _) (hd _) (fun z hz => ?_) fun z hz => ?_
    · have hz' := (K.height_mem_of_mem_edgeFigure hz).2
      filter_upwards [(hh z.1).eventually (gt_mem_nhds (show z.1.2.2 < 4 / 3 by linarith))]
        with p hp
      simp only [slabMap, squeeze, level]
      rw [stackChart_of_le (by simp only; norm_num; linarith)]
      norm_num
      ring_nf
    · rw [fderiv_squeeze]
      exact stackField_squeeze_false hN' (K.height_mem_of_mem_edgeFigure hz).2
  have e2 : slabFigure (stackChart v w t) (stackField N N') (mapPoint (squeeze true) ''
      L.edgeFigure) = mapPoint (squeeze true) '' slabFigure (rowChart w t) N' L.edgeFigure := by
    refine slabFigure_map h2.contDiff h3.contDiff (hd _) (hd _) (fun z hz => ?_) fun z hz => ?_
    · have hz' := (L.height_mem_of_mem_edgeFigure hz).1
      filter_upwards [(hh z.1).eventually (lt_mem_nhds (show -(1 / 3) < z.1.2.2 by linarith))]
        with p hp
      simp only [slabMap, squeeze, level]
      rw [stackChart_of_ge (by simp only; norm_num; linarith)]
      norm_num
      ring_nf
    · rw [fderiv_squeeze]
      exact stackField_squeeze_true hN (L.height_mem_of_mem_edgeFigure hz).1
  rw [Diagram.IsStack, figure_diagram h1 hN, figure_diagram h2 hN', figure_diagram h3 hN'',
    edgeFigure_stackTangle, slabFigure_union, e1, e2]
  exact ⟨rfl, by simp [Figure.map]⟩

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y Z : FreeMonoidalCategory (V × Bool)} {K K' : RibbonTangle V} {E : RibbonDiagramB V X Y}
  {E' : RibbonDiagramB V Y Z}

/-- **A stack of ribbon tangles is read as a composite.** -/
theorem IsReadAs.stackTangle (hK : IsReadAs K E) (hK' : IsReadAs K' E') (h : K.target = K'.source) :
    IsReadAs (stackTangle K K' h) (E.comp E') := by
  obtain ⟨D, D', S, hD, hD', hS, hDS⟩ := exists_isStack h hK.source_eq hK.target_eq hK'.target_eq
  obtain ⟨D₁, F, hD₁, hF, hDF⟩ := hK
  obtain ⟨D₁', F', hD₁', hF', hDF'⟩ := hK'
  obtain ⟨G, hG⟩ := isDrawn (E.comp E')
  refine ⟨S, G, hS, hG, Export.isDeformableTo_of_isStack ((hD.isDeformableTo hD₁).trans hDF)
    ((hD'.isDeformableTo hD₁').trans hDF') hDS ?_⟩
  constructor <;> rw [hF, hF', hG] <;> rfl

end ComparisonTheorems.RibbonTangleFunctor
