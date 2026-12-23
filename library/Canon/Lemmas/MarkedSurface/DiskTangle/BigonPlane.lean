/-
The chart of a bigon in the plane: a Jordan curve with a crosscut and a closed set that crosses
the curve at the ends of the crosscut look, near the cell cut off, like the graph of the tent
function and the real axis.
-/
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.CutEquivalence
import Canon.Lemmas.MarkedSurface.DiskTangle.Tail
import Canon.Lemmas.MarkedSurface.DiskTangle.TentExpand
import Canon.Lemmas.MarkedSurface.GeneralPosition.CrosscutHomeomorph

/-!
# The chart of a bigon in the plane

Let `σ` be a crosscut of a Jordan curve `Γ` of the plane, cutting off a cell `E` with the arc
`Γ₁` of `Γ`, and let `K` be a closed set that meets `E` exactly in `σ` and continues beyond each
end of `σ` in an arc that leaves the cell of `Γ`: a bigon between `K` and `Γ`.  Then a
homeomorphism of the plane maps a neighbourhood of `E` onto a neighbourhood of the disc of
radius `3` in which `K` is the real axis, `Γ` the graph of the tent function and the cell of
`Γ` the part below the graph.

No curve is constructed by hand.  A homeomorphism of the plane carries `Γ` with its crosscut to
the boundary of the square `|re z| + |im z| ≤ 1` with its horizontal diagonal
(`Jordan.IsCut.exists_homeomorph_plane`); a horizontal stretch of the lower half turns the
lower edges into the continuations of the upper ones; the two arcs of `K` beyond the ends of
`σ` are straightened in half-discs outside the square (`MarkedSurface.exists_homeomorph_tail`);
and the picture is expanded to radius `3` (`MarkedSurface.exists_homeomorph_tent_expand`).

## Main definitions and results

* `MarkedSurface.cell_upperEdges_union_diagonal`: the upper half of the square is the closed
  Jordan domain of its boundary.
* `MarkedSurface.lowerStretch`, `MarkedSurface.lowerStretchHomeomorph`: the stretch of the
  lower half.
* `MarkedSurface.exists_homeomorph_bigon`: the chart of a bigon in the plane.
-/

open Set Topology Metric

noncomputable section

namespace MarkedSurface

/-! ### The upper triangle of the square -/

/-- The convex function whose sublevel set is the closed triangle between the real axis and the
graph of `1 - |x|`. -/
private def triangleFun (z : ℂ) : ℝ := max (-z.im) (z.im - (1 - |z.re|))

private theorem continuous_triangleFun : Continuous triangleFun := by
  unfold triangleFun
  fun_prop

private theorem convexOn_triangleFun : ConvexOn ℝ univ triangleFun := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
  have habs : |a * x.re + b * y.re| ≤ a * |x.re| + b * |y.re| := by
    calc |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
      _ = a * |x.re| + b * |y.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 : -x.im ≤ triangleFun x := le_max_left _ _
  have h2 : x.im - (1 - |x.re|) ≤ triangleFun x := le_max_right _ _
  have h3 : -y.im ≤ triangleFun y := le_max_left _ _
  have h4 : y.im - (1 - |y.re|) ≤ triangleFun y := le_max_right _ _
  have h5 := mul_le_mul_of_nonneg_left h1 ha
  have h6 := mul_le_mul_of_nonneg_left h2 ha
  have h7 := mul_le_mul_of_nonneg_left h3 hb
  have h8 := mul_le_mul_of_nonneg_left h4 hb
  show triangleFun (a • x + b • y) ≤ a * triangleFun x + b * triangleFun y
  unfold triangleFun at *
  rw [hre, him]
  refine max_le ?_ ?_
  · nlinarith
  · nlinarith

private theorem triangleFun_le_zero_iff {z : ℂ} :
    triangleFun z ≤ 0 ↔ 0 ≤ z.im ∧ z.im ≤ 1 - |z.re| := by
  unfold triangleFun
  rw [max_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

private theorem triangleFun_eq_zero_iff {z : ℂ} :
    triangleFun z = 0 ↔ (|z.re| ≤ 1 ∧ z.im = 1 - |z.re|) ∨ (z.im = 0 ∧ |z.re| ≤ 1) := by
  unfold triangleFun
  constructor
  · intro h
    rcases max_choice (-z.im) (z.im - (1 - |z.re|)) with h1 | h1
    · have h2 : z.im - (1 - |z.re|) ≤ max (-z.im) (z.im - (1 - |z.re|)) := le_max_right _ _
      rw [h1] at h
      rw [h1, h] at h2
      right
      exact ⟨by linarith, by linarith⟩
    · have h2 : -z.im ≤ max (-z.im) (z.im - (1 - |z.re|)) := le_max_left _ _
      rw [h1] at h
      rw [h1, h] at h2
      left
      exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [max_eq_right (by linarith)]
      linarith
    · rw [max_eq_left (by linarith)]
      linarith

/-- The closed Jordan domain of the upper edges of the square together with its horizontal
diagonal is the closed triangle between the real axis and the graph of `1 - |x|`. -/
theorem cell_upperEdges_union_diagonal :
    Jordan.cell ({z : ℂ | |z.re| ≤ 1 ∧ z.im = 1 - |z.re|} ∪ {z : ℂ | z.im = 0 ∧ |z.re| ≤ 1}) =
      {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1 - |z.re|} := by
  have h₀ : triangleFun (Complex.I / 2) < 0 := by
    unfold triangleFun
    simp
    norm_num
  have hset : {z : ℂ | triangleFun z ≤ 0} = {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1 - |z.re|} := by
    ext z
    exact triangleFun_le_zero_iff
  have hfr : frontier {z : ℂ | triangleFun z ≤ 0} =
      {z : ℂ | |z.re| ≤ 1 ∧ z.im = 1 - |z.re|} ∪ {z : ℂ | z.im = 0 ∧ |z.re| ≤ 1} := by
    rw [Jordan.frontier_sublevel_of_convexOn convexOn_triangleFun continuous_triangleFun h₀]
    ext z
    exact triangleFun_eq_zero_iff
  have hconv : Convex ℝ {z : ℂ | triangleFun z ≤ 0} := by
    simpa using convexOn_triangleFun.convex_le 0
  have hcomp : IsCompact {z : ℂ | triangleFun z ≤ 0} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le continuous_triangleFun continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    obtain ⟨h1, h2⟩ := triangleFun_le_zero_iff.1 hz
    rw [mem_closedBall_zero_iff]
    have h3 : |z.im| ≤ 1 := by
      rw [abs_of_nonneg h1]
      linarith [abs_nonneg z.re]
    have h4 : |z.re| ≤ 1 := by linarith
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have hint : (interior {z : ℂ | triangleFun z ≤ 0}).Nonempty := by
    rw [Jordan.interior_sublevel_of_convexOn convexOn_triangleFun continuous_triangleFun h₀]
    exact ⟨_, h₀⟩
  have h := Jordan.cell_frontier_of_convex hconv hcomp hint
  rw [hfr, hset] at h
  exact h

/-! ### The stretch of the lower half -/

/-- The factor of the horizontal stretch that turns the lower edges of the square
`|re z| + |im z| ≤ 1` into the continuations of its upper edges: `(1 - y) / (1 + y)` for
`-1 / 2 ≤ y ≤ 0`, constant above and below. -/
def lowerStretch (y : ℝ) : ℝ :=
  (1 - max (min y 0) (-1 / 2)) / (1 + max (min y 0) (-1 / 2))

private theorem lowerStretch_aux (y : ℝ) :
    -1 / 2 ≤ max (min y 0) (-1 / 2) ∧ max (min y 0) (-1 / 2) ≤ 0 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩

theorem lowerStretch_pos (y : ℝ) : 0 < lowerStretch y := by
  obtain ⟨h1, h2⟩ := lowerStretch_aux y
  unfold lowerStretch
  apply div_pos <;> linarith

theorem continuous_lowerStretch : Continuous lowerStretch := by
  unfold lowerStretch
  refine Continuous.div (by fun_prop) (by fun_prop) fun y => ?_
  have h := (lowerStretch_aux y).1
  linarith

theorem lowerStretch_of_nonneg {y : ℝ} (hy : 0 ≤ y) : lowerStretch y = 1 := by
  unfold lowerStretch
  rw [min_eq_right hy, max_eq_left (by norm_num)]
  norm_num

theorem lowerStretch_of_mem {y : ℝ} (h1 : -1 / 2 ≤ y) (h2 : y ≤ 0) :
    lowerStretch y = (1 - y) / (1 + y) := by
  unfold lowerStretch
  rw [min_eq_left h2, max_eq_left h1]

/-- The homeomorphism `(x, y) ↦ (lowerStretch y * x, y)` of the plane.  It does not move the
points of the closed upper half-plane, and for `-1 / 2 < y` it maps the square
`|re z| + |im z| ≤ 1` onto the part of the plane below the graph of `1 - |x|`. -/
def lowerStretchHomeomorph : ℂ ≃ₜ ℂ where
  toFun z := ⟨lowerStretch z.im * z.re, z.im⟩
  invFun z := ⟨z.re / lowerStretch z.im, z.im⟩
  left_inv z := by
    apply Complex.ext
    · show lowerStretch z.im * z.re / lowerStretch z.im = z.re
      rw [mul_div_assoc, mul_div_cancel₀ _ (lowerStretch_pos z.im).ne']
    · rfl
  right_inv z := by
    apply Complex.ext
    · show lowerStretch z.im * (z.re / lowerStretch z.im) = z.re
      rw [mul_div_cancel₀ _ (lowerStretch_pos z.im).ne']
    · rfl
  continuous_toFun := by
    have h := continuous_lowerStretch
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((h.comp Complex.continuous_im).mul Complex.continuous_re).prodMk Complex.continuous_im)
  continuous_invFun := by
    have h := continuous_lowerStretch
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.div (h.comp Complex.continuous_im)
        fun z => (lowerStretch_pos z.im).ne').prodMk Complex.continuous_im)

@[simp] theorem lowerStretchHomeomorph_im (z : ℂ) : (lowerStretchHomeomorph z).im = z.im :=
  rfl

theorem lowerStretchHomeomorph_re (z : ℂ) :
    (lowerStretchHomeomorph z).re = lowerStretch z.im * z.re :=
  rfl

theorem lowerStretchHomeomorph_of_nonneg {z : ℂ} (hz : 0 ≤ z.im) :
    lowerStretchHomeomorph z = z := by
  apply Complex.ext
  · rw [lowerStretchHomeomorph_re, lowerStretch_of_nonneg hz, one_mul]
  · rfl

/-- Above the height `-1 / 2` the stretch maps the square onto the part below the graph of
`1 - |x|`. -/
theorem lowerStretchHomeomorph_le_iff {z : ℂ} (hz : -1 / 2 < z.im) :
    (lowerStretchHomeomorph z).im ≤ 1 - |(lowerStretchHomeomorph z).re| ↔
      |z.re| + |z.im| ≤ 1 := by
  rcases le_or_gt 0 z.im with h0 | h0
  · rw [lowerStretchHomeomorph_of_nonneg h0, abs_of_nonneg h0]
    constructor <;> intro h <;> linarith
  · have hP : 0 < 1 + z.im := by linarith
    have hQ : 0 < 1 - z.im := by linarith
    rw [lowerStretchHomeomorph_im, lowerStretchHomeomorph_re,
      lowerStretch_of_mem hz.le h0.le, abs_mul, abs_of_pos (div_pos hQ hP), abs_of_neg h0,
      div_mul_eq_mul_div]
    constructor
    · intro h
      have h1 : (1 - z.im) * |z.re| / (1 + z.im) ≤ 1 - z.im := by linarith
      rw [div_le_iff₀ hP] at h1
      have h2 := le_of_mul_le_mul_left h1 hQ
      linarith
    · intro h
      have h1 : (1 - z.im) * |z.re| / (1 + z.im) ≤ 1 - z.im := by
        rw [div_le_iff₀ hP]
        exact mul_le_mul_of_nonneg_left (by linarith) hQ.le
      linarith

/-- Above the height `-1 / 2` the stretch maps the boundary of the square onto the graph of
`1 - |x|`. -/
theorem lowerStretchHomeomorph_eq_iff {z : ℂ} (hz : -1 / 2 < z.im) :
    (lowerStretchHomeomorph z).im = 1 - |(lowerStretchHomeomorph z).re| ↔
      |z.re| + |z.im| = 1 := by
  rcases le_or_gt 0 z.im with h0 | h0
  · rw [lowerStretchHomeomorph_of_nonneg h0, abs_of_nonneg h0]
    constructor <;> intro h <;> linarith
  · have hP : 0 < 1 + z.im := by linarith
    have hQ : 0 < 1 - z.im := by linarith
    rw [lowerStretchHomeomorph_im, lowerStretchHomeomorph_re,
      lowerStretch_of_mem hz.le h0.le, abs_mul, abs_of_pos (div_pos hQ hP), abs_of_neg h0,
      div_mul_eq_mul_div]
    constructor
    · intro h
      have h1 : (1 - z.im) * |z.re| / (1 + z.im) = 1 - z.im := by linarith
      rw [div_eq_iff hP.ne'] at h1
      have h2 := mul_left_cancel₀ hQ.ne' h1
      linarith
    · intro h
      have h1 : (1 - z.im) * |z.re| / (1 + z.im) = 1 - z.im := by
        rw [div_eq_iff hP.ne']
        congr 1
        linarith
      linarith

/-! ### The chart of a bigon in the plane -/

/-- The linear form `z ↦ im z - re z`, positive on the outer side of the upper left edge. -/
private def formLeft : ℂ →L[ℝ] ℝ := Complex.imCLM - Complex.reCLM

/-- The linear form `z ↦ im z + re z`, positive on the outer side of the upper right edge. -/
private def formRight : ℂ →L[ℝ] ℝ := Complex.imCLM + Complex.reCLM

private theorem formLeft_apply (z : ℂ) : formLeft z = z.im - z.re := rfl

private theorem formRight_apply (z : ℂ) : formRight z = z.im + z.re := rfl

/-- A point within `1 / 2` of `-1` has real part in `(-3/2, -1/2)` and small imaginary part. -/
private theorem re_im_of_dist_neg_one {z : ℂ} (h : dist z (-1) < 1 / 2) :
    z.re < -1 / 2 ∧ -3 / 2 < z.re ∧ |z.im| < 1 / 2 := by
  rw [Complex.dist_eq] at h
  have h1 := (Complex.abs_re_le_norm (z - -1)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (z - -1)).trans_lt h
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.sub_im, Complex.neg_im,
    Complex.one_im, neg_zero, sub_zero] at h1 h2
  rw [abs_lt] at h1
  exact ⟨by linarith, by linarith, h2⟩

/-- A point within `1 / 2` of `1` has real part in `(1/2, 3/2)` and small imaginary part. -/
private theorem re_im_of_dist_one {z : ℂ} (h : dist z 1 < 1 / 2) :
    1 / 2 < z.re ∧ z.re < 3 / 2 ∧ |z.im| < 1 / 2 := by
  rw [Complex.dist_eq] at h
  have h1 := (Complex.abs_re_le_norm (z - 1)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (z - 1)).trans_lt h
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h1 h2
  rw [abs_lt] at h1
  exact ⟨by linarith, by linarith, h2⟩

/-- A point at height at most `-1 / 2` is at distance at least `1 / 2` from a real point. -/
private theorem le_dist_of_im_le {z : ℂ} (h : z.im ≤ -1 / 2) (x : ℝ) :
    1 / 2 ≤ dist z (x : ℂ) := by
  rw [Complex.dist_eq]
  have h2 := Complex.abs_im_le_norm (z - (x : ℂ))
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  rw [abs_of_nonpos (by linarith)] at h2
  linarith

/-- **The chart of a bigon, in the plane.**  Let `σ` be a crosscut of the Jordan curve `Γ`,
cutting off the cell `E` with the arc `Γ₁`, and let `K` be a closed set which meets `E` exactly
in `σ`, is `σ` near the inner points of `σ`, and near each end of `σ` is `σ` together with an
arc leaving the cell of `Γ`.  Then a homeomorphism of the plane maps, on a neighbourhood `N` of
`E` inside a given open set, `K` to the real axis, `Γ` to the graph of the tent function and
the cell of `Γ` to the part below it, the image of `N` containing the disc of radius `3`. -/
theorem exists_homeomorph_bigon {Γ Γ₁ Γ₂ σ K W : Set ℂ} {u v : ℂ}
    (hcut : Jordan.IsCut Γ Γ₁ Γ₂ σ u v) (hK : IsClosed K)
    (hKE : K ∩ Jordan.cell (Γ₁ ∪ σ) = σ)
    (hline : ∀ x ∈ σ, x ≠ u → x ≠ v → ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧ K ∩ O ⊆ σ)
    (hu : ∃ (O t : Set ℂ) (q : ℂ), IsOpen O ∧ u ∈ O ∧ Jordan.IsArc t u q ∧ t ⊆ K ∧
      t ∩ Jordan.cell Γ = {u} ∧ K ∩ O ⊆ σ ∪ t)
    (hv : ∃ (O t : Set ℂ) (q : ℂ), IsOpen O ∧ v ∈ O ∧ Jordan.IsArc t v q ∧ t ⊆ K ∧
      t ∩ Jordan.cell Γ = {v} ∧ K ∩ O ⊆ σ ∪ t)
    (hW : IsOpen W) (hEW : Jordan.cell (Γ₁ ∪ σ) ⊆ W) :
    ∃ (ψ : ℂ ≃ₜ ℂ) (N : Set ℂ), IsOpen N ∧ Jordan.cell (Γ₁ ∪ σ) ⊆ N ∧ N ⊆ W ∧
      closedBall (0 : ℂ) 3 ⊆ ψ '' N ∧ (∀ z ∈ N, z ∈ K ↔ (ψ z).im = 0) ∧
      (∀ z ∈ N, z ∈ Γ ↔ (ψ z).im = tent (ψ z).re) ∧
      ∀ z ∈ N, z ∈ Jordan.cell Γ ↔ (ψ z).im ≤ tent (ψ z).re := by
  have hσK : σ ⊆ K := fun x hx => (hKE.symm.subset hx).1
  have hσE : σ ⊆ Jordan.cell (Γ₁ ∪ σ) := fun x hx => (hKE.symm.subset hx).2
  have hΓB : Γ ⊆ Jordan.cell Γ := Jordan.subset_cell Γ
  -- the square with its diagonal
  have h' := isCut_diamondCurve isArc_diagonal diagonal_subset
  obtain ⟨G₁, hG1, hG2, hGσ, hGu, hGv⟩ := hcut.exists_homeomorph_plane h'
  have hG₁Γ : G₁ '' Γ = {z : ℂ | |z.re| + |z.im| = 1} := by
    rw [← hcut.union_eq, image_union, hG1, hG2, upperEdges_union_lowerEdges]
  have hG₁B : ∀ z, z ∈ Jordan.cell Γ ↔ |(G₁ z).re| + |(G₁ z).im| ≤ 1 := by
    intro z
    have h1 : G₁ '' Jordan.cell Γ = diamond 1 := by
      rw [← Jordan.cell_image, hG₁Γ, cell_diamondCurve]
    rw [← G₁.injective.mem_set_image, h1]
    rfl
  have hG₁Γ' : ∀ z, z ∈ Γ ↔ |(G₁ z).re| + |(G₁ z).im| = 1 := by
    intro z
    rw [← G₁.injective.mem_set_image, hG₁Γ]
    rfl
  have hG₁E : ∀ z, z ∈ Jordan.cell (Γ₁ ∪ σ) ↔ 0 ≤ (G₁ z).im ∧ (G₁ z).im ≤ 1 - |(G₁ z).re| := by
    intro z
    have h1 : G₁ '' Jordan.cell (Γ₁ ∪ σ) = {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1 - |z.re|} := by
      rw [← Jordan.cell_image, image_union, hG1, hGσ, cell_upperEdges_union_diagonal]
    rw [← G₁.injective.mem_set_image, h1]
    rfl
  have hG₁σ : ∀ z, z ∈ σ ↔ (G₁ z).im = 0 ∧ |(G₁ z).re| ≤ 1 := by
    intro z
    rw [← G₁.injective.mem_set_image, hGσ]
    rfl
  -- the lower edges are stretched to the continuation of the upper edges
  set G : ℂ ≃ₜ ℂ := G₁.trans lowerStretchHomeomorph with hG
  have hGapp : ∀ z, G z = lowerStretchHomeomorph (G₁ z) := fun z => rfl
  have hGim : ∀ z, (G z).im = (G₁ z).im := fun z => rfl
  have hGB : ∀ z, -1 / 2 < (G z).im → (z ∈ Jordan.cell Γ ↔ (G z).im ≤ 1 - |(G z).re|) := by
    intro z hz
    rw [hG₁B, hGapp, lowerStretchHomeomorph_le_iff (by rw [← hGim]; exact hz)]
  have hGΓ : ∀ z, -1 / 2 < (G z).im → (z ∈ Γ ↔ (G z).im = 1 - |(G z).re|) := by
    intro z hz
    rw [hG₁Γ', hGapp, lowerStretchHomeomorph_eq_iff (by rw [← hGim]; exact hz)]
  have hGE : ∀ z, z ∈ Jordan.cell (Γ₁ ∪ σ) ↔ 0 ≤ (G z).im ∧ (G z).im ≤ 1 - |(G z).re| := by
    intro z
    rw [hG₁E]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hGapp, lowerStretchHomeomorph_of_nonneg h1]
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : 0 ≤ (G₁ z).im := by rw [← hGim]; exact h1
      rw [hGapp, lowerStretchHomeomorph_of_nonneg h3] at h2
      exact ⟨h3, h2⟩
  have hGσ' : ∀ z, z ∈ σ ↔ (G z).im = 0 ∧ |(G z).re| ≤ 1 := by
    intro z
    rw [hG₁σ]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hGapp, lowerStretchHomeomorph_of_nonneg h1.ge]
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : (G₁ z).im = 0 := by rw [← hGim]; exact h1
      rw [hGapp, lowerStretchHomeomorph_of_nonneg h3.ge] at h2
      exact ⟨h3, h2⟩
  have hGu' : G u = -1 := by
    rw [hGapp, hGu]
    exact lowerStretchHomeomorph_of_nonneg (by simp)
  have hGv' : G v = 1 := by
    rw [hGapp, hGv]
    exact lowerStretchHomeomorph_of_nonneg (by simp)
  -- the tail at `u` is straightened
  obtain ⟨Ou, tu, qu, hOu, huOu, htu, htuK, htuB, hKOu⟩ := hu
  obtain ⟨Ov, tv, qv, hOv, hvOv, htv, htvK, htvB, hKOv⟩ := hv
  have houtside : ∀ {t : Set ℂ} {a : ℂ}, t ∩ Jordan.cell Γ = {a} → ∀ y ∈ t, y ≠ a →
      -1 / 2 < (G y).im → 1 - |(G y).re| < (G y).im := by
    intro t a hta y hy hya hyim
    by_contra hcon
    have h1 : y ∈ Jordan.cell Γ := (hGB y hyim).2 (not_lt.1 hcon)
    have h2 : y ∈ ({a} : Set ℂ) := hta ▸ (⟨hy, h1⟩ : y ∈ t ∩ Jordan.cell Γ)
    exact hya h2
  have ht₁ : Jordan.IsArc (G '' tu) (-1) (G qu) := by
    have h := htu.image (f := G) G.continuous.continuousOn G.injective.injOn
    rwa [hGu'] at h
  have hside₁ : ∀ z ∈ G '' tu, z ≠ -1 → dist z (-1) < 1 / 2 → formLeft (-1) < formLeft z := by
    rintro _ ⟨y, hy, rfl⟩ hne hd
    obtain ⟨h1, h2, h3⟩ := re_im_of_dist_neg_one hd
    have h4 := houtside htuB y hy (fun h => hne (by rw [h, hGu'])) (by linarith [(abs_lt.1 h3).1])
    rw [abs_of_neg (by linarith)] at h4
    rw [formLeft_apply, formLeft_apply]
    simp only [Complex.neg_im, Complex.one_im, Complex.neg_re, Complex.one_re]
    linarith
  obtain ⟨Φu, εu, hεu, hΦu, hΦut⟩ := exists_homeomorph_tail formLeft (r := 1 / 2) (by norm_num)
    ht₁ hside₁ (d := -1) (by rw [formLeft_apply]; simp)
  -- the tail at `v` is straightened
  have hΦu1 : ∀ z : ℂ, dist z 1 < 1 / 2 → Φu z = z := by
    intro z hz
    refine hΦu z (Or.inr ?_)
    have h1 : dist (1 : ℂ) (-1) = 2 := by
      rw [Complex.dist_eq]
      norm_num
    have h2 := dist_triangle (1 : ℂ) z (-1)
    rw [dist_comm (1 : ℂ) z] at h2
    linarith
  have ht₂ : Jordan.IsArc (Φu '' (G '' tv)) 1 (Φu (G qv)) := by
    have h := (htv.image (f := G) G.continuous.continuousOn G.injective.injOn).image (f := Φu)
      Φu.continuous.continuousOn Φu.injective.injOn
    rwa [hGv', hΦu1 1 (by simp)] at h
  have hside₂ : ∀ z ∈ Φu '' (G '' tv), z ≠ 1 → dist z 1 < 1 / 2 →
      formRight 1 < formRight z := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hne hd
    have h0 : Φu (G y) = G y := Φu.injective (hΦu1 _ hd)
    rw [h0] at hne hd ⊢
    obtain ⟨h1, h2, h3⟩ := re_im_of_dist_one hd
    have h4 := houtside htvB y hy (fun h => hne (by rw [h, hGv'])) (by linarith [(abs_lt.1 h3).1])
    rw [abs_of_pos (by linarith)] at h4
    rw [formRight_apply, formRight_apply]
    simp only [Complex.one_im, Complex.one_re]
    linarith
  obtain ⟨Φv, εv, hεv, hΦv, hΦvt⟩ := exists_homeomorph_tail formRight (r := 1 / 2) (by norm_num)
    ht₂ hside₂ (d := 1) (by rw [formRight_apply]; simp)
  have hΦv1 : ∀ z : ℂ, dist z (-1) < 1 / 2 → Φv z = z := by
    intro z hz
    refine hΦv z (Or.inr ?_)
    have h1 : dist (1 : ℂ) (-1) = 2 := by
      rw [Complex.dist_eq]
      norm_num
    have h2 := dist_triangle (1 : ℂ) z (-1)
    rw [dist_comm (1 : ℂ) z] at h2
    linarith
  -- the two homeomorphisms do not move the part below the graph of `1 - |x|`
  have hfixu : ∀ z : ℂ, z.im ≤ 1 - |z.re| → Φu z = z := by
    intro z hz
    refine hΦu z (Or.inl ?_)
    rw [formLeft_apply, formLeft_apply]
    simp only [Complex.neg_im, Complex.one_im, Complex.neg_re, Complex.one_re]
    linarith [neg_abs_le z.re]
  have hfixv : ∀ z : ℂ, z.im ≤ 1 - |z.re| → Φv z = z := by
    intro z hz
    refine hΦv z (Or.inl ?_)
    rw [formRight_apply, formRight_apply]
    simp only [Complex.one_im, Complex.one_re]
    linarith [le_abs_self z.re]
  set G₂ : ℂ ≃ₜ ℂ := G.trans (Φu.trans Φv) with hG₂
  have hG₂app : ∀ z, G₂ z = Φv (Φu (G z)) := fun z => rfl
  -- a point whose image lies below the graph is not moved by the two homeomorphisms
  have hback : ∀ z, (G₂ z).im ≤ 1 - |(G₂ z).re| → G₂ z = G z := by
    intro z hz
    have h1 : Φv (G₂ z) = G₂ z := hfixv _ hz
    have h2 : G₂ z = Φu (G z) := Φv.injective h1
    have h3 : Φu (G₂ z) = G₂ z := hfixu _ hz
    rw [h2] at h3
    rw [h2]
    exact Φu.injective h3
  have hcell : ∀ z ∈ Jordan.cell Γ, G₂ z = G z := by
    intro z hz
    rcases lt_or_ge (-1 / 2) (G z).im with h1 | h1
    · have h2 := (hGB z h1).1 hz
      rw [hG₂app, hfixu _ h2, hfixv _ h2]
    · have h2 : Φu (G z) = G z := hΦu _ (Or.inr (by simpa using le_dist_of_im_le h1 (-1)))
      have h3 : Φv (G z) = G z := hΦv _ (Or.inr (by simpa using le_dist_of_im_le h1 1))
      rw [hG₂app, h2, h3]
  have hG₂B : ∀ z, -1 / 2 < (G₂ z).im →
      (z ∈ Jordan.cell Γ ↔ (G₂ z).im ≤ 1 - |(G₂ z).re|) := by
    intro z hz
    constructor
    · intro h
      rw [hcell z h] at hz ⊢
      exact (hGB z hz).1 h
    · intro h
      rw [hback z h] at hz h
      exact (hGB z hz).2 h
  have hG₂Γ : ∀ z, -1 / 2 < (G₂ z).im → (z ∈ Γ ↔ (G₂ z).im = 1 - |(G₂ z).re|) := by
    intro z hz
    constructor
    · intro h
      rw [hcell z (hΓB h)] at hz ⊢
      exact (hGΓ z hz).1 h
    · intro h
      rw [hback z h.le] at hz h
      exact (hGΓ z hz).2 h
  have hE₂ : ∀ z ∈ Jordan.cell (Γ₁ ∪ σ), G₂ z = G z := by
    intro z hz
    have h2 := ((hGE z).1 hz).2
    rw [hG₂app, hfixu _ h2, hfixv _ h2]
  have hG₂E : ∀ z, z ∈ Jordan.cell (Γ₁ ∪ σ) ↔ 0 ≤ (G₂ z).im ∧ (G₂ z).im ≤ 1 - |(G₂ z).re| := by
    intro z
    constructor
    · intro h
      rw [hE₂ z h]
      exact (hGE z).1 h
    · intro h
      rw [hback z h.2] at h
      exact (hGE z).2 h
  have hG₂σ : ∀ z, z ∈ σ ↔ (G₂ z).im = 0 ∧ |(G₂ z).re| ≤ 1 := by
    intro z
    constructor
    · intro h
      rw [hE₂ z (hσE h)]
      exact (hGσ' z).1 h
    · intro h
      have h1 : (G₂ z).im ≤ 1 - |(G₂ z).re| := by linarith [h.1, h.2]
      rw [hback z h1] at h
      exact (hGσ' z).2 h
  -- a point of the real axis of norm at most one is the image of a point of `σ`
  have hdiag : ∀ z : ℂ, z.im = 0 → |z.re| ≤ 1 → G₂.symm z ∈ σ := by
    intro z h1 h2
    rw [hG₂σ, G₂.apply_symm_apply]
    exact ⟨h1, h2⟩
  -- the points with a neighbourhood in which the image of `K` is the real axis
  set N₂ : Set ℂ := {w | ∃ O : Set ℂ, IsOpen O ∧ w ∈ O ∧ ∀ z ∈ O, G₂.symm z ∈ K ↔ z.im = 0}
    with hN₂
  have hN₂o : IsOpen N₂ := by
    rw [isOpen_iff_forall_mem_open]
    rintro w ⟨O, hO, hwO, hOK⟩
    exact ⟨O, fun z hz => ⟨O, hO, hz, hOK⟩, hO, hwO⟩
  have hN₂K : ∀ z ∈ N₂, G₂.symm z ∈ K ↔ z.im = 0 := by
    rintro z ⟨O, -, hzO, hOK⟩
    exact hOK z hzO
  have htri : ∀ w : ℂ, 0 ≤ w.im → w.im ≤ 1 - |w.re| → w ∈ N₂ := by
    intro w hw1 hw2
    have hwE : G₂.symm w ∈ Jordan.cell (Γ₁ ∪ σ) := by
      rw [hG₂E, G₂.apply_symm_apply]
      exact ⟨hw1, hw2⟩
    rcases hw1.lt_or_eq with hpos | hzero
    · -- above the axis: the image of `K` is closed and does not contain the point
      have hwK : G₂.symm w ∉ K := by
        intro h
        have h1 : G₂.symm w ∈ σ := hKE ▸ (⟨h, hwE⟩ : G₂.symm w ∈ K ∩ Jordan.cell (Γ₁ ∪ σ))
        rw [hG₂σ, G₂.apply_symm_apply] at h1
        exact hpos.ne' h1.1
      refine ⟨G₂.symm ⁻¹' Kᶜ ∩ {z : ℂ | 0 < z.im},
        (hK.isOpen_compl.preimage G₂.symm.continuous).inter
          (isOpen_lt continuous_const Complex.continuous_im), ⟨hwK, hpos⟩, ?_⟩
      rintro z ⟨hzK, hzpos⟩
      exact ⟨fun h => absurd h hzK, fun h => absurd h (ne_of_gt hzpos)⟩
    · have hre : |w.re| ≤ 1 := by linarith
      have hwσ : G₂.symm w ∈ σ := hdiag w hzero.symm hre
      rcases hre.lt_or_eq with hlt | heq
      · -- an inner point of the diagonal
        have hne : ∀ a : ℂ, |a.re| = 1 → G₂ (G₂.symm w) ≠ a := by
          intro a ha h
          rw [G₂.apply_symm_apply] at h
          rw [h, ha] at hlt
          exact lt_irrefl _ hlt
        have hwu : G₂.symm w ≠ u := by
          intro h
          have h1 := hE₂ u (hσE hcut.arc.left_mem)
          rw [hGu'] at h1
          exact hne (-1) (by simp) (by rw [h, h1])
        have hwv : G₂.symm w ≠ v := by
          intro h
          have h1 := hE₂ v (hσE hcut.arc.right_mem)
          rw [hGv'] at h1
          exact hne 1 (by simp) (by rw [h, h1])
        obtain ⟨O, hO, hwO, hOK⟩ := hline _ hwσ hwu hwv
        refine ⟨G₂.symm ⁻¹' O ∩ {z : ℂ | |z.re| < 1},
          (hO.preimage G₂.symm.continuous).inter
            (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const),
          ⟨hwO, hlt⟩, ?_⟩
        rintro z ⟨hzO, hzre⟩
        constructor
        · intro h
          have h1 : G₂.symm z ∈ σ := hOK ⟨h, hzO⟩
          rw [hG₂σ, G₂.apply_symm_apply] at h1
          exact h1.1
        · intro h
          exact hσK (hdiag z h (le_of_lt hzre))
      · -- an end of the diagonal
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 heq with hone | hone
        · -- the end `1`
          have hw : w = 1 := Complex.ext (by simpa using hone) (by simpa using hzero.symm)
          subst hw
          have hv1 : G₂ v = 1 := by rw [hE₂ v (hσE hcut.arc.right_mem), hGv']
          have hsv : G₂.symm 1 = v := by rw [← hv1, G₂.symm_apply_apply]
          refine ⟨G₂.symm ⁻¹' Ov ∩ ball 1 (min εv (1 / 2)),
            (hOv.preimage G₂.symm.continuous).inter isOpen_ball,
            ⟨by rw [mem_preimage, hsv]; exact hvOv, mem_ball_self (lt_min hεv (by norm_num))⟩,
            ?_⟩
          rintro z ⟨hzO, hzb⟩
          have hzε : z ∈ ball (1 : ℂ) εv := ball_subset_ball (min_le_left _ _) hzb
          have hzd : dist z 1 < 1 / 2 := lt_of_lt_of_le hzb (min_le_right _ _)
          constructor
          · intro h
            rcases hKOv ⟨h, hzO⟩ with h1 | h1
            · rw [hG₂σ, G₂.apply_symm_apply] at h1
              exact h1.1
            · have h2 : z ∈ Φv '' (Φu '' (G '' tv)) :=
                ⟨Φu (G (G₂.symm z)), ⟨G (G₂.symm z), ⟨_, h1, rfl⟩, rfl⟩, by
                  rw [← hG₂app, G₂.apply_symm_apply]⟩
              obtain ⟨s, -, hs⟩ := (hΦvt z hzε).1 h2
              rw [hs]
              simp
          · intro h
            obtain ⟨h1, h2, -⟩ := re_im_of_dist_one hzd
            rcases le_or_gt z.re 1 with hle | hgt
            · exact hσK (hdiag z h (abs_le.2 ⟨by linarith, hle⟩))
            · have h3 : z ∈ Φv '' (Φu '' (G '' tv)) := by
                refine (hΦvt z hzε).2 ⟨z.re - 1, by linarith, ?_⟩
                apply Complex.ext <;> simp [h]
              obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hyz⟩ := h3
              have h4 : G₂.symm z = y := by
                rw [← hyz, ← hG₂app, G₂.symm_apply_apply]
              rw [h4]
              exact htvK hy
        · -- the end `-1`
          have hw : w = -1 := Complex.ext (by simpa using hone) (by simpa using hzero.symm)
          subst hw
          have hu1 : G₂ u = -1 := by rw [hE₂ u (hσE hcut.arc.left_mem), hGu']
          have hsu : G₂.symm (-1) = u := by rw [← hu1, G₂.symm_apply_apply]
          refine ⟨G₂.symm ⁻¹' Ou ∩ ball (-1) (min εu (1 / 2)),
            (hOu.preimage G₂.symm.continuous).inter isOpen_ball,
            ⟨by rw [mem_preimage, hsu]; exact huOu, mem_ball_self (lt_min hεu (by norm_num))⟩,
            ?_⟩
          rintro z ⟨hzO, hzb⟩
          have hzε : z ∈ ball (-1 : ℂ) εu := ball_subset_ball (min_le_left _ _) hzb
          have hzd : dist z (-1) < 1 / 2 := lt_of_lt_of_le hzb (min_le_right _ _)
          constructor
          · intro h
            rcases hKOu ⟨h, hzO⟩ with h1 | h1
            · rw [hG₂σ, G₂.apply_symm_apply] at h1
              exact h1.1
            · have h2 : Φv (Φu (G (G₂.symm z))) = z := by
                rw [← hG₂app, G₂.apply_symm_apply]
              have h3 : Φu (G (G₂.symm z)) = z := by
                apply Φv.injective
                rw [h2, hΦv1 z hzd]
              have h4 : z ∈ Φu '' (G '' tu) := ⟨G (G₂.symm z), ⟨_, h1, rfl⟩, h3⟩
              obtain ⟨s, -, hs⟩ := (hΦut z hzε).1 h4
              rw [hs]
              simp
          · intro h
            obtain ⟨h1, h2, -⟩ := re_im_of_dist_neg_one hzd
            rcases le_or_gt (-1) z.re with hle | hgt
            · exact hσK (hdiag z h (abs_le.2 ⟨hle, by linarith⟩))
            · have h3 : z ∈ Φu '' (G '' tu) := by
                refine (hΦut z hzε).2 ⟨-1 - z.re, by linarith, ?_⟩
                apply Complex.ext <;> simp [h]
              obtain ⟨_, ⟨y, hy, rfl⟩, hyz⟩ := h3
              have h4 : G₂.symm z = y := by
                rw [← hΦv1 z hzd, ← hyz, ← hG₂app, G₂.symm_apply_apply]
              rw [h4]
              exact htuK hy
  -- the expansion
  have hO₃ : IsOpen (N₂ ∩ G₂.symm ⁻¹' W ∩ {z : ℂ | -1 / 2 < z.im}) :=
    (hN₂o.inter (hW.preimage G₂.symm.continuous)).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have htriO : {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1 - |z.re|} ⊆
      N₂ ∩ G₂.symm ⁻¹' W ∩ {z : ℂ | -1 / 2 < z.im} := by
    rintro w ⟨hw1, hw2⟩
    refine ⟨⟨htri w hw1 hw2, hEW ?_⟩, ?_⟩
    · rw [hG₂E, G₂.apply_symm_apply]
      exact ⟨hw1, hw2⟩
    · show -1 / 2 < w.im
      linarith
  obtain ⟨X, hX1, hX2, hX3, hX4⟩ := exists_homeomorph_tent_expand hO₃ htriO
  refine ⟨G₂.trans X, G₂ ⁻¹' (N₂ ∩ G₂.symm ⁻¹' W ∩ {z : ℂ | -1 / 2 < z.im}),
    hO₃.preimage G₂.continuous, fun z hz => htriO ((hG₂E z).1 hz), ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨⟨-, hzW⟩, -⟩
    rw [mem_preimage, G₂.symm_apply_apply] at hzW
    exact hzW
  · intro w hw
    refine ⟨G₂.symm (X.symm w), ?_, ?_⟩
    · rw [mem_preimage, G₂.apply_symm_apply]
      exact hX4 w hw
    · rw [Homeomorph.trans_apply, G₂.apply_symm_apply, X.apply_symm_apply]
  · rintro z ⟨⟨hzN, -⟩, -⟩
    have h := hN₂K _ hzN
    rw [G₂.symm_apply_apply] at h
    rw [Homeomorph.trans_apply, hX1, h]
  · rintro z ⟨-, hzim⟩
    rw [Homeomorph.trans_apply, hX2, hG₂Γ z hzim]
  · rintro z ⟨-, hzim⟩
    rw [Homeomorph.trans_apply, hX3, hG₂B z hzim]

end MarkedSurface
