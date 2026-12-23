/-
The expansion of the bigon picture: a homeomorphism of the plane that blows a small neighbourhood
of the triangle under the graph of `1 - |x|` up to a large disc.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Tent
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Expansion of the bigon picture

In the plane let `T` be the triangle between the real axis and the graph of `1 - |x|`.  The
chart of a bigon move must show the real axis and the graph of the tent function
`MarkedSurface.tent` on the whole disc of radius `3`, while the bigon is only known inside a
small neighbourhood of `T`.  The homeomorphism of this file repairs that.  It is the composition
of a horizontal stretch outside `[-1, 1]`, a rescaling of the lower half-plane and a vertical
stretch above the higher and below the lower of the two curves; all three are piecewise linear
on each line, with explicit inverses.

## Main result

* `MarkedSurface.exists_homeomorph_tent_expand`: for every open set `O` around `T` there is a
  homeomorphism of the plane which maps the real axis onto itself, the graph of `1 - |x|` onto
  the graph of the tent function and the part below the one onto the part below the other, and
  whose inverse maps the closed disc of radius `3` into `O`.
-/

open Set Topology Metric

namespace MarkedSurface

/-! ### Scaling a line on one side of a point -/

/-- The line scaled by `k` below the level `b`: the identity above `b`. -/
private def scaleBelow (k b y : ℝ) : ℝ := y + (k - 1) * min (y - b) 0

/-- The line scaled by `k` above the level `t`: the identity below `t`. -/
private def scaleAbove (k t y : ℝ) : ℝ := -scaleBelow k (-t) (-y)

private theorem scaleBelow_of_le {k b y : ℝ} (h : b ≤ y) : scaleBelow k b y = y := by
  rw [scaleBelow, min_eq_right (sub_nonneg.2 h), mul_zero, add_zero]

private theorem scaleBelow_of_ge {k b y : ℝ} (h : y ≤ b) :
    scaleBelow k b y = b + k * (y - b) := by
  rw [scaleBelow, min_eq_left (sub_nonpos.2 h)]
  ring

private theorem scaleAbove_of_le {k t y : ℝ} (h : y ≤ t) : scaleAbove k t y = y := by
  rw [scaleAbove, scaleBelow_of_le (neg_le_neg h), neg_neg]

private theorem scaleAbove_of_ge {k t y : ℝ} (h : t ≤ y) :
    scaleAbove k t y = t + k * (y - t) := by
  rw [scaleAbove, scaleBelow_of_ge (neg_le_neg h)]
  ring

private theorem scaleBelow_inv_scaleBelow {k : ℝ} (hk : 0 < k) (b y : ℝ) :
    scaleBelow k⁻¹ b (scaleBelow k b y) = y := by
  rcases le_total b y with h | h
  · rw [scaleBelow_of_le h, scaleBelow_of_le h]
  · have h1 : b + k * (y - b) ≤ b := by nlinarith [mul_nonneg hk.le (sub_nonneg.2 h)]
    rw [scaleBelow_of_ge h, scaleBelow_of_ge h1]
    field_simp
    ring

private theorem scaleBelow_scaleBelow_inv {k : ℝ} (hk : 0 < k) (b y : ℝ) :
    scaleBelow k b (scaleBelow k⁻¹ b y) = y := by
  simpa using scaleBelow_inv_scaleBelow (inv_pos.2 hk) b y

private theorem scaleAbove_inv_scaleAbove {k : ℝ} (hk : 0 < k) (t y : ℝ) :
    scaleAbove k⁻¹ t (scaleAbove k t y) = y := by
  rw [scaleAbove, scaleAbove, neg_neg, scaleBelow_inv_scaleBelow hk, neg_neg]

private theorem scaleAbove_scaleAbove_inv {k : ℝ} (hk : 0 < k) (t y : ℝ) :
    scaleAbove k t (scaleAbove k⁻¹ t y) = y := by
  rw [scaleAbove, scaleAbove, neg_neg, scaleBelow_scaleBelow_inv hk, neg_neg]

private theorem strictMono_scaleBelow {k : ℝ} (hk : 0 < k) (b : ℝ) :
    StrictMono (scaleBelow k b) := by
  intro y₁ y₂ h
  rcases le_total b y₁ with h1 | h1
  · rw [scaleBelow_of_le h1, scaleBelow_of_le (h1.trans h.le)]
    exact h
  · rcases le_total b y₂ with h2 | h2
    · rw [scaleBelow_of_ge h1, scaleBelow_of_le h2]
      rcases h1.lt_or_eq with h3 | h3
      · nlinarith [mul_pos hk (sub_pos.2 h3)]
      · rw [h3, sub_self, mul_zero, add_zero]
        exact h3 ▸ h
    · rw [scaleBelow_of_ge h1, scaleBelow_of_ge h2]
      nlinarith [mul_pos hk (sub_pos.2 h)]

private theorem strictMono_scaleAbove {k : ℝ} (hk : 0 < k) (t : ℝ) :
    StrictMono (scaleAbove k t) :=
  fun _ _ h => neg_lt_neg (strictMono_scaleBelow hk (-t) (neg_lt_neg h))

/-- A lower bound of a value of `scaleBelow`. -/
private theorem le_scaleBelow {k b y r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (h : b - r ≤ y) :
    b - k * r ≤ scaleBelow k b y := by
  rcases le_total b y with h1 | h1
  · rw [scaleBelow_of_le h1]
    nlinarith [mul_nonneg hk hr]
  · rw [scaleBelow_of_ge h1]
    nlinarith [mul_le_mul_of_nonneg_left (show b - y ≤ r by linarith) hk]

/-- An upper bound of a value of `scaleBelow`. -/
private theorem scaleBelow_le {k b y : ℝ} (hk : 0 ≤ k) : scaleBelow k b y ≤ max y b := by
  rcases le_total b y with h1 | h1
  · rw [scaleBelow_of_le h1]
    exact le_max_left _ _
  · rw [scaleBelow_of_ge h1]
    exact le_trans (by nlinarith [mul_nonneg hk (sub_nonneg.2 h1)]) (le_max_right _ _)

/-- An upper bound of a value of `scaleAbove`. -/
private theorem scaleAbove_le {k t y r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (h : y ≤ t + r) :
    scaleAbove k t y ≤ t + k * r := by
  have h1 := le_scaleBelow (b := -t) (y := -y) hk hr (by linarith)
  rw [scaleAbove]
  linarith

/-- A lower bound of a value of `scaleAbove`. -/
private theorem le_scaleAbove {k t y : ℝ} (hk : 0 ≤ k) : min y t ≤ scaleAbove k t y := by
  have h1 := scaleBelow_le (b := -t) (y := -y) hk
  rw [max_neg_neg] at h1
  rw [scaleAbove]
  linarith

private theorem continuous_scaleBelow {X : Type*} [TopologicalSpace X] {k b y : X → ℝ}
    (hk : Continuous k) (hb : Continuous b) (hy : Continuous y) :
    Continuous fun p => scaleBelow (k p) (b p) (y p) :=
  hy.add ((hk.sub continuous_const).mul ((hy.sub hb).min continuous_const))

private theorem continuous_scaleAbove {X : Type*} [TopologicalSpace X] {k t y : X → ℝ}
    (hk : Continuous k) (ht : Continuous t) (hy : Continuous y) :
    Continuous fun p => scaleAbove (k p) (t p) (y p) :=
  (continuous_scaleBelow hk ht.neg hy.neg).neg

/-! ### The expansion and its inverse, in coordinates -/

/-- The horizontal stretch by `ε⁻¹` outside `[-1, 1]`. -/
private noncomputable def expandRe (ε x : ℝ) : ℝ := scaleAbove ε⁻¹ 1 (scaleBelow ε⁻¹ (-1) x)

/-- The inverse of the horizontal stretch. -/
private def shrinkRe (ε u : ℝ) : ℝ := scaleBelow ε (-1) (scaleAbove ε 1 u)

/-- The vertical map of the expansion on the line of real part `u`: the part below the axis is
rescaled so that the graph of `1 - |x|`, stretched horizontally, becomes the graph of the tent,
then the parts above the higher and below the lower of the two curves are stretched by `ε⁻¹`. -/
private noncomputable def expandIm (ε u y : ℝ) : ℝ :=
  scaleAbove ε⁻¹ (max 0 (tent u)) (scaleBelow ε⁻¹ (min 0 (tent u))
    (scaleBelow (ε * max (|u| - 1) 1)⁻¹ 0 y))

/-- The inverse of the vertical map of the expansion. -/
private def shrinkIm (ε u v : ℝ) : ℝ :=
  scaleBelow (ε * max (|u| - 1) 1) 0 (scaleBelow ε (min 0 (tent u))
    (scaleAbove ε (max 0 (tent u)) v))

private theorem shrinkRe_expandRe {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    shrinkRe ε (expandRe ε x) = x := by
  rw [shrinkRe, expandRe, scaleAbove_scaleAbove_inv hε, scaleBelow_scaleBelow_inv hε]

private theorem expandRe_shrinkRe {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    expandRe ε (shrinkRe ε u) = u := by
  rw [expandRe, shrinkRe, scaleBelow_inv_scaleBelow hε, scaleAbove_inv_scaleAbove hε]

private theorem factor_pos {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 < ε * max (|u| - 1) 1 :=
  mul_pos hε (lt_of_lt_of_le one_pos (le_max_right _ _))

private theorem shrinkIm_expandIm {ε : ℝ} (hε : 0 < ε) (u y : ℝ) :
    shrinkIm ε u (expandIm ε u y) = y := by
  rw [shrinkIm, expandIm, scaleAbove_scaleAbove_inv hε, scaleBelow_scaleBelow_inv hε,
    scaleBelow_scaleBelow_inv (factor_pos hε u)]

private theorem expandIm_shrinkIm {ε : ℝ} (hε : 0 < ε) (u v : ℝ) :
    expandIm ε u (shrinkIm ε u v) = v := by
  rw [expandIm, shrinkIm, scaleBelow_inv_scaleBelow (factor_pos hε u),
    scaleBelow_inv_scaleBelow hε, scaleAbove_inv_scaleAbove hε]

private theorem expandIm_zero {ε : ℝ} (u : ℝ) : expandIm ε u 0 = 0 := by
  rw [expandIm, scaleBelow_of_le le_rfl, scaleBelow_of_le (min_le_left _ _),
    scaleAbove_of_le (le_max_left _ _)]

private theorem strictMono_expandIm {ε : ℝ} (hε : 0 < ε) (u : ℝ) : StrictMono (expandIm ε u) :=
  (strictMono_scaleAbove (inv_pos.2 hε) _).comp ((strictMono_scaleBelow (inv_pos.2 hε) _).comp
    (strictMono_scaleBelow (inv_pos.2 (factor_pos hε u)) 0))

private theorem expandRe_of_abs_le {ε x : ℝ} (h : |x| ≤ 1) : expandRe ε x = x := by
  rw [expandRe, scaleBelow_of_le (abs_le.1 h).1, scaleAbove_of_le (abs_le.1 h).2]

private theorem abs_expandRe {ε x : ℝ} (hε : 0 < ε) (h : 1 ≤ |x|) :
    |expandRe ε x| = 1 + ε⁻¹ * (|x| - 1) := by
  have hi := inv_pos.2 hε
  rcases le_abs.1 h with h1 | h1
  · have h2 : 0 ≤ ε⁻¹ * (x - 1) := mul_nonneg hi.le (sub_nonneg.2 h1)
    rw [expandRe, scaleBelow_of_le (by linarith), scaleAbove_of_ge h1, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
  · have h2 : 0 ≤ ε⁻¹ * (-1 - x) := mul_nonneg hi.le (by linarith)
    have h3 : -1 + ε⁻¹ * (x - -1) ≤ -1 := by linarith
    rw [expandRe, scaleBelow_of_ge (by linarith), scaleAbove_of_le (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

/-- The vertical map of the expansion takes the graph of `1 - |x|` to the graph of the tent. -/
private theorem expandIm_expandRe {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    expandIm ε (expandRe ε x) (1 - |x|) = tent (expandRe ε x) := by
  have key : scaleBelow (ε * max (|expandRe ε x| - 1) 1)⁻¹ 0 (1 - |x|) = tent (expandRe ε x) := by
    rcases le_total |x| 1 with h | h
    · rw [expandRe_of_abs_le h, scaleBelow_of_le (by linarith), tent,
        max_eq_left (by linarith [abs_nonneg x])]
    · rw [scaleBelow_of_ge (by linarith), tent, abs_expandRe hε h]
      have hs : 0 ≤ ε⁻¹ * (|x| - 1) := mul_nonneg (inv_pos.2 hε).le (by linarith)
      rcases le_total (ε⁻¹ * (|x| - 1)) 1 with h1 | h1
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        field_simp
        ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        have h2 : |x| - 1 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at h1
          linarith
        have h3 : ε * (1 + ε⁻¹ * (|x| - 1) - 1) = |x| - 1 := by
          rw [add_sub_cancel_left, mul_inv_cancel_left₀ hε.ne']
        rw [h3, zero_add, sub_zero, ← neg_sub |x| 1, mul_neg, inv_mul_cancel₀ h2]
  rw [expandIm, key, scaleBelow_of_le (min_le_right _ _), scaleAbove_of_le (le_max_right _ _)]

/-! ### The inverse near the triangle -/

private theorem shrinkRe_of_abs_le {ε u : ℝ} (h : |u| ≤ 1) : shrinkRe ε u = u := by
  rw [shrinkRe, scaleAbove_of_le (abs_le.1 h).2, scaleBelow_of_le (abs_le.1 h).1]

private theorem abs_shrinkRe_le {ε u : ℝ} (hε : 0 < ε) (h : |u| ≤ 3) :
    |shrinkRe ε u| ≤ 1 + ε * 2 := by
  have h1 : scaleAbove ε 1 u ≤ 1 + ε * 2 :=
    scaleAbove_le hε.le (by norm_num) (by linarith [(abs_le.1 h).2])
  have h2 : -3 ≤ scaleAbove ε 1 u :=
    le_trans (le_min (abs_le.1 h).1 (by norm_num)) (le_scaleAbove hε.le)
  have h3 : -1 - ε * 2 ≤ shrinkRe ε u := le_scaleBelow hε.le (by norm_num) (by linarith)
  have h4 : shrinkRe ε u ≤ 1 + ε * 2 :=
    le_trans (scaleBelow_le hε.le) (max_le h1 (by linarith [mul_nonneg hε.le zero_le_two]))
  exact abs_le.2 ⟨by linarith, h4⟩

private theorem shrinkIm_mem {ε u v : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : |u| ≤ 3)
    (hv : |v| ≤ 3) :
    -(ε * 8) ≤ shrinkIm ε u v ∧ shrinkIm ε u v ≤ max 0 (tent u) + ε * 3 := by
  have htop : (0 : ℝ) ≤ max 0 (tent u) := le_max_left _ _
  have hbot : min 0 (tent u) ≤ 0 := min_le_left _ _
  have hbot' : -1 ≤ min 0 (tent u) := le_min (by norm_num) (neg_one_le_tent u)
  have hm : max (|u| - 1) 1 ≤ 2 := max_le (by linarith) (by norm_num)
  have hε3 : 0 ≤ ε * 3 := mul_nonneg hε.le (by norm_num)
  have h1 : scaleAbove ε (max 0 (tent u)) v ≤ max 0 (tent u) + ε * 3 :=
    scaleAbove_le hε.le (by norm_num) (by linarith [(abs_le.1 hv).2])
  have h2 : -3 ≤ scaleAbove ε (max 0 (tent u)) v :=
    le_trans (le_min (abs_le.1 hv).1 (by linarith)) (le_scaleAbove hε.le)
  have h3 : min 0 (tent u) - ε * 3 ≤
      scaleBelow ε (min 0 (tent u)) (scaleAbove ε (max 0 (tent u)) v) :=
    le_scaleBelow hε.le (by norm_num) (by linarith)
  have h4 : scaleBelow ε (min 0 (tent u)) (scaleAbove ε (max 0 (tent u)) v) ≤
      max 0 (tent u) + ε * 3 :=
    le_trans (scaleBelow_le hε.le) (max_le h1 (by linarith))
  have h5 : 0 - ε * max (|u| - 1) 1 * 4 ≤ shrinkIm ε u v :=
    le_scaleBelow (factor_pos hε u).le (by norm_num) (by linarith)
  have h6 : shrinkIm ε u v ≤ max 0 (tent u) + ε * 3 :=
    le_trans (scaleBelow_le (factor_pos hε u).le) (max_le h4 (by linarith))
  have h7 : ε * max (|u| - 1) 1 ≤ ε * 2 := mul_le_mul_of_nonneg_left hm hε.le
  exact ⟨by linarith, h6⟩

/-! ### The homeomorphism -/

private theorem continuous_expandRe {ε : ℝ} : Continuous (expandRe ε) :=
  continuous_scaleAbove continuous_const continuous_const
    (continuous_scaleBelow continuous_const continuous_const continuous_id)

private theorem continuous_shrinkRe {ε : ℝ} : Continuous (shrinkRe ε) :=
  continuous_scaleBelow continuous_const continuous_const
    (continuous_scaleAbove continuous_const continuous_const continuous_id)

private theorem continuous_factor {ε : ℝ} :
    Continuous fun p : ℝ × ℝ => ε * max (|p.1| - 1) 1 :=
  continuous_const.mul (((continuous_abs.comp continuous_fst).sub continuous_const).max
    continuous_const)

private theorem continuous_expandIm {ε : ℝ} (hε : 0 < ε) :
    Continuous fun p : ℝ × ℝ => expandIm ε p.1 p.2 :=
  continuous_scaleAbove continuous_const
    (continuous_const.max (continuous_tent.comp continuous_fst))
    (continuous_scaleBelow continuous_const
      (continuous_const.min (continuous_tent.comp continuous_fst))
      (continuous_scaleBelow (continuous_factor.inv₀ fun p => (factor_pos hε p.1).ne')
        continuous_const continuous_snd))

private theorem continuous_shrinkIm {ε : ℝ} : Continuous fun p : ℝ × ℝ => shrinkIm ε p.1 p.2 :=
  continuous_scaleBelow continuous_factor continuous_const
    (continuous_scaleBelow continuous_const
      (continuous_const.min (continuous_tent.comp continuous_fst))
      (continuous_scaleAbove continuous_const
        (continuous_const.max (continuous_tent.comp continuous_fst)) continuous_snd))

private theorem continuous_mk {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => (⟨f z, g z⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

/-- The expansion of the bigon picture with parameter `ε`. -/
private noncomputable def tentExpand (ε : ℝ) (hε : 0 < ε) : ℂ ≃ₜ ℂ where
  toFun z := ⟨expandRe ε z.re, expandIm ε (expandRe ε z.re) z.im⟩
  invFun w := ⟨shrinkRe ε w.re, shrinkIm ε w.re w.im⟩
  left_inv z := Complex.ext (shrinkRe_expandRe hε z.re) (shrinkIm_expandIm hε _ z.im)
  right_inv w := Complex.ext (expandRe_shrinkRe hε w.re) (by
    change expandIm ε (expandRe ε (shrinkRe ε w.re)) (shrinkIm ε w.re w.im) = w.im
    rw [expandRe_shrinkRe hε, expandIm_shrinkIm hε])
  continuous_toFun := continuous_mk (continuous_expandRe.comp Complex.continuous_re)
    ((continuous_expandIm hε).comp
      ((continuous_expandRe.comp Complex.continuous_re).prodMk Complex.continuous_im))
  continuous_invFun := continuous_mk (continuous_shrinkRe.comp Complex.continuous_re)
    (continuous_shrinkIm.comp (Complex.continuous_re.prodMk Complex.continuous_im))

/-- **Expansion of the bigon picture.**  For every open set around the triangle between the
real axis and the graph of `1 - |x|` there is a homeomorphism of the plane which maps the real
axis onto itself, the graph of `1 - |x|` onto the graph of the tent function and the part below
the one onto the part below the other, and whose inverse maps the closed disc of radius `3` into
the open set. -/
theorem exists_homeomorph_tent_expand {O : Set ℂ} (hO : IsOpen O)
    (hE : {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1 - |z.re|} ⊆ O) :
    ∃ X : ℂ ≃ₜ ℂ, (∀ z, (X z).im = 0 ↔ z.im = 0) ∧
      (∀ z, (X z).im = tent (X z).re ↔ z.im = 1 - |z.re|) ∧
      (∀ z, (X z).im ≤ tent (X z).re ↔ z.im ≤ 1 - |z.re|) ∧
      ∀ w ∈ closedBall (0 : ℂ) 3, X.symm w ∈ O := by
  -- the triangle is compact, so that a uniform neighbourhood of it lies in `O`
  have hT : IsCompact {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1 - |z.re|} := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im
          (continuous_const.sub (continuous_abs.comp Complex.continuous_re))))
      ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_)
    rw [mem_closedBall, dist_zero_right]
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz.1] at h1
    linarith [hz.2]
  obtain ⟨δ, hδ, hδO⟩ := hT.exists_thickening_subset_open hO hE
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * 10 < δ :=
    ⟨min 1 (δ / 11), lt_min one_pos (by positivity), min_le_left _ _, by
      linarith [min_le_right 1 (δ / 11)]⟩
  refine ⟨tentExpand ε hε, fun z => ?_, fun z => ?_, fun z => ?_, fun w hw => hδO ?_⟩
  · have h := (strictMono_expandIm hε (expandRe ε z.re)).injective.eq_iff (a := z.im) (b := 0)
    rw [expandIm_zero] at h
    exact h
  · have h := (strictMono_expandIm hε (expandRe ε z.re)).injective.eq_iff (a := z.im)
      (b := 1 - |z.re|)
    rw [expandIm_expandRe hε] at h
    exact h
  · have h := (strictMono_expandIm hε (expandRe ε z.re)).le_iff_le (a := z.im) (b := 1 - |z.re|)
    rw [expandIm_expandRe hε] at h
    exact h
  · -- the inverse of a point of the disc lies within `10 ε` of the triangle
    rw [mem_closedBall, dist_zero_right] at hw
    have hu : |w.re| ≤ 3 := (Complex.abs_re_le_norm w).trans hw
    have hv : |w.im| ≤ 3 := (Complex.abs_im_le_norm w).trans hw
    have hx := abs_le.1 (abs_shrinkRe_le hε hu)
    obtain ⟨hy1, hy2⟩ := shrinkIm_mem hε hε1 hu hv
    set x := shrinkRe ε w.re with hxdef
    set y := shrinkIm ε w.re w.im with hydef
    set x₀ := max (-1) (min x 1) with hx₀
    have hx₀1 : |x₀| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    -- the height of the triangle over `x₀` bounds the higher of the two curves over `w.re`
    have htop : max 0 (tent w.re) ≤ 1 - |x₀| := by
      rcases le_total |w.re| 1 with h | h
      · have h1 : x₀ = w.re := by
          rw [hx₀, hxdef, shrinkRe_of_abs_le h, min_eq_left (abs_le.1 h).2,
            max_eq_right (abs_le.1 h).1]
        rw [h1, tent, max_eq_left (show (-1 : ℝ) ≤ 1 - |w.re| by linarith),
          max_eq_right (show (0 : ℝ) ≤ 1 - |w.re| by linarith)]
      · rw [tent, max_eq_left (max_le (by linarith) (by norm_num))]
        linarith
    rw [mem_thickening_iff]
    refine ⟨⟨x₀, max 0 (min y (1 - |x₀|))⟩, ⟨le_max_left _ _, max_le (by linarith)
      (min_le_right _ _)⟩, ?_⟩
    have h1 : |x - x₀| ≤ ε * 2 := by
      rw [hx₀]
      rcases le_total x 1 with h | h
      · rw [min_eq_left h]
        rcases le_total (-1) x with h' | h'
        · rw [max_eq_right h', sub_self, abs_zero]
          exact mul_nonneg hε.le zero_le_two
        · rw [max_eq_left h']
          exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [min_eq_right h, max_eq_right (by norm_num)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |y - max 0 (min y (1 - |x₀|))| ≤ ε * 8 := by
      rcases le_total y (1 - |x₀|) with h | h
      · rw [min_eq_left h]
        rcases le_total 0 y with h' | h'
        · rw [max_eq_right h', sub_self, abs_zero]
          exact mul_nonneg hε.le (by norm_num)
        · rw [max_eq_left h']
          exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [min_eq_right h, max_eq_right (by linarith)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
    calc dist ((tentExpand ε hε).symm w) ⟨x₀, max 0 (min y (1 - |x₀|))⟩
        ≤ |x - x₀| + |y - max 0 (min y (1 - |x₀|))| := by
          rw [dist_eq_norm]
          exact Complex.norm_le_abs_re_add_abs_im _
      _ < δ := by linarith

end MarkedSurface
