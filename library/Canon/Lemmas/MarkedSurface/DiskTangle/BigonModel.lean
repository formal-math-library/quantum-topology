/-
The second Reidemeister move of a state sum, in a chart.
-/
import Canon.Lemmas.MarkedSurface.StateSum.DiskTangle
import Canon.Lemmas.MarkedSurface.StateSum.Ring
import Canon.Lemmas.MarkedSurface.DiskTangle.Alexander
import Canon.Lemmas.MarkedSurface.DiskTangle.Tent
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.MarkedSurface.TorusDoubleLoop

/-!
# The bigon move in a chart

Two curve diagrams on a marked surface agree outside a planar chart whose image contains the
closed disc of radius `3`, free of marked points.  In the chart the first is the real axis
together with the graph of the tent function, which crosses the axis at `-1` and `1`; the second
is the real axis together with the line of height `-1`.  Every state sum takes the same value on
the two diagrams (`MarkedSurface.IsStateSum.eq_of_bigon_chart`).

The two crossings are resolved, first the one at `1`, then the one at `-1`.  All pictures are
described by the heights `upperStrand`, `lowerStrand` of two strands: the state in which both
crossings are resolved along the strands is the union of their graphs, and in the other three
states the strands are cut over `[1/2, 3/2]`, over `[-3/2, -1/2]`, or over both, and closed
by vertical segments.  A homeomorphism of the plane along the vertical lines flattens the two
strands to the real axis and the line of height `-1`; there the state with two turns is a pair of
caps and a rectangle (relation (U): `-2`), and each state with one turn becomes the pair of caps
after a push along the horizontal lines.  So the four states add up to
`N K' + (1 + 1 - 2) • N caps`.

## Main results

* `MarkedSurface.plMap`: a piecewise linear map of the line with two prescribed values.
* `MarkedSurface.exists_homeomorph_strands`, `MarkedSurface.exists_homeomorph_push`: the two
  homeomorphisms of the plane.
* `MarkedSurface.implant`: the subset with a given picture in a chart.
* `MarkedSurface.ambientIsotopic_implant_image`: a homeomorphism of the plane supported in the
  disc of radius `3` moves pictures by an ambient isotopy.
* `MarkedSurface.isResolution_implant`: the resolution of a crossing of a picture at `1`.
* `MarkedSurface.IsStateSum.eq_of_bigon_chart`: the bigon move.
-/

open Set Topology Metric

namespace MarkedSurface

/-! ### A piecewise linear map of the line -/

/-- The piecewise linear map of the line that fixes every point outside `(-2, 2)`, maps `p₁` to
`q₁` and `p₂` to `q₂`, and is affine on `[-2, p₁]`, `[p₁, p₂]` and `[p₂, 2]`. -/
noncomputable def plMap (p₁ p₂ q₁ q₂ y : ℝ) : ℝ :=
  y - max (-2) (min 2 y) - 2 + (q₁ + 2) / (p₁ + 2) * (max (-2) (min p₁ y) + 2) +
    (q₂ - q₁) / (p₂ - p₁) * (max p₁ (min p₂ y) - p₁) +
    (2 - q₂) / (2 - p₂) * (max p₂ (min 2 y) - p₂)

section plMap

variable {p₁ p₂ : ℝ}

theorem plMap_of_two_le_abs (h1 : -2 < p₁) (h12 : p₁ < p₂) (h2 : p₂ < 2) (q₁ q₂ : ℝ) {y : ℝ}
    (hy : 2 ≤ |y|) : plMap p₁ p₂ q₁ q₂ y = y := by
  unfold plMap
  rcases le_abs.1 hy with h | h
  · have c0 : max (-2) (min 2 y) = 2 := by grind
    have c1 : max (-2) (min p₁ y) = p₁ := by grind
    have c2 : max p₁ (min p₂ y) = p₂ := by grind
    have c3 : max p₂ (min 2 y) = 2 := by grind
    rw [c0, c1, c2, c3, div_mul_cancel₀ _ (by linarith : p₁ + 2 ≠ 0),
      div_mul_cancel₀ _ (by linarith : p₂ - p₁ ≠ 0), div_mul_cancel₀ _ (by linarith : 2 - p₂ ≠ 0)]
    ring
  · have c0 : max (-2) (min 2 y) = -2 := by grind
    have c1 : max (-2) (min p₁ y) = -2 := by grind
    have c2 : max p₁ (min p₂ y) = p₁ := by grind
    have c3 : max p₂ (min 2 y) = p₂ := by grind
    rw [c0, c1, c2, c3]
    ring

theorem plMap_left (h1 : -2 < p₁) (h12 : p₁ < p₂) (h2 : p₂ < 2) (q₁ q₂ : ℝ) :
    plMap p₁ p₂ q₁ q₂ p₁ = q₁ := by
  unfold plMap
  have c0 : max (-2) (min 2 p₁) = p₁ := by grind
  have c1 : max (-2) (min p₁ p₁) = p₁ := by grind
  have c2 : max p₁ (min p₂ p₁) = p₁ := by grind
  have c3 : max p₂ (min 2 p₁) = p₂ := by grind
  rw [c0, c1, c2, c3, div_mul_cancel₀ _ (by linarith : p₁ + 2 ≠ 0)]
  ring

theorem plMap_right (h1 : -2 < p₁) (h12 : p₁ < p₂) (h2 : p₂ < 2) (q₁ q₂ : ℝ) :
    plMap p₁ p₂ q₁ q₂ p₂ = q₂ := by
  unfold plMap
  have c0 : max (-2) (min 2 p₂) = p₂ := by grind
  have c1 : max (-2) (min p₁ p₂) = p₁ := by grind
  have c2 : max p₁ (min p₂ p₂) = p₂ := by grind
  have c3 : max p₂ (min 2 p₂) = p₂ := by grind
  rw [c0, c1, c2, c3, div_mul_cancel₀ _ (by linarith : p₁ + 2 ≠ 0),
    div_mul_cancel₀ _ (by linarith : p₂ - p₁ ≠ 0)]
  ring

/-- The three clamps add up. -/
private theorem clamp_add (h1 : -2 < p₁) (h12 : p₁ < p₂) (h2 : p₂ < 2) (y : ℝ) :
    max (-2) (min p₁ y) + max p₁ (min p₂ y) + max p₂ (min 2 y) =
      max (-2) (min 2 y) + p₁ + p₂ := by
  grind

theorem plMap_self (h1 : -2 < p₁) (h12 : p₁ < p₂) (h2 : p₂ < 2) (y : ℝ) :
    plMap p₁ p₂ p₁ p₂ y = y := by
  unfold plMap
  rw [div_self (by linarith), div_self (by linarith), div_self (by linarith)]
  linarith [clamp_add h1 h12 h2 y]

theorem strictMono_plMap (h1 : -2 < p₁) (h12 : p₁ < p₂) (h2 : p₂ < 2) {q₁ q₂ : ℝ}
    (hq1 : -2 < q₁) (hq12 : q₁ < q₂) (hq2 : q₂ < 2) : StrictMono (plMap p₁ p₂ q₁ q₂) := by
  intro y y' hyy'
  have hm1 : 0 < (q₁ + 2) / (p₁ + 2) := div_pos (by linarith) (by linarith)
  have hm2 : 0 < (q₂ - q₁) / (p₂ - p₁) := div_pos (by linarith) (by linarith)
  have hm3 : 0 < (2 - q₂) / (2 - p₂) := div_pos (by linarith) (by linarith)
  set m₁ := (q₁ + 2) / (p₁ + 2)
  set m₂ := (q₂ - q₁) / (p₂ - p₁)
  set m₃ := (2 - q₂) / (2 - p₂)
  obtain ⟨m, hm, hm0, hm1', hm2', hm3'⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ m ≤ m₁ ∧ m ≤ m₂ ∧ m ≤ m₃ :=
    ⟨min 1 (min m₁ (min m₂ m₃)), lt_min one_pos (lt_min hm1 (lt_min hm2 hm3)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hs := clamp_add h1 h12 h2 y
  have hs' := clamp_add h1 h12 h2 y'
  have d0 : max (-2) (min 2 y') - max (-2) (min 2 y) ≤ y' - y := by grind
  have d1 : max (-2) (min p₁ y) ≤ max (-2) (min p₁ y') :=
    max_le_max le_rfl (min_le_min le_rfl hyy'.le)
  have d2 : max p₁ (min p₂ y) ≤ max p₁ (min p₂ y') :=
    max_le_max le_rfl (min_le_min le_rfl hyy'.le)
  have d3 : max p₂ (min 2 y) ≤ max p₂ (min 2 y') :=
    max_le_max le_rfl (min_le_min le_rfl hyy'.le)
  have e0 := mul_le_mul_of_nonneg_right hm0 (sub_nonneg.2 d0)
  have e1 := mul_le_mul_of_nonneg_right hm1' (sub_nonneg.2 d1)
  have e2 := mul_le_mul_of_nonneg_right hm2' (sub_nonneg.2 d2)
  have e3 := mul_le_mul_of_nonneg_right hm3' (sub_nonneg.2 d3)
  have e4 : 0 < m * (y' - y) := mul_pos hm (sub_pos.2 hyy')
  unfold plMap
  nlinarith

theorem continuous_plMap (p₁ p₂ : ℝ) {q₁ q₂ : ℝ → ℝ} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂) :
    Continuous fun p : ℝ × ℝ => plMap p₁ p₂ (q₁ p.1) (q₂ p.1) p.2 := by
  unfold plMap
  fun_prop

end plMap

/-! ### Homeomorphisms of the plane along the vertical and the horizontal lines -/

private theorem continuous_mk {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z : ℂ => (⟨f z, g z⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

/-- The reflection of the plane in the diagonal. -/
private noncomputable def swapHomeomorph : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.im, z.re⟩
  invFun z := ⟨z.im, z.re⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_mk Complex.continuous_im Complex.continuous_re
  continuous_invFun := continuous_mk Complex.continuous_im Complex.continuous_re

/-- A continuous map of the plane that keeps imaginary parts, is strictly increasing on every
horizontal line and does not move the points whose real part is at least `r` in absolute value,
is a homeomorphism of the plane. -/
theorem exists_homeomorph_of_strictMono_re {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) (hmono : ∀ y, StrictMono (φ y)) {r : ℝ}
    (hid : ∀ y x, r ≤ |x| → φ y x = x) :
    ∃ k : ℂ ≃ₜ ℂ, ∀ z, k z = ⟨φ z.im z.re, z.im⟩ := by
  obtain ⟨k, hk⟩ := exists_homeomorph_of_strictMono_im hφ hmono hid
  refine ⟨swapHomeomorph.trans (k.trans swapHomeomorph), fun z => ?_⟩
  change swapHomeomorph (k (swapHomeomorph z)) = _
  rw [hk]
  rfl

/-- The reflection of the plane in the imaginary axis. -/
noncomputable def mirror : ℂ ≃ₜ ℂ where
  toFun z := ⟨-z.re, z.im⟩
  invFun z := ⟨-z.re, z.im⟩
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_mk Complex.continuous_re.neg Complex.continuous_im
  continuous_invFun := continuous_mk Complex.continuous_re.neg Complex.continuous_im

@[simp] theorem mirror_re (z : ℂ) : (mirror z).re = -z.re := rfl

@[simp] theorem mirror_im (z : ℂ) : (mirror z).im = z.im := rfl

@[simp] theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z := mirror.left_inv z

@[simp] theorem norm_mirror (z : ℂ) : ‖mirror z‖ = ‖z‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, mirror_re, mirror_im, neg_sq]

/-! ### The two strands -/

/-- The height of the upper strand of the bigon picture after both crossings are resolved along
the strands: the real axis outside `[-3/2, 3/2]`, the tent over `[-1/2, 1/2]`, and the sides of
the two resolution squares in between. -/
noncomputable def upperStrand (x : ℝ) : ℝ := max 0 (max (1 - |x|) ((3 / 2 - |x|) / 2))

/-- The height of the lower strand: the graph of the tent function outside `[-3/2, 3/2]`, the
real axis over `[-1/2, 1/2]`, and the sides of the two resolution squares in between. -/
noncomputable def lowerStrand (x : ℝ) : ℝ :=
  max (-1) (min 0 (min ((1 / 2 - |x|) / 2) (1 - |x|)))

theorem continuous_upperStrand : Continuous upperStrand := by
  unfold upperStrand
  fun_prop

theorem continuous_lowerStrand : Continuous lowerStrand := by
  unfold lowerStrand
  fun_prop

@[simp] theorem upperStrand_neg (x : ℝ) : upperStrand (-x) = upperStrand x := by
  unfold upperStrand
  rw [abs_neg]

@[simp] theorem lowerStrand_neg (x : ℝ) : lowerStrand (-x) = lowerStrand x := by
  unfold lowerStrand
  rw [abs_neg]

theorem lowerStrand_lt_upperStrand (x : ℝ) : lowerStrand x < upperStrand x := by
  unfold lowerStrand upperStrand
  grind

theorem neg_one_le_lowerStrand (x : ℝ) : -1 ≤ lowerStrand x := le_max_left _ _

theorem upperStrand_le_one (x : ℝ) : upperStrand x ≤ 1 := by
  unfold upperStrand
  grind

theorem upperStrand_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) : upperStrand x = 0 := by
  unfold upperStrand
  grind

theorem lowerStrand_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) : lowerStrand x = -1 := by
  unfold lowerStrand
  grind

/-- **The straightening of the two strands.**  A homeomorphism of the plane that keeps real
parts, does not move the points outside the square `|re z| < 2`, `|im z| < 2`, is increasing on
the vertical lines, and maps the real axis onto the upper strand and the line of height `-1`
onto the lower strand. -/
theorem exists_homeomorph_strands :
    ∃ k : ℂ ≃ₜ ℂ, (∀ z, (k z).re = z.re) ∧ (∀ z, 2 ≤ |z.re| ∨ 2 ≤ |z.im| → k z = z) ∧
      (∀ z, (k z).im = upperStrand z.re ↔ z.im = 0) ∧
      (∀ z, (k z).im = lowerStrand z.re ↔ z.im = -1) ∧
      (∀ z, (k z).im ≤ upperStrand z.re ↔ z.im ≤ 0) ∧
      ∀ z, lowerStrand z.re ≤ (k z).im ↔ -1 ≤ z.im := by
  have h1 : (-2 : ℝ) < -1 := by norm_num
  have h12 : (-1 : ℝ) < 0 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hmono : ∀ x, StrictMono (plMap (-1) 0 (lowerStrand x) (upperStrand x)) := fun x =>
    strictMono_plMap h1 h12 h2 (by linarith [neg_one_le_lowerStrand x])
      (lowerStrand_lt_upperStrand x) (by linarith [upperStrand_le_one x])
  obtain ⟨k, hk⟩ := exists_homeomorph_of_strictMono_im
    (φ := fun x y => plMap (-1) 0 (lowerStrand x) (upperStrand x) y) (r := 2)
    (continuous_plMap (-1) 0 continuous_lowerStrand continuous_upperStrand) hmono
    (fun x y hy => plMap_of_two_le_abs h1 h12 h2 _ _ hy)
  have hu : ∀ x, plMap (-1) 0 (lowerStrand x) (upperStrand x) 0 = upperStrand x := fun x =>
    plMap_right h1 h12 h2 _ _
  have hl : ∀ x, plMap (-1) 0 (lowerStrand x) (upperStrand x) (-1) = lowerStrand x := fun x =>
    plMap_left h1 h12 h2 _ _
  refine ⟨k, fun z => by rw [hk], fun z hz => ?_, fun z => ?_, fun z => ?_, fun z => ?_,
    fun z => ?_⟩
  · rw [hk]
    rcases hz with hz | hz
    · refine Complex.ext rfl ?_
      change plMap (-1) 0 (lowerStrand z.re) (upperStrand z.re) z.im = z.im
      rw [lowerStrand_of_two_le_abs hz, upperStrand_of_two_le_abs hz, plMap_self h1 h12 h2]
    · exact Complex.ext rfl (plMap_of_two_le_abs h1 h12 h2 _ _ hz)
  · rw [hk]
    change plMap (-1) 0 (lowerStrand z.re) (upperStrand z.re) z.im = upperStrand z.re ↔ z.im = 0
    exact ⟨fun h => (hmono z.re).injective (h.trans (hu z.re).symm), fun h => by rw [h, hu]⟩
  · rw [hk]
    change plMap (-1) 0 (lowerStrand z.re) (upperStrand z.re) z.im = lowerStrand z.re ↔ z.im = -1
    exact ⟨fun h => (hmono z.re).injective (h.trans (hl z.re).symm), fun h => by rw [h, hl]⟩
  · rw [hk]
    change plMap (-1) 0 (lowerStrand z.re) (upperStrand z.re) z.im ≤ upperStrand z.re ↔ z.im ≤ 0
    have h := (hmono z.re).le_iff_le (a := z.im) (b := 0)
    rwa [hu] at h
  · rw [hk]
    change lowerStrand z.re ≤ plMap (-1) 0 (lowerStrand z.re) (upperStrand z.re) z.im ↔ -1 ≤ z.im
    have h := (hmono z.re).le_iff_le (a := -1) (b := z.im)
    rwa [hl] at h

/-- The profile of the push: `1` on `[-1, 1]`, `0` outside `(-2, 2)`. -/
private noncomputable def pushBump (y : ℝ) : ℝ := max 0 (min 1 (2 - |y|))

/-- **The push of a cap.**  A homeomorphism of the plane that keeps imaginary parts, does not
move the points outside the square `|re z| < 2`, `|im z| < 2` nor the points with `1 ≤ re z`,
is increasing on the horizontal lines, and on the strip `-1 ≤ im z ≤ 0` maps the vertical line
`re z = 1/2` onto the vertical line `re z = -3/2`. -/
theorem exists_homeomorph_push :
    ∃ k : ℂ ≃ₜ ℂ, (∀ z, (k z).im = z.im) ∧ (∀ z, 2 ≤ |z.re| ∨ 2 ≤ |z.im| → k z = z) ∧
      (∀ z, 1 ≤ z.re → k z = z) ∧ (∀ z, z.re < 1 → (k z).re < 1) ∧
      (∀ z, -1 ≤ z.im → z.im ≤ 0 → ((k z).re ≤ -3 / 2 ↔ z.re ≤ 1 / 2)) ∧
      ∀ z, -1 ≤ z.im → z.im ≤ 0 → ((k z).re = -3 / 2 ↔ z.re = 1 / 2) := by
  have h1 : (-2 : ℝ) < 1 / 2 := by norm_num
  have h12 : (1 / 2 : ℝ) < 1 := by norm_num
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hb0 : ∀ y, 0 ≤ pushBump y := fun y => le_max_left _ _
  have hb1 : ∀ y, pushBump y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
  have hbc : Continuous pushBump := by
    unfold pushBump
    fun_prop
  have hmono : ∀ y, StrictMono (plMap (1 / 2) 1 (1 / 2 - 2 * pushBump y) 1) := fun y =>
    strictMono_plMap h1 h12 h2 (by linarith [hb1 y]) (by linarith [hb0 y]) (by norm_num)
  obtain ⟨k, hk⟩ := exists_homeomorph_of_strictMono_re
    (φ := fun y x => plMap (1 / 2) 1 (1 / 2 - 2 * pushBump y) 1 x) (r := 2)
    (continuous_plMap (1 / 2) 1 (continuous_const.sub (continuous_const.mul hbc))
      continuous_const) hmono
    (fun y x hx => plMap_of_two_le_abs h1 h12 h2 _ _ hx)
  have hr : ∀ y, plMap (1 / 2) 1 (1 / 2 - 2 * pushBump y) 1 1 = 1 := fun y =>
    plMap_right h1 h12 h2 _ _
  have hl : ∀ y, -1 ≤ y → y ≤ 0 → plMap (1 / 2) 1 (1 / 2 - 2 * pushBump y) 1 (1 / 2) = -3 / 2 := by
    intro y hy1 hy0
    rw [plMap_left h1 h12 h2]
    have : pushBump y = 1 := by
      unfold pushBump
      grind
    rw [this]
    norm_num
  have hfix : ∀ y x, 1 ≤ x → plMap (1 / 2) 1 (1 / 2 - 2 * pushBump y) 1 x = x := by
    intro y x hx
    unfold plMap
    have c0 : max (-2) (min 2 x) = min 2 x := by grind
    have c1 : max (-2) (min (1 / 2) x) = 1 / 2 := by grind
    have c2 : max (1 / 2) (min 1 x) = 1 := by grind
    have c3 : max 1 (min 2 x) = min 2 x := by grind
    rw [c0, c1, c2, c3]
    norm_num
  refine ⟨k, fun z => by rw [hk], fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz1 hz0 => ?_, fun z hz1 hz0 => ?_⟩
  · rw [hk]
    rcases hz with hz | hz
    · exact Complex.ext (plMap_of_two_le_abs h1 h12 h2 _ _ hz) rfl
    · refine Complex.ext ?_ rfl
      change plMap (1 / 2) 1 (1 / 2 - 2 * pushBump z.im) 1 z.re = z.re
      have : pushBump z.im = 0 := by
        unfold pushBump
        grind
      rw [this]
      norm_num
      exact plMap_self h1 h12 h2 _
  · rw [hk]
    exact Complex.ext (hfix _ _ hz) rfl
  · rw [hk]
    change plMap (1 / 2) 1 (1 / 2 - 2 * pushBump z.im) 1 z.re < 1
    have h := hmono z.im hz
    rwa [hr] at h
  · rw [hk]
    change plMap (1 / 2) 1 (1 / 2 - 2 * pushBump z.im) 1 z.re ≤ -3 / 2 ↔ z.re ≤ 1 / 2
    have h := (hmono z.im).le_iff_le (a := z.re) (b := 1 / 2)
    rwa [hl z.im hz1 hz0] at h
  · rw [hk]
    change plMap (1 / 2) 1 (1 / 2 - 2 * pushBump z.im) 1 z.re = -3 / 2 ↔ z.re = 1 / 2
    exact ⟨fun h => (hmono z.im).injective (h.trans (hl z.im hz1 hz0).symm),
      fun h => by rw [h, hl z.im hz1 hz0]⟩

section strandValues

variable {x : ℝ}

private theorem upperStrand_of_le (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : upperStrand x = 1 - x := by
  unfold upperStrand
  rw [abs_of_nonneg h0]
  grind

private theorem upperStrand_of_mid (h0 : 1 / 2 ≤ x) (h : x ≤ 3 / 2) :
    upperStrand x = (3 / 2 - x) / 2 := by
  unfold upperStrand
  rw [abs_of_nonneg (by linarith)]
  grind

private theorem upperStrand_of_ge (h0 : 3 / 2 ≤ x) : upperStrand x = 0 := by
  unfold upperStrand
  rw [abs_of_nonneg (by linarith)]
  grind

private theorem lowerStrand_of_le (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : lowerStrand x = 0 := by
  unfold lowerStrand
  rw [abs_of_nonneg h0]
  grind

private theorem lowerStrand_of_mid (h0 : 1 / 2 ≤ x) (h : x ≤ 3 / 2) :
    lowerStrand x = (1 / 2 - x) / 2 := by
  unfold lowerStrand
  rw [abs_of_nonneg (by linarith)]
  grind

private theorem lowerStrand_of_ge (h0 : 3 / 2 ≤ x) (h : x ≤ 2) : lowerStrand x = 1 - x := by
  unfold lowerStrand
  rw [abs_of_nonneg (by linarith)]
  grind

private theorem lowerStrand_of_two_le (h0 : 2 ≤ x) : lowerStrand x = -1 := by
  unfold lowerStrand
  rw [abs_of_nonneg (by linarith)]
  grind

private theorem tent_of_le_two (h0 : 0 ≤ x) (h : x ≤ 2) : tent x = 1 - x := by
  unfold tent
  rw [abs_of_nonneg h0]
  grind

private theorem tent_of_two_le (h0 : 2 ≤ x) : tent x = -1 := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  grind

end strandValues

/-! ### The pictures at the crossing `1` -/

section crossing

variable {x y : ℝ}

private theorem zero_le_mul_chart_iff :
    0 ≤ 1 * (2 * (x - 1 + y) * (2 * y)) ↔ 0 ≤ x - 1 + y ∧ 0 ≤ y ∨ x - 1 + y ≤ 0 ∧ y ≤ 0 := by
  rw [one_mul, mul_nonneg_iff]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

private theorem zero_le_neg_mul_chart_iff :
    0 ≤ -1 * (2 * (x - 1 + y) * (2 * y)) ↔ 0 ≤ x - 1 + y ∧ y ≤ 0 ∨ x - 1 + y ≤ 0 ∧ 0 ≤ y := by
  rw [neg_one_mul, neg_nonneg, mul_nonpos_iff]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- Inside the square of the chart, real parts lie in `(0, 2)`. -/
private theorem pos_of_mem_square (h : |2 * (x - 1 + y)| + |2 * y| < 2) : 0 < x ∧ x < 2 := by
  grind

/-- In the square the real axis with the graph of the tent is the cross of the chart. -/
private theorem crossed_iff (h : |2 * (x - 1 + y)| + |2 * y| < 2) :
    y = 0 ∨ y = tent x ↔ 2 * (x - 1 + y) = 0 ∨ 2 * y = 0 := by
  obtain ⟨h0, h2⟩ := pos_of_mem_square h
  rw [tent_of_le_two h0.le h2.le]
  grind

/-- In the square the two strands are the smoothing of the cross along the strands. -/
private theorem through_iff (h : |2 * (x - 1 + y)| + |2 * y| < 2) :
    y = upperStrand x ∨ y = lowerStrand x ↔
      1 ≤ |2 * (x - 1 + y)| + |2 * y| ∧ (2 * (x - 1 + y) = 0 ∨ 2 * y = 0) ∨
        |2 * (x - 1 + y)| + |2 * y| = 1 ∧ 0 ≤ 1 * (2 * (x - 1 + y) * (2 * y)) := by
  obtain ⟨h0, h2⟩ := pos_of_mem_square h
  rw [zero_le_mul_chart_iff]
  rcases le_total x (1 / 2) with h1 | h1
  · rw [upperStrand_of_le h0.le h1, lowerStrand_of_le h0.le h1]
    grind
  rcases le_total x (3 / 2) with h3 | h3
  · rw [upperStrand_of_mid h1 h3, lowerStrand_of_mid h1 h3]
    grind
  · rw [upperStrand_of_ge h3, lowerStrand_of_ge h3 h2.le]
    grind

/-- In the square the two strands, cut over `(1/2, 3/2)` and closed by the two vertical segments,
are the other smoothing of the cross. -/
private theorem turn_iff (h : |2 * (x - 1 + y)| + |2 * y| < 2) :
    (x ≤ 1 / 2 ∨ 3 / 2 ≤ x) ∧ (y = upperStrand x ∨ y = lowerStrand x) ∨
        (x = 1 / 2 ∨ x = 3 / 2) ∧ lowerStrand x ≤ y ∧ y ≤ upperStrand x ↔
      1 ≤ |2 * (x - 1 + y)| + |2 * y| ∧ (2 * (x - 1 + y) = 0 ∨ 2 * y = 0) ∨
        |2 * (x - 1 + y)| + |2 * y| = 1 ∧ 0 ≤ -1 * (2 * (x - 1 + y) * (2 * y)) := by
  obtain ⟨h0, h2⟩ := pos_of_mem_square h
  rw [zero_le_neg_mul_chart_iff]
  rcases le_total x (1 / 2) with h1 | h1
  · rw [upperStrand_of_le h0.le h1, lowerStrand_of_le h0.le h1]
    grind
  rcases le_total x (3 / 2) with h3 | h3
  · rw [upperStrand_of_mid h1 h3, lowerStrand_of_mid h1 h3]
    grind
  · rw [upperStrand_of_ge h3, lowerStrand_of_ge h3 h2.le]
    grind

/-- Outside the square, on the right half-plane, the two strands are the real axis with the graph
of the tent. -/
private theorem through_iff_crossed (h0 : 0 ≤ x) (h : ¬ |2 * (x - 1 + y)| + |2 * y| < 2) :
    y = upperStrand x ∨ y = lowerStrand x ↔ y = 0 ∨ y = tent x := by
  rcases le_total x (1 / 2) with h1 | h1
  · rw [upperStrand_of_le h0 h1, lowerStrand_of_le h0 h1, tent_of_le_two h0 (by linarith)]
    grind
  rcases le_total x (3 / 2) with h3 | h3
  · rw [upperStrand_of_mid h1 h3, lowerStrand_of_mid h1 h3, tent_of_le_two h0 (by linarith)]
    grind
  rcases le_total x 2 with h2 | h2
  · rw [upperStrand_of_ge h3, lowerStrand_of_ge h3 h2, tent_of_le_two h0 h2]
  · rw [upperStrand_of_ge h3, lowerStrand_of_two_le h2, tent_of_two_le h2]

/-- Outside the square, on the right half-plane, the two cut strands are the real axis with the
graph of the tent. -/
private theorem turn_iff_crossed (h0 : 0 ≤ x) (h : ¬ |2 * (x - 1 + y)| + |2 * y| < 2) :
    (x ≤ 1 / 2 ∨ 3 / 2 ≤ x) ∧ (y = upperStrand x ∨ y = lowerStrand x) ∨
        (x = 1 / 2 ∨ x = 3 / 2) ∧ lowerStrand x ≤ y ∧ y ≤ upperStrand x ↔
      y = 0 ∨ y = tent x := by
  rcases le_total x (1 / 2) with h1 | h1
  · rw [upperStrand_of_le h0 h1, lowerStrand_of_le h0 h1, tent_of_le_two h0 (by linarith)]
    grind
  rcases le_total x (3 / 2) with h3 | h3
  · rw [upperStrand_of_mid h1 h3, lowerStrand_of_mid h1 h3, tent_of_le_two h0 (by linarith)]
    grind
  rcases le_total x 2 with h2 | h2
  · rw [upperStrand_of_ge h3, lowerStrand_of_ge h3 h2, tent_of_le_two h0 h2]
    grind
  · rw [upperStrand_of_ge h3, lowerStrand_of_two_le h2, tent_of_two_le h2]
    grind

end crossing

/-! ### Pictures in a chart -/

section implant

variable {S : Type*} [TopologicalSpace S]

/-- The subset of `S` that agrees with `K` outside the source of the planar chart `e` and whose
part in the source is the set of the points that `e` maps into `P`: the set with the picture `P`
in the chart. -/
def implant (e : OpenPartialHomeomorph S ℂ) (K : Set S) (P : Set ℂ) : Set S :=
  {x | x ∉ e.source ∧ x ∈ K ∨ x ∈ e.source ∧ e x ∈ P}

theorem mem_implant_iff_of_mem {e : OpenPartialHomeomorph S ℂ} {K : Set S} {P : Set ℂ} {x : S}
    (hx : x ∈ e.source) : x ∈ implant e K P ↔ e x ∈ P := by
  simp [implant, hx]

theorem mem_implant_iff_of_notMem {e : OpenPartialHomeomorph S ℂ} {K : Set S} {P : Set ℂ}
    {x : S} (hx : x ∉ e.source) : x ∈ implant e K P ↔ x ∈ K := by
  simp [implant, hx]

/-- A set that agrees with `K` outside the chart and has the picture `P` in the chart is the
set with the picture `P`. -/
theorem eq_implant {e : OpenPartialHomeomorph S ℂ} {K K' : Set S} {P : Set ℂ}
    (hout : K' \ e.source = K \ e.source) (h : e '' (K' ∩ e.source) = P ∩ e.target) :
    K' = implant e K P := by
  ext x
  by_cases hx : x ∈ e.source
  · rw [mem_implant_iff_of_mem hx]
    exact (image_inter_source_eq_iff e).1 h x hx
  · rw [mem_implant_iff_of_notMem hx]
    have h1 := Set.ext_iff.1 hout x
    simpa [hx] using h1

/-- The picture in the chart followed by a homeomorphism of the plane. -/
theorem implant_transHomeomorph (e : OpenPartialHomeomorph S ℂ) (g : ℂ ≃ₜ ℂ) (K : Set S)
    (P : Set ℂ) : implant (e.transHomeomorph g) K P = implant e K (g ⁻¹' P) :=
  rfl

private theorem image_eq_of_forall {g : ℂ ≃ₜ ℂ} {P Q : Set ℂ} (h : ∀ z, g z ∈ Q ↔ z ∈ P) :
    g '' P = Q := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h z).2 hz
  · intro hw
    exact ⟨g.symm w, (h _).1 (by rwa [g.apply_symm_apply]), g.apply_symm_apply w⟩

private theorem two_le_abs_of_three_le_norm {z : ℂ} (hz : 3 ≤ ‖z‖) :
    2 ≤ |z.re| ∨ 2 ≤ |z.im| := by
  by_contra h
  push Not at h
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h2 := abs_lt.1 h.1
  have h3 := abs_lt.1 h.2
  nlinarith

/-- **Moving a picture.**  Let the image of the planar chart `e` contain the closed disc of
radius `3`, on which no marked point lies, and let `g` be a homeomorphism of the plane that does
not move the points outside the open disc of radius `3`.  Then the set with the picture `P` in
the chart is ambient isotopic to the set with the picture `g '' P`. -/
theorem ambientIsotopic_implant_image [T2Space S] {M : Set S} (e : OpenPartialHomeomorph S ℂ)
    (he : closedBall (0 : ℂ) 3 ⊆ e.target) (hM : ∀ x ∈ e.source ∩ M, 3 < ‖e x‖) (g : ℂ ≃ₜ ℂ)
    (hg : ∀ z, 3 ≤ ‖z‖ → g z = z) (K : Set S) (P : Set ℂ) :
    AmbientIsotopic M (implant e K P) (implant e K (g '' P)) := by
  classical
  have hgs : ∀ z, 3 ≤ ‖z‖ → g.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hg z hz]
  have hnot : ∀ z : ℂ, z ∉ closedBall (0 : ℂ) 3 → 3 ≤ ‖z‖ := fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact hz.le
  have hgC : ∀ z ∈ closedBall (0 : ℂ) 3, g z ∈ closedBall (0 : ℂ) 3 := by
    intro z hz
    by_contra h
    have h1 := hgs (g z) (hnot _ h)
    rw [g.symm_apply_apply] at h1
    exact h (h1 ▸ hz)
  have hgsC : ∀ z ∈ closedBall (0 : ℂ) 3, g.symm z ∈ closedBall (0 : ℂ) 3 := by
    intro z hz
    by_contra h
    have h1 := hg (g.symm z) (hnot _ h)
    rw [g.apply_symm_apply] at h1
    exact h (h1 ▸ hz)
  have hgt : ∀ z ∈ e.target, g z ∈ e.target := fun z hz => by
    by_cases h : z ∈ closedBall (0 : ℂ) 3
    · exact he (hgC z h)
    · rwa [hg z (hnot z h)]
  have hgst : ∀ z ∈ e.target, g.symm z ∈ e.target := fun z hz => by
    by_cases h : z ∈ closedBall (0 : ℂ) 3
    · exact he (hgsC z h)
    · rwa [hgs z (hnot z h)]
  have hc := continuous_implant_of_chart e (isCompact_closedBall 0 3) he (fun _ : Unit => g)
    (g.continuous.comp continuous_snd) (fun _ z hz => hg z (hnot z hz)) (fun _ => hgC)
  have hc' := continuous_implant_of_chart e (isCompact_closedBall 0 3) he
    (fun _ : Unit => g.symm) (g.symm.continuous.comp continuous_snd)
    (fun _ z hz => hgs z (hnot z hz)) (fun _ => hgsC)
  let h : S ≃ₜ S :=
    { toFun := fun x => if x ∈ e.source then e.symm (g (e x)) else x
      invFun := fun x => if x ∈ e.source then e.symm (g.symm (e x)) else x
      left_inv := fun x => by
        by_cases hx : x ∈ e.source
        · have h1 : g (e x) ∈ e.target := hgt _ (e.map_source hx)
          simp only [if_pos hx, if_pos (e.map_target h1), e.right_inv h1, g.symm_apply_apply,
            e.left_inv hx]
        · simp only [if_neg hx]
      right_inv := fun x => by
        by_cases hx : x ∈ e.source
        · have h1 : g.symm (e x) ∈ e.target := hgst _ (e.map_source hx)
          simp only [if_pos hx, if_pos (e.map_target h1), e.right_inv h1, g.apply_symm_apply,
            e.left_inv hx]
        · simp only [if_neg hx]
      continuous_toFun := hc.comp (Continuous.prodMk_right ())
      continuous_invFun := hc'.comp (Continuous.prodMk_right ()) }
  have hh : ∀ x, h x = if x ∈ e.source then e.symm (g (e x)) else x := fun _ => rfl
  have hhs : ∀ x, h.symm x = if x ∈ e.source then e.symm (g.symm (e x)) else x := fun _ => rfl
  -- the disc of radius `3` in the chart
  have h3 : ∀ z ∈ closedBall (0 : ℂ) 1, (3 : ℂ) * z ∈ e.target := fun z hz => by
    refine he ?_
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hD : IsDisk ((fun z : ℂ => e.symm (3 * z)) '' closedBall 0 1)
      ((fun z : ℂ => e.symm (3 * z)) '' sphere 0 1) := by
    refine isDisk_closedBall.image_of_injOn ?_ ?_
    · exact e.continuousOn_symm.comp (continuous_const.mul continuous_id).continuousOn h3
    · intro z hz w hw hzw
      exact mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
        (e.symm.injOn (h3 z hz) (h3 w hw) hzw)
  have hDC : (fun z : ℂ => e.symm (3 * z)) '' closedBall 0 1 \
      (fun z : ℂ => e.symm (3 * z)) '' sphere 0 1 = e.source ∩ e ⁻¹' ball 0 3 := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      have hlt : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h =>
        hx ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
      refine ⟨e.map_target (h3 z hz), ?_⟩
      rw [mem_preimage, e.right_inv (h3 z hz), mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith
    · rintro ⟨hx, hx3⟩
      rw [mem_preimage, mem_ball_zero_iff] at hx3
      refine ⟨⟨e x / 3, ?_, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
        linarith
      · change e.symm (3 * (e x / 3)) = x
        rw [mul_div_cancel₀ _ (by norm_num : (3 : ℂ) ≠ 0), e.left_inv hx]
      · rintro ⟨w, hw, hwx⟩
        have hw' : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
        have h4 : e x = 3 * w := by
          rw [← hwx]
          exact e.right_inv (h3 w hw')
        rw [h4, norm_mul, Complex.norm_ofNat, mem_sphere_zero_iff_norm.1 hw] at hx3
        linarith
  have hfix : ∀ x, x ∉ (fun z : ℂ => e.symm (3 * z)) '' closedBall 0 1 \
      (fun z : ℂ => e.symm (3 * z)) '' sphere 0 1 → h x = x := by
    intro x hx
    rw [hDC] at hx
    rw [hh]
    by_cases hxs : x ∈ e.source
    · have h4 : 3 ≤ ‖e x‖ := by
        by_contra h4
        exact hx ⟨hxs, by rw [mem_preimage, mem_ball_zero_iff]; exact not_le.1 h4⟩
      rw [if_pos hxs, hg _ h4, e.left_inv hxs]
    · rw [if_neg hxs]
  have hDM : (fun z : ℂ => e.symm (3 * z)) '' closedBall 0 1 ∩ M ⊆
      (fun z : ℂ => e.symm (3 * z)) '' sphere 0 1 := by
    rintro x ⟨⟨z, hz, rfl⟩, hxM⟩
    exfalso
    have h4 := hM _ ⟨e.map_target (h3 z hz), hxM⟩
    rw [e.right_inv (h3 z hz), norm_mul, Complex.norm_ofNat] at h4
    have := mem_closedBall_zero_iff.1 hz
    linarith
  have key := hD.ambientIsotopic_image (by rw [hDC]; exact e.isOpen_inter_preimage isOpen_ball)
    hDM h hfix (implant e K P)
  have himg : h '' implant e K P = implant e K (g '' P) := by
    ext y
    have h5 : y ∈ h '' implant e K P ↔ h.symm y ∈ implant e K P :=
      ⟨by rintro ⟨x, hx, rfl⟩; rwa [h.symm_apply_apply], fun hy => ⟨_, hy, h.apply_symm_apply y⟩⟩
    rw [h5, hhs]
    by_cases hy : y ∈ e.source
    · have h1 : g.symm (e y) ∈ e.target := hgst _ (e.map_source hy)
      rw [if_pos hy, mem_implant_iff_of_mem (e.map_target h1), e.right_inv h1,
        mem_implant_iff_of_mem hy]
      constructor
      · intro h2
        exact ⟨_, h2, g.apply_symm_apply _⟩
      · rintro ⟨w, hw, hwy⟩
        rwa [← hwy, g.symm_apply_apply]
    · rw [if_neg hy, mem_implant_iff_of_notMem hy, mem_implant_iff_of_notMem hy]
  rwa [himg] at key

/-! ### The resolution of a crossing of a picture -/

/-- The affine chart of the plane at the crossing `1` of the real axis with the tent: it maps
`1` to `0`, the real axis onto the real axis and the line `im z = 1 - re z` onto the imaginary
axis. -/
noncomputable def crossingChart : ℂ ≃ₜ ℂ where
  toFun z := ⟨2 * (z.re - 1 + z.im), 2 * z.im⟩
  invFun w := ⟨1 + w.re / 2 - w.im / 2, w.im / 2⟩
  left_inv z := by
    apply Complex.ext
    · change 1 + 2 * (z.re - 1 + z.im) / 2 - 2 * z.im / 2 = z.re
      ring
    · change 2 * z.im / 2 = z.im
      ring
  right_inv w := by
    apply Complex.ext
    · change 2 * (1 + w.re / 2 - w.im / 2 - 1 + w.im / 2) = w.re
      ring
    · change 2 * (w.im / 2) = w.im
      ring
  continuous_toFun := continuous_mk (by fun_prop) (by fun_prop)
  continuous_invFun := continuous_mk (by fun_prop) (by fun_prop)

/-- The open square around the crossing `1` in which the crossing is resolved: the preimage
under `crossingChart` of the square `|re w| + |im w| < 2`. -/
def crossingSquare : Set ℂ := {z | |2 * (z.re - 1 + z.im)| + |2 * z.im| < 2}

theorem isOpen_crossingSquare : IsOpen crossingSquare :=
  isOpen_lt (by fun_prop) continuous_const

theorem crossingSquare_subset_closedBall : crossingSquare ⊆ closedBall (0 : ℂ) 3 := by
  intro z hz
  have h1 : |z.re| + |z.im| ≤ 3 := by
    have hz' : |2 * (z.re - 1 + z.im)| + |2 * z.im| < 2 := hz
    grind
  rw [mem_closedBall_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans h1

/-- **Resolving a crossing of a picture.**  Let the image of the planar chart `e` contain the
closed disc of radius `3`, on which no marked point lies.  If the picture `P` is, in the open
square around `1`, the cross of the affine chart `crossingChart`, and the pictures `P₁`, `P₂` are
there the two smoothings of the cross and agree with `P` outside the square, then the sets with
the pictures `P₁`, `P₂` are the two resolutions of the set with the picture `P` at the point of
the chart over `1`. -/
theorem isResolution_implant {M : Set S} (e : OpenPartialHomeomorph S ℂ)
    (he : closedBall (0 : ℂ) 3 ⊆ e.target) (hM : ∀ x ∈ e.source ∩ M, 3 < ‖e x‖) (K : Set S)
    {P P₁ P₂ : Set ℂ} (hP : ∀ z ∈ crossingSquare, (z ∈ P ↔ crossingChart z ∈ cross))
    (hP₁ : ∀ z ∈ crossingSquare, (z ∈ P₁ ↔ crossingChart z ∈ smoothing 1))
    (hP₂ : ∀ z ∈ crossingSquare, (z ∈ P₂ ↔ crossingChart z ∈ smoothing (-1)))
    (h₁ : ∀ z, z ∉ crossingSquare → (z ∈ P₁ ↔ z ∈ P))
    (h₂ : ∀ z, z ∉ crossingSquare → (z ∈ P₂ ↔ z ∈ P)) :
    IsResolution M (implant e K P) (e.symm 1) (implant e K P₁) (implant e K P₂) := by
  have hsq : ∀ z ∈ crossingSquare, z ∈ e.target := fun z hz =>
    he (crossingSquare_subset_closedBall hz)
  have h1sq : (1 : ℂ) ∈ crossingSquare := by
    change |2 * ((1 : ℂ).re - 1 + (1 : ℂ).im)| + |2 * (1 : ℂ).im| < 2
    norm_num
  let e₁ : OpenPartialHomeomorph S ℂ := (e.transHomeomorph crossingChart).restrOpen
    (e.source ∩ e ⁻¹' crossingSquare) (e.isOpen_inter_preimage isOpen_crossingSquare)
  have hsrc : ∀ x, x ∈ e₁.source ↔ x ∈ e.source ∧ e x ∈ crossingSquare := fun x =>
    ⟨fun hx => hx.2, fun hx => ⟨hx.1, hx⟩⟩
  have hval : ∀ x, e₁ x = crossingChart (e x) := fun _ => rfl
  have hout : ∀ {Q : Set ℂ}, (∀ z, z ∉ crossingSquare → (z ∈ Q ↔ z ∈ P)) →
      implant e K Q \ e₁.source = implant e K P \ e₁.source := by
    intro Q hQ
    ext x
    simp only [mem_sdiff, hsrc]
    refine and_congr_left fun hx => ?_
    by_cases hxs : x ∈ e.source
    · rw [mem_implant_iff_of_mem hxs, mem_implant_iff_of_mem hxs]
      exact hQ _ fun h => hx ⟨hxs, h⟩
    · rw [mem_implant_iff_of_notMem hxs, mem_implant_iff_of_notMem hxs]
  refine ⟨e₁, (hsrc _).2 ⟨e.map_target (hsq 1 h1sq), ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, hout h₁,
    hout h₂⟩
  · rw [e.right_inv (hsq 1 h1sq)]
    exact h1sq
  · rw [hval, e.right_inv (hsq 1 h1sq)]
    apply Complex.ext
    · change 2 * ((1 : ℂ).re - 1 + (1 : ℂ).im) = (0 : ℂ).re
      norm_num
    · change 2 * (1 : ℂ).im = (0 : ℂ).im
      norm_num
  · intro w hw
    have hw' : |w.re| + |w.im| ≤ 1 := hw
    have h2 : crossingChart.symm w ∈ crossingSquare := by
      change |(crossingChart (crossingChart.symm w)).re| +
        |(crossingChart (crossingChart.symm w)).im| < 2
      rw [crossingChart.apply_symm_apply]
      linarith
    have h3 : e.symm (crossingChart.symm w) ∈ e₁.source :=
      (hsrc _).2 ⟨e.map_target (hsq _ h2), by rwa [e.right_inv (hsq _ h2)]⟩
    have h4 := e₁.map_source h3
    rwa [hval, e.right_inv (hsq _ h2), crossingChart.apply_symm_apply] at h4
  · rintro x ⟨hx, hxM⟩
    exfalso
    have h2 := hM x ⟨((hsrc x).1 hx).1, hxM⟩
    have h3 := mem_closedBall_zero_iff.1 (crossingSquare_subset_closedBall ((hsrc x).1 hx).2)
    linarith
  · refine (image_inter_source_eq_iff e₁).2 fun x hx => ?_
    rw [mem_implant_iff_of_mem ((hsrc x).1 hx).1, hval]
    exact hP _ ((hsrc x).1 hx).2
  · refine (image_inter_source_eq_iff e₁).2 fun x hx => ?_
    rw [mem_implant_iff_of_mem ((hsrc x).1 hx).1, hval]
    exact hP₁ _ ((hsrc x).1 hx).2
  · refine (image_inter_source_eq_iff e₁).2 fun x hx => ?_
    rw [mem_implant_iff_of_mem ((hsrc x).1 hx).1, hval]
    exact hP₂ _ ((hsrc x).1 hx).2

end implant

/-! ### The pictures of the bigon and of its states -/

/-- The graphs of `g₁` and `g₂` over the set `s`, together with the vertical segments between
the two graphs over the points of `E`. -/
def strands (s E : Set ℝ) (g₁ g₂ : ℝ → ℝ) : Set ℂ :=
  {z | z.re ∈ s ∧ (z.im = g₁ z.re ∨ z.im = g₂ z.re) ∨
    z.re ∈ E ∧ g₂ z.re ≤ z.im ∧ z.im ≤ g₁ z.re}

/-- The picture that is `R` on the right half-plane and the mirror image of `L` on the left
half-plane. -/
def halves (L R : Set ℂ) : Set ℂ :=
  {z | z.re ≤ 0 ∧ mirror z ∈ L ∨ 0 ≤ z.re ∧ z ∈ R}

/-- The real axis together with the graph of the tent function. -/
def crossedHalf : Set ℂ := {z | z.im = 0 ∨ z.im = tent z.re}

theorem mirror_preimage_halves (L R : Set ℂ) : mirror ⁻¹' halves L R = halves R L := by
  ext z
  simp only [mem_preimage, halves, mem_ofPred_eq, mirror_re, mirror_mirror, neg_nonpos,
    neg_nonneg]
  exact or_comm

theorem mem_halves_iff_of_pos {L R : Set ℂ} {z : ℂ} (hz : 0 < z.re) :
    z ∈ halves L R ↔ z ∈ R := by
  simp [halves, hz.le, not_le.2 hz]

/-- The two crossed halves form the real axis together with the graph of the tent function. -/
theorem halves_crossedHalf :
    halves crossedHalf crossedHalf = {z | z.im = 0} ∪ {z | z.im = tent z.re} := by
  have htent : ∀ x : ℝ, tent (-x) = tent x := fun x => by
    unfold tent
    rw [abs_neg]
  ext z
  simp only [halves, crossedHalf, mem_ofPred_eq, mirror_re, mirror_im, mem_union, htent]
  rcases le_total z.re 0 with h | h <;> tauto

/-- The two flat strands, uncut, form the real axis together with the line of height `-1`. -/
theorem halves_strands_univ :
    halves (strands univ ∅ (fun _ => 0) fun _ => -1) (strands univ ∅ (fun _ => 0) fun _ => -1) =
      {z | z.im = 0} ∪ {z | z.im = -1} := by
  ext z
  simp only [halves, strands, mem_ofPred_eq, mirror_im, mem_univ, true_and, mem_empty_iff_false,
    false_and, or_false, mem_union]
  rcases le_total z.re 0 with h | h <;> tauto

/-- A homeomorphism of the plane along the vertical lines that maps the real axis onto the upper
strand and the line of height `-1` onto the lower strand maps a picture of flat strands onto the
same picture of the two strands. -/
private theorem mem_halves_strands_iff {k : ℂ ≃ₜ ℂ} (hre : ∀ z, (k z).re = z.re)
    (hu : ∀ z, (k z).im = upperStrand z.re ↔ z.im = 0)
    (hl : ∀ z, (k z).im = lowerStrand z.re ↔ z.im = -1)
    (hle : ∀ z, (k z).im ≤ upperStrand z.re ↔ z.im ≤ 0)
    (hge : ∀ z, lowerStrand z.re ≤ (k z).im ↔ -1 ≤ z.im) (s E s' E' : Set ℝ) (z : ℂ) :
    k z ∈ halves (strands s E upperStrand lowerStrand)
        (strands s' E' upperStrand lowerStrand) ↔
      z ∈ halves (strands s E (fun _ => 0) fun _ => -1)
        (strands s' E' (fun _ => 0) fun _ => -1) := by
  simp only [halves, strands, mem_ofPred_eq, mirror_re, mirror_im, hre, upperStrand_neg,
    lowerStrand_neg, hu, hl, hle, hge]

/-- The push carries the flat picture with one turn onto the pair of flat caps. -/
private theorem push_mem_halves_iff {p : ℂ ≃ₜ ℂ} (pim : ∀ z, (p z).im = z.im)
    (pfix : ∀ z, 1 ≤ z.re → p z = z) (plt : ∀ z, z.re < 1 → (p z).re < 1)
    (ple : ∀ z, -1 ≤ z.im → z.im ≤ 0 → ((p z).re ≤ -3 / 2 ↔ z.re ≤ 1 / 2))
    (peq : ∀ z, -1 ≤ z.im → z.im ≤ 0 → ((p z).re = -3 / 2 ↔ z.re = 1 / 2)) (z : ℂ) :
    p z ∈ halves (strands (Ici (3 / 2)) {3 / 2} (fun _ => 0) fun _ => -1)
        (strands (Ici (3 / 2)) {3 / 2} (fun _ => 0) fun _ => -1) ↔
      z ∈ halves (strands univ ∅ (fun _ => 0) fun _ => -1)
        (strands (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} (fun _ => 0) fun _ => -1) := by
  simp only [halves, strands, mem_ofPred_eq, mirror_re, mirror_im, pim, mem_Ici,
    mem_singleton_iff, mem_univ, true_and, mem_empty_iff_false, false_and, or_false, mem_union,
    mem_Iic, mem_insert_iff]
  by_cases hy : -1 ≤ z.im ∧ z.im ≤ 0
  · have a := ple z hy.1 hy.2
    have b := peq z hy.1 hy.2
    rcases le_or_gt 1 z.re with hx | hx
    · rw [pfix z hx]
      grind
    · have c := plt z hx
      grind
  · grind

private theorem mem_frontier_rect_iff (z : ℂ) :
    z ∈ frontier (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0) ↔
      (-1 / 2 ≤ z.re ∧ z.re ≤ 1 / 2) ∧ (z.im = -1 ∨ z.im = 0) ∨
        (z.re = -1 / 2 ∨ z.re = 1 / 2) ∧ -1 ≤ z.im ∧ z.im ≤ 0 := by
  rw [Complex.frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc (by norm_num),
    frontier_Icc (by norm_num)]
  simp only [mem_union, Complex.mem_reProdIm, mem_Icc, mem_insert_iff, mem_singleton_iff]

/-- The flat picture with two turns is the pair of flat caps together with the boundary of a
rectangle. -/
private theorem mem_halves_turn_iff (z : ℂ) :
    z ∈ halves (strands (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} (fun _ => 0) fun _ => -1)
        (strands (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} (fun _ => 0) fun _ => -1) ↔
      z ∈ halves (strands (Ici (3 / 2)) {3 / 2} (fun _ => 0) fun _ => -1)
          (strands (Ici (3 / 2)) {3 / 2} (fun _ => 0) fun _ => -1) ∨
        z ∈ frontier (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0) := by
  rw [mem_frontier_rect_iff]
  simp only [halves, strands, mem_ofPred_eq, mirror_re, mirror_im, mem_Ici, mem_singleton_iff,
    mem_union, mem_Iic, mem_insert_iff]
  grind

/-- The rectangle does not meet the pair of flat caps. -/
private theorem notMem_halves_cap {z : ℂ}
    (hz : z ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0) :
    z ∉ halves (strands (Ici (3 / 2)) {3 / 2} (fun _ => 0) fun _ => -1)
      (strands (Ici (3 / 2)) {3 / 2} (fun _ => 0) fun _ => -1) := by
  simp only [Complex.mem_reProdIm, mem_Icc] at hz
  simp only [halves, strands, mem_ofPred_eq, mirror_re, mirror_im, mem_Ici, mem_singleton_iff]
  grind

/-! ### The states of the bigon -/

section states

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The crossing at `1` of a picture whose right half is the real axis with the graph of the
tent function: its two resolutions have as right halves the two strands, and the two strands
cut over `[1/2, 3/2]` and closed by the two vertical segments. -/
theorem isResolution_halves (e : OpenPartialHomeomorph S ℂ)
    (he : closedBall (0 : ℂ) 3 ⊆ e.target) (hM : ∀ x ∈ e.source ∩ M, 3 < ‖e x‖) (K : Set S)
    (L : Set ℂ) :
    IsResolution M (implant e K (halves L crossedHalf)) (e.symm 1)
      (implant e K (halves L (strands univ ∅ upperStrand lowerStrand)))
      (implant e K (halves L
        (strands (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} upperStrand lowerStrand))) := by
  have hsq : ∀ z ∈ crossingSquare, |2 * (z.re - 1 + z.im)| + |2 * z.im| < 2 := fun z hz => hz
  have hnsq : ∀ z, z ∉ crossingSquare → ¬ |2 * (z.re - 1 + z.im)| + |2 * z.im| < 2 :=
    fun z hz => hz
  have hT : ∀ z : ℂ, z ∈ strands univ ∅ upperStrand lowerStrand ↔
      z.im = upperStrand z.re ∨ z.im = lowerStrand z.re := fun z => by
    simp [strands]
  refine isResolution_implant e he hM K (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_)
  · rw [mem_halves_iff_of_pos (pos_of_mem_square (hsq z hz)).1]
    exact crossed_iff (hsq z hz)
  · rw [mem_halves_iff_of_pos (pos_of_mem_square (hsq z hz)).1, hT]
    exact through_iff (hsq z hz)
  · rw [mem_halves_iff_of_pos (pos_of_mem_square (hsq z hz)).1]
    exact turn_iff (hsq z hz)
  · exact or_congr Iff.rfl (and_congr_right fun h0 =>
      (hT z).trans (through_iff_crossed h0 (hnsq z hz)))
  · exact or_congr Iff.rfl (and_congr_right fun h0 => turn_iff_crossed h0 (hnsq z hz))

variable [T2Space S]

/-- The state in which both crossings are resolved along the strands is ambient isotopic to the
diagram whose picture is the real axis with the line of height `-1`. -/
theorem ambientIsotopic_through (e : OpenPartialHomeomorph S ℂ)
    (he : closedBall (0 : ℂ) 3 ⊆ e.target) (hM : ∀ x ∈ e.source ∩ M, 3 < ‖e x‖) (K : Set S) :
    AmbientIsotopic M
      (implant e K (halves (strands univ ∅ upperStrand lowerStrand)
        (strands univ ∅ upperStrand lowerStrand)))
      (implant e K ({z | z.im = 0} ∪ {z | z.im = -1})) := by
  obtain ⟨k, hre, hfix, hu, hl, hle, hge⟩ := exists_homeomorph_strands
  have h := ambientIsotopic_implant_image e he hM k.symm (fun z hz => by
    rw [Homeomorph.symm_apply_eq, hfix z (two_le_abs_of_three_le_norm hz)]) K
    (halves (strands univ ∅ upperStrand lowerStrand) (strands univ ∅ upperStrand lowerStrand))
  have himg : k.symm '' halves (strands univ ∅ upperStrand lowerStrand)
      (strands univ ∅ upperStrand lowerStrand) = {z | z.im = 0} ∪ {z | z.im = -1} := by
    rw [← halves_strands_univ]
    refine image_eq_of_forall fun z => ?_
    have h1 := mem_halves_strands_iff hre hu hl hle hge univ ∅ univ ∅ (k.symm z)
    rw [k.apply_symm_apply] at h1
    exact h1.symm
  rwa [himg] at h

/-- The state with one turn, at the crossing `1`, is ambient isotopic to the pair of caps. -/
theorem ambientIsotopic_turn (e : OpenPartialHomeomorph S ℂ)
    (he : closedBall (0 : ℂ) 3 ⊆ e.target) (hM : ∀ x ∈ e.source ∩ M, 3 < ‖e x‖) (K : Set S) :
    AmbientIsotopic M
      (implant e K (halves (strands univ ∅ upperStrand lowerStrand)
        (strands (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} upperStrand lowerStrand)))
      (implant e K (halves (strands (Ici (3 / 2)) {3 / 2} upperStrand lowerStrand)
        (strands (Ici (3 / 2)) {3 / 2} upperStrand lowerStrand))) := by
  obtain ⟨k, hre, hfix, hu, hl, hle, hge⟩ := exists_homeomorph_strands
  obtain ⟨p, pim, pfix, pfix1, plt, ple, peq⟩ := exists_homeomorph_push
  have hks : ∀ z : ℂ, 3 ≤ ‖z‖ → k.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hfix z (two_le_abs_of_three_le_norm hz)]
  have h := ambientIsotopic_implant_image e he hM (k.symm.trans (p.trans k)) (fun z hz => by
    change k (p (k.symm z)) = z
    rw [hks z hz, pfix z (two_le_abs_of_three_le_norm hz),
      hfix z (two_le_abs_of_three_le_norm hz)]) K
    (halves (strands univ ∅ upperStrand lowerStrand)
      (strands (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} upperStrand lowerStrand))
  have himg : (k.symm.trans (p.trans k)) '' halves (strands univ ∅ upperStrand lowerStrand)
      (strands (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} upperStrand lowerStrand) =
      halves (strands (Ici (3 / 2)) {3 / 2} upperStrand lowerStrand)
        (strands (Ici (3 / 2)) {3 / 2} upperStrand lowerStrand) := by
    refine image_eq_of_forall fun z => ?_
    change k (p (k.symm z)) ∈ _ ↔ _
    have h1 := mem_halves_strands_iff hre hu hl hle hge univ ∅ (Iic (1 / 2) ∪ Ici (3 / 2))
      {1 / 2, 3 / 2} (k.symm z)
    rw [k.apply_symm_apply] at h1
    rw [mem_halves_strands_iff hre hu hl hle hge, push_mem_halves_iff pim pfix1 plt ple peq, h1]
  rwa [himg] at h

/-- The state with two turns is the pair of caps together with a loop that bounds a disc
without marked points, disjoint from the caps. -/
theorem isLoopRemoval_turn (e : OpenPartialHomeomorph S ℂ)
    (he : closedBall (0 : ℂ) 3 ⊆ e.target) (hM : ∀ x ∈ e.source ∩ M, 3 < ‖e x‖) (K : Set S) :
    IsLoopRemoval M
      (implant e K (halves
        (strands (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} upperStrand lowerStrand)
        (strands (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} upperStrand lowerStrand)))
      (implant e K (halves (strands (Ici (3 / 2)) {3 / 2} upperStrand lowerStrand)
        (strands (Ici (3 / 2)) {3 / 2} upperStrand lowerStrand))) ∅ := by
  obtain ⟨k, hre, -, hu, hl, hle, hge⟩ := exists_homeomorph_strands
  obtain ⟨g, hg1, hg2⟩ := exists_homeomorph_image_closedBall_eq_rect
    (a := -1 / 2) (b := 1 / 2) (c := -1) (d := 0) (by norm_num) (by norm_num)
  have hball : ∀ w ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0, k w ∈ closedBall (0 : ℂ) 3 := by
    intro w hw
    have h1 : |(k w).re| ≤ 1 / 2 := by
      rw [hre]
      exact abs_le.2 ⟨by linarith [hw.1.1], hw.1.2⟩
    have h2 : (k w).im ≤ upperStrand w.re := (hle w).2 hw.2.2
    have h3 : lowerStrand w.re ≤ (k w).im := (hge w).2 hw.2.1
    have h4 : |(k w).im| ≤ 1 :=
      abs_le.2 ⟨by linarith [neg_one_le_lowerStrand w.re], by linarith [upperStrand_le_one w.re]⟩
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have htar : ∀ w ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0, k w ∈ e.target :=
    fun w hw => he (hball w hw)
  have hfr : frontier (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0) ⊆
      Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0 :=
    (isClosed_Icc.reProdIm isClosed_Icc).frontier_subset
  have hD : IsDisk ((fun w => e.symm (k w)) '' (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0))
      ((fun w => e.symm (k w)) '' frontier (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0)) := by
    have hgm : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0 :=
      fun z hz => hg1 ▸ mem_image_of_mem g hz
    have h1 := isDisk_closedBall.image_of_injOn (ψ := fun z => e.symm (k (g z)))
      (e.continuousOn_symm.comp (k.continuous.comp g.continuous).continuousOn
        fun z hz => htar _ (hgm z hz))
      (fun z hz w hw hzw => g.injective (k.injective
        (e.symm.injOn (htar _ (hgm z hz)) (htar _ (hgm w hw)) hzw)))
    rwa [← image_image (fun w => e.symm (k w)) g, ← image_image (fun w => e.symm (k w)) g, hg1,
      hg2] at h1
  refine ⟨_, _, hD, ?_, ?_, ?_, empty_inter _⟩
  · ext x
    by_cases hx : x ∈ e.source
    · have hC : x ∈ (fun w => e.symm (k w)) ''
          frontier (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0) ↔
          k.symm (e x) ∈ frontier (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 : ℝ) 0) := by
        constructor
        · rintro ⟨w, hw, rfl⟩
          rwa [e.right_inv (htar w (hfr hw)), k.symm_apply_apply]
        · intro hw
          refine ⟨_, hw, ?_⟩
          change e.symm (k (k.symm (e x))) = x
          rw [k.apply_symm_apply, e.left_inv hx]
      have t1 := mem_halves_strands_iff hre hu hl hle hge (Iic (1 / 2) ∪ Ici (3 / 2))
        {1 / 2, 3 / 2} (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} (k.symm (e x))
      have t2 := mem_halves_strands_iff hre hu hl hle hge (Ici (3 / 2)) {3 / 2} (Ici (3 / 2))
        {3 / 2} (k.symm (e x))
      rw [k.apply_symm_apply] at t1 t2
      rw [mem_implant_iff_of_mem hx, mem_union, mem_implant_iff_of_mem hx, hC, t1, t2]
      exact mem_halves_turn_iff _
    · rw [mem_implant_iff_of_notMem hx, mem_union, mem_implant_iff_of_notMem hx]
      refine ⟨Or.inl, fun h => h.resolve_right ?_⟩
      rintro ⟨w, hw, rfl⟩
      exact hx (e.map_target (htar w (hfr hw)))
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨⟨w, hw, rfl⟩, hx⟩
    rw [mem_implant_iff_of_mem (e.map_target (htar w hw)), e.right_inv (htar w hw),
      mem_halves_strands_iff hre hu hl hle hge] at hx
    exact notMem_halves_cap hw hx
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨⟨w, hw, rfl⟩, hxM⟩
    have h1 := hM _ ⟨e.map_target (htar w hw), hxM⟩
    rw [e.right_inv (htar w hw)] at h1
    have h2 := mem_closedBall_zero_iff.1 (hball w hw)
    linarith

end states

section bigon

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {N : Set S → StateModule M}

/-- **BIGON-MODEL** (the second Reidemeister move in a chart).  Two diagrams that agree outside
a planar chart without marked points in the ball of radius `3`, and are in the chart the real
axis with the graph of the tent function, respectively with the line `im z = -1`, have the same
state sum.  (Resolve the crossings at `1` and `-1`: of the four states, one is the second
picture up to ambient isotopy, and the other three are `1 + 1 - 2` times one diagram.) -/
theorem IsStateSum.eq_of_bigon_chart (hN : IsStateSum M N) {K K' : Set S}
    (e : OpenPartialHomeomorph S ℂ) (he : closedBall (0 : ℂ) 3 ⊆ e.target)
    (hM : ∀ x ∈ e.source ∩ M, 3 < ‖e x‖) (hout : K' \ e.source = K \ e.source)
    (hK : e '' (K ∩ e.source) = ({z | z.im = 0} ∪ {z | z.im = tent z.re}) ∩ e.target)
    (hK' : e '' (K' ∩ e.source) = ({z | z.im = 0} ∪ {z | z.im = -1}) ∩ e.target)
    (hd : IsCurveDiagram M K) (hd' : IsCurveDiagram M K') : N K = N K' := by
  -- the mirrored chart
  have he' : closedBall (0 : ℂ) 3 ⊆ (e.transHomeomorph mirror).target := by
    intro z hz
    refine he ?_
    rw [mem_closedBall_zero_iff] at hz ⊢
    exact (norm_mirror z).le.trans hz
  have hM' : ∀ x ∈ (e.transHomeomorph mirror).source ∩ M, 3 < ‖e.transHomeomorph mirror x‖ :=
    fun x hx => (hM x hx).trans_eq (norm_mirror (e x)).symm
  have hmir : ∀ L R : Set ℂ, implant (e.transHomeomorph mirror) K (halves L R) =
      implant e K (halves R L) := fun L R => by
    rw [implant_transHomeomorph, mirror_preimage_halves]
  -- the two diagrams
  have hKeq : K = implant e K (halves crossedHalf crossedHalf) :=
    eq_implant rfl (by rw [halves_crossedHalf, hK])
  have hK'eq : K' = implant e K ({z | z.im = 0} ∪ {z | z.im = -1}) := eq_implant hout hK'
  -- the three resolutions
  have r1 := isResolution_halves e he hM K crossedHalf
  have r2 := isResolution_halves (e.transHomeomorph mirror) he' hM' K
    (strands univ ∅ upperStrand lowerStrand)
  have r3 := isResolution_halves (e.transHomeomorph mirror) he' hM' K
    (strands (Iic (1 / 2) ∪ Ici (3 / 2)) {1 / 2, 3 / 2} upperStrand lowerStrand)
  rw [hmir, hmir, hmir] at r2 r3
  -- the states are curve diagrams
  have d0 : IsCurveDiagram M (implant e K (halves crossedHalf crossedHalf)) := hKeq ▸ hd
  have dT := r1.isCurveDiagram_left d0
  have dU := r1.isCurveDiagram_right d0
  have dTT := r2.isCurveDiagram_left dT
  have dUT := r2.isCurveDiagram_right dT
  have dTU := r3.isCurveDiagram_left dU
  have dUU := r3.isCurveDiagram_right dU
  -- the isotopies and the loop
  have i1 := ambientIsotopic_through (M := M) e he hM K
  rw [← hK'eq] at i1
  have i2 := ambientIsotopic_turn (M := M) e he hM K
  have i3 := ambientIsotopic_turn (M := M) (e.transHomeomorph mirror) he' hM' K
  rw [hmir, hmir] at i3
  have dCC := i2.isCurveDiagram dTU
  have l := isLoopRemoval_turn (M := M) e he hM K
  calc N K = N (implant e K (halves crossedHalf crossedHalf)) := congrArg N hKeq
    _ = N K' := by
      rw [hN.resolution _ _ _ _ d0 dT dU r1, hN.resolution _ _ _ _ dT dTT dUT r2,
        hN.resolution _ _ _ _ dU dTU dUU r3, hN.isotopy _ _ dTT hd' i1,
        hN.isotopy _ _ dUT dCC i3, hN.isotopy _ _ dTU dCC i2, hN.loop _ _ dUU dCC l]
      module

end bigon

end MarkedSurface
