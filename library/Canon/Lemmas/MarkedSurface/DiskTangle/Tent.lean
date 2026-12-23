/-
The tent function of the bigon picture and the homeomorphism of the plane that flattens it.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Defs

/-!
# The tent and its flattening

In the chart of a bigon move the rest of the diagram is the real axis, and the boundary circle
of the disc is the graph of the *tent function* `MarkedSurface.tent`: the two sides of a tent
over `[-1, 1]`, continued down to the line of height `-1`, and that line outside `[-2, 2]`.  The
move replaces the graph of the tent by the line of height `-1`.

## Main results

* `MarkedSurface.tent` and its elementary properties.
* `MarkedSurface.exists_homeomorph_of_strictMono_im`: a continuous map of the plane that keeps
  real parts and is strictly increasing on every vertical line, without moving the points of
  large height, is a homeomorphism.
* `MarkedSurface.exists_homeomorph_tent`: a homeomorphism of the plane, the identity outside the
  square `|re z| < 2`, `|im z| < 2`, which maps the line of height `-1` onto the graph of the
  tent function and the half-plane below the line onto the part below the graph.
-/

open Set Topology

namespace MarkedSurface

/-- The tent function of the bigon picture: `1 - |x|`, cut off at `-1`. -/
def tent (x : ℝ) : ℝ := max (1 - |x|) (-1)

/-- The tent function is continuous. -/
theorem continuous_tent : Continuous tent :=
  (continuous_const.sub continuous_abs).max continuous_const

/-- The tent function is at least `-1`. -/
theorem neg_one_le_tent (x : ℝ) : -1 ≤ tent x :=
  le_max_right _ _

/-- The tent function is at most `1`. -/
theorem tent_le_one (x : ℝ) : tent x ≤ 1 :=
  max_le (by linarith [abs_nonneg x]) (by norm_num)

/-- Outside `(-2, 2)` the tent function is `-1`. -/
theorem tent_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) : tent x = -1 :=
  max_eq_right (by linarith)

/-- The tent function vanishes exactly at `1` and `-1`. -/
theorem tent_eq_zero_iff {x : ℝ} : tent x = 0 ↔ |x| = 1 := by
  unfold tent
  constructor
  · intro h
    rcases max_choice (1 - |x|) (-1) with h1 | h1
    · rw [h1] at h
      linarith
    · rw [h1] at h
      norm_num at h
  · intro h
    rw [h]
    norm_num

/-! ### Maps of the plane along the vertical lines -/

/-- A continuous map of the plane that keeps real parts, is strictly increasing on every
vertical line and does not move the points of height at least `r` in absolute value, is a
homeomorphism of the plane. -/
theorem exists_homeomorph_of_strictMono_im {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) (hmono : ∀ x, StrictMono (φ x)) {r : ℝ}
    (hid : ∀ x y, r ≤ |y| → φ x y = y) :
    ∃ k : ℂ ≃ₜ ℂ, ∀ z, k z = ⟨z.re, φ z.re z.im⟩ := by
  -- on each vertical line the map is onto
  have hsurj : ∀ x w, ∃ y, φ x y = w := by
    intro x w
    by_cases hw : r ≤ |w|
    · exact ⟨w, hid x w hw⟩
    · rw [not_le] at hw
      have hr : 0 < r := lt_of_le_of_lt (abs_nonneg w) hw
      have h1 : φ x (-r) = -r := hid x (-r) (by rw [abs_neg, abs_of_pos hr])
      have h2 : φ x r = r := hid x r (by rw [abs_of_pos hr])
      have hc : ContinuousOn (φ x) (Icc (-r) r) :=
        (hφ.comp (Continuous.prodMk_right x)).continuousOn
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc (by linarith) hc
        (show w ∈ Icc (φ x (-r)) (φ x r) from
          ⟨by rw [h1]; exact (abs_lt.1 hw).1.le, by rw [h2]; exact (abs_lt.1 hw).2.le⟩)
      exact ⟨y, hy⟩
  choose ψ hψ using hsurj
  have hψ' : ∀ x y, ψ x (φ x y) = y := fun x y => (hmono x).injective (hψ x _)
  -- the inverse is continuous
  have hcont : Continuous fun p : ℝ × ℝ => ψ p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p => tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have h1 : φ p.1 a < p.2 := by
        rw [← hψ p.1 p.2]
        exact hmono p.1 ha
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, φ q.1 a < q.2 :=
        (isOpen_lt (hφ.comp (continuous_fst.prodMk continuous_const)) continuous_snd).mem_nhds h1
      filter_upwards [h2] with q hq
      refine (hmono q.1).lt_iff_lt.1 ?_
      rw [hψ]
      exact hq
    · have h1 : p.2 < φ p.1 b := by
        rw [← hψ p.1 p.2]
        exact hmono p.1 hb
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 < φ q.1 b :=
        (isOpen_lt continuous_snd (hφ.comp (continuous_fst.prodMk continuous_const))).mem_nhds h1
      filter_upwards [h2] with q hq
      refine (hmono q.1).lt_iff_lt.1 ?_
      rw [hψ]
      exact hq
  have hmk : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) →
      Continuous fun z : ℂ => (⟨z.re, f z.re z.im⟩ : ℂ) := fun {f} hf =>
    Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (hf.comp (Complex.continuous_re.prodMk Complex.continuous_im)))
  exact ⟨{ toFun := fun z => ⟨z.re, φ z.re z.im⟩
           invFun := fun z => ⟨z.re, ψ z.re z.im⟩
           left_inv := fun z => by simp [hψ']
           right_inv := fun z => by simp [hψ]
           continuous_toFun := hmk hφ
           continuous_invFun := hmk hcont }, fun z => rfl⟩

/-! ### The flattening of the tent -/

/-- The profile of the flattening of the tent: `1` at height `-1`, `0` outside `(-2, 2)`,
affine in between. -/
private noncomputable def tentBump (y : ℝ) : ℝ := max 0 (min (y + 2) ((2 - y) / 3))

private theorem continuous_tentBump : Continuous tentBump :=
  continuous_const.max ((continuous_id.add continuous_const).min
    ((continuous_const.sub continuous_id).div_const 3))

private theorem tentBump_neg_one : tentBump (-1) = 1 := by
  unfold tentBump
  norm_num

private theorem tentBump_of_two_le_abs {y : ℝ} (hy : 2 ≤ |y|) : tentBump y = 0 := by
  unfold tentBump
  refine max_eq_left ?_
  rcases le_abs.1 hy with h | h
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

private theorem tentBump_nonneg (y : ℝ) : 0 ≤ tentBump y :=
  le_max_left _ _

/-- The profile falls with slope at least `-1/3`. -/
private theorem tentBump_sub_le {y y' : ℝ} (h : y ≤ y') :
    tentBump y - tentBump y' ≤ (y' - y) / 3 := by
  have h1 : min (y + 2) ((2 - y) / 3) ≤ min (y' + 2) ((2 - y') / 3) + (y' - y) / 3 := by
    refine le_trans ?_ (min_add_add_right _ _ _).le
    exact min_le_min (by linarith) (by linarith)
  have h2 : min (y' + 2) ((2 - y') / 3) ≤ tentBump y' := le_max_right _ _
  have h3 : tentBump y ≤ tentBump y' + (y' - y) / 3 := by
    refine max_le ?_ (by linarith)
    linarith [tentBump_nonneg y']
  linarith

/-- **The flattening of the tent.**  There is a homeomorphism `k` of the plane which keeps real
parts, does not move the points outside the square `|re z| < 2`, `|im z| < 2`, and maps the line
of height `-1` onto the graph of the tent function and the closed half-plane below the line onto
the part of the plane below the graph. -/
theorem exists_homeomorph_tent :
    ∃ k : ℂ ≃ₜ ℂ, (∀ z, (k z).re = z.re) ∧ (∀ z, 2 ≤ |z.re| ∨ 2 ≤ |z.im| → k z = z) ∧
      (∀ z, (k z).im = tent z.re ↔ z.im = -1) ∧ ∀ z, (k z).im ≤ tent z.re ↔ z.im ≤ -1 := by
  have hmono : ∀ x, StrictMono fun y => y + (tent x + 1) * tentBump y := by
    intro x y y' hyy'
    have h1 := tentBump_sub_le hyy'.le
    have h2 : 0 ≤ tent x + 1 := by linarith [neg_one_le_tent x]
    have h3 : tent x + 1 ≤ 2 := by linarith [tent_le_one x]
    have h4 : (tent x + 1) * (tentBump y - tentBump y') ≤ (tent x + 1) * ((y' - y) / 3) :=
      mul_le_mul_of_nonneg_left h1 h2
    have h5 : (tent x + 1) * ((y' - y) / 3) ≤ 2 * ((y' - y) / 3) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    change y + (tent x + 1) * tentBump y < y' + (tent x + 1) * tentBump y'
    nlinarith
  obtain ⟨k, hk⟩ := exists_homeomorph_of_strictMono_im
    (φ := fun x y => y + (tent x + 1) * tentBump y) (r := 2)
    (by
      have h1 := continuous_tent
      have h2 := continuous_tentBump
      fun_prop)
    hmono (fun x y hy => by simp [tentBump_of_two_le_abs hy])
  have hval : ∀ x, (-1 : ℝ) + (tent x + 1) * tentBump (-1) = tent x := fun x => by
    rw [tentBump_neg_one]
    ring
  refine ⟨k, fun z => by rw [hk], fun z hz => ?_, fun z => ?_, fun z => ?_⟩
  · rw [hk]
    rcases hz with hz | hz
    · exact Complex.ext rfl (by simp [tent_of_two_le_abs hz])
    · exact Complex.ext rfl (by simp [tentBump_of_two_le_abs hz])
  · rw [hk]
    change z.im + (tent z.re + 1) * tentBump z.im = tent z.re ↔ z.im = -1
    constructor
    · intro h
      exact (hmono z.re).injective (h.trans (hval z.re).symm)
    · intro h
      rw [h]
      exact hval z.re
  · rw [hk]
    change z.im + (tent z.re + 1) * tentBump z.im ≤ tent z.re ↔ z.im ≤ -1
    have h := (hmono z.re).le_iff_le (a := z.im) (b := -1)
    simp only [hval] at h
    exact h

end MarkedSurface
