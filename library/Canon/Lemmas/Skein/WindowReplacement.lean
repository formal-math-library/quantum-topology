/-
Replacing lengthwise windows of a family of bands by moving rectangles.
-/
import Canon.Lemmas.Skein.BandFamilyUnion
import Canon.Lemmas.Skein.BandGerm
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Replacing windows of a family of bands

Let `B` be a family of bands in a normed space and let some rectangles be lengthwise windows of
bands of `B`: the `j`-th rectangle is `(x, t) ↦ B (ι j) (α j + w j * x, e j * t)` on
`[0, 1] × [-1, 1]`.  If the rectangles move in a smooth family which does not change them near
their two ends, the bands follow: the difference between the moving rectangle and the window is
cut off near the ends, made periodic along the band and added to the band.  As long as the moving
rectangles stay immersed, embedded, pairwise disjoint and away from the rest of the bands, the
result is a deformation of bands.

## Main results

* `Skein.WindowReplacement.contDiff_comp_fract`: a smooth map supported, in its first variable,
  inside `(0, 1)` stays smooth when made periodic in this variable.
* `Skein.WindowReplacement.exists_bands_of_windows`: the bands obtained by replacing windows by
  rectangles of a smooth family, at every parameter at which the rectangles are embedded: their
  band set, the rectangles as windows of the new bands, and the old bands off the windows.
* `Skein.WindowReplacement.exists_isBandDeformation`: the deformation of bands obtained by
  replacing windows by moving rectangles, with its band set at every time.
-/

open Set Function

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace WindowReplacement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth map which vanishes unless its first variable lies in an interval `[a, b]` inside
`(0, 1)` stays smooth when the first variable is replaced by its fractional part. -/
theorem contDiff_comp_fract {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : ℝ × Q → V}
    (hg : ContDiff ℝ ∞ g) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hsupp : ∀ x q, x ∉ Icc a b → g (x, q) = 0) :
    ContDiff ℝ ∞ fun p : ℝ × Q => g (Int.fract p.1, p.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s₀, q₀⟩
  by_cases h : Int.fract s₀ = 0
  · -- near an integer the map vanishes
    have hs₀ : (⌊s₀⌋ : ℝ) = s₀ := by
      have := Int.fract_add_floor s₀
      linarith
    have hU : {p : ℝ × Q | s₀ - (1 - b) < p.1 ∧ p.1 < s₀ + a} ∈ 𝓝 ((s₀, q₀) : ℝ × Q) := by
      apply IsOpen.mem_nhds
      · exact (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)
      · exact ⟨by simp only; linarith, by simp only; linarith⟩
    have hev : ∀ᶠ p : ℝ × Q in 𝓝 (s₀, q₀), g (Int.fract p.1, p.2) = 0 := by
      filter_upwards [hU] with p hp
      apply hsupp
      rintro ⟨h1, h2⟩
      rcases lt_or_ge p.1 s₀ with hlt | hge
      · have h3 : Int.fract p.1 = p.1 - ((⌊s₀⌋ - 1 : ℤ) : ℝ) := by
          rw [Int.fract_eq_iff]
          push_cast
          refine ⟨by linarith [hp.1], by linarith, ⌊s₀⌋ - 1, by push_cast; ring⟩
        rw [h3] at h2
        push_cast at h2
        linarith [hp.1]
      · have h3 : Int.fract p.1 = p.1 - ((⌊s₀⌋ : ℤ) : ℝ) := by
          rw [Int.fract_eq_iff]
          refine ⟨by linarith, by linarith [hp.2], ⌊s₀⌋, by ring⟩
        rw [h3] at h1
        linarith [hp.2]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · -- away from the integers the fractional part is a translation
    have h1 : (⌊s₀⌋ : ℝ) < s₀ := by
      have h2 := Int.fract_nonneg s₀
      have h3 := Int.fract_add_floor s₀
      have h4 : 0 < Int.fract s₀ := lt_of_le_of_ne h2 (Ne.symm h)
      linarith
    have hU : {p : ℝ × Q | (⌊s₀⌋ : ℝ) < p.1 ∧ p.1 < ⌊s₀⌋ + 1} ∈ 𝓝 ((s₀, q₀) : ℝ × Q) := by
      apply IsOpen.mem_nhds
      · exact (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)
      · exact ⟨h1, Int.lt_floor_add_one s₀⟩
    have hev : ∀ᶠ p : ℝ × Q in 𝓝 (s₀, q₀), g (Int.fract p.1, p.2) = g (p.1 - ⌊s₀⌋, p.2) := by
      filter_upwards [hU] with p hp
      have h2 : ⌊p.1⌋ = ⌊s₀⌋ := Int.floor_eq_iff.2 ⟨hp.1.le, hp.2⟩
      rw [← h2]
      rfl
    have hsm : ContDiff ℝ ∞ fun p : ℝ × Q => g (p.1 - ⌊s₀⌋, p.2) :=
      hg.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    exact hsm.contDiffAt.congr_of_eventuallyEq hev

/-! ### The lengthwise coordinate of a window -/

/-- The sign of a nonzero real number as an integer: `1` for positive numbers, `-1` otherwise. -/
def sgn (w : ℝ) : ℤ :=
  if 0 < w then 1 else -1

/-- The sign squares to one. -/
theorem sgn_mul_self (w : ℝ) : ((sgn w : ℤ) : ℝ) * sgn w = 1 := by
  unfold sgn
  split_ifs <;> norm_num

/-- The sign times the number is the absolute value. -/
theorem sgn_mul (w : ℝ) : ((sgn w : ℤ) : ℝ) * w = |w| := by
  unfold sgn
  split_ifs with h
  · rw [abs_of_pos h]
    simp
  · rw [abs_of_nonpos (not_lt.1 h)]
    simp

/-- The sign times the absolute value is the number. -/
theorem sgn_mul_abs (w : ℝ) : ((sgn w : ℤ) : ℝ) * |w| = w := by
  rw [← sgn_mul w, ← mul_assoc, sgn_mul_self, one_mul]

/-- The lengthwise coordinate of a window: the window of a band runs through the lengthwise
parameters `α + w * x`, `x ∈ [0, 1]`, modulo the period `1`, and `coord α w s` is the `x` of the
parameter `s`, taken in `[0, 1 / |w|)`. -/
def coord (α w s : ℝ) : ℝ :=
  Int.fract (((sgn w : ℤ) : ℝ) * (s - α)) / |w|

/-- The coordinate has period `1`. -/
theorem coord_add_one (α w s : ℝ) : coord α w (s + 1) = coord α w s := by
  unfold coord
  have h : ((sgn w : ℤ) : ℝ) * (s + 1 - α) = ((sgn w : ℤ) : ℝ) * (s - α) + ((sgn w : ℤ) : ℝ) := by
    ring
  rw [h, Int.fract_add_intCast]

/-- The coordinate is nonnegative. -/
theorem coord_nonneg (α w s : ℝ) : 0 ≤ coord α w s :=
  div_nonneg (Int.fract_nonneg _) (abs_nonneg _)

/-- On the window, the coordinate is the parameter of the window. -/
theorem coord_eq {α w : ℝ} (hw : w ≠ 0) (hw1 : |w| < 1) {s x : ℝ} {k : ℤ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hs : s = α + w * x + k) : coord α w s = x := by
  unfold coord
  have hpos : 0 < |w| := abs_pos.2 hw
  have h : ((sgn w : ℤ) : ℝ) * (s - α) = |w| * x + ((sgn w * k : ℤ) : ℝ) := by
    rw [hs, ← sgn_mul w]
    push_cast
    ring
  have h2 : Int.fract (|w| * x) = |w| * x := by
    rw [Int.fract_eq_self]
    exact ⟨by positivity, by nlinarith⟩
  rw [h, Int.fract_add_intCast, h2]
  field_simp

/-- Every lengthwise parameter is the point of the window, continued, at its coordinate, up to a
period. -/
theorem eq_add_mul_coord {α w : ℝ} (hw : w ≠ 0) (s : ℝ) :
    s = α + w * coord α w s + ((sgn w * ⌊((sgn w : ℤ) : ℝ) * (s - α)⌋ : ℤ) : ℝ) := by
  unfold coord
  have hpos : 0 < |w| := abs_pos.2 hw
  have h1 : w * (Int.fract (((sgn w : ℤ) : ℝ) * (s - α)) / |w|) =
      ((sgn w : ℤ) : ℝ) * Int.fract (((sgn w : ℤ) : ℝ) * (s - α)) := by
    nth_rewrite 1 [← sgn_mul_abs w]
    field_simp
  have h2 := Int.fract_add_floor (((sgn w : ℤ) : ℝ) * (s - α))
  have h3 : ((sgn w : ℤ) : ℝ) * (((sgn w : ℤ) : ℝ) * (s - α)) = s - α := by
    rw [← mul_assoc, sgn_mul_self, one_mul]
  rw [h1]
  push_cast
  rw [← h2] at h3
  linarith

/-- Beyond the window the coordinate stays beyond the window nearby. -/
theorem eventually_one_lt_coord {α w : ℝ} (hw : w ≠ 0) {s : ℝ} (h : 1 < coord α w s) :
    ∀ᶠ s' in 𝓝 s, 1 < coord α w s' := by
  have hpos : 0 < |w| := abs_pos.2 hw
  have h1 : 0 < Int.fract (((sgn w : ℤ) : ℝ) * (s - α)) := by
    unfold coord at h
    rw [lt_div_iff₀ hpos] at h
    linarith
  have h2 : ((sgn w : ℤ) : ℝ) * (s - α) ≠ ⌊((sgn w : ℤ) : ℝ) * (s - α)⌋ := by
    intro h3
    rw [Int.fract, ← h3, sub_self] at h1
    exact lt_irrefl _ h1
  have hc : ContinuousAt (coord α w) s := by
    unfold coord
    refine ContinuousAt.div_const ?_ _
    exact ContinuousAt.comp (f := fun s : ℝ => ((sgn w : ℤ) : ℝ) * (s - α)) (continuousAt_fract h2)
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
  exact hc.eventually (lt_mem_nhds h)

/-! ### The cut-off -/

/-- A smooth cut-off: `1` on `[ε, 1 - ε]` and `0` outside `[ε / 2, 1 - ε / 2]`. -/
def cut (ε x : ℝ) : ℝ :=
  Real.smoothTransition ((x - ε / 2) / (ε / 2)) *
    Real.smoothTransition ((1 - ε / 2 - x) / (ε / 2))

/-- The cut-off is smooth. -/
theorem contDiff_cut (ε : ℝ) : ContDiff ℝ ∞ (cut ε) := by
  unfold cut
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The cut-off is `1` on `[ε, 1 - ε]`. -/
theorem cut_eq_one {ε x : ℝ} (hε : 0 < ε) (h1 : ε ≤ x) (h2 : x ≤ 1 - ε) : cut ε x = 1 := by
  unfold cut
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith

/-- The cut-off vanishes outside `[ε / 2, 1 - ε / 2]`. -/
theorem cut_eq_zero {ε x : ℝ} (hε : 0 < ε) (h : x ∉ Icc (ε / 2) (1 - ε / 2)) : cut ε x = 0 := by
  unfold cut
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · rw [Real.smoothTransition.zero_of_nonpos (x := (1 - ε / 2 - x) / (ε / 2)), mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Precomposition with an affine change of both variables of the strip keeps the derivative
injective. -/
theorem injective_fderiv_comp_affine {S : ℝ × ℝ → V} {a c e : ℝ} (hc : c ≠ 0) (he : e ≠ 0)
    {q : ℝ × ℝ} (hS : DifferentiableAt ℝ S (a + c * q.1, e * q.2))
    (h : Injective (fderiv ℝ S (a + c * q.1, e * q.2))) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => S (a + c * p.1, e * p.2)) q) := by
  have hA : HasFDerivAt (fun p : ℝ × ℝ => ((a + c * p.1, e * p.2) : ℝ × ℝ))
      ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((hasFDerivAt_fst.const_mul c).const_add a).prodMk (hasFDerivAt_snd.const_mul e)
  have hcomp : HasFDerivAt (fun p : ℝ × ℝ => S (a + c * p.1, e * p.2))
      ((fderiv ℝ S (a + c * q.1, e * q.2)).comp
        ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    hS.hasFDerivAt.comp q hA
  rw [hcomp.fderiv]
  intro u v huv
  have h1 := h huv
  simp only [ContinuousLinearMap.coe_prod, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_fst, ContinuousLinearMap.coe_snd, LinearMap.prod_apply,
    LinearMap.coe_smul, LinearMap.coe_fst, LinearMap.coe_snd, Function.prod_apply, Pi.smul_apply,
    smul_eq_mul, Prod.mk.injEq] at h1
  exact Prod.ext (mul_left_cancel₀ hc h1.1) (mul_left_cancel₀ he h1.2)

/-! ### The replacement -/

/-- **Replacing windows of a family of bands.**  Let `B` be a family of bands and let rectangles
`A j`, depending smoothly on a parameter `u`, be at `u = 0` lengthwise windows of bands of `B`:
`B (ι j) (α j + w j * x, e j * t) = A j (0, x, t)` on `[0, 1] × [-1, 1]`.  Suppose that the
rectangles do not depend on `u` near their two ends, to the depth `ε`, and let `S` be a set of
parameters, containing `0`, at which they are immersed, embedded, pairwise disjoint, and meet the
bands of `B` only in points of the windows.  Then there is a smooth family `G` of maps which at
every parameter `u` of `S` is a family of bands: its band set is the band set of `B` without the
windows, together with the rectangles at `u`.  At every parameter the rectangles are windows of
`G u`, with the parameters of the old windows, and off the windows `G u` is `B`. -/
theorem exists_bands_of_windows {N m : ℕ} {B : Fin N → ℝ × ℝ → V}
    (hB : IsBandFamily 𝓘(ℝ, V) B) (A : Fin m → ℝ × ℝ × ℝ → V) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    {ε : ℝ} (hε : 0 < ε) (ι : Fin m → Fin N) (α w e : Fin m → ℝ) (hw : ∀ j, w j ≠ 0)
    (he : ∀ j, |e j| = 1)
    (hwin : ∀ j x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 →
      B (ι j) (α j + w j * x, e j * t) = A j (0, x, t))
    (hend : ∀ j u x t, 0 ≤ x → x ≤ 1 → x ≤ ε ∨ 1 - ε ≤ x → |t| ≤ 1 →
      A j (u, x, t) = A j (0, x, t))
    {S : Set ℝ} (h0S : (0 : ℝ) ∈ S)
    (himm : ∀ u ∈ S, ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Injective (fderiv ℝ (fun q : ℝ × ℝ => A j (u, q)) p))
    (hinj : ∀ u ∈ S, ∀ j j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A j (u, p) = A j' (u, p') → j = j' ∧ p = p')
    (hrest : ∀ u ∈ S, ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ i s t,
      |t| ≤ 1 → B i (s, t) = A j (u, p) →
        ∃ j', ∃ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, B i (s, t) = A j' (0, p')) :
    ∃ G : ℝ → Fin N → ℝ × ℝ → V,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2) ∧
      (∀ u ∈ S, IsBandFamily 𝓘(ℝ, V) (G u)) ∧
      (∀ u ∈ S, bandSet (G u) =
        (bandSet B \ ⋃ j, (fun q : ℝ × ℝ => A j (0, q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
          ⋃ j, (fun q : ℝ × ℝ => A j (u, q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ u j x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 →
        G u (ι j) (α j + w j * x, e j * t) = A j (u, x, t)) ∧
      ∀ u i s t, (∀ j (k : ℤ) x, ι j = i → x ∈ Icc (0 : ℝ) 1 → s ≠ α j + w j * x + k) →
        G u i (s, t) = B i (s, t) := by
  classical
  obtain ⟨hBsm, hBper, hBimm, hBinj⟩ := isBandFamily_iff_fderiv.1 hB
  have hBint : ∀ i s t (k : ℤ), B i (s + k, t) = B i (s, t) := fun i s t k =>
    apply_add_int_of_periodic (hBper i) k s t
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hee : ∀ j t, e j * (e j * t) = t := by
    intro j t
    have h1 : e j * e j = 1 := by
      rw [← abs_mul_abs_self (e j), he j, one_mul]
    rw [← mul_assoc, h1, one_mul]
  have habs : ∀ j t, |e j * t| = |t| := fun j t => by rw [abs_mul, he j, one_mul]
  have he0 : ∀ j, e j ≠ 0 := by
    intro j h
    have := he j
    rw [h, abs_zero] at this
    exact zero_ne_one this
  -- the bands on the windows
  have hBwin : ∀ j s t (k : ℤ) x, x ∈ Icc (0 : ℝ) 1 → s = α j + w j * x + k → |t| ≤ 1 →
      B (ι j) (s, t) = A j (0, x, e j * t) := by
    intro j s t k x hx hs ht
    have h1 := hwin j x (e j * t) hx.1 hx.2 (by rw [habs]; exact ht)
    rw [hee] at h1
    rw [hs, hBint, h1]
  -- the windows are shorter than a period
  have hw1 : ∀ j, |w j| < 1 := by
    intro j
    by_contra hge
    rw [not_lt] at hge
    have hpos : 0 < |w j| := abs_pos.2 (hw j)
    have hx : 1 / |w j| ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hpos]; exact hge⟩
    have h1 := hBwin j (α j + w j * 0 + (0 : ℤ)) 0 0 0 h01 rfl (by simp)
    have h2 := hBwin j (α j + w j * 0 + (0 : ℤ)) 0 (-sgn (w j)) (1 / |w j|) hx (by
      have h3 : w j * (1 / |w j|) = ((sgn (w j) : ℤ) : ℝ) := by
        nth_rewrite 1 [← sgn_mul_abs (w j)]
        field_simp
      rw [h3]
      push_cast
      ring) (by simp)
    have h5 := (hinj 0 h0S j j (0, e j * 0) ⟨h01, by norm_num, by norm_num⟩ (1 / |w j|, e j * 0)
      ⟨hx, by norm_num, by norm_num⟩ (h1.symm.trans h2)).2
    have h6 : (0 : ℝ) = 1 / |w j| := congrArg Prod.fst h5
    have h7 : 0 < 1 / |w j| := by positivity
    linarith
  -- two windows of one band do not overlap
  have hdisj : ∀ j j' s (k k' : ℤ) x x', x ∈ Icc (0 : ℝ) 1 → x' ∈ Icc (0 : ℝ) 1 → ι j = ι j' →
      s = α j + w j * x + k → s = α j' + w j' * x' + k' → j = j' := by
    intro j j' s k k' x x' hx hx' hι hs hs'
    have h1 := hBwin j s 0 k x hx hs (by simp)
    have h2 := hBwin j' s 0 k' x' hx' hs' (by simp)
    rw [hι] at h1
    exact (hinj 0 h0S j j' (x, e j * 0) ⟨hx, by norm_num, by norm_num⟩ (x', e j' * 0)
      ⟨hx', by norm_num, by norm_num⟩ (h1.symm.trans h2)).1
  -- the differences, cut off near the ends
  have hDsm : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => cut ε q.2.1 • (A j q - A j (0, q.2)) := by
    intro j
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => cut ε q.2.1 :=
      (contDiff_cut ε).comp (contDiff_fst.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => A j (0, q.2) :=
      (hA j).comp (contDiff_const.prodMk contDiff_snd)
    exact h1.smul ((hA j).sub h2)
  have hD0 : ∀ j u x t, x ∉ Icc (ε / 2) (1 - ε / 2) →
      cut ε x • (A j (u, x, t) - A j (0, x, t)) = 0 := by
    intro j u x t hx
    rw [cut_eq_zero hε hx, zero_smul]
  have hDrect : ∀ j u x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 →
      cut ε x • (A j (u, x, t) - A j (0, x, t)) = A j (u, x, t) - A j (0, x, t) := by
    intro j u x t hx0 hx1 ht
    by_cases hx : x ≤ ε ∨ 1 - ε ≤ x
    · rw [hend j u x t hx0 hx1 hx ht, sub_self, smul_zero]
    · have h1 : ε ≤ x := by
        by_contra h
        exact hx (Or.inl (not_le.1 h).le)
      have h2 : x ≤ 1 - ε := by
        by_contra h
        exact hx (Or.inr (not_le.1 h).le)
      rw [cut_eq_one hε h1 h2, one_smul]
  -- the differences, periodised along the bands
  let per : Fin m → ℝ × ℝ × ℝ → V := fun j q =>
    cut ε (coord (α j) (w j) q.2.1) •
      (A j (q.1, coord (α j) (w j) q.2.1, e j * q.2.2) -
        A j (0, coord (α j) (w j) q.2.1, e j * q.2.2))
  have hpersm : ∀ j, ContDiff ℝ ∞ (per j) := by
    intro j
    have hpos : 0 < |w j| := abs_pos.2 (hw j)
    have hg : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
        cut ε (z.1 / |w j|) • (A j (z.2.1, z.1 / |w j|, e j * z.2.2) -
          A j (0, z.1 / |w j|, e j * z.2.2)) :=
      (hDsm j).comp (f := fun z : ℝ × ℝ × ℝ => (z.2.1, z.1 / |w j|, e j * z.2.2)) (by fun_prop)
    have hsupp : ∀ (y : ℝ) (q : ℝ × ℝ), y ∉ Icc (|w j| * (ε / 2)) (|w j| * (1 - ε / 2)) →
        cut ε (y / |w j|) • (A j (q.1, y / |w j|, e j * q.2) -
          A j (0, y / |w j|, e j * q.2)) = 0 := by
      intro y q hy
      apply hD0
      rintro ⟨h1, h2⟩
      exact hy ⟨by rwa [le_div_iff₀ hpos, mul_comm] at h1,
        by rwa [div_le_iff₀ hpos, mul_comm] at h2⟩
    have hb1 : |w j| * (1 - ε / 2) < 1 := by
      have h1 : |w j| * (1 - ε / 2) < |w j| * 1 := mul_lt_mul_of_pos_left (by linarith) hpos
      linarith [hw1 j]
    have h := contDiff_comp_fract hg (a := |w j| * (ε / 2)) (b := |w j| * (1 - ε / 2))
      (by positivity) hb1 hsupp
    exact h.comp (f := fun q : ℝ × ℝ × ℝ => (((sgn (w j) : ℤ) : ℝ) * (q.2.1 - α j), (q.1, q.2.2)))
      (by fun_prop)
  have hper_in : ∀ j u s t (k : ℤ) x, x ∈ Icc (0 : ℝ) 1 → s = α j + w j * x + k →
      per j (u, s, t) = cut ε x • (A j (u, x, e j * t) - A j (0, x, e j * t)) := by
    intro j u s t k x hx hs
    show cut ε (coord (α j) (w j) s) • _ = _
    rw [coord_eq (hw j) (hw1 j) hx.1 hx.2 hs]
  have hcoord_out : ∀ j s, (∀ (k : ℤ) x, x ∈ Icc (0 : ℝ) 1 → s ≠ α j + w j * x + k) →
      1 < coord (α j) (w j) s := by
    intro j s hs
    by_contra hle
    rw [not_lt] at hle
    exact hs _ _ ⟨coord_nonneg _ _ _, hle⟩ (eq_add_mul_coord (hw j) s)
  have hper_of_lt : ∀ j u s t, 1 < coord (α j) (w j) s → per j (u, s, t) = 0 := by
    intro j u s t hs
    exact hD0 j u _ _ fun h => by linarith [h.2]
  -- the values of the new bands on the windows and off them
  have hG_in : ∀ u j s t (k : ℤ) x, x ∈ Icc (0 : ℝ) 1 → s = α j + w j * x + k →
      (B (ι j) (s, t) + ∑ j', if ι j' = ι j then per j' (u, s, t) else 0) =
        B (ι j) (s, t) + cut ε x • (A j (u, x, e j * t) - A j (0, x, e j * t)) := by
    intro u j s t k x hx hs
    rw [Finset.sum_eq_single j, if_pos rfl, hper_in j u s t k x hx hs]
    · intro j' _ hne
      split_ifs with hι
      · apply hper_of_lt
        apply hcoord_out
        intro k' x' hx' hs'
        exact hne (hdisj j' j s k' k x' x hx' hx hι hs' hs)
      · rfl
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hG_in' : ∀ u j s t (k : ℤ) x, x ∈ Icc (0 : ℝ) 1 → s = α j + w j * x + k → |t| ≤ 1 →
      (B (ι j) (s, t) + ∑ j', if ι j' = ι j then per j' (u, s, t) else 0) =
        A j (u, x, e j * t) := by
    intro u j s t k x hx hs ht
    rw [hG_in u j s t k x hx hs, hBwin j s t k x hx hs ht,
      hDrect j u x (e j * t) hx.1 hx.2 (by rw [habs]; exact ht)]
    abel
  have hG_out : ∀ u i s t, (∀ j (k : ℤ) x, ι j = i → x ∈ Icc (0 : ℝ) 1 → s ≠ α j + w j * x + k) →
      (B i (s, t) + ∑ j, if ι j = i then per j (u, s, t) else 0) = B i (s, t) := by
    intro u i s t hs
    rw [Finset.sum_eq_zero, add_zero]
    intro j _
    split_ifs with hι
    · exact hper_of_lt j u s t (hcoord_out j s fun k x hx => hs j k x hι hx)
    · rfl
  -- off the windows the old bands miss the rectangles
  have hoff : ∀ u ∈ S, ∀ i s t, |t| ≤ 1 →
      (∀ j (k : ℤ) x, ι j = i → x ∈ Icc (0 : ℝ) 1 → s ≠ α j + w j * x + k) →
      ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, B i (s, t) ≠ A j (u, p) := by
    intro u hu i s t ht hs j p hp h
    obtain ⟨j', p', hp', h3⟩ := hrest u hu j p hp i s t ht h
    have h4 := hwin j' p'.1 p'.2 hp'.1.1 hp'.1.2 (abs_le.2 hp'.2)
    obtain ⟨hi, -, k, hk⟩ := hBinj _ _ _ _ _ _ (by rw [habs]; exact abs_le.2 hp'.2) ht
      (h4.trans h3.symm)
    exact hs j' k p'.1 hi hp'.1 hk
  have hmemrect : ∀ j x t, x ∈ Icc (0 : ℝ) 1 → |t| ≤ 1 →
      ((x, e j * t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun j x t hx ht =>
    ⟨hx, abs_le.1 (by rw [habs]; exact ht)⟩
  -- the family
  refine ⟨fun u i p => B i p + ∑ j, if ι j = i then per j (u, p) else 0, fun i => ?_, ?_, ?_,
    fun u j x t hx0 hx1 ht => ?_, fun u i s t hs => hG_out u i s t hs⟩
  · -- smoothness
    refine ((hBsm i).comp contDiff_snd).add (ContDiff.sum fun j _ => ?_)
    by_cases hj : ι j = i
    · simp only [hj, if_true]
      exact hpersm j
    · simp only [hj, if_false]
      exact contDiff_const
  · -- a family of bands at every parameter of `S`
    intro u hu
    rw [isBandFamily_iff_fderiv]
    have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        B i p + ∑ j, if ι j = i then per j (u, p) else 0 := by
      intro i
      refine (hBsm i).add (ContDiff.sum fun j _ => ?_)
      by_cases hj : ι j = i
      · simp only [hj, if_true]
        exact (hpersm j).comp (contDiff_const.prodMk contDiff_id)
      · simp only [hj, if_false]
        exact contDiff_const
    refine ⟨hsm, fun i s t => ?_, fun i s t ht => ?_, fun i i' s t s' t' ht ht' h => ?_⟩
    · -- periodic
      show B i (s + 1, t) + ∑ j, (if ι j = i then per j (u, s + 1, t) else 0) =
        B i (s, t) + ∑ j, if ι j = i then per j (u, s, t) else 0
      rw [hBper i s t]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      show (if ι j = i then cut ε (coord (α j) (w j) (s + 1)) • _ else 0) = _
      rw [coord_add_one]
    · -- immersion
      by_cases hin : ∃ (j : Fin m) (k : ℤ) (x : ℝ), ι j = i ∧ x ∈ Icc (0 : ℝ) 1 ∧
          s = α j + w j * x + k
      · obtain ⟨j, k, x, rfl, hx, hs⟩ := hin
        -- the band read in the coordinates of the window
        have hHsm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
            B (ι j) (α j + w j * p.1 + k, e j * p.2) +
              ∑ j', if ι j' = ι j then per j' (u, α j + w j * p.1 + k, e j * p.2) else 0 :=
          (hsm (ι j)).comp (f := fun p : ℝ × ℝ => (α j + w j * p.1 + k, e j * p.2)) (by fun_prop)
        have hHA : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
            B (ι j) (α j + w j * p.1 + k, e j * p.2) +
              ∑ j', (if ι j' = ι j then per j' (u, α j + w j * p.1 + k, e j * p.2) else 0) =
            A j (u, p) := by
          rintro ⟨x', t'⟩ ⟨hx', ht'⟩
          have h1 := hG_in' u j (α j + w j * x' + k) (e j * t') k x' hx' rfl
            (by rw [habs]; exact abs_le.2 ht')
          rw [hee] at h1
          exact h1
        have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
          (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
        have hmem := hmemrect j x t hx ht
        have hAu : ContDiff ℝ ∞ fun q : ℝ × ℝ => A j (u, q) :=
          (hA j).comp (contDiff_const.prodMk contDiff_id)
        have hHinj := himm u hu j _ hmem
        rw [← (hAu.differentiable (by simp)).differentiableAt.fderivWithin (hud _ hmem),
          ← fderivWithin_congr hHA (hHA _ hmem),
          (hHsm.differentiable (by simp)).differentiableAt.fderivWithin (hud _ hmem)] at hHinj
        -- back to the band
        have hxs : -(α j + k) / w j + 1 / w j * s = x := by
          rw [hs]
          field_simp [hw j]
          ring
        have h2 := injective_fderiv_comp_affine (a := -(α j + k) / w j) (c := 1 / w j) (e := e j)
          (q := (s, t)) (one_div_ne_zero (hw j)) (he0 j)
          ((hHsm.differentiable (by simp)).differentiableAt) (by
            show Injective (fderiv ℝ _ (-(α j + k) / w j + 1 / w j * s, e j * t))
            rw [hxs]
            exact hHinj)
        convert h2 using 3
        funext p
        have h3 : α j + w j * (-(α j + k) / w j + 1 / w j * p.1) + k = p.1 := by
          field_simp [hw j]
          ring
        simp only [h3, hee]
      · -- off the windows
        push Not at hin
        have hev : (fun p : ℝ × ℝ => B i p + ∑ j, if ι j = i then per j (u, p) else 0) =ᶠ[𝓝 (s, t)]
            B i := by
          have h1 : ∀ j, ∀ᶠ s' in 𝓝 s, ι j = i → 1 < coord (α j) (w j) s' := by
            intro j
            by_cases hι : ι j = i
            · filter_upwards [eventually_one_lt_coord (hw j)
                (hcoord_out j s fun k x hx => hin j k x hι hx)] with s' hs' _ using hs'
            · exact Filter.Eventually.of_forall fun s' h => absurd h hι
          have h2 : ∀ᶠ s' in 𝓝 s, ∀ j, ι j = i → 1 < coord (α j) (w j) s' :=
            Filter.eventually_all.2 h1
          have h3 : ∀ᶠ p in 𝓝 ((s, t) : ℝ × ℝ), ∀ j, ι j = i → 1 < coord (α j) (w j) p.1 :=
            (continuous_fst.tendsto ((s, t) : ℝ × ℝ)).eventually h2
          filter_upwards [h3] with p hp
          rw [Finset.sum_eq_zero, add_zero]
          intro j _
          split_ifs with hι
          · exact hper_of_lt j u p.1 p.2 (hp j hι)
          · rfl
        rw [hev.fderiv_eq]
        exact hBimm i s t ht
    · -- injectivity
      have h' : (B i (s, t) + ∑ j, if ι j = i then per j (u, s, t) else 0) =
          B i' (s', t') + ∑ j, if ι j = i' then per j (u, s', t') else 0 := h
      by_cases hin : ∃ (j : Fin m) (k : ℤ) (x : ℝ), ι j = i ∧ x ∈ Icc (0 : ℝ) 1 ∧
          s = α j + w j * x + k
      · obtain ⟨j, k, x, rfl, hx, hs⟩ := hin
        rw [hG_in' u j s t k x hx hs ht] at h'
        by_cases hin' : ∃ (j' : Fin m) (k' : ℤ) (x' : ℝ), ι j' = i' ∧ x' ∈ Icc (0 : ℝ) 1 ∧
            s' = α j' + w j' * x' + k'
        · obtain ⟨j', k', x', rfl, hx', hs'⟩ := hin'
          rw [hG_in' u j' s' t' k' x' hx' hs' ht'] at h'
          obtain ⟨rfl, h2⟩ := hinj u hu j j' _ (hmemrect j x t hx ht) _
            (hmemrect j' x' t' hx' ht') h'
          have hxx : x = x' := congrArg Prod.fst h2
          have htt : e j * t = e j * t' := congrArg Prod.snd h2
          refine ⟨rfl, mul_left_cancel₀ (he0 j) htt, k' - k, ?_⟩
          rw [hs', hs, hxx]
          push_cast
          ring
        · push Not at hin'
          rw [hG_out u i' s' t' fun j' k' x' hι hx' => hin' j' k' x' hι hx'] at h'
          exact absurd h'.symm (hoff u hu i' s' t' ht'
            (fun j' k' x' hι hx' => hin' j' k' x' hι hx') j _ (hmemrect j x t hx ht))
      · push Not at hin
        rw [hG_out u i s t fun j k x hι hx => hin j k x hι hx] at h'
        by_cases hin' : ∃ (j' : Fin m) (k' : ℤ) (x' : ℝ), ι j' = i' ∧ x' ∈ Icc (0 : ℝ) 1 ∧
            s' = α j' + w j' * x' + k'
        · obtain ⟨j', k', x', rfl, hx', hs'⟩ := hin'
          rw [hG_in' u j' s' t' k' x' hx' hs' ht'] at h'
          exact absurd h' (hoff u hu i s t ht (fun j k x hι hx => hin j k x hι hx) j' _
            (hmemrect j' x' t' hx' ht'))
        · push Not at hin'
          rw [hG_out u i' s' t' fun j' k' x' hι hx' => hin' j' k' x' hι hx'] at h'
          exact hBinj i i' s t s' t' ht ht' h'
  · -- the band sets
    intro u hu
    ext y
    simp only [bandSet, mem_ofPred_eq, mem_union, mem_sdiff, mem_iUnion, mem_image]
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      by_cases hin : ∃ (j : Fin m) (k : ℤ) (x : ℝ), ι j = i ∧ x ∈ Icc (0 : ℝ) 1 ∧
          s = α j + w j * x + k
      · obtain ⟨j, k, x, rfl, hx, hs⟩ := hin
        exact Or.inr ⟨j, (x, e j * t), hmemrect j x t hx ht, (hG_in' u j s t k x hx hs ht).symm⟩
      · push Not at hin
        have h1 := hG_out u i s t fun j k x hι hx => hin j k x hι hx
        refine Or.inl ⟨⟨i, s, t, ht, h1.symm⟩, ?_⟩
        rintro ⟨j, p, hp, h⟩
        exact hoff 0 h0S i s t ht (fun j k x hι hx => hin j k x hι hx) j p hp (h1.symm.trans h.symm)
    · rintro (⟨⟨i, s, t, ht, rfl⟩, hnot⟩ | ⟨j, p, hp, rfl⟩)
      · have hout : ∀ j (k : ℤ) x, ι j = i → x ∈ Icc (0 : ℝ) 1 → s ≠ α j + w j * x + k := by
          intro j k x hι hx hs
          subst hι
          exact hnot ⟨j, (x, e j * t), hmemrect j x t hx ht, (hBwin j s t k x hx hs ht).symm⟩
        exact ⟨i, s, t, ht, hG_out u i s t hout⟩
      · refine ⟨ι j, α j + w j * p.1 + (0 : ℤ), e j * p.2, by rw [habs]; exact abs_le.2 hp.2, ?_⟩
        have h1 := hG_in' u j (α j + w j * p.1 + (0 : ℤ)) (e j * p.2) 0 p.1 hp.1 rfl
          (by rw [habs]; exact abs_le.2 hp.2)
        rw [hee] at h1
        exact h1
  · -- the rectangles are windows of the new bands
    have h1 := hG_in' u j (α j + w j * x + (0 : ℤ)) (e j * t) 0 x ⟨hx0, hx1⟩ rfl
      (by rw [habs]; exact ht)
    rw [hee] at h1
    rw [← h1]
    simp

/-- **Replacing windows of a family of bands, in a family.**  Let `B` be a family of bands and
let rectangles `A j`, depending smoothly on a parameter `u`, be at `u = 0` lengthwise windows of
bands of `B`: `B (ι j) (α j + w j * x, e j * t) = A j (0, x, t)` on `[0, 1] × [-1, 1]`.  Suppose
that the rectangles do not depend on `u` near their two ends, to the depth `ε`, and that for
every `u` in `[0, 1]` they are immersed, embedded, pairwise disjoint, and meet the bands of `B`
only in points of the windows.  Then replacing the windows by the rectangles at the parameter `u`
gives a deformation of bands: its band set at `u` is the band set of `B` without the windows,
together with the rectangles at `u`. -/
theorem exists_isBandDeformation {N m : ℕ} {B : Fin N → ℝ × ℝ → V}
    (hB : IsBandFamily 𝓘(ℝ, V) B) (A : Fin m → ℝ × ℝ × ℝ → V) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    {ε : ℝ} (hε : 0 < ε) (ι : Fin m → Fin N) (α w e : Fin m → ℝ) (hw : ∀ j, w j ≠ 0)
    (he : ∀ j, |e j| = 1)
    (hwin : ∀ j x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 →
      B (ι j) (α j + w j * x, e j * t) = A j (0, x, t))
    (hend : ∀ j u x t, 0 ≤ x → x ≤ 1 → x ≤ ε ∨ 1 - ε ≤ x → |t| ≤ 1 →
      A j (u, x, t) = A j (0, x, t))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Injective (fderiv ℝ (fun q : ℝ × ℝ => A j (u, q)) p))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A j (u, p) = A j' (u, p') → j = j' ∧ p = p')
    (hrest : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ i s t,
      |t| ≤ 1 → B i (s, t) = A j (u, p) →
        ∃ j', ∃ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, B i (s, t) = A j' (0, p')) :
    ∃ G : ℝ → Fin N → ℝ × ℝ → V, IsBandDeformation 𝓘(ℝ, V) G ∧
      ∀ u ∈ Icc (0 : ℝ) 1, bandSet (G u) =
        (bandSet B \ ⋃ j, (fun q : ℝ × ℝ => A j (0, q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
          ⋃ j, (fun q : ℝ × ℝ => A j (u, q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨G, hsm, hband, hset, -, -⟩ := exists_bands_of_windows hB A hA hε ι α w e hw he hwin hend
    (S := Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ himm hinj hrest
  exact ⟨G, ⟨fun i => contMDiff_iff_contDiff.2 (hsm i), hband⟩, hset⟩

end WindowReplacement

end Skein
