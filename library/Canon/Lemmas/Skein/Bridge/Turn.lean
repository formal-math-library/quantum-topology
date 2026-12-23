/-
The germ of the turned crossing: the bands of a flat crossing turned about their cores.
-/
import Canon.Lemmas.Skein.Bridge.Angle
import Canon.Lemmas.Skein.Pictures
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The germ of the turned crossing

A family of bands `b` which meets a coordinate ball `φ` in the two flat bands of the standard
crossing is changed, inside the ball, into the two turned strips `Skein.Bridge.turnedOver` and
`Skein.Bridge.turnedUnder`: near the two ends of the ball the turned strips are the flat bands,
so the change is smooth.  The new maps are defined for all parameters; they are the old bands
and the turned strips for the parameters `|t| ≤ 1 / 2` across the bands.

## Main definitions

* `Skein.Bridge.smoothClamp`: a smooth function with values in `[-1, 1]`, the identity on
  `[-1 / 2, 1 / 2]`.

## Main results

* `Skein.Bridge.contDiff_smoothClamp`, `Skein.Bridge.smoothClamp_of_abs_le`,
  `Skein.Bridge.abs_smoothClamp_le`: the clamp is smooth, the identity near `0`, and bounded.
* `Skein.Bridge.exists_turnedGerm`: the germ of the turned crossing.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace Bridge

/-! ### A smooth clamp -/

/-- A smooth function with values in `[-1, 1]` which is the identity on `[-1 / 2, 1 / 2]` and
vanishes off `(-1, 1)`. -/
def smoothClamp (t : ℝ) : ℝ :=
  t * Real.smoothTransition ((4 - 4 * (t * t)) / 3)

/-- The smooth clamp is a smooth function. -/
theorem contDiff_smoothClamp : ContDiff ℝ ∞ smoothClamp := by
  unfold smoothClamp
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_id.mul contDiff_id))).div_const _))

/-- The smooth clamp is the identity on `[-1 / 2, 1 / 2]`. -/
theorem smoothClamp_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) : smoothClamp t = t := by
  have h : t * t ≤ 1 / 4 := by
    have := abs_le.1 ht
    nlinarith [this.1, this.2]
  unfold smoothClamp
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- The smooth clamp has its values in `[-1, 1]`. -/
theorem abs_smoothClamp_le (t : ℝ) : |smoothClamp t| ≤ 1 := by
  unfold smoothClamp
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  rcases le_or_gt |t| 1 with h | h
  · calc |t| * Real.smoothTransition ((4 - 4 * (t * t)) / 3) ≤ 1 * 1 :=
          mul_le_mul h (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
            zero_le_one
      _ = 1 := one_mul 1
  · have h2 : 1 ≤ t * t := by
      rcases lt_abs.1 h with h | h <;> nlinarith
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), mul_zero]
    exact zero_le_one

/-! ### The germ of the turned crossing -/

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-- A band has every integer as a period in its lengthwise parameter. -/
private theorem apply_add_intCast (hb : IsBandFamily J b) (i : Fin n) (s t : ℝ) (k : ℤ) :
    b i (s + k, t) = b i (s, t) := by
  have h : Function.Periodic (fun s => b i (s, t)) 1 := fun s => hb.2.1 i s t
  have := h.int_mul k s
  simpa using this

/-- The cores of the two flat bands of the standard crossing, for the lengthwise coordinates of
absolute value at most `17 / 6`: the part of the cores along which the bands are turned. -/
private def coreArcs : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun x : ℝ => overStrip (x, 0)) '' Icc (-(17 / 6)) (17 / 6) ∪
    (fun y : ℝ => underStrip (y, 0)) '' Icc (-(17 / 6)) (17 / 6)

private theorem isCompact_coreArcs : IsCompact coreArcs :=
  (isCompact_Icc.image (continuous_overStrip.comp (continuous_id.prodMk continuous_const))).union
    (isCompact_Icc.image (continuous_underStrip.comp (continuous_id.prodMk continuous_const)))

private theorem coreArcs_subset : coreArcs ⊆ standardBall := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact overStrip_mem_standardBall
      (mk_mem_prod ⟨by linarith [hx.1], by linarith [hx.2]⟩ h0)
  · exact underStrip_mem_standardBall
      (mk_mem_prod ⟨by linarith [hy.1], by linarith [hy.2]⟩ h0)

/-- The lengthwise coordinate of a point of the window of the upper band is determined by the
parameter of the band. -/
private theorem over_eq_of_eq (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    {x x' : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) (hx' : x' ∈ Icc (-3 : ℝ) 3) {k k' : ℤ}
    (h : t₁ + c₁ * x + k = t₁ + c₁ * x' + k') : x = x' := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e1 := hover x hx 0 h0
  have e2 := hover x' hx' 0 h0
  rw [mul_zero] at e1 e2
  have e3 : b i₁ (t₁ + c₁ * x, 0) = b i₁ (t₁ + c₁ * x', 0) := by
    have : t₁ + c₁ * x = t₁ + c₁ * x' + ((k' - k : ℤ) : ℝ) := by push_cast; linarith
    rw [this, apply_add_intCast hb]
  have e4 := hinj (overStrip_mem_standardBall (mk_mem_prod hx h0))
    (overStrip_mem_standardBall (mk_mem_prod hx' h0)) (e1.symm.trans (e3.trans e2))
  exact (Prod.ext_iff.1 (overStrip_injective e4)).1

/-- The lengthwise coordinate of a point of the window of the lower band is determined by the
parameter of the band. -/
private theorem under_eq_of_eq (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    {y y' : ℝ} (hy : y ∈ Icc (-3 : ℝ) 3) (hy' : y' ∈ Icc (-3 : ℝ) 3) {k k' : ℤ}
    (h : t₂ + c₂ * y + k = t₂ + c₂ * y' + k') : y = y' := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e1 := hunder y hy 0 h0
  have e2 := hunder y' hy' 0 h0
  rw [mul_zero] at e1 e2
  have e3 : b i₂ (t₂ + c₂ * y, 0) = b i₂ (t₂ + c₂ * y', 0) := by
    have : t₂ + c₂ * y = t₂ + c₂ * y' + ((k' - k : ℤ) : ℝ) := by push_cast; linarith
    rw [this, apply_add_intCast hb]
  have e4 := hinj (underStrip_mem_standardBall (mk_mem_prod hy h0))
    (underStrip_mem_standardBall (mk_mem_prod hy' h0)) (e1.symm.trans (e3.trans e2))
  exact (Prod.ext_iff.1 (underStrip_injective e4)).1

/-- The windows of the two bands of the crossing have no parameter in common. -/
private theorem over_ne_under (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hi : i₁ = i₂) {x y : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) (hy : y ∈ Icc (-3 : ℝ) 3) {k k' : ℤ}
    (h : t₁ + c₁ * x + k = t₂ + c₂ * y + k') : False := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e1 := hover x hx 0 h0
  have e2 := hunder y hy 0 h0
  rw [mul_zero] at e1 e2
  have e3 : b i₁ (t₁ + c₁ * x, 0) = b i₂ (t₂ + c₂ * y, 0) := by
    have : t₁ + c₁ * x = t₂ + c₂ * y + ((k' - k : ℤ) : ℝ) := by push_cast; linarith
    rw [this, apply_add_intCast hb, hi]
  have e4 := hinj (overStrip_mem_standardBall (mk_mem_prod hx h0))
    (underStrip_mem_standardBall (mk_mem_prod hy h0)) (e1.symm.trans (e3.trans e2))
  exact overStrip_ne_underStrip (p := (x, 0)) (q := (y, 0)) h0 e4

open Classical in
/-- The germ of the turned crossing, defined for all parameters: in the window of the upper band
the turned upper strip, in the window of the lower band the turned lower strip, elsewhere the
band `b i`, with the parameter across the band clamped to `[-1, 1]`. -/
private def turnedGerm (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (i₁ i₂ : Fin n) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ) (i : Fin n) (p : ℝ × ℝ) : M :=
  if h : i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, p.1 = t₁ + c₁ * x + k then
    φ (turnedOver e₁ (h.2.choose, smoothClamp p.2))
  else if h' : i = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, p.1 = t₂ + c₂ * y + k then
    φ (turnedUnder e₂ (h'.2.choose, smoothClamp p.2))
  else b i (p.1, smoothClamp p.2)

private theorem turnedGerm_over (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) (k : ℤ) (t : ℝ) :
    turnedGerm b φ i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ (t₁ + c₁ * x + k, t) =
      φ (turnedOver e₁ (x, smoothClamp t)) := by
  have h : i₁ = i₁ ∧ ∃ x' ∈ Icc (-3 : ℝ) 3, ∃ k' : ℤ,
      (t₁ + c₁ * x + k, t).1 = t₁ + c₁ * x' + k' := ⟨rfl, x, hx, k, rfl⟩
  rw [turnedGerm, dif_pos h]
  obtain ⟨hx', k', hk'⟩ := h.2.choose_spec
  rw [← over_eq_of_eq hb hinj hover hx hx' hk']

private theorem turnedGerm_under (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    {y : ℝ} (hy : y ∈ Icc (-3 : ℝ) 3) (k : ℤ) (t : ℝ) :
    turnedGerm b φ i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ (t₂ + c₂ * y + k, t) =
      φ (turnedUnder e₂ (y, smoothClamp t)) := by
  have h1 : ¬(i₂ = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k' : ℤ,
      (t₂ + c₂ * y + k, t).1 = t₁ + c₁ * x + k') := by
    rintro ⟨hi, x, hx, k', hk'⟩
    exact over_ne_under hb hinj hover hunder hi.symm hx hy hk'.symm
  have h2 : i₂ = i₂ ∧ ∃ y' ∈ Icc (-3 : ℝ) 3, ∃ k' : ℤ,
      (t₂ + c₂ * y + k, t).1 = t₂ + c₂ * y' + k' := ⟨rfl, y, hy, k, rfl⟩
  rw [turnedGerm, dif_neg h1, dif_pos h2]
  obtain ⟨hy', k', hk'⟩ := h2.2.choose_spec
  rw [← under_eq_of_eq hb hinj hunder hy hy' hk']

omit [TopologicalSpace M] in
private theorem turnedGerm_of_not (i : Fin n) (p : ℝ × ℝ)
    (h1 : ¬(i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, p.1 = t₁ + c₁ * x + k))
    (h2 : ¬(i = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, p.1 = t₂ + c₂ * y + k)) :
    turnedGerm b φ i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i p = b i (p.1, smoothClamp p.2) := by
  rw [turnedGerm, dif_neg h1, dif_neg h2]

/-- Over a core point off the turned part of the cores, the germ is the band `b i`. -/
private theorem turnedGerm_of_notMem (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (i : Fin n) (s t : ℝ) (h : b i (s, 0) ∉ φ '' coreArcs) :
    turnedGerm b φ i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i (s, t) = b i (s, smoothClamp t) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  by_cases h1 : i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, s = t₁ + c₁ * x + k
  · obtain ⟨rfl, x, hx, k, rfl⟩ := h1
    rw [turnedGerm_over hb hinj hover hx, apply_add_intCast hb]
    have hx' : 17 / 6 ≤ |x| := by
      by_contra hlt
      rw [not_le] at hlt
      apply h
      refine ⟨overStrip (x, 0), Or.inl ⟨x, abs_le.1 hlt.le, rfl⟩, ?_⟩
      have := hover x hx 0 h0
      rw [mul_zero] at this
      rw [apply_add_intCast hb]
      exact this.symm
    have hs : e₁ * smoothClamp t ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 (by rw [abs_mul, he₁, one_mul]; exact abs_smoothClamp_le t)
    have he : e₁ * e₁ = 1 := by rw [← abs_mul_abs_self, he₁, one_mul]
    rw [turnedOver_of_le_abs e₁ hx', ← hover x hx _ hs, ← mul_assoc, he, one_mul]
  · by_cases h2 : i = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, s = t₂ + c₂ * y + k
    · obtain ⟨rfl, y, hy, k, rfl⟩ := h2
      rw [turnedGerm_under hb hinj hover hunder hy, apply_add_intCast hb]
      have hy' : 17 / 6 ≤ |y| := by
        by_contra hlt
        rw [not_le] at hlt
        apply h
        refine ⟨underStrip (y, 0), Or.inr ⟨y, abs_le.1 hlt.le, rfl⟩, ?_⟩
        have := hunder y hy 0 h0
        rw [mul_zero] at this
        rw [apply_add_intCast hb]
        exact this.symm
      have hs : e₂ * smoothClamp t ∈ Icc (-1 : ℝ) 1 :=
        abs_le.1 (by rw [abs_mul, he₂, one_mul]; exact abs_smoothClamp_le t)
      have he : e₂ * e₂ = 1 := by rw [← abs_mul_abs_self, he₂, one_mul]
      rw [turnedUnder_of_le_abs e₂ hy', ← hunder y hy _ hs, ← mul_assoc, he, one_mul]
    · exact turnedGerm_of_not i (s, t) h1 h2

end Germ

section Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-- The germ of the turned crossing: a germ of bands with the cores of the flat bands `b`, equal
to `b` off the ball and to the turned strips inside, for the parameters `|t| ≤ 1 / 2` of the
transversals.  The last hypothesis, that the bands meet the ball in the standard crossing, is
not used: it is kept so that the statement has the hypotheses of its companions. -/
theorem exists_turnedGerm [T2Space M] (hb : IsBandFamily J b)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ) (hinj : InjOn φ standardBall)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (_hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) :
    ∃ g : Fin n → ℝ × ℝ → M, (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (g i)) ∧
      (∀ i s t, g i (s + 1, t) = g i (s, t)) ∧
      (∀ i s t, |t| ≤ 1 / 2 → b i (s, 0) ∉ φ '' standardBall → g i (s, t) = b i (s, t)) ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
        g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t))) ∧
      ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
        g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨turnedGerm b φ i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂, fun i p => ?_, fun i s t => ?_,
    fun i s t ht hs => ?_, fun x hx t ht => ?_, fun y hy t ht => ?_⟩
  · by_cases hp : b i (p.1, 0) ∈ φ '' coreArcs
    · obtain ⟨c, hc, hcp⟩ := hp
      rcases hc with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · have hx3 : x ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have e1 := hover x hx3 0 h0
        rw [mul_zero] at e1
        obtain ⟨hi, -, k, hk⟩ := hb.2.2.2.1 i i₁ p.1 0 (t₁ + c₁ * x) 0 (by norm_num)
          (by norm_num) (hcp.symm.trans e1.symm)
        subst hi
        have hU : {q : ℝ × ℝ | |(q.1 - t₁ + k) / c₁| < 3} ∈ 𝓝 p := by
          refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
          have hxe : (p.1 - t₁ + k) / c₁ = x := by
            rw [div_eq_iff hc₁]
            linarith
          show |(p.1 - t₁ + k) / c₁| < 3
          rw [hxe, abs_lt]
          constructor <;> linarith [hx.1, hx.2]
        have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ =>
            φ (turnedOver e₁ ((q.1 - t₁ + k) / c₁, smoothClamp q.2)) :=
          hφ.comp ((contDiff_turnedOver e₁).comp
            ((((contDiff_fst.sub contDiff_const).add contDiff_const).div_const c₁).prodMk
              (contDiff_smoothClamp.comp contDiff_snd))).contMDiff
        refine hsm.contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [hU] with q hq
        have hq3 : (q.1 - t₁ + k) / c₁ ∈ Icc (-3 : ℝ) 3 :=
          ⟨(abs_lt.1 hq).1.le, (abs_lt.1 hq).2.le⟩
        have hqe : q = (t₁ + c₁ * ((q.1 - t₁ + k) / c₁) + ((-k : ℤ) : ℝ), q.2) := by
          refine Prod.ext ?_ rfl
          show q.1 = t₁ + c₁ * ((q.1 - t₁ + k) / c₁) + ((-k : ℤ) : ℝ)
          rw [mul_div_cancel₀ _ hc₁]
          push_cast
          ring
        have h := turnedGerm_over (i₂ := i₂) (t₂ := t₂) (c₂ := c₂) (e₂ := e₂) hb hinj hover hq3
          (-k) q.2
        rw [← hqe] at h
        exact h
      · have hy3 : y ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have e1 := hunder y hy3 0 h0
        rw [mul_zero] at e1
        obtain ⟨hi, -, k, hk⟩ := hb.2.2.2.1 i i₂ p.1 0 (t₂ + c₂ * y) 0 (by norm_num)
          (by norm_num) (hcp.symm.trans e1.symm)
        subst hi
        have hU : {q : ℝ × ℝ | |(q.1 - t₂ + k) / c₂| < 3} ∈ 𝓝 p := by
          refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
          have hye : (p.1 - t₂ + k) / c₂ = y := by
            rw [div_eq_iff hc₂]
            linarith
          show |(p.1 - t₂ + k) / c₂| < 3
          rw [hye, abs_lt]
          constructor <;> linarith [hy.1, hy.2]
        have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ =>
            φ (turnedUnder e₂ ((q.1 - t₂ + k) / c₂, smoothClamp q.2)) :=
          hφ.comp ((contDiff_turnedUnder e₂).comp
            ((((contDiff_fst.sub contDiff_const).add contDiff_const).div_const c₂).prodMk
              (contDiff_smoothClamp.comp contDiff_snd))).contMDiff
        refine hsm.contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [hU] with q hq
        have hq3 : (q.1 - t₂ + k) / c₂ ∈ Icc (-3 : ℝ) 3 :=
          ⟨(abs_lt.1 hq).1.le, (abs_lt.1 hq).2.le⟩
        have hqe : q = (t₂ + c₂ * ((q.1 - t₂ + k) / c₂) + ((-k : ℤ) : ℝ), q.2) := by
          refine Prod.ext ?_ rfl
          show q.1 = t₂ + c₂ * ((q.1 - t₂ + k) / c₂) + ((-k : ℤ) : ℝ)
          rw [mul_div_cancel₀ _ hc₂]
          push_cast
          ring
        have h := turnedGerm_under hb hinj hover hunder hq3 (-k) q.2
        rw [← hqe] at h
        exact h
    · have hcl : IsClosed (φ '' coreArcs) := (isCompact_coreArcs.image hφ.continuous).isClosed
      have hU : {q : ℝ × ℝ | b i (q.1, 0) ∉ φ '' coreArcs} ∈ 𝓝 p :=
        (hcl.isOpen_compl.preimage ((hb.1 i).continuous.comp
          (continuous_fst.prodMk continuous_const))).mem_nhds hp
      have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ => b i (q.1, smoothClamp q.2) :=
        (hb.1 i).comp (contDiff_fst.prodMk (contDiff_smoothClamp.comp contDiff_snd)).contMDiff
      refine hsm.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU] with q hq
      exact turnedGerm_of_notMem hb hinj he₁ he₂ hover hunder i q.1 q.2 hq
  · by_cases h1 : i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, s = t₁ + c₁ * x + k
    · obtain ⟨rfl, x, hx, k, rfl⟩ := h1
      have hk : t₁ + c₁ * x + (k : ℝ) + 1 = t₁ + c₁ * x + ((k + 1 : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hk, turnedGerm_over hb hinj hover hx, turnedGerm_over hb hinj hover hx]
    · by_cases h2 : i = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, s = t₂ + c₂ * y + k
      · obtain ⟨rfl, y, hy, k, rfl⟩ := h2
        have hk : t₂ + c₂ * y + (k : ℝ) + 1 = t₂ + c₂ * y + ((k + 1 : ℤ) : ℝ) := by
          push_cast
          ring
        rw [hk, turnedGerm_under hb hinj hover hunder hy,
          turnedGerm_under hb hinj hover hunder hy]
      · have h1' : ¬(i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, s + 1 = t₁ + c₁ * x + k) := by
          rintro ⟨hi, x, hx, k, hk⟩
          exact h1 ⟨hi, x, hx, k - 1, by push_cast; linarith⟩
        have h2' : ¬(i = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, s + 1 = t₂ + c₂ * y + k) := by
          rintro ⟨hi, y, hy, k, hk⟩
          exact h2 ⟨hi, y, hy, k - 1, by push_cast; linarith⟩
        rw [turnedGerm_of_not i (s + 1, t) h1' h2', turnedGerm_of_not i (s, t) h1 h2]
        exact hb.2.1 i s _
  · rw [turnedGerm_of_notMem hb hinj he₁ he₂ hover hunder i s t
      (fun h => hs (image_mono coreArcs_subset h)), smoothClamp_of_abs_le ht]
  · have h := turnedGerm_over (i₂ := i₂) (t₂ := t₂) (c₂ := c₂) (e₂ := e₂) hb hinj hover hx 0 t
    rw [Int.cast_zero, add_zero, smoothClamp_of_abs_le ht] at h
    exact h
  · have h := turnedGerm_under hb hinj hover hunder hy 0 t
    rw [Int.cast_zero, add_zero, smoothClamp_of_abs_le ht] at h
    exact h

end Turn

end Bridge

end Skein
