/-
The band of the kink in the source of the exponential polar covering.
-/
import Canon.Lemmas.Skein.Kink.Chart
import Canon.Lemmas.Skein.Kink.Zigzag
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Analysis.PlanePartials

/-!
# The band of the kink

A closed curve with one kink winds twice around the third axis of `ℝ³` and crosses itself once.
In the source of the exponential polar covering `Skein.Kink.cover` it is the graph of the zigzag
`Skein.Kink.zig`; the band `Skein.Kink.kinkBand` about this graph rises over the band of the
next turn where they cross.  This file shows that it is a family of bands modulo the lattice of
the covering, that near the crossing it is made of the two bands of the standard crossing, and
describes the set it sweeps out.

## Main definitions and results

* `Skein.Kink.kinkBand`: the band of the kink.
* `Skein.Kink.isBandFamilyMod_kinkBand`: it is a family of bands modulo the lattice.
* `Skein.Kink.kinkBand_over`, `Skein.Kink.kinkBand_under`: it contains the upper band of the
  standard crossing, and a translate of the lower band.
* `Skein.Kink.bandSet_kinkBand`, `Skein.Kink.saturation_strand`: the set swept out by the band,
  and the union `Skein.Kink.coverCrossing` of its translates.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.Kink

/-- The lengthwise coordinate of the band of the kink: the point `(τ, s)` of the band lies over
the point `384 τ + ε s / 4` of the axis of the zigzag, where `ε` is `1` near the integers and
`-1` near the half-integers.  The shear by `ε s / 4` makes the cross-sections of the band
perpendicular to its core where the core is a straight line of slope `1` or `-1`. -/
def glide (q : ℝ × ℝ) : ℝ :=
  384 * q.1 + squareWave (4 * q.1) * q.2 / 4

/-- The lengthwise coordinate is smooth. -/
theorem contDiff_glide : ContDiff ℝ ∞ glide :=
  (contDiff_const.mul contDiff_fst).add
    (((contDiff_squareWave.comp (contDiff_const.mul contDiff_fst)).mul contDiff_snd).div_const 4)

/-- The lengthwise coordinate grows by `384` when the band is run through once. -/
theorem glide_add_one (τ s : ℝ) : glide (τ + 1, s) = glide (τ, s) + 384 := by
  unfold glide
  have h : 4 * (τ + 1) = 4 * τ + 2 + 2 := by ring
  simp only
  rw [h, squareWave_add_two, squareWave_add_two]
  ring

/-- The lengthwise coordinate grows by `384 k` when the band is run through `k` times. -/
theorem glide_add_int (τ s : ℝ) (k : ℤ) : glide (τ + k, s) = glide (τ, s) + 384 * k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : τ + ((n : ℤ) + 1 : ℤ) = τ + (n : ℤ) + 1 := by push_cast; ring
    rw [h, glide_add_one, ih]
    push_cast
    ring
  | pred n ih =>
    have h : τ + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = τ + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have h2 := glide_add_one (τ + ((-(n : ℤ) - 1 : ℤ) : ℝ)) s
    rw [h, ih] at h2
    push_cast at h2 ⊢
    linarith

/-- The derivative of the lengthwise coordinate along the band. -/
theorem hasDerivAt_glide_fst (τ s : ℝ) :
    HasDerivAt (fun t => glide (t, s)) (384 + deriv squareWave (4 * τ) * s) τ := by
  have h1 : HasDerivAt (fun t : ℝ => 4 * t) 4 τ := by
    simpa using (hasDerivAt_id τ).const_mul 4
  have hw : HasDerivAt squareWave (deriv squareWave (4 * τ)) (4 * τ) :=
    (contDiff_squareWave.differentiable (by simp) _).hasDerivAt
  have h2 := ((hw.comp τ h1).mul_const s).div_const 4
  have h3 := ((hasDerivAt_id τ).const_mul 384).add h2
  have e : 384 * 1 + deriv squareWave (4 * τ) * 4 * s / 4 = 384 + deriv squareWave (4 * τ) * s := by
    ring
  rw [e] at h3
  exact h3

/-- The derivative of the lengthwise coordinate across the band. -/
theorem hasDerivAt_glide_snd (τ s : ℝ) :
    HasDerivAt (fun t => glide (τ, t)) (squareWave (4 * τ) / 4) s := by
  have h := (((hasDerivAt_id s).const_mul (squareWave (4 * τ))).div_const 4).const_add (384 * τ)
  simp only [glide]
  simpa using h

/-- On the band the lengthwise coordinate has positive derivative along the band. -/
theorem glide_deriv_pos (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    0 < 384 + deriv squareWave (4 * τ) * s := by
  have h := abs_deriv_squareWave_le (4 * τ)
  have : |deriv squareWave (4 * τ) * s| ≤ 48 := by
    rw [abs_mul]
    calc |deriv squareWave (4 * τ)| * |s| ≤ 48 * 1 :=
          mul_le_mul h hs (abs_nonneg _) (by norm_num)
      _ = 48 := by norm_num
  linarith [(abs_le.1 this).1]

/-- On the band the lengthwise coordinate is strictly increasing along the band. -/
theorem strictMono_glide {s : ℝ} (hs : |s| ≤ 1) : StrictMono fun τ => glide (τ, s) :=
  strictMono_of_hasDerivAt_pos (fun τ => hasDerivAt_glide_fst τ s) fun τ => glide_deriv_pos τ hs

/-- The lengthwise coordinate takes every value on every line across the band. -/
theorem surjective_glide (s : ℝ) : Function.Surjective fun τ => glide (τ, s) := by
  intro v
  have hc : Continuous fun τ : ℝ => glide (τ, s) :=
    contDiff_glide.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v - glide (0, s) < 384 * k := by
    obtain ⟨k, hk⟩ := exists_int_gt ((v - glide (0, s)) / 384)
    exact ⟨k, by rw [div_lt_iff₀ (by norm_num)] at hk; linarith⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, 384 * (j : ℝ) < v - glide (0, s) := by
    obtain ⟨j, hj⟩ := exists_int_lt ((v - glide (0, s)) / 384)
    exact ⟨j, by rw [lt_div_iff₀ (by norm_num)] at hj; linarith⟩
  have h1 : glide ((j : ℝ), s) < v := by
    have := glide_add_int 0 s j
    rw [zero_add] at this
    linarith
  have h2 : v < glide ((k : ℝ), s) := by
    have := glide_add_int 0 s k
    rw [zero_add] at this
    linarith
  have hjk : (j : ℝ) ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (384 : ℝ) * k < 384 * j := by linarith
    linarith
  obtain ⟨τ, -, hτ⟩ := intermediate_value_Icc hjk hc.continuousOn ⟨h1.le, h2.le⟩
  exact ⟨τ, hτ⟩

/-- Near the beginning of the band the lengthwise coordinate is `t + s / 4`. -/
theorem glide_over {t : ℝ} (ht : |t| ≤ 3) (s : ℝ) : glide (t / 384, s) = t + s / 4 := by
  unfold glide
  simp only
  rw [squareWave_of_abs_le]
  · ring
  · have e : 4 * (t / 384) = t / 96 := by ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96), div_le_iff₀ (by norm_num)]
    linarith

/-- Near the middle of the band the lengthwise coordinate is `192 + t - s / 4`. -/
theorem glide_under {t : ℝ} (ht : |t| ≤ 3) (s : ℝ) :
    glide (1 / 2 + t / 384, s) = 192 + t - s / 4 := by
  unfold glide
  simp only
  have e : 4 * (1 / 2 + t / 384) = t / 96 + 2 := by ring
  rw [e, squareWave_add_two, squareWave_of_abs_le]
  · ring
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 96), div_le_iff₀ (by norm_num)]
    linarith

/-- The band of the kink in the source of the exponential polar covering.  In the coordinates
`u = x - y`, `v = x + y` its core is the graph `u = zig v` of the zigzag, the band is the set
`|u - zig v| ≤ 1/2`, and its height is `sgn v * hill ((u + zig v) / 2)`: the band rises where the
zigzag crosses the axis `u = 0` upwards and dips where it crosses it downwards.  The point
`kinkBand (τ, s)` has `v = glide (τ, s)` and `u = zig v - s / 2`. -/
def kinkBand (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(glide q + zig (glide q) - q.2 / 2) / 2, (glide q - zig (glide q) + q.2 / 2) / 2,
    sgn (glide q) * hill (zig (glide q) - q.2 / 4)]

/-- The first coordinate of a point of the band of the kink. -/
theorem kinkBand_apply_zero (q : ℝ × ℝ) :
    kinkBand q 0 = (glide q + zig (glide q) - q.2 / 2) / 2 := by
  simp [kinkBand]

/-- The second coordinate of a point of the band of the kink. -/
theorem kinkBand_apply_one (q : ℝ × ℝ) :
    kinkBand q 1 = (glide q - zig (glide q) + q.2 / 2) / 2 := by
  simp [kinkBand]

/-- The height of a point of the band of the kink. -/
theorem kinkBand_apply_two (q : ℝ × ℝ) :
    kinkBand q 2 = sgn (glide q) * hill (zig (glide q) - q.2 / 4) := by
  simp [kinkBand]

/-- The band of the kink is smooth. -/
theorem contDiff_kinkBand : ContDiff ℝ ∞ kinkBand := by
  rw [contDiff_euclidean]
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ => zig (glide q) := contDiff_zig.comp contDiff_glide
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, kinkBand_apply_zero]
    exact ((contDiff_glide.add hz).sub (contDiff_snd.div_const 2)).div_const 2
  · simp only [Fin.mk_one, kinkBand_apply_one]
    exact ((contDiff_glide.sub hz).add (contDiff_snd.div_const 2)).div_const 2
  · simp only [Fin.reduceFinMk, kinkBand_apply_two]
    exact (contDiff_sgn.comp contDiff_glide).mul
      (contDiff_hill.comp (hz.sub (contDiff_snd.div_const 4)))

/-- Running once through the band of the kink translates by twice the generator of the
lattice. -/
theorem kinkBand_add_one (τ s : ℝ) : kinkBand (τ + 1, s) - kinkBand (τ, s) ∈ lattice := by
  rw [mem_lattice_iff]
  have hg := glide_add_one τ s
  have e : glide (τ, s) + 192 * ((2 : ℤ) : ℝ) = glide (τ + 1, s) := by
    rw [hg]
    push_cast
    ring
  have hz : zig (glide (τ + 1, s)) = zig (glide (τ, s)) := by
    have h := zig_add_int (glide (τ, s)) 2
    rw [e] at h
    rw [h]
    norm_num
  have hs : sgn (glide (τ + 1, s)) = sgn (glide (τ, s)) := by
    have h := sgn_add_int (glide (τ, s)) 2
    rw [e] at h
    rw [h]
    norm_num
  refine ⟨2, ?_, ?_, ?_⟩
  · simp only [PiLp.sub_apply, kinkBand_apply_zero]
    rw [hz, hg]
    push_cast
    ring
  · simp only [PiLp.sub_apply, kinkBand_apply_one]
    rw [hz, hg]
    push_cast
    ring
  · simp only [PiLp.sub_apply, kinkBand_apply_two]
    rw [hz, hs]
    ring

/-- The coordinates `(v, u - zig v)` in which the band of the kink is a straight strip. -/
def straighten (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (p 0 + p 1, p 0 - p 1 - zig (p 0 + p 1))

/-- The straightening coordinates are differentiable. -/
theorem differentiable_straighten : Differentiable ℝ straighten := by
  have h0 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => (p 0 : ℝ) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  have h1 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => (p 1 : ℝ) :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  have hz : Differentiable ℝ zig := contDiff_zig.differentiable (by simp)
  exact (h0.add h1).prodMk ((h0.sub h1).sub (hz.comp (h0.add h1)))

/-- In the straightening coordinates the band of the kink is the strip `(τ, s) ↦
(glide (τ, s), -s / 2)`. -/
theorem straighten_kinkBand (q : ℝ × ℝ) : straighten (kinkBand q) = (glide q, -q.2 / 2) := by
  unfold straighten
  rw [kinkBand_apply_zero, kinkBand_apply_one]
  have e : (glide q + zig (glide q) - q.2 / 2) / 2 + (glide q - zig (glide q) + q.2 / 2) / 2 =
      glide q := by ring
  rw [e]
  ext
  · rfl
  · simp only
    ring

/-- On the band the differential of the band of the kink is injective. -/
theorem injective_fderiv_kinkBand (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    Function.Injective (fderiv ℝ kinkBand (τ, s)) := by
  have hb : DifferentiableAt ℝ kinkBand (τ, s) := contDiff_kinkBand.differentiable (by simp) _
  refine injective_fderiv_of_comp (differentiable_straighten _) hb ?_
  have hcomp : straighten ∘ kinkBand = fun q : ℝ × ℝ => (glide q, -q.2 / 2) :=
    funext straighten_kinkBand
  rw [hcomp]
  have hd2 : Differentiable ℝ fun q : ℝ × ℝ => -q.2 / 2 := by fun_prop
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => (glide q, -q.2 / 2)) (τ, s) :=
    ((contDiff_glide.differentiable (by simp)).prodMk hd2) _
  have hA : HasDerivAt (fun t : ℝ => (glide (t, s), -s / 2))
      (384 + deriv squareWave (4 * τ) * s, 0) τ :=
    (hasDerivAt_glide_fst τ s).prodMk (hasDerivAt_const τ _)
  have hB : HasDerivAt (fun t : ℝ => (glide (τ, t), -t / 2))
      (squareWave (4 * τ) / 4, -1 / 2) s := by
    refine (hasDerivAt_glide_snd τ s).prodMk ?_
    simpa using ((hasDerivAt_id s).neg).div_const 2
  refine injective_fderiv_of_partials hd hA hB ?_
  have := glide_deriv_pos τ hs
  simp only
  intro h
  linarith

/-- Two points of the band of the kink differ by an element of the lattice only if they have
the same coordinate across the band and their coordinates along the band differ by an
integer. -/
theorem kinkBand_sub_mem_lattice {τ s τ' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : kinkBand (τ, s) - kinkBand (τ', s') ∈ lattice) : s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨m, h0, h1, h2⟩ := (mem_lattice_iff _).1 h
  simp only [PiLp.sub_apply, kinkBand_apply_zero, kinkBand_apply_one, kinkBand_apply_two]
    at h0 h1 h2
  set l := glide (τ, s) with hl
  set l' := glide (τ', s') with hl'
  have hV : l = l' + 192 * m := by linarith
  have hU : zig l - s / 2 = zig l' - s' / 2 := by linarith
  have hz : zig l = (-1) ^ m * zig l' := by rw [hV, zig_add_int]
  have hsg : sgn l = (-1) ^ m * sgn l' := by rw [hV, sgn_add_int]
  rcases Int.even_or_odd m with hm | hm
  · rw [hm.neg_one_zpow, one_mul] at hz
    have hss : s = s' := by linarith
    refine ⟨hss, ?_⟩
    obtain ⟨j, rfl⟩ := hm
    have hg := glide_add_int τ' s' j
    have hinj := (strictMono_glide hs).injective
    have : glide (τ, s) = glide (τ' + (j : ℝ), s) := by
      rw [← hl, hV, hss, hg, ← hl']
      push_cast
      ring
    have hτ : τ = τ' + (j : ℝ) := hinj this
    refine ⟨-j, ?_⟩
    rw [hτ]
    push_cast
    ring
  · exfalso
    rw [hm.neg_one_zpow] at hz hsg
    have hz' : zig l' = (s' - s) / 4 := by linarith
    have hs1 := abs_le.1 hs
    have hs2 := abs_le.1 hs'
    have hlt : |zig l'| < 64 := by
      rw [hz', abs_lt]
      constructor <;> linarith
    obtain ⟨k, -, -, hk⟩ := exists_int_of_abs_zig_lt hlt
    rw [hsg, hz, hk] at h2
    have e1 : -1 * zig l' - s / 4 = -(s' / 4) := by linarith
    have e2 : zig l' - s' / 4 = -(s / 4) := by linarith
    rw [e1, e2, hill_neg, hill_neg] at h2
    have hp1 : 0 < hill (s / 4) := hill_pos (by nlinarith)
    have hp2 : 0 ≤ hill (s' / 4) := hill_nonneg _
    have hne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero _ (by norm_num)
    have : (-1 : ℝ) ^ k * (hill (s' / 4) + hill (s / 4)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact hne h'
    · linarith

/-- The band of the kink is a family of bands modulo the lattice. -/
theorem isBandFamilyMod_kinkBand : IsBandFamilyMod lattice fun _ : Fin 1 => kinkBand :=
  ⟨fun _ => contDiff_kinkBand, fun _ τ s => kinkBand_add_one τ s,
    fun _ τ _ hs => injective_fderiv_kinkBand τ hs,
    fun i j _ _ _ _ hs hs' h =>
      ⟨Subsingleton.elim i j, kinkBand_sub_mem_lattice hs hs' h⟩⟩

/-- Near its beginning the band of the kink is the upper band of the standard crossing. -/
theorem kinkBand_over {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    kinkBand (0 + 1 / 384 * t, 1 * s) = overStrip (t, s) := by
  have ht' : |t| ≤ 3 := abs_le.2 ht
  have hg : glide (0 + 1 / 384 * t, 1 * s) = t + s / 4 := by
    have e : ((0 + 1 / 384 * t, 1 * s) : ℝ × ℝ) = (t / 384, s) :=
      Prod.ext (by show (0 : ℝ) + 1 / 384 * t = t / 384; ring) (by show 1 * s = s; ring)
    rw [e, glide_over ht' s]
  have hz : zig (t + s / 4) = t + s / 4 := by
    apply zig_of_abs_le
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have hsg : sgn (t + s / 4) = 1 := by
    apply sgn_of_abs_le
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, kinkBand_apply_zero, overStrip_apply_zero, hg, hz]
    ring
  · simp only [Fin.mk_one, kinkBand_apply_one, overStrip_apply_one, hg, hz]
    ring
  · simp only [Fin.reduceFinMk, kinkBand_apply_two, overStrip_apply_two, hg, hz, hsg]
    have : t + s / 4 - 1 * s / 4 = t := by ring
    rw [this, one_mul]

/-- Near its middle the band of the kink is a translate by the generator of the lattice of the
lower band of the standard crossing. -/
theorem kinkBand_under {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    kinkBand (1 / 2 + 1 / 384 * t, -1 * s) = underStrip (t, s) + period := by
  have ht' : |t| ≤ 3 := abs_le.2 ht
  have hg : glide (1 / 2 + 1 / 384 * t, -1 * s) = t + s / 4 + 192 * ((1 : ℤ) : ℝ) := by
    have := glide_under ht' (-1 * s)
    have e : ((1 / 2 + 1 / 384 * t, -1 * s) : ℝ × ℝ) = (1 / 2 + t / 384, -1 * s) :=
      Prod.ext (by show (1 : ℝ) / 2 + 1 / 384 * t = 1 / 2 + t / 384; ring) rfl
    rw [e, this]
    push_cast
    ring
  have hz0 : zig (t + s / 4) = t + s / 4 := by
    apply zig_of_abs_le
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have hsg0 : sgn (t + s / 4) = 1 := by
    apply sgn_of_abs_le
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have hz : zig (t + s / 4 + 192 * ((1 : ℤ) : ℝ)) = -(t + s / 4) := by
    rw [zig_add_int, hz0]
    norm_num
  have hsg : sgn (t + s / 4 + 192 * ((1 : ℤ) : ℝ)) = -1 := by
    rw [sgn_add_int, hsg0]
    norm_num
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, kinkBand_apply_zero, PiLp.add_apply, underStrip_apply_zero, hg, hz]
    simp [period]
    ring
  · simp only [Fin.mk_one, kinkBand_apply_one, PiLp.add_apply, underStrip_apply_one, hg, hz]
    simp [period]
    ring
  · simp only [Fin.reduceFinMk, kinkBand_apply_two, PiLp.add_apply, underStrip_apply_two, hg, hz,
      hsg]
    have : -(t + s / 4) - -1 * s / 4 = -t := by ring
    rw [this, hill_neg]
    simp [period]

/-- The set swept out by the band of the kink in the source of the exponential polar covering:
in the coordinates `u = x - y`, `v = x + y` it is the strip `|u - zig v| ≤ 1/2` about the graph
of the zigzag, at the height `sgn v * hill ((u + zig v) / 2)`. -/
def strand : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0 - p 1 - zig (p 0 + p 1)| ≤ 1 / 2 ∧
    p 2 = sgn (p 0 + p 1) * hill ((p 0 - p 1 + zig (p 0 + p 1)) / 2)}

/-- The band of the kink sweeps out the strip about the graph of the zigzag. -/
theorem bandSet_kinkBand : bandSet (fun _ : Fin 1 => kinkBand) = strand := by
  ext p
  constructor
  · rintro ⟨-, τ, s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [kinkBand_apply_zero, kinkBand_apply_one]
      have e : (glide (τ, s) + zig (glide (τ, s)) - s / 2) / 2 -
          (glide (τ, s) - zig (glide (τ, s)) + s / 2) / 2 -
          zig ((glide (τ, s) + zig (glide (τ, s)) - s / 2) / 2 +
            (glide (τ, s) - zig (glide (τ, s)) + s / 2) / 2) = -(s / 2) := by
        have e' : (glide (τ, s) + zig (glide (τ, s)) - s / 2) / 2 +
            (glide (τ, s) - zig (glide (τ, s)) + s / 2) / 2 = glide (τ, s) := by ring
        rw [e']
        ring
      rw [e, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rw [kinkBand_apply_zero, kinkBand_apply_one, kinkBand_apply_two]
      have e' : (glide (τ, s) + zig (glide (τ, s)) - s / 2) / 2 +
          (glide (τ, s) - zig (glide (τ, s)) + s / 2) / 2 = glide (τ, s) := by ring
      rw [e']
      congr 2
      ring
  · rintro ⟨h1, h2⟩
    obtain ⟨τ, hτ⟩ := surjective_glide (-2 * (p 0 - p 1 - zig (p 0 + p 1))) (p 0 + p 1)
    simp only at hτ
    refine ⟨0, τ, -2 * (p 0 - p 1 - zig (p 0 + p 1)), ?_, ?_⟩
    · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, kinkBand_apply_zero, hτ]
        ring
      · simp only [Fin.mk_one, kinkBand_apply_one, hτ]
        ring
      · simp only [Fin.reduceFinMk, kinkBand_apply_two, hτ]
        rw [h2]
        congr 2
        ring

/-- The crossing in the source of the exponential polar covering: the strip about the graph of
the zigzag together with its translate by the generator of the lattice, which is the strip
`|u + zig v| ≤ 1/2` about the graph of the opposite zigzag at the height
`-sgn v * hill ((u - zig v) / 2)`. -/
def coverCrossing : Set (EuclideanSpace ℝ (Fin 3)) :=
  strand ∪ {p | |p 0 - p 1 + zig (p 0 + p 1)| ≤ 1 / 2 ∧
    p 2 = -(sgn (p 0 + p 1) * hill ((p 0 - p 1 - zig (p 0 + p 1)) / 2))}

/-- The translates of the strip about the graph of the zigzag by the lattice make up the
crossing in the source of the covering. -/
theorem saturation_strand : saturation lattice strand = coverCrossing := by
  ext p
  constructor
  · rintro ⟨γ, hγ, h1, h2⟩
    obtain ⟨k, h0, h1', h2'⟩ := (mem_lattice_iff γ).1 hγ
    simp only [PiLp.add_apply, h0, h1', h2', add_zero] at h1 h2
    have eU : p 0 + 96 * (k : ℝ) - (p 1 + 96 * k) = p 0 - p 1 := by ring
    have eV : p 0 + 96 * (k : ℝ) + (p 1 + 96 * k) = p 0 + p 1 + 192 * k := by ring
    rw [eU, eV, zig_add_int] at h1
    rw [eU, eV, zig_add_int, sgn_add_int] at h2
    rcases Int.even_or_odd k with hk | hk
    · rw [hk.neg_one_zpow, one_mul] at h1 h2
      exact Or.inl ⟨h1, by rw [h2]; ring_nf⟩
    · rw [hk.neg_one_zpow] at h1 h2
      refine Or.inr ⟨?_, ?_⟩
      · have e : p 0 - p 1 + zig (p 0 + p 1) = p 0 - p 1 - -1 * zig (p 0 + p 1) := by ring
        rw [e]
        exact h1
      · rw [h2]
        have e : (p 0 - p 1 + -1 * zig (p 0 + p 1)) / 2 = (p 0 - p 1 - zig (p 0 + p 1)) / 2 := by
          ring
        rw [e]
        ring
  · rintro (h | ⟨h1, h2⟩)
    · exact subset_saturation _ _ h
    · refine ⟨period, AddSubgroup.mem_zmultiples period, ?_, ?_⟩
      · have e0 : (p + period) 0 = p 0 + 96 := by simp [period]
        have e1 : (p + period) 1 = p 1 + 96 := by simp [period]
        rw [e0, e1]
        have eU : p 0 + 96 - (p 1 + 96) = p 0 - p 1 := by ring
        have eV : p 0 + 96 + (p 1 + 96) = p 0 + p 1 + 192 * ((1 : ℤ) : ℝ) := by
          push_cast
          ring
        rw [eU, eV, zig_add_int]
        have e : p 0 - p 1 - (-1) ^ (1 : ℤ) * zig (p 0 + p 1) = p 0 - p 1 + zig (p 0 + p 1) := by
          norm_num
        rw [e]
        exact h1
      · have e0 : (p + period) 0 = p 0 + 96 := by simp [period]
        have e1 : (p + period) 1 = p 1 + 96 := by simp [period]
        have e2 : (p + period) 2 = p 2 := by simp [period]
        rw [e0, e1, e2]
        have eU : p 0 + 96 - (p 1 + 96) = p 0 - p 1 := by ring
        have eV : p 0 + 96 + (p 1 + 96) = p 0 + p 1 + 192 * ((1 : ℤ) : ℝ) := by
          push_cast
          ring
        rw [eU, eV, zig_add_int, sgn_add_int, h2]
        have e : (p 0 - p 1 + (-1) ^ (1 : ℤ) * zig (p 0 + p 1)) / 2 =
            (p 0 - p 1 - zig (p 0 + p 1)) / 2 := by
          norm_num
          ring
        rw [e]
        norm_num

end Skein.Kink
