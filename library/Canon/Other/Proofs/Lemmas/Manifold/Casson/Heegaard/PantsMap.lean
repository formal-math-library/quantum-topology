import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Thickening
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A pair of pants in angle coordinates

A band of angle coordinates without a small disc is mapped by an immersion, injective up to the
periods, into a disc a little larger than the unit one less two points, so that the circle of
radius two goes onto the unit circle and the ends of the band go round the two points conformally.

## Main definitions

* `Canon.CassonHeegaard.pantsDomain`
* `Canon.CassonHeegaard.pants`

## Main results

* `Canon.CassonHeegaard.exists_pantsMap`
-/

noncomputable section

open Set Filter Function Topology Real
open Complex (equivRealProdCLM equivRealProdCLM_symm_apply)
open scoped ContDiff

namespace Canon.CassonHeegaard

/-- The band of angle coordinates without a small disc about each lattice point. -/
def pantsDomain : Set (ℝ × ℝ) :=
  {a | |a.1| < 3 ∧ ∀ n : ℤ, 1 / 4 < a.1 ^ 2 + (a.2 + 2 * π * n) ^ 2}

/-- The conformal pair of pants in logarithmic coordinates. -/
def pants (w : ℂ) : ℂ := -(1 / 2) - 1 / (Complex.exp w - 1)

/-- A decreasing cut-off from one to zero over the interval from `a` to `b`. -/
def cutOff (a b s : ℝ) : ℝ := 1 - smoothTransition ((s - a) / (b - a))

theorem contDiff_cutOff (a b : ℝ) : ContDiff ℝ ∞ (cutOff a b) :=
  contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem cutOff_mem_Icc (a b s : ℝ) : cutOff a b s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

theorem cutOff_of_le {a b s : ℝ} (hab : a < b) (hs : s ≤ a) : cutOff a b s = 1 := by
  rw [cutOff, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]

theorem cutOff_of_ge {a b s : ℝ} (hab : a < b) (hs : b ≤ s) : cutOff a b s = 0 := by
  rw [cutOff, smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    sub_self]

theorem antitone_cutOff {a b : ℝ} (hab : a < b) : Antitone (cutOff a b) := fun _ _ h =>
  sub_le_sub_left (smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h a) (by linarith))) 1

/-- A function with a derivative that blends towards another one by a cut-off. -/
theorem hasDerivAt_blend {f g c : ℝ → ℝ} {x f' g' c' : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hc : HasDerivAt c c' x) :
    HasDerivAt (fun t => f t + c t * (g t - f t))
      ((1 - c x) * f' + c x * g' + c' * (g x - f x)) x :=
  (hf.add (hc.mul (hg.sub hf))).congr_deriv (by simp only [Pi.sub_apply]; ring)

theorem blend_pos {c f' g' w : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hf : 0 < f') (hg : 0 < g')
    (hw : 0 ≤ w) : 0 < (1 - c) * f' + c * g' + w := by
  obtain ⟨h0, h1⟩ := hc
  rcases eq_or_lt_of_le h0 with rfl | h0
  · linarith
  · nlinarith [mul_pos h0 hg]

/-- The first coordinate that turns the circle of radius two into the preimage of the unit
circle. -/
def longCoord (x : ℝ) : ℝ := 2 * arsinh (x / (2 * √3))

/-- The second coordinate that turns the circle of radius two into the preimage of the unit
circle. -/
def shortCoord (y : ℝ) : ℝ := 2 * arcsin (y / (2 * √5))

/-- The change to logarithmic coordinates, linear of the given slope near the ends of the band. -/
def logCoord (k : ℝ) (a : ℝ × ℝ) : ℝ × ℝ :=
  (k * a.1 + cutOff ((208 / 100) ^ 2) ((225 / 100) ^ 2) (a.1 ^ 2) * (longCoord a.1 - k * a.1),
    a.2 + cutOff ((208 / 100) ^ 2) ((225 / 100) ^ 2) (a.1 ^ 2 + a.2 ^ 2) * (shortCoord a.2 - a.2))

/-- The new radius in a squeeze that carries the radii up to two close to two. -/
def squeezeRadius (ε r : ℝ) : ℝ := r + cutOff (205 / 100) (220 / 100) r * ((1 - ε) * (2 - r))

/-- The radial squeeze. -/
def bandSqueeze (ε : ℝ) (a : ℝ × ℝ) : ℝ × ℝ :=
  (squeezeRadius ε √(a.1 ^ 2 + a.2 ^ 2) / √(a.1 ^ 2 + a.2 ^ 2)) • a

/-- The representative in the fundamental band. -/
def wrapAngle (y : ℝ) : ℝ := toIocMod two_pi_pos (-π) y

/-- The map of the band. -/
def pantsMap (ε k : ℝ) (a : ℝ × ℝ) : ℂ :=
  pants (equivRealProdCLM.symm (logCoord k (bandSqueeze ε (a.1, wrapAngle a.2))))

variable {ε k : ℝ}

theorem abs_longCoord_le (x : ℝ) : |longCoord x| ≤ |x| ∧ 0 ≤ x * longCoord x := by
  have key : ∀ t, 0 ≤ t → 0 ≤ arsinh t ∧ arsinh t ≤ t := fun t ht => by
    refine ⟨arsinh_nonneg_iff.2 ht, ?_⟩
    rw [← sinh_le_sinh, sinh_arsinh]
    exact self_le_sinh_iff.2 ht
  have h3 : 1 ≤ √3 := by rw [← sqrt_one]; exact sqrt_le_sqrt (by norm_num)
  rcases le_total 0 x with hx | hx
  · obtain ⟨h0, h1⟩ := key (x / (2 * √3)) (by positivity)
    have : x / (2 * √3) ≤ x / 2 := div_le_div_of_nonneg_left hx two_pos (by linarith)
    rw [longCoord, abs_of_nonneg (by linarith), abs_of_nonneg hx]
    exact ⟨by linarith, mul_nonneg hx (by linarith)⟩
  · obtain ⟨h0, h1⟩ := key (-x / (2 * √3)) (div_nonneg (by linarith) (by linarith))
    have : -x / (2 * √3) ≤ -x / 2 :=
      div_le_div_of_nonneg_left (by linarith) two_pos (by linarith)
    rw [neg_div] at h0 h1 this
    rw [arsinh_neg] at h0 h1
    rw [longCoord, abs_of_nonpos (by linarith), abs_of_nonpos hx]
    exact ⟨by linarith, mul_nonneg_of_nonpos_of_nonpos hx (by linarith)⟩

theorem hasDerivAt_longCoord (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt longCoord d x := by
  refine ⟨_, ?_, (((hasDerivAt_id x).div_const (2 * √3)).arsinh).const_mul 2⟩
  simp only [id_eq, smul_eq_mul]
  positivity

theorem sqrt_five_bounds : 2 < √5 ∧ √5 * √5 = 5 :=
  ⟨(lt_sqrt (by norm_num)).2 (by norm_num), mul_self_sqrt (by norm_num)⟩

theorem hasDerivAt_shortCoord {y : ℝ} (hy : |y| < 4) :
    ∃ d, 0 < d ∧ d ≤ 1 ∧ HasDerivAt shortCoord d y := by
  obtain ⟨h5, h55⟩ := sqrt_five_bounds
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  set t := y / (2 * √5) with ht
  have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  have ht2 : -1 < t := by rw [ht, lt_div_iff₀ (by linarith)]; linarith
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have hd := ((hasDerivAt_arcsin ht2.ne' ht1.ne).comp y
    ((hasDerivAt_id y).div_const (2 * √5))).const_mul 2
  refine ⟨_, ?_, ?_, hd⟩
  · positivity
  · have hs : 1 / √5 ≤ √(1 - t ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      rw [ht, div_pow, div_pow, mul_pow, sq_sqrt (by norm_num)]
      nlinarith
    rw [show 2 * (1 / √(1 - t ^ 2) * (1 / (2 * √5))) = 1 / (√(1 - t ^ 2) * √5) by field_simp]
    rw [div_le_one (by positivity)]
    rw [div_le_iff₀ (by linarith)] at hs
    exact hs

theorem abs_shortCoord_le {y : ℝ} (hy : |y| ≤ 4) :
    |shortCoord y| ≤ |y| ∧ 0 ≤ y * shortCoord y := by
  obtain ⟨h5, -⟩ := sqrt_five_bounds
  have hlip : ∀ u v, u ∈ Icc (-4 : ℝ) 4 → v ∈ Icc (-4 : ℝ) 4 → u ≤ v →
      v - u ≥ shortCoord v - shortCoord u ∧ shortCoord u ≤ shortCoord v := by
    intro u v hu hv huv
    have hc : ContinuousOn shortCoord (Icc (-4) 4) := by
      unfold shortCoord; fun_prop
    refine ⟨(convex_Icc (-4 : ℝ) 4).image_sub_le_mul_sub_of_deriv_le (C := 1) hc ?_ ?_ u hu v hv
      huv |>.trans_eq (one_mul _), ?_⟩
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, -, -, hd⟩ := hasDerivAt_shortCoord (abs_lt.2 ht)
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, -, hd1, hd⟩ := hasDerivAt_shortCoord (abs_lt.2 ht)
      rwa [hd.deriv]
    · exact mul_le_mul_of_nonneg_left (monotone_arcsin
        (div_le_div_of_nonneg_right huv (by linarith))) zero_le_two
  have h0 : shortCoord 0 = 0 := by simp [shortCoord]
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hz : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  rcases le_total 0 y with h | h
  · obtain ⟨a, b⟩ := hlip 0 y hz ⟨hy1, hy2⟩ h
    rw [h0] at a b
    rw [abs_of_nonneg b, abs_of_nonneg h]
    exact ⟨by linarith, mul_nonneg h b⟩
  · obtain ⟨a, b⟩ := hlip y 0 ⟨hy1, hy2⟩ hz h
    rw [h0] at a b
    rw [abs_of_nonpos b, abs_of_nonpos h]
    exact ⟨by linarith, mul_nonneg_of_nonpos_of_nonpos h b⟩

theorem hasDerivAt_logCoord_fst (hk : 4 ≤ k) (x y : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => (logCoord k (t, y)).1) d x := by
  obtain ⟨d, hd, hD⟩ := hasDerivAt_longCoord x
  set a : ℝ := (208 / 100) ^ 2
  set b : ℝ := (225 / 100) ^ 2
  have hc : HasDerivAt (fun t => cutOff a b (t ^ 2)) (deriv (cutOff a b) (x ^ 2) * (2 * x)) x := by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact ((contDiff_cutOff a b).differentiable (by simp) _).hasDerivAt.comp x h2
  refine ⟨_, ?_, hasDerivAt_blend (by simpa using (hasDerivAt_id x).const_mul k) hD hc⟩
  refine blend_pos (cutOff_mem_Icc _ _ _) (by linarith) hd ?_
  have hle : deriv (cutOff a b) (x ^ 2) ≤ 0 :=
    (antitone_cutOff (by norm_num [a, b])).deriv_nonpos
  obtain ⟨h1, h2⟩ := abs_longCoord_le x
  have : x * (longCoord x - k * x) ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
    rw [← abs_mul, abs_of_nonneg h2, abs_mul_abs_self] at h
    nlinarith [mul_self_nonneg x]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hle this]

theorem hasDerivAt_logCoord_snd (x : ℝ) {y : ℝ} (hy : |y| < 4) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => (logCoord k (x, t)).2) d y := by
  obtain ⟨d, hd, -, hD⟩ := hasDerivAt_shortCoord hy
  set a : ℝ := (208 / 100) ^ 2
  set b : ℝ := (225 / 100) ^ 2
  have hc : HasDerivAt (fun t => cutOff a b (x ^ 2 + t ^ 2))
      (deriv (cutOff a b) (x ^ 2 + y ^ 2) * (2 * y)) y := by
    have h2 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    exact ((contDiff_cutOff a b).differentiable (by simp) _).hasDerivAt.comp y h2
  refine ⟨_, ?_, hasDerivAt_blend (hasDerivAt_id y) hD hc⟩
  refine blend_pos (cutOff_mem_Icc _ _ _) one_pos hd ?_
  have hle : deriv (cutOff a b) (x ^ 2 + y ^ 2) ≤ 0 :=
    (antitone_cutOff (by norm_num [a, b])).deriv_nonpos
  obtain ⟨h1, h2⟩ := abs_shortCoord_le hy.le
  have : y * (shortCoord y - y) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg y)
    rw [← abs_mul, abs_of_nonneg h2, abs_mul_abs_self] at this
    linarith
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hle this]

theorem strictMono_logCoord_fst (hk : 4 ≤ k) (y : ℝ) :
    StrictMono fun t => (logCoord k (t, y)).1 :=
  strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, hD⟩ := hasDerivAt_logCoord_fst hk t y
    rwa [hD.deriv]

theorem strictMonoOn_logCoord_snd (x : ℝ) :
    StrictMonoOn (fun t => (logCoord k (x, t)).2) (Ioo (-4) 4) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => by
      obtain ⟨d, -, hD⟩ := hasDerivAt_logCoord_snd x (abs_lt.2 ht)
      exact hD.continuousAt.continuousWithinAt)
    fun t ht => by
      rw [interior_Ioo] at ht
      obtain ⟨d, hd, hD⟩ := hasDerivAt_logCoord_snd x (abs_lt.2 ht)
      rwa [hD.deriv]

theorem logCoord_of_le {a : ℝ × ℝ} (h : a.1 ^ 2 + a.2 ^ 2 ≤ (208 / 100) ^ 2) :
    logCoord k a = (longCoord a.1, shortCoord a.2) := by
  rw [logCoord, cutOff_of_le (by norm_num) (by nlinarith [sq_nonneg a.2]),
    cutOff_of_le (by norm_num) h]
  ext <;> simp

theorem contDiffAt_logCoord (k : ℝ) {a : ℝ × ℝ} (ha : |a.2| < 4) :
    ContDiffAt ℝ ∞ (logCoord k) a := by
  obtain ⟨h5, -⟩ := sqrt_five_bounds
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => longCoord p.1 :=
    contDiff_const.mul (contDiff_arsinh.comp (contDiff_fst.div_const _))
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => shortCoord p.2) a :=
    contDiffAt_const.mul ((contDiffAt_arcsin
      (by rw [ne_eq, div_eq_iff (by linarith)]; linarith)
      (by rw [ne_eq, div_eq_iff (by linarith)]; linarith)).comp a
        (contDiffAt_snd.div_const _))
  have hc : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun p => cutOff ((208 / 100) ^ 2) ((225 / 100) ^ 2) (g p) :=
    fun g hg => (contDiff_cutOff _ _).comp hg
  exact ((contDiffAt_const.mul contDiffAt_fst).add ((hc _ (contDiff_fst.pow 2)).contDiffAt.mul
      (hl.contDiffAt.sub (contDiffAt_const.mul contDiffAt_fst)))).prodMk
    (contDiffAt_snd.add ((hc _ ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).contDiffAt.mul
      (hs.sub contDiffAt_snd)))

theorem injective_fderiv_logCoord (hk : 4 ≤ k) {a : ℝ × ℝ} (ha : |a.2| < 4) :
    Injective (fderiv ℝ (logCoord k) a) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd := ((contDiffAt_logCoord k ha).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨d₁, hd₁, hD₁⟩ := hasDerivAt_logCoord_fst hk a.1 a.2
  obtain ⟨d₂, hd₂, hD₂⟩ := hasDerivAt_logCoord_snd (k := k) a.1 ha
  have e1 : (fderiv ℝ (logCoord k) a v).1 = d₁ * v.1 := by
    have h : HasFDerivAt (fun p : ℝ × ℝ => (logCoord k (p.1, a.2)).1)
        (((1 : ℝ →L[ℝ] ℝ).smulRight d₁).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) a :=
      hD₁.hasFDerivAt.comp a hasFDerivAt_fst
    have := hd.fst.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun p => rfl))
    simpa [mul_comm] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) this
  rw [hv] at e1
  have hv1 : v.1 = 0 := (mul_eq_zero.1 e1.symm).resolve_left hd₁.ne'
  have e2 : fderiv ℝ (logCoord k) a (0, 1) = (0, d₂) := by
    have hl : HasDerivAt (fun t : ℝ => (a.1, t)) (0, 1) a.2 :=
      (hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id a.2)
    have := hd.comp_hasDerivAt a.2 hl
    exact this.unique ((hasDerivAt_const a.2 (logCoord k (a.1, a.2)).1).prodMk hD₂)
  have hv' : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [hv1]) (by simp)
  rw [hv', map_smul, e2] at hv
  refine Prod.ext hv1 ?_
  simpa [hd₂.ne'] using congrArg Prod.snd hv

theorem squeezeRadius_spec (hε : 0 < ε) (hε1 : ε ≤ 1) :
    StrictMono (squeezeRadius ε) ∧ ∀ r, ∃ d, 0 < d ∧ HasDerivAt (squeezeRadius ε) d r := by
  suffices h : ∀ r, ∃ d, 0 < d ∧ HasDerivAt (squeezeRadius ε) d r from
    ⟨strictMono_of_deriv_pos fun r => by obtain ⟨d, hd, hD⟩ := h r; rwa [hD.deriv], h⟩
  intro r
  set c := cutOff (205 / 100) (220 / 100)
  have hD := (hasDerivAt_id r).add
    (((contDiff_cutOff (205 / 100) (220 / 100)).differentiable (by simp) r).hasDerivAt.mul
      (((hasDerivAt_id r).const_sub 2).const_mul (1 - ε)))
  refine ⟨_, ?_, hD⟩
  obtain ⟨h0, h1⟩ := cutOff_mem_Icc (205 / 100) (220 / 100) r
  have hw : 0 ≤ deriv (cutOff (205 / 100) (220 / 100)) r * ((1 - ε) * (2 - id r)) := by
    simp only [id_eq]
    rcases lt_or_ge r (205 / 100) with hr | hr
    · have : deriv (cutOff (205 / 100) (220 / 100)) r = 0 := by
        have he : cutOff (205 / 100) (220 / 100) =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
          filter_upwards [Iio_mem_nhds hr] with s hs using cutOff_of_le (by norm_num) hs.le
        rw [he.deriv_eq, deriv_const]
      rw [this, zero_mul]
    · exact mul_nonneg_of_nonpos_of_nonpos (antitone_cutOff (by norm_num)).deriv_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hε1)]

theorem squeezeRadius_bounds (hε : 0 < ε) (hε1 : ε ≤ 1) {r : ℝ} (hr : 1 / 2 < r) :
    0 < squeezeRadius ε r ∧ (r ≤ 2 → 2 - 3 / 2 * ε ≤ squeezeRadius ε r ∧ squeezeRadius ε r ≤ 2) ∧
      (2 ≤ r → squeezeRadius ε r ≤ r) ∧ (2 < r → 2 < squeezeRadius ε r) := by
  have hlow : ∀ s, s ≤ 2 → squeezeRadius ε s = 2 - ε * (2 - s) := fun s hs => by
    rw [squeezeRadius, cutOff_of_le (by norm_num) (by linarith)]; ring
  obtain ⟨hm, -⟩ := squeezeRadius_spec hε hε1
  have h2 : squeezeRadius ε 2 = 2 := by rw [hlow 2 le_rfl]; ring
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => h2 ▸ hm h⟩
  · have := hlow (1 / 2) (by norm_num) ▸ hm hr
    linarith
  · rw [hlow r h]
    exact ⟨by nlinarith, by nlinarith⟩
  · have := cutOff_mem_Icc (205 / 100) (220 / 100) r
    rw [squeezeRadius]
    nlinarith [mul_nonneg (mul_nonneg this.1 (sub_nonneg.2 hε1)) (sub_nonneg.2 h)]

/-- The squeeze sets the radius. -/
theorem sq_bandSqueeze (ε : ℝ) {a : ℝ × ℝ} (ha : 0 < a.1 ^ 2 + a.2 ^ 2) :
    (bandSqueeze ε a).1 ^ 2 + (bandSqueeze ε a).2 ^ 2 =
      squeezeRadius ε √(a.1 ^ 2 + a.2 ^ 2) ^ 2 := by
  have hs := sq_sqrt ha.le
  have hne : √(a.1 ^ 2 + a.2 ^ 2) ≠ 0 := (sqrt_pos.2 ha).ne'
  simp only [bandSqueeze, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add, div_pow,
    hs]
  field_simp

theorem bandSqueeze_of_ge (ε : ℝ) {a : ℝ × ℝ} (ha : (220 / 100) ^ 2 ≤ a.1 ^ 2 + a.2 ^ 2) :
    bandSqueeze ε a = a := by
  have hr : 220 / 100 ≤ √(a.1 ^ 2 + a.2 ^ 2) := le_sqrt_of_sq_le ha
  rw [bandSqueeze, squeezeRadius, cutOff_of_ge (by norm_num) hr, zero_mul, add_zero,
    div_self (by linarith), one_smul]

theorem bandSqueeze_snd_mem_Ioc (hε : 0 < ε) (hε1 : ε ≤ 1) {a : ℝ × ℝ}
    (ha : 1 / 4 < a.1 ^ 2 + a.2 ^ 2) (hy : a.2 ∈ Ioc (-π) π) :
    (bandSqueeze ε a).2 ∈ Ioc (-π) π := by
  set r := √(a.1 ^ 2 + a.2 ^ 2)
  have hr : 1 / 2 < r := (lt_sqrt (by norm_num)).2 (by linarith)
  obtain ⟨h0, hle, hge, -⟩ := squeezeRadius_bounds hε hε1 hr
  rw [show (bandSqueeze ε a).2 = squeezeRadius ε r / r * a.2 from rfl]
  have hs : 0 < squeezeRadius ε r / r := div_pos h0 (by linarith)
  obtain ⟨y1, y2⟩ := hy
  rcases le_total r 2 with h | h
  · have h2 : |a.2| ≤ r := abs_le_sqrt (by nlinarith [sq_nonneg a.1])
    have : |squeezeRadius ε r / r * a.2| ≤ squeezeRadius ε r := by
      rw [abs_mul, abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left h2 hs.le).trans_eq (div_mul_cancel₀ _ (by linarith))
    obtain ⟨l1, l2⟩ := abs_le.1 this
    constructor <;> linarith [(hle h).2, pi_gt_three]
  · have : squeezeRadius ε r / r ≤ 1 := (div_le_one (by linarith)).2 (hge h)
    constructor <;> nlinarith [pi_pos]

theorem contDiffAt_bandSqueeze (ε : ℝ) {a : ℝ × ℝ} (ha : 0 < a.1 ^ 2 + a.2 ^ 2) :
    ContDiffAt ℝ ∞ (bandSqueeze ε) a := by
  have hr : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => √(p.1 ^ 2 + p.2 ^ 2)) a :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt ha.ne'
  have hg : ContDiff ℝ ∞ (squeezeRadius ε) :=
    contDiff_id.add
      ((contDiff_cutOff _ _).mul (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  exact ((hg.contDiffAt.comp a hr).div hr (sqrt_pos.2 ha).ne').smul contDiffAt_id

theorem injective_fderiv_bandSqueeze (hε : 0 < ε) (hε1 : ε ≤ 1) {a : ℝ × ℝ}
    (ha : 1 / 4 < a.1 ^ 2 + a.2 ^ 2) : Injective (fderiv ℝ (bandSqueeze ε) a) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set r := √(a.1 ^ 2 + a.2 ^ 2) with hrdef
  have hr : 1 / 2 < r := (lt_sqrt (by norm_num)).2 (by linarith)
  have hrs : r ^ 2 = a.1 ^ 2 + a.2 ^ 2 := sq_sqrt (by linarith)
  obtain ⟨d, hd, hD⟩ := (squeezeRadius_spec hε hε1).2 r
  have hg0 := (squeezeRadius_bounds hε hε1 hr).1
  set p := a.1 * v.1 + a.2 * v.2 with hp
  have hline : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hq : HasDerivAt (fun t : ℝ => √((a + t • v).1 ^ 2 + (a + t • v).2 ^ 2)) (p / r) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add a.1).pow 2 |>.add
      ((((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add a.2).pow 2)
    refine (h.sqrt (by simp; linarith)).congr_deriv ?_ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp)
    simp [← hrdef, hp]
    field_simp
  have hh : HasDerivAt (fun s => squeezeRadius ε s / s)
      ((d * r - squeezeRadius ε r) / r ^ 2) r := by
    exact (hD.div (hasDerivAt_id r) (by linarith : r ≠ 0)).congr_deriv (by simp)
  have hh0 := hh.comp_of_eq (0 : ℝ) hq (by simp [← hrdef])
  have h1 := hh0.smul hline
  have h2 : HasDerivAt (fun t : ℝ => bandSqueeze ε (a + t • v))
      (fderiv ℝ (bandSqueeze ε) a v) 0 :=
    ((contDiffAt_bandSqueeze ε (by linarith)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have e := h2.unique h1
  simp only [zero_smul, add_zero, Function.comp_apply, ← hrdef, hv] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp at e1 e2
  have key : d * p = 0 := by
    have hr0 : r ≠ 0 := by linarith
    set g := squeezeRadius ε r
    calc d * p = g / r * p + (d * r - g) / r ^ 2 * (p / r) * r ^ 2 := by field_simp; ring
      _ = 0 := by
        linear_combination -a.1 * e1 - a.2 * e2 + (g / r) * hp +
          (d * r - g) / r ^ 2 * (p / r) * hrs
  have hp0 : p = 0 := (mul_eq_zero.1 key).resolve_left hd.ne'
  rw [hp0] at e1 e2
  simp [hg0.ne', (by linarith : r ≠ 0)] at e1 e2
  exact Prod.ext e1 e2

theorem bandSqueeze_injOn (hε : 0 < ε) (hε1 : ε ≤ 1) :
    InjOn (bandSqueeze ε) {a | 1 / 4 < a.1 ^ 2 + a.2 ^ 2} := by
  intro a ha b hb e
  have hr : ∀ {c : ℝ × ℝ}, 1 / 4 < c.1 ^ 2 + c.2 ^ 2 →
      0 < squeezeRadius ε √(c.1 ^ 2 + c.2 ^ 2) ∧ 0 < √(c.1 ^ 2 + c.2 ^ 2) := fun hc =>
    ⟨(squeezeRadius_bounds hε hε1 ((lt_sqrt (by norm_num)).2 (by linarith))).1,
      sqrt_pos.2 (by linarith)⟩
  have hs := sq_bandSqueeze ε (a := a) (by linarith [ha.out])
  rw [e, sq_bandSqueeze ε (by linarith [hb.out])] at hs
  have := (squeezeRadius_spec hε hε1).1.injective
    ((sq_eq_sq₀ (hr ha).1.le (hr hb).1.le).1 hs.symm)
  simp only [bandSqueeze, this] at e
  exact smul_right_injective (ℝ × ℝ) (div_pos (hr hb).1 (hr hb).2).ne' e

theorem pants_add_two_pi (w : ℂ) (n : ℤ) : pants (w + 2 * π * n * Complex.I) = pants w := by
  rw [pants, pants, Complex.exp_add, show (2 * π * n * Complex.I : ℂ) = n * (2 * π * Complex.I) by
    ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exp_eq_one_of_pants {w : ℂ} : pants w = 1 / 2 ∨ pants w = -(1 / 2) → Complex.exp w = 1 := by
  intro h
  by_contra hne
  have hne' : Complex.exp w - 1 ≠ 0 := sub_ne_zero.2 hne
  rcases h with h | h <;> rw [pants] at h <;> field_simp at h
  · exact Complex.exp_ne_zero w (by linear_combination (-1 / 2 : ℂ) * h)
  · norm_num at h

/-- Where the pair of pants lies in the unit disc. -/
theorem norm_pants_le_one_iff {u v : ℝ} (h : Complex.exp (equivRealProdCLM.symm (u, v)) ≠ 1) :
    (‖pants (equivRealProdCLM.symm (u, v))‖ < 1 ↔ 5 * cos v < 3 * cosh u) ∧
      (‖pants (equivRealProdCLM.symm (u, v))‖ = 1 ↔ 5 * cos v = 3 * cosh u) := by
  set e := Complex.exp (equivRealProdCLM.symm (u, v)) with he
  have hne : e - 1 ≠ 0 := sub_ne_zero.2 h
  have hsq : ‖pants (equivRealProdCLM.symm (u, v))‖ ^ 2 = ‖e + 1‖ ^ 2 / (4 * ‖e - 1‖ ^ 2) := by
    rw [pants, ← he, show -(1 / 2) - 1 / (e - 1) = -(e + 1) / (2 * (e - 1)) by field_simp; ring,
      norm_div, norm_neg, norm_mul, div_pow, mul_pow, Complex.norm_ofNat]
    norm_num
  have hpos : 0 < ‖e - 1‖ ^ 2 := by positivity
  have hre : e.re = Real.exp u * cos v := by
    simp [he, equivRealProdCLM_symm_apply, Complex.exp_re]
  have him : e.im = Real.exp u * sin v := by
    simp [he, equivRealProdCLM_symm_apply, Complex.exp_im]
  have key : 4 * ‖e - 1‖ ^ 2 - ‖e + 1‖ ^ 2 = 2 * Real.exp u * (3 * cosh u - 5 * cos v) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.one_re, Complex.add_im, Complex.sub_im, Complex.one_im, hre, him, cosh_eq,
      Real.exp_neg]
    field_simp
    linear_combination (3 * Real.exp u ^ 2) * sin_sq_add_cos_sq v
  have hu := Real.exp_pos u
  have h1 : ∀ x : ℝ, 0 ≤ x → (x < 1 ↔ x ^ 2 < 1) ∧ (x = 1 ↔ x ^ 2 = 1) := fun x hx =>
    ⟨(sq_lt_one_iff₀ hx).symm, (pow_eq_one_iff_of_nonneg hx two_ne_zero).symm⟩
  obtain ⟨a, b⟩ := h1 _ (norm_nonneg (pants (equivRealProdCLM.symm (u, v))))
  rw [a, b, hsq, div_lt_one (by positivity), div_eq_one_iff_eq (by positivity)]
  constructor <;> constructor <;> intro h <;> nlinarith

theorem three_cosh_sub_five_cos {a : ℝ × ℝ} (ha : |a.2| ≤ 4) :
    3 * cosh (longCoord a.1) - 5 * cos (shortCoord a.2) = (a.1 ^ 2 + a.2 ^ 2 - 4) / 2 := by
  obtain ⟨h5, h55⟩ := sqrt_five_bounds
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  have hsn : sin (arcsin (a.2 / (2 * √5))) = a.2 / (2 * √5) :=
    sin_arcsin (by rw [le_div_iff₀ (by linarith)]; linarith)
      (by rw [div_le_one (by linarith)]; linarith)
  rw [longCoord, shortCoord, cosh_two_mul, cos_two_mul, cosh_sq, sinh_arsinh, cos_sq', hsn,
    div_pow, div_pow, mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
  ring

/-- The squeezed band outside the circle of radius two goes into the open disc. -/
theorem five_cos_lt_three_cosh (hk : 4 ≤ k) {a : ℝ × ℝ} (hy : |a.2| ≤ π)
    (ha : 4 < a.1 ^ 2 + a.2 ^ 2) :
    5 * cos (logCoord k a).2 < 3 * cosh (logCoord k a).1 := by
  have h4 : |a.2| ≤ 4 := hy.trans pi_le_four
  obtain ⟨hA, hA'⟩ := abs_longCoord_le a.1
  obtain ⟨hB, hB'⟩ := abs_shortCoord_le h4
  have key : ∀ c f g : ℝ, c ∈ Icc (0 : ℝ) 1 → |g| ≤ |f| → 0 ≤ f * g →
      |g| ≤ |f + c * (g - f)| ∧ |f + c * (g - f)| ≤ |f| := by
    rintro c f g ⟨h0, h1⟩ hgf hfg
    rcases le_total 0 f with hf | hf
    · rcases eq_or_lt_of_le hf with rfl | hf
      · simp at hgf; simp [hgf]
      · have hg : 0 ≤ g := nonneg_of_mul_nonneg_right hfg hf
        rw [abs_of_nonneg hg, abs_of_pos hf] at hgf
        rw [abs_of_nonneg hg, abs_of_pos hf,
          abs_of_nonneg (a := f + c * (g - f)) (by nlinarith)]
        constructor <;> nlinarith
    · rcases eq_or_lt_of_le hf with rfl | hf
      · simp at hgf; simp [hgf]
      · have hg : g ≤ 0 := by nlinarith
        rw [abs_of_nonpos hg, abs_of_neg hf] at hgf
        rw [abs_of_nonpos hg, abs_of_neg hf,
          abs_of_nonpos (a := f + c * (g - f)) (by nlinarith)]
        constructor <;> nlinarith
  have k1 := key (cutOff ((208 / 100) ^ 2) ((225 / 100) ^ 2) (a.1 ^ 2)) (k * a.1) (longCoord a.1)
    (cutOff_mem_Icc _ _ _)
    (hA.trans (by rw [abs_mul, abs_of_pos (by linarith : 0 < k)]; nlinarith [abs_nonneg a.1]))
    (by rw [mul_assoc]; exact mul_nonneg (by linarith) hA')
  have k2 := key (cutOff ((208 / 100) ^ 2) ((225 / 100) ^ 2) (a.1 ^ 2 + a.2 ^ 2)) a.2
    (shortCoord a.2) (cutOff_mem_Icc _ _ _) hB hB'
  have hcosh : cosh (longCoord a.1) ≤ cosh (logCoord k a).1 := cosh_le_cosh.2 k1.1
  have hcos : cos (logCoord k a).2 ≤ cos (shortCoord a.2) := by
    rw [← cos_abs (logCoord k a).2, ← cos_abs (shortCoord a.2)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (k2.2.trans hy) k2.1
  have := three_cosh_sub_five_cos h4
  linarith

theorem logCoord_snd_mem_Ioc {a : ℝ × ℝ} (hy : a.2 ∈ Ioc (-π) π) :
    (logCoord k a).2 ∈ Ioc (-π) π := by
  obtain ⟨hB, hB'⟩ := abs_shortCoord_le ((abs_le.2 ⟨hy.1.le, hy.2⟩).trans pi_le_four)
  have hS : shortCoord a.2 ∈ Ioc (-π) π := by
    obtain ⟨b1, b2⟩ := abs_le.1 hB
    rcases le_total 0 a.2 with h | h
    · rw [abs_of_nonneg h] at b1 b2
      refine ⟨?_, b2.trans hy.2⟩
      rcases eq_or_lt_of_le h with h | h
      · linarith [pi_pos]
      · linarith [nonneg_of_mul_nonneg_right hB' h, pi_pos]
    · rw [abs_of_nonpos h] at b1 b2
      exact ⟨by linarith [hy.1], by linarith [hy.1]⟩
  exact (convex_Ioc (-π) π).add_smul_sub_mem hy hS (cutOff_mem_Icc _ _ _)

theorem logCoord_injOn (hk : 4 ≤ k) : InjOn (logCoord k) {a | |a.2| < 4} := by
  intro a ha b hb e
  have h1 : (logCoord k (a.1, a.2)).1 = (logCoord k (b.1, a.2)).1 :=
    (congrArg Prod.fst e :)
  have hx : a.1 = b.1 := (strictMono_logCoord_fst hk a.2).injective h1
  refine Prod.ext hx ((strictMonoOn_logCoord_snd (k := k) a.1).injOn (abs_lt.1 (ha : _))
    (abs_lt.1 (hb : _)) ((congrArg Prod.snd e).trans ?_))
  rw [hx]

theorem wrapAngle_spec (y : ℝ) :
    (-π < wrapAngle y ∧ wrapAngle y ≤ π) ∧ ∃ n : ℤ, wrapAngle y = y + 2 * π * n := by
  obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc two_pi_pos (-π) y
  exact ⟨⟨h1, by simp only [wrapAngle]; linarith⟩, -toIocDiv two_pi_pos (-π) y, by
    rw [wrapAngle, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩

theorem expPair_wrapAngle (a : ℝ × ℝ) : expPair (a.1, wrapAngle a.2) = expPair a := by
  obtain ⟨-, n, hn⟩ := wrapAngle_spec a.2
  refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨n, ?_⟩)
  rw [show ((a.1, wrapAngle a.2) : ℝ × ℝ).2 = wrapAngle a.2 from rfl, hn]
  ring

/-- Near a point of the band the map is the composite after a translation by periods. -/
theorem exists_pantsMap_eventuallyEq (ε k : ℝ) {a : ℝ × ℝ} (ha : a ∈ pantsDomain) :
    ∃ n : ℤ, 1 / 4 < a.1 ^ 2 + (a.2 + 2 * π * n) ^ 2 ∧ a.2 + 2 * π * n ∈ Ioc (-π) π ∧
      pantsMap ε k =ᶠ[𝓝 a]
        fun b =>
          pants (equivRealProdCLM.symm (logCoord k (bandSqueeze ε (b.1, b.2 + 2 * π * n)))) := by
  obtain ⟨⟨h1, h2⟩, n, hn⟩ := wrapAngle_spec a.2
  rw [hn] at h1 h2
  refine ⟨n, ha.2 n, ⟨h1, h2⟩, ?_⟩
  rcases lt_or_eq_of_le h2 with h2 | h2
  · filter_upwards [(continuous_snd (X := ℝ)).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (a := -π - 2 * π * n) (b := π - 2 * π * n) (x := a.2) (by linarith)
        (by linarith))] with b hb
    simp only [mem_preimage, mem_Ioo] at hb
    rw [pantsMap, show wrapAngle b.2 = b.2 + 2 * π * n from
      (toIocMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, -n, by rw [zsmul_eq_mul]; push_cast; ring⟩]
  · filter_upwards [(continuous_snd (X := ℝ)).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (a := a.2 - 1 / 4) (b := a.2 + 1 / 4) (x := a.2) (by linarith)
        (by linarith))] with b hb
    simp only [mem_preimage, mem_Ioo] at hb
    have hlin : ∀ j : ℤ, (225 / 100) ^ 2 ≤ (b.2 + 2 * π * j) ^ 2 →
        pants (equivRealProdCLM.symm (logCoord k (bandSqueeze ε (b.1, b.2 + 2 * π * j)))) =
          pants (equivRealProdCLM.symm ((logCoord k (b.1, 0)).1, b.2)) := by
      intro j hj
      rw [bandSqueeze_of_ge ε (by nlinarith [sq_nonneg b.1]),
        ← pants_add_two_pi (equivRealProdCLM.symm ((logCoord k (b.1, 0)).1, b.2)) j]
      congr 1
      simp only [logCoord, equivRealProdCLM_symm_apply]
      rw [cutOff_of_ge (b := (225 / 100) ^ 2) (by norm_num) (s := b.1 ^ 2 + _)
        (by nlinarith [sq_nonneg b.1])]
      push_cast
      ring
    obtain ⟨⟨m1, m2⟩, m, hm⟩ := wrapAngle_spec b.2
    rw [hm] at m1 m2
    have hmn : m = n ∨ m = n - 1 := by
      have l1 : ((m - n : ℤ) : ℝ) < 1 := by push_cast; nlinarith [pi_gt_three]
      have l2 : (-2 : ℝ) < ((m - n : ℤ) : ℝ) := by push_cast; nlinarith [pi_gt_three]
      norm_cast at l1 l2
      omega
    rw [pantsMap, hm, hlin m ?_, hlin n ?_]
    · nlinarith [pi_gt_three]
    · rcases hmn with rfl | rfl
      · nlinarith [pi_gt_three]
      · push_cast
        nlinarith [pi_gt_three]

theorem pantsMap_of_ge (ε k : ℝ) {a : ℝ × ℝ} (ha : 9 / 4 ≤ |a.1|) :
    pantsMap ε k a = pants (k * a.1 + a.2 * Complex.I) := by
  have hx : (225 / 100) ^ 2 ≤ a.1 ^ 2 := by
    rw [← sq_abs a.1]
    gcongr
    linarith
  obtain ⟨-, n, hn⟩ := wrapAngle_spec a.2
  rw [pantsMap, bandSqueeze_of_ge ε (by nlinarith [sq_nonneg (wrapAngle a.2)]), hn,
    ← pants_add_two_pi (k * a.1 + a.2 * Complex.I) n]
  congr 1
  simp only [logCoord, equivRealProdCLM_symm_apply]
  rw [cutOff_of_ge (by norm_num) hx, cutOff_of_ge (by norm_num)
    (by nlinarith [sq_nonneg (a.2 + 2 * π * n)])]
  push_cast
  ring

theorem exp_logCoord_ne_one (hk : 4 ≤ k) {a : ℝ × ℝ} (hy : a.2 ∈ Ioc (-π) π)
    (ha : a ≠ 0) : Complex.exp (equivRealProdCLM.symm (logCoord k a)) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have h1 : (logCoord k a).1 = 0 := by
    simpa [equivRealProdCLM_symm_apply] using congrArg Complex.re hn
  have h2 : (logCoord k a).2 = n * (2 * π) := by
    simpa [equivRealProdCLM_symm_apply] using congrArg Complex.im hn
  obtain ⟨v1, v2⟩ := logCoord_snd_mem_Ioc (k := k) hy
  have hn0 : n = 0 := by
    have l1 : (n : ℝ) < 1 := by nlinarith [pi_pos]
    have l2 : (-1 : ℝ) < (n : ℝ) := by nlinarith [pi_pos]
    norm_cast at l1 l2
    omega
  have h0 : logCoord k 0 = 0 := by simp [logCoord, longCoord, shortCoord]
  refine ha (logCoord_injOn hk ?_ ?_ ?_)
  · exact lt_of_le_of_lt (abs_le.2 ⟨hy.1.le, hy.2⟩) pi_lt_four
  · simp
  · rw [h0]
    exact Prod.ext h1 (by simp [h2, hn0])

theorem hasFDerivAt_pants {b : ℝ × ℝ} (hb : Complex.exp (equivRealProdCLM.symm b) ≠ 1) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ,
      Injective L ∧ HasFDerivAt (fun p => pants (equivRealProdCLM.symm p)) L b := by
  have hne : Complex.exp (equivRealProdCLM.symm b) - 1 ≠ 0 := sub_ne_zero.2 hb
  have hd : HasDerivAt pants
      (Complex.exp (equivRealProdCLM.symm b) / (Complex.exp (equivRealProdCLM.symm b) - 1) ^ 2)
      (equivRealProdCLM.symm b) := by
    refine ((((Complex.hasDerivAt_exp _).sub_const 1).inv hne).const_sub (-(1 / 2))).congr_deriv
      (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [pants]
  refine ⟨_, ?_, (hd.hasFDerivAt.restrictScalars ℝ).comp b equivRealProdCLM.symm.hasFDerivAt⟩
  intro u v h
  apply equivRealProdCLM.symm.injective
  simpa [hne] using h

/-- The circle of radius two goes onto the unit circle. -/
theorem exists_pants_logCoord_eq (k : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ c : ℝ × ℝ, c.1 ^ 2 + c.2 ^ 2 = 4 ∧ pants (equivRealProdCLM.symm (logCoord k c)) = z := by
  have hz1 : z + 1 / 2 ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_left h] at hz; norm_num at hz
  have hz2 : z - 1 / 2 ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hz; norm_num at hz
  set l := Complex.log ((z - 1 / 2) / (z + 1 / 2)) with hl
  have he : Complex.exp l = (z - 1 / 2) / (z + 1 / 2) := Complex.exp_log (div_ne_zero hz2 hz1)
  have hl1 : equivRealProdCLM.symm (l.re, l.im) = l := equivRealProdCLM.symm_apply_apply l
  have hpl : pants l = z := by
    rw [pants, he, div_sub_one hz1]
    field_simp
    ring
  have hel : Complex.exp l ≠ 1 := by
    rw [he, ne_eq, div_eq_one_iff_eq hz1]
    intro h
    norm_num [sub_eq_add_neg] at h
  have heq := (norm_pants_le_one_iff (u := l.re) (v := l.im) (by rwa [hl1])).2.1
    (by rw [hl1, hpl, hz])
  obtain ⟨h5, h55⟩ := sqrt_five_bounds
  set c : ℝ × ℝ := (2 * √3 * sinh (l.re / 2), 2 * √5 * sin (l.im / 2))
  have hcK : c.1 ^ 2 + c.2 ^ 2 = 4 := by
    have e1 : cosh l.re = 1 + 2 * sinh (l.re / 2) ^ 2 := by
      rw [← mul_div_cancel₀ l.re two_ne_zero, cosh_two_mul, cosh_sq,
        mul_div_cancel₀ l.re two_ne_zero]
      ring
    have e2 : cos l.im = 1 - 2 * sin (l.im / 2) ^ 2 := by
      rw [← mul_div_cancel₀ l.im two_ne_zero, cos_two_mul, cos_sq',
        mul_div_cancel₀ l.im two_ne_zero]
      ring
    simp only [c, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [e1, e2] at heq
    linarith
  refine ⟨c, hcK, ?_⟩
  have hL : longCoord c.1 = l.re := by
    rw [longCoord, mul_div_cancel_left₀ _ (by positivity), arsinh_sinh]
    ring
  have hS : shortCoord c.2 = l.im := by
    rw [shortCoord, mul_div_cancel_left₀ _ (by positivity),
      arcsin_sin (by linarith [Complex.neg_pi_lt_log_im ((z - 1 / 2) / (z + 1 / 2))])
        (by linarith [Complex.log_im_le_pi ((z - 1 / 2) / (z + 1 / 2))])]
    ring
  rw [logCoord_of_le (by rw [hcK]; norm_num), hL, hS, hl1, hpl]

/-- A band without a small disc maps onto a disc a little larger than the unit one less two
points, by an immersion injective up to periods, conformal near the ends, and the circle of radius
two onto the unit circle. -/
theorem exists_pantsMap {η k : ℝ} (hη : 0 < η) (hk : 4 ≤ k) : ∃ G : ℝ × ℝ → ℂ,
    ContDiffOn ℝ ∞ G pantsDomain ∧ (∀ a ∈ pantsDomain, Injective (fderiv ℝ G a)) ∧
    (∀ x y, G (x, y + 2 * π) = G (x, y)) ∧
    (∀ a ∈ pantsDomain, ∀ b ∈ pantsDomain, G a = G b → expPair a = expPair b) ∧
    (∀ a : ℝ × ℝ, 9 / 4 ≤ |a.1| → |a.1| < 3 → G a = pants (k * a.1 + a.2 * Complex.I)) ∧
    (∀ a ∈ pantsDomain, ‖G a‖ < 1 + η ∧ G a ≠ 1 / 2 ∧ G a ≠ -(1 / 2)) ∧
    G '' {a | a.1 ^ 2 + a.2 ^ 2 = 4} = Metric.sphere 0 1 := by
  set P : ℝ × ℝ → ℂ := fun c => pants (equivRealProdCLM.symm (logCoord k c)) with hP
  set K : Set (ℝ × ℝ) := {c | c.1 ^ 2 + c.2 ^ 2 = 4} with hK
  have hKy : ∀ c ∈ K, c ≠ 0 ∧ c.2 ∈ Ioc (-π) π ∧ |c.2| ≤ 2 := by
    intro c hc
    have h2 : |c.2| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg c.1, hc.out]) two_pos.le
    refine ⟨?_, ⟨?_, ?_⟩, h2⟩
    · rintro rfl
      simp [hK] at hc
    all_goals linarith [abs_le.1 h2, pi_gt_three]
  have hcircle : ∀ c ∈ K, logCoord k c = (longCoord c.1, shortCoord c.2) ∧ ‖P c‖ = 1 := by
    intro c hc
    obtain ⟨h0, hy, h2⟩ := hKy c hc
    have he := logCoord_of_le (k := k) (a := c) (by rw [hc.out]; norm_num)
    have hne := exp_logCoord_ne_one hk hy h0
    rw [he] at hne
    refine ⟨he, ?_⟩
    simp only [hP, he]
    refine (norm_pants_le_one_iff hne).2.2 ?_
    have := three_cosh_sub_five_cos (a := c) (by linarith)
    rw [hc.out] at this
    linarith
  set W : Set (ℝ × ℝ) := {c | |c.2| < 4 ∧ Complex.exp (equivRealProdCLM.symm (logCoord k c)) ≠ 1}
  have hcont : ContinuousOn (logCoord k) {c | |c.2| < 4} := fun c hc =>
    (contDiffAt_logCoord k hc).continuousAt.continuousWithinAt
  have hW : IsOpen W :=
    ((Complex.continuous_exp.comp equivRealProdCLM.symm.continuous).comp_continuousOn hcont
      ).isOpen_inter_preimage (isOpen_lt continuous_snd.abs continuous_const) isOpen_compl_singleton
  have hPc : ContinuousOn P W := by
    intro c hc
    obtain ⟨L, -, hL⟩ := hasFDerivAt_pants hc.2
    exact (hL.continuousAt.comp (contDiffAt_logCoord k hc.1).continuousAt).continuousWithinAt
  have hKW : K ⊆ W ∩ P ⁻¹' {z | ‖z‖ < 1 + η} := fun c hc =>
    ⟨⟨by linarith [(hKy c hc).2.2], exp_logCoord_ne_one hk (hKy c hc).2.1 (hKy c hc).1⟩,
      by simp [(hcircle c hc).2, hη]⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (by fun_prop) continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 2)).subset ?_)
    intro c hc
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg c.2, hc.out]) two_pos.le, (hKy c hc).2.2⟩
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_thickening_subset_open
    (hPc.isOpen_inter_preimage hW (isOpen_lt continuous_norm continuous_const)) hKW
  set ε := min (1 / 2) (δ / 3)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεδ : ε ≤ δ / 3 := min_le_right _ _
  have hε1 : ε ≤ 1 := by linarith
  have hpos : ∀ c : ℝ × ℝ, 1 / 4 < c.1 ^ 2 + c.2 ^ 2 → bandSqueeze ε c ≠ 0 := fun c hc h => by
    have := sq_bandSqueeze ε (a := c) (by linarith)
    have hg := (squeezeRadius_bounds hε hε1 ((lt_sqrt (by norm_num)).2
      (by linarith : (1 / 2) ^ 2 < c.1 ^ 2 + c.2 ^ 2))).1
    simp [h] at this
    nlinarith
  have hC : ∀ a ∈ pantsDomain, 1 / 4 < a.1 ^ 2 + wrapAngle a.2 ^ 2 ∧
      (bandSqueeze ε (a.1, wrapAngle a.2)).2 ∈ Ioc (-π) π := by
    intro a ha
    obtain ⟨hw, n, hn⟩ := wrapAngle_spec a.2
    have h := hn ▸ ha.2 n
    exact ⟨h, bandSqueeze_snd_mem_Ioc hε hε1 h hw⟩
  have hne : ∀ a ∈ pantsDomain,
      Complex.exp (equivRealProdCLM.symm (logCoord k (bandSqueeze ε (a.1, wrapAngle a.2)))) ≠ 1 :=
    fun a ha => exp_logCoord_ne_one hk (hC a ha).2 (hpos _ (hC a ha).1)
  have hmain : ∀ a ∈ pantsDomain,
      ContDiffAt ℝ ∞ (pantsMap ε k) a ∧ Injective (fderiv ℝ (pantsMap ε k) a) := by
    intro a ha
    obtain ⟨n, hn, hy, hev⟩ := exists_pantsMap_eventuallyEq ε k ha
    have hT : HasFDerivAt (fun b : ℝ × ℝ => (b.1, b.2 + 2 * π * n))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) a :=
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add_const (2 * π * n))).congr_fderiv
        (ContinuousLinearMap.ext fun v => rfl)
    have hc1 : 0 < a.1 ^ 2 + (a.2 + 2 * π * n) ^ 2 := by linarith
    have hy' := bandSqueeze_snd_mem_Ioc (a := (a.1, a.2 + 2 * π * n)) hε hε1 hn hy
    have h4 : |(bandSqueeze ε (a.1, a.2 + 2 * π * n)).2| < 4 :=
      lt_of_le_of_lt (abs_le.2 ⟨hy'.1.le, hy'.2⟩) pi_lt_four
    have hw := exp_logCoord_ne_one hk hy' (hpos _ hn)
    obtain ⟨L, hL, hL'⟩ := hasFDerivAt_pants hw
    have hS := contDiffAt_bandSqueeze ε (a := (a.1, a.2 + 2 * π * n)) hc1
    have hQ := contDiffAt_logCoord k h4
    have hD := ((hL'.comp _ (hQ.differentiableAt (by simp)).hasFDerivAt).comp _
      (hS.differentiableAt (by simp)).hasFDerivAt).comp a hT
    refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ hev, ?_⟩
    · have hp : ContDiffAt ℝ ∞ pants
          (equivRealProdCLM.symm (logCoord k (bandSqueeze ε (a.1, a.2 + 2 * π * n)))) := by
        unfold pants
        simp only [one_div]
        exact contDiffAt_const.sub
          (((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.sub contDiffAt_const).inv
            (sub_ne_zero.2 hw))
      have hT' := hp.comp _ (f := ⇑equivRealProdCLM.symm) equivRealProdCLM.symm.contDiff.contDiffAt
      exact ((hT'.comp _ hQ).comp _ hS).comp a
        (f := fun b : ℝ × ℝ => (b.1, b.2 + 2 * π * n))
        (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
    · rw [hev.fderiv_eq]
      simp only [Function.comp_def] at hD
      rw [hD.fderiv]
      exact ((hL.comp (injective_fderiv_logCoord hk h4)).comp
        (injective_fderiv_bandSqueeze hε hε1 hn)).comp injective_id
  refine ⟨pantsMap ε k, fun a ha => (hmain a ha).1.contDiffWithinAt,
    fun a ha => (hmain a ha).2, fun x y => ?_, fun a ha b hb h => ?_,
    fun a h _ => pantsMap_of_ge ε k h, fun a ha => ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [pantsMap, wrapAngle, toIocMod_add_right]
  · simp only [pantsMap, pants, one_div, sub_right_inj, inv_inj, sub_left_inj] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    obtain ⟨u1, u2⟩ := logCoord_snd_mem_Ioc (k := k) (hC a ha).2
    obtain ⟨v1, v2⟩ := logCoord_snd_mem_Ioc (k := k) (hC b hb).2
    have h1 := congrArg Complex.re hn
    have h2 := congrArg Complex.im hn
    simp [equivRealProdCLM_symm_apply] at h1 h2
    have hn0 : n = 0 := by
      have l1 : (n : ℝ) < 1 := by nlinarith [pi_pos]
      have l2 : (-1 : ℝ) < (n : ℝ) := by nlinarith [pi_pos]
      norm_cast at l1 l2
      omega
    have hlt : ∀ c ∈ pantsDomain, |(bandSqueeze ε (c.1, wrapAngle c.2)).2| < 4 := fun c hc =>
      lt_of_le_of_lt (abs_le.2 ⟨(hC c hc).2.1.le, (hC c hc).2.2⟩) pi_lt_four
    have := bandSqueeze_injOn hε hε1 (hC a ha).1 (hC b hb).1
      (logCoord_injOn hk (hlt a ha) (hlt b hb) (Prod.ext h1 (by simpa [hn0] using h2)))
    rw [← expPair_wrapAngle a, ← expPair_wrapAngle b, this]
  · obtain ⟨hc, hy⟩ := hC a ha
    rcases le_or_gt √(a.1 ^ 2 + wrapAngle a.2 ^ 2) 2 with hr | hr
    · set c := bandSqueeze ε (a.1, wrapAngle a.2) with hcdef
      set s := squeezeRadius ε √(a.1 ^ 2 + wrapAngle a.2 ^ 2) with hsdef
      obtain ⟨h0, hle, -, -⟩ := squeezeRadius_bounds hε hε1 ((lt_sqrt (by norm_num)).2
        (by linarith : (1 / 2) ^ 2 < a.1 ^ 2 + wrapAngle a.2 ^ 2))
      obtain ⟨s1, s2⟩ := hle hr
      rw [← hsdef] at h0 s1 s2
      have hs : c.1 ^ 2 + c.2 ^ 2 = s ^ 2 := sq_bandSqueeze ε (by linarith)
      have hn : ‖c‖ ≤ s := by
        rw [Prod.norm_def, max_le_iff]
        exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg c.2]) h0.le,
          abs_le_of_sq_le_sq (by nlinarith [sq_nonneg c.1]) h0.le⟩
      refine (hδU (Metric.mem_thickening_iff.2 ⟨(2 / s) • c, ?_, ?_⟩)).2
      · simp only [hK, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, div_pow,
          ← mul_add, hs]
        field_simp
        norm_num
      · rw [dist_eq_norm', show (2 / s) • c - c = (2 / s - 1) • c by rw [sub_smul, one_smul],
          norm_smul, norm_of_nonneg (by rw [sub_nonneg, le_div_iff₀ h0]; linarith)]
        calc (2 / s - 1) * ‖c‖ ≤ (2 / s - 1) * s :=
              mul_le_mul_of_nonneg_left hn (by rw [sub_nonneg, le_div_iff₀ h0]; linarith)
          _ = 2 - s := by field_simp
          _ < δ := by linarith
    · have hout : 4 < (bandSqueeze ε (a.1, wrapAngle a.2)).1 ^ 2 +
          (bandSqueeze ε (a.1, wrapAngle a.2)).2 ^ 2 := by
        rw [sq_bandSqueeze ε (a := (a.1, wrapAngle a.2)) (by linarith)]
        nlinarith [(squeezeRadius_bounds hε hε1 (by linarith)).2.2.2 hr]
      have := (norm_pants_le_one_iff (hne a ha)).1.2
        (five_cos_lt_three_cosh hk (abs_le.2 ⟨hy.1.le, hy.2⟩) hout)
      exact lt_add_of_lt_of_pos this hη
  · exact fun h => hne a ha (exp_eq_one_of_pants (Or.inl h))
  · exact fun h => hne a ha (exp_eq_one_of_pants (Or.inr h))
  · have hid : ∀ c ∈ K, pantsMap ε k c = P c := by
      intro c hc
      have hw : wrapAngle c.2 = c.2 := (toIocMod_eq_self _).2
        ⟨(hKy c hc).2.1.1, by linarith [(hKy c hc).2.1.2]⟩
      have h2 : √(c.1 ^ 2 + c.2 ^ 2) = 2 := by
        rw [hc.out, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq two_pos.le]
      have hg : squeezeRadius ε 2 = 2 := by simp [squeezeRadius]
      simp [pantsMap, hP, hw, bandSqueeze, h2, hg]
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨c, hc, rfl⟩
      simp [hid c hc, (hcircle c hc).2]
    obtain ⟨c, hc, rfl⟩ := exists_pants_logCoord_eq k (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨c, hc, hid c hc⟩

end Canon.CassonHeegaard

end
