import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndModel
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp

/-!
# The tube onto which a deformed end develops

The end model of parameter `c` takes the horoball above height `H` onto the tube
`‖c z + 1‖ H < t` about the line `c z + 1 = 0`, without that line; for `c = 0` the tube is the
horoball and the line is empty. When a coprime pair `(a, b)` has `c (a + b T) = 2 π i`, two points
have the same image exactly when an element of the lattice with trivial holonomy moves one to the
other, and the holonomy of the lattice is cyclic and moves the line discretely.

## Main results

* `Canon.DeformedEnd.image_endModel`
* `Canon.DeformedEnd.exists_lattice_of_endModel_eq`
* `Canon.DeformedEnd.exists_ball_subset_tube`
* `Canon.DeformedEnd.finite_bendIso_small`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp

variable {c T τ₀ : ℂ} {H : ℝ}

/-- The hyperbolic sine of the distance from the line `c z + 1 = 0`, times `|c|`; for `c = 0` the
inverse of the height. -/
def ratio (c : ℂ) (p : UpperHalfSpace3) : ℝ := ‖c * p.base + 1‖ / p.height

/-- The tube of the deformed end above height `H`. -/
def tube (c : ℂ) (H : ℝ) : Set UpperHalfSpace3 := {p | ratio c p * H < 1}

/-- The line about which a deformed end spirals. -/
def core (c : ℂ) : Set UpperHalfSpace3 := {p | c * p.base + 1 = 0}

/-- A coprime pair is the coefficient of the end, or the end is a cusp. -/
def IsIntegralCoefficient (c T : ℂ) : Prop :=
  c = 0 ∨ ∃ a b : ℤ, IsCoprime a b ∧ c * (a + b * T) = 2 * Real.pi * Complex.I

/-- The ratio is continuous. -/
theorem continuous_ratio (c : ℂ) : Continuous (ratio c) :=
  ((continuous_base.const_mul c).add continuous_const).norm.div continuous_height
    fun p => p.height_pos.ne'

/-- The tube is open. -/
theorem isOpen_tube (c : ℂ) (H : ℝ) : IsOpen (tube c H) :=
  isOpen_lt ((continuous_ratio c).mul continuous_const) continuous_const

/-- The line is closed. -/
theorem isClosed_core (c : ℂ) : IsClosed (core c) :=
  isClosed_eq ((continuous_base.const_mul c).add continuous_const) continuous_const

/-- The line has ratio zero. -/
theorem ratio_of_mem_core {p : UpperHalfSpace3} (hp : p ∈ core c) : ratio c p = 0 := by
  rw [ratio, show c * p.base + 1 = 0 from hp, norm_zero, zero_div]

/-- The line lies in every tube. -/
theorem core_subset_tube (c : ℂ) (H : ℝ) : core c ⊆ tube c H := fun p hp => by
  show ratio c p * H < 1
  rw [ratio_of_mem_core hp, zero_mul]
  exact one_pos

/-- Without bending there is no line. -/
theorem core_zero : core 0 = ∅ := eq_empty_of_forall_notMem fun p hp => by
  simp [core] at hp

/-- A bent horizontal coordinate. -/
theorem mul_base_bend_add_one (c : ℂ) (p : UpperHalfSpace3) :
    c * (bend c p).base + 1 = Complex.exp (c * p.base) := by
  simp [bend, mul_bendBase]

/-- The model turns height into ratio. -/
theorem ratio_bend (c : ℂ) (p : UpperHalfSpace3) : ratio c (bend c p) = 1 / p.height := by
  rw [ratio, mul_base_bend_add_one, Complex.norm_exp]
  show _ / (Real.exp (c * p.base).re * p.height) = _
  field_simp

/-- The model avoids the line. -/
theorem bend_notMem_core (c : ℂ) (p : UpperHalfSpace3) : bend c p ∉ core c := by
  simp [core, mul_base_bend_add_one, Complex.exp_ne_zero]

/-- Every point off the line is a bent point. -/
theorem exists_bend_eq {w : UpperHalfSpace3} (hw : w ∉ core c) : ∃ q, bend c q = w := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨w, by ext1 <;> simp [bend, bendBase_zero]⟩
  have hn : c * w.base + 1 ≠ 0 := hw
  refine ⟨⟨Complex.log (c * w.base + 1) / c, w.height / ‖c * w.base + 1‖,
    div_pos w.height_pos (norm_pos_iff.2 hn)⟩, ?_⟩
  have hz : c * (Complex.log (c * w.base + 1) / c) = Complex.log (c * w.base + 1) :=
    mul_div_cancel₀ _ hc
  ext1
  · refine mul_left_cancel₀ hc ?_
    simp [bend, mul_bendBase, hz, Complex.exp_log hn]
  · simp [bend, hz, Complex.log_re, Real.exp_log (norm_pos_iff.2 hn),
      mul_div_cancel₀ _ (norm_ne_zero_iff.2 hn)]

/-- The shear with two honest moduli is a homeomorphism. -/
def shearHomeomorph (h₀ : τ₀.im ≠ 0) (hT : T.im ≠ 0) : UpperHalfSpace3 ≃ₜ UpperHalfSpace3 where
  toFun := shearPoint τ₀ T
  invFun := shearPoint T τ₀
  left_inv p := by
    ext1
    · apply Complex.ext <;> simp [shearPoint, shearBase, h₀, hT]
      ring
    · rfl
  right_inv p := by
    ext1
    · apply Complex.ext <;> simp [shearPoint, shearBase, h₀, hT]
      ring
    · rfl
  continuous_toFun := by
    have := continuous_base
    have := continuous_height
    refine continuous_of_coordinates ?_ ?_ <;> simp only [shearPoint, shearBase] <;> fun_prop
  continuous_invFun := by
    have := continuous_base
    have := continuous_height
    refine continuous_of_coordinates ?_ ?_ <;> simp only [shearPoint, shearBase] <;> fun_prop

/-- The end model is a local homeomorphism. -/
theorem isLocalHomeomorph_endModel (h₀ : τ₀.im ≠ 0) (hT : T.im ≠ 0) (c : ℂ) :
    IsLocalHomeomorph (endModel τ₀ T c) :=
  (isLocalHomeomorph_bend c).comp (shearHomeomorph h₀ hT).isLocalHomeomorph

/-- The ratio of a developed point. -/
theorem ratio_endModel (τ₀ T c : ℂ) (p : UpperHalfSpace3) :
    ratio c (endModel τ₀ T c p) = 1 / p.height :=
  ratio_bend c _

/-- A developed point is in the tube exactly when it starts above its height. -/
theorem endModel_mem_tube {p : UpperHalfSpace3} :
    endModel τ₀ T c p ∈ tube c H ↔ H < p.height := by
  show ratio c (endModel τ₀ T c p) * H < 1 ↔ _
  rw [ratio_endModel, one_div_mul_eq_div, div_lt_one p.height_pos]

/-- The horoball is developed onto the tube without its line. -/
theorem image_endModel (h₀ : τ₀.im ≠ 0) (hT : T.im ≠ 0) (c : ℂ) (H : ℝ) :
    endModel τ₀ T c '' {p | H < p.height} = tube c H \ core c := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨endModel_mem_tube.2 hp, bend_notMem_core c _⟩
  · rintro ⟨hwt, hwc⟩
    obtain ⟨q, rfl⟩ := exists_bend_eq hwc
    obtain ⟨p, rfl⟩ := (shearHomeomorph h₀ hT).surjective q
    exact ⟨p, endModel_mem_tube.1 hwt, rfl⟩

/-- A bent translation multiplies the distance from the line and the height alike. -/
theorem mul_base_bendIso_add_one (c n : ℂ) (p : UpperHalfSpace3) :
    c * (bendIso c n p).base + 1 = Complex.exp (c * n) * (c * p.base + 1) := by
  rw [(bendIso_apply c n p).1, mul_add c, mul_bendBase]
  ring

/-- Bent translations keep the ratio. -/
theorem ratio_bendIso (c n : ℂ) (p : UpperHalfSpace3) :
    ratio c (bendIso c n p) = ratio c p := by
  rw [ratio, mul_base_bendIso_add_one, norm_mul, Complex.norm_exp, (bendIso_apply c n p).2,
    mul_div_mul_left _ _ (Real.exp_ne_zero _), ratio]

/-- Bent translations keep the line. -/
theorem bendIso_mem_core_iff (c n : ℂ) {p : UpperHalfSpace3} :
    bendIso c n p ∈ core c ↔ p ∈ core c := by
  simp [core, mul_base_bendIso_add_one, Complex.exp_ne_zero]

/-- Bent translations keep each tube. -/
theorem bendIso_mem_tube_iff (c n : ℂ) {p : UpperHalfSpace3} :
    bendIso c n p ∈ tube c H ↔ p ∈ tube c H := by
  simp [tube, ratio_bendIso]

/-- A bent translation is trivial when it is one full turn. -/
theorem bendIso_eq_one {c n : ℂ} (hc : c ≠ 0) (h : Complex.exp (c * n) = 1) :
    bendIso c n = 1 := by
  have hb : bendBase c n = 0 := mul_left_cancel₀ hc (by rw [mul_bendBase, h, sub_self, mul_zero])
  have hre : Real.exp (c * n).re = 1 := by rw [← Complex.norm_exp, h, norm_one]
  refine IsometryEquiv.ext fun p => ?_
  ext1
  · rw [(bendIso_apply c n p).1, h, hb]; simp
  · rw [(bendIso_apply c n p).2, hre]; simp

/-- Two points with one developed image differ by an element of the lattice whose holonomy is
trivial. -/
theorem exists_lattice_of_endModel_eq (h₀ : τ₀.im ≠ 0) (hT : T.im ≠ 0)
    (hd : IsIntegralCoefficient c T) {p q : UpperHalfSpace3}
    (h : endModel τ₀ T c p = endModel τ₀ T c q) :
    ∃ a b : ℤ, bendIso c (a + b * T) = 1 ∧ q = translationMatrix (a + b * τ₀) • p := by
  have hh : p.height = q.height := by
    have := congrArg (ratio c) h
    rw [ratio_endModel, ratio_endModel] at this
    simpa using this
  rcases hd with rfl | ⟨a, b, -, hab⟩
  · refine ⟨0, 0, IsometryEquiv.ext fun w => ?_, ?_⟩
    · rw [bendIso_zero]; ext1 <;> simp
    · have : shearHomeomorph h₀ hT p = shearHomeomorph h₀ hT q := by
        have hb := congrArg UpperHalfSpace3.base h
        ext1
        · simpa [endModel, bend, bendBase_zero, shearHomeomorph] using hb
        · exact hh
      rw [(shearHomeomorph h₀ hT).injective this]
      ext1 <;> simp
  have hc : c ≠ 0 := fun h0 => by simp [h0, Real.pi_ne_zero] at hab
  have he : Complex.exp (c * (shearPoint τ₀ T q).base) =
      Complex.exp (c * (shearPoint τ₀ T p).base) := by
    have hb := congrArg (fun w => c * UpperHalfSpace3.base w + 1) h
    simp only [endModel, mul_base_bend_add_one] at hb
    exact hb.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hbase : (shearPoint τ₀ T q).base =
      (shearPoint τ₀ T p).base + (((n * a : ℤ) : ℂ) + ((n * b : ℤ) : ℂ) * T) := by
    refine mul_left_cancel₀ hc ?_
    rw [hn, ← hab]
    push_cast
    ring
  refine ⟨n * a, n * b, bendIso_eq_one hc ?_, (shearHomeomorph h₀ hT).injective ?_⟩
  · have : c * (((n * a : ℤ) : ℂ) + ((n * b : ℤ) : ℂ) * T) = n * (2 * Real.pi * Complex.I) := by
      rw [← hab]; push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  · ext1
    · refine hbase.trans ?_
      show _ = shearBase τ₀ T (translationMatrix _ • p).base
      rw [translationMatrix_smul_base, shearBase_add h₀]
      rfl
    · show q.height = (translationMatrix _ • p).height
      rw [translationMatrix_smul_height, hh]

/-- The ratio grows at most linearly with a moved point. -/
theorem ratio_le (c : ℂ) (p q : UpperHalfSpace3) :
    ratio c q ≤ Real.exp (dist p q) *
      (ratio c p + ‖c‖ * √(2 * (Real.cosh (dist p q) - 1))) := by
  set d := dist p q
  set s := √(2 * (Real.cosh d - 1))
  have hp := p.height_pos
  have hq := q.height_pos
  have hE : p.height ≤ Real.exp d * q.height := by
    simpa [d, dist_comm] using height_le_exp_dist q p
  have hE' : √(p.height * q.height) ≤ Real.exp d * q.height := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have := mul_le_mul_of_nonneg_right hE hq.le
    have h1 : (1 : ℝ) ≤ Real.exp d := Real.one_le_exp dist_nonneg
    nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos d).le (sub_nonneg.2 h1)) (sq_nonneg q.height)]
  have hb : ‖q.base - p.base‖ ≤ s * √(p.height * q.height) := by
    rw [← Real.sqrt_mul (by linarith [Real.one_le_cosh d]), Real.le_sqrt (norm_nonneg _)
      (mul_nonneg (by linarith [Real.one_le_cosh d]) (by positivity))]
    have := cosh_dist p q
    rw [sq_dist_toEuclidean, eq_comm, ← eq_sub_iff_add_eq', div_eq_iff (by positivity)] at this
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith [sq_nonneg (p.height - q.height)]
  have htri : ‖c * q.base + 1‖ ≤ ‖c * p.base + 1‖ + ‖c‖ * ‖q.base - p.base‖ := by
    rw [← norm_mul]
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1
    ring
  have hr : ‖c * p.base + 1‖ = ratio c p * p.height := (div_mul_cancel₀ _ hp.ne').symm
  rw [ratio, div_le_iff₀ hq]
  calc ‖c * q.base + 1‖ ≤ ratio c p * p.height + ‖c‖ * (s * √(p.height * q.height)) := by
        rw [← hr]; exact htri.trans (by gcongr)
    _ ≤ ratio c p * (Real.exp d * q.height) + ‖c‖ * (s * (Real.exp d * q.height)) := by
        have : 0 ≤ ratio c p := div_nonneg (norm_nonneg _) hp.le
        gcongr
    _ = _ := by ring

/-- Balls of one radius about the points of a smaller tube lie in a bigger one. -/
theorem exists_ball_subset_tube (c : ℂ) {H H' : ℝ} (hH : 0 < H) (hH' : H < H') :
    ∃ r > 0, ∀ p, ratio c p * H' ≤ 1 → ball p r ⊆ tube c H := by
  set F : ℝ → ℝ := fun d => Real.exp d * (1 / H' + ‖c‖ * √(2 * (Real.cosh d - 1))) * H
  have hF : ContinuousAt F 0 := Continuous.continuousAt (by fun_prop)
  have h0 : F 0 < 1 := by
    simp only [F, Real.exp_zero, Real.cosh_zero, sub_self, mul_zero, Real.sqrt_zero, add_zero,
      one_mul]
    rw [one_div_mul_eq_div, div_lt_one (hH.trans hH')]
    exact hH'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hF (Iio_mem_nhds h0))
  refine ⟨r, hr, fun p hp q hq => ?_⟩
  have hd : dist p q < r := by rwa [dist_comm]
  have h1 : F (dist p q) < 1 := hball (by
    rw [mem_ball, Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]; exact hd)
  have hp' : ratio c p ≤ 1 / H' := by rwa [le_div_iff₀ (hH.trans hH')]
  refine lt_of_le_of_lt ?_ h1
  exact mul_le_mul_of_nonneg_right ((ratio_le c p q).trans (mul_le_mul_of_nonneg_left
    (by linarith) (Real.exp_pos _).le)) hH.le

/-- The line lies in the closure of its complement. -/
theorem core_subset_closure (c : ℂ) {O : Set UpperHalfSpace3} (hO : IsOpen O) :
    O ∩ core c ⊆ closure (O \ core c) := by
  rintro p ⟨hpO, hp⟩
  have hc : c ≠ 0 := by rintro rfl; simp [core] at hp
  let f : ℝ → UpperHalfSpace3 := fun t => ⟨p.base + t, p.height, p.height_pos⟩
  have hf : Continuous f := continuous_of_coordinates
    (continuous_const.add Complex.continuous_ofReal) continuous_const
  have hf0 : f 0 = p := by ext1 <;> simp [f]
  refine mem_closure_of_tendsto (hf0 ▸ (hf.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [nhdsWithin_le_nhds ((hf.tendsto 0) (hO.mem_nhds (hf0.symm ▸ hpO))),
    self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  refine ⟨ht, fun h => ?_⟩
  have h1 : c * (p.base + t) + 1 = 0 := h
  have h2 : c * p.base + 1 = 0 := hp
  have : c * (t : ℂ) = 0 := by linear_combination h1 - h2
  simp [hc, ht0.ne'] at this

/-- The translation along the line is at most the displacement. -/
theorem abs_re_le_dist (c n : ℂ) (p : UpperHalfSpace3) :
    |(c * n).re| ≤ dist p (bendIso c n p) := by
  have h1 := height_le_exp_dist p (bendIso c n p)
  have h2 := height_le_exp_dist (bendIso c n p) p
  rw [(bendIso_apply c n p).2] at h1 h2
  rw [dist_comm] at h2
  have hp := p.height_pos
  rw [abs_le]
  constructor
  · have : 1 ≤ Real.exp (dist p (bendIso c n p)) * Real.exp (c * n).re := by
      refine le_of_mul_le_mul_right (a := p.height) ?_ hp
      rw [one_mul, mul_assoc]
      exact h2
    rw [← Real.exp_add, Real.one_le_exp_iff] at this
    linarith
  · exact Real.exp_le_exp.1 (le_of_mul_le_mul_right h1 hp)

/-- Only finitely many holonomies of the lattice move along the line by at most a given amount. -/
theorem finite_bendIso_small (hT : T.im ≠ 0) (hc : c ≠ 0) (hd : IsIntegralCoefficient c T)
    (r : ℝ) :
    {e | ∃ x y : ℤ, e = bendIso c (x + y * T) ∧ |(c * (x + y * T)).re| ≤ r}.Finite := by
  obtain ⟨a, b, ⟨u, v, huv⟩, hab⟩ := hd.resolve_left hc
  set ε : ℂ := (v : ℂ) - u * T
  have hdecomp : ∀ x y : ℤ, (x : ℂ) + y * T =
      ((x * u + y * v : ℤ) : ℂ) * (a + b * T) + ((x * b - y * a : ℤ) : ℂ) * ε := by
    intro x y
    have h : (u : ℂ) * a + v * b = 1 := by exact_mod_cast huv
    simp only [ε]
    push_cast
    linear_combination -((x : ℂ) + y * T) * h
  have hε : (c * ε).re ≠ 0 := by
    intro h0
    have h1 : (a + b * T : ℂ) ≠ 0 := fun h => by simp [h, Real.pi_ne_zero] at hab
    -- `ε` would be a real multiple of `a + b T`
    set θ : ℝ := (c * ε).im / (2 * Real.pi)
    have hεθ : ε = θ * (a + b * T) := by
      refine mul_left_cancel₀ hc ?_
      rw [mul_left_comm, hab]
      rw [← Complex.re_add_im (c * ε), h0]
      push_cast [θ]
      field_simp [Real.pi_ne_zero]
      ring
    have him : -(u : ℝ) = θ * b := by
      have := congrArg Complex.im hεθ
      simp [ε] at this
      exact mul_right_cancel₀ hT (by linear_combination this)
    have hre : (v : ℝ) = θ * a := by
      have := congrArg Complex.re hεθ
      simp [ε] at this
      linear_combination this + (T.re) * (-him)
    have : (u : ℝ) * a + v * b = 1 := by exact_mod_cast huv
    have hzero : (u : ℝ) * a + v * b = 0 := by linear_combination -(a : ℝ) * him + (b : ℝ) * hre
    linarith
  have hkey : ∀ x y : ℤ, (c * (x + y * T)).re = ((x * b - y * a : ℤ) : ℝ) * (c * ε).re ∧
      bendIso c (x + y * T) = bendIso c (((x * b - y * a : ℤ) : ℂ) * ε) := by
    intro x y
    rw [hdecomp x y]
    refine ⟨?_, ?_⟩
    · rw [mul_add, show c * (((x * u + y * v : ℤ) : ℂ) * (a + b * T)) =
        ((x * u + y * v : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by rw [← hab]; ring]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    · rw [bendIso_add, bendIso_eq_one hc (n := ((x * u + y * v : ℤ) : ℂ) * (a + b * T)) ?_, one_mul]
      rw [show c * (((x * u + y * v : ℤ) : ℂ) * (a + b * T)) =
        ((x * u + y * v : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by rw [← hab]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
  set B : ℤ := ⌈r / |(c * ε).re|⌉
  refine ((Set.finite_Icc (-B) B).image fun j : ℤ => bendIso c ((j : ℂ) * ε)).subset ?_
  rintro _ ⟨x, y, rfl, hr⟩
  obtain ⟨hre, heq⟩ := hkey x y
  refine ⟨x * b - y * a, ?_, heq.symm⟩
  rw [hre, abs_mul, ← le_div_iff₀ (abs_pos.2 hε)] at hr
  have h : ((|x * b - y * a| : ℤ) : ℝ) ≤ (B : ℝ) := by
    rw [Int.cast_abs]
    exact hr.trans (Int.le_ceil _)
  exact abs_le.1 (Int.cast_le.1 h)

/-- A holonomy of the lattice that fixes a point of the line is trivial. -/
theorem bendIso_eq_one_of_fixed (hT : T.im ≠ 0) (hd : IsIntegralCoefficient c T)
    {w : UpperHalfSpace3} (hw : w ∈ core c) {x y : ℤ}
    (hfix : bendIso c (x + y * T) w = w) : bendIso c (x + y * T) = 1 := by
  have hc : c ≠ 0 := by rintro rfl; simp [core] at hw
  have hre : (c * (x + y * T)).re = 0 := by
    have := abs_re_le_dist c (x + y * T) w
    rwa [hfix, dist_self, abs_nonpos_iff] at this
  obtain ⟨a, b, hcop, hab⟩ := hd.resolve_left hc
  set θ : ℝ := (c * ((x : ℂ) + y * T)).im / (2 * Real.pi)
  have hθ : (x : ℂ) + y * T = θ * (a + b * T) := by
    refine mul_left_cancel₀ hc ?_
    rw [mul_left_comm, hab]
    rw [← Complex.re_add_im (c * ((x : ℂ) + y * T)), hre]
    push_cast [θ]
    field_simp [Real.pi_ne_zero]
    ring
  have hy : (y : ℝ) = θ * b := by
    have := congrArg Complex.im hθ
    simp at this
    exact mul_right_cancel₀ hT (by linear_combination this)
  have hx : (x : ℝ) = θ * a := by
    have := congrArg Complex.re hθ
    simp at this
    linear_combination this + T.re * (-hy)
  obtain ⟨u, v, huv⟩ := hcop
  have hint : ((u * x + v * y : ℤ) : ℝ) = θ := by
    have : (u : ℝ) * a + v * b = 1 := by exact_mod_cast huv
    push_cast
    linear_combination (u : ℝ) * hx + (v : ℝ) * hy + θ * this
  refine bendIso_eq_one hc ?_
  rw [hθ, ← hint, mul_left_comm, hab, Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I]

end Canon.DeformedEnd

end
