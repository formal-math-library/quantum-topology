import Canon.Geometry.Manifold.Diffeomorph.DiskBundle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Filter Metric Topology Manifold
open scoped ContDiff

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝕊" d:max => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

namespace DiskTwist

/-- The bump `ρ(v) = smoothTransition (1 - 4‖v‖²)`: equal to `1` at `0`, zero for `‖v‖ ≥ 1/2`. -/
def bump (v : 𝔼 2) : ℝ := Real.smoothTransition (1 - 4 * ‖v‖ ^ 2)

/-- The rotation of the plane by the angle `a`, in coordinates. -/
def rot (a : ℝ) (v : 𝔼 2) : 𝔼 2 :=
  WithLp.toLp 2 ![Real.cos a * v 0 - Real.sin a * v 1, Real.sin a * v 0 + Real.cos a * v 1]

/-- The first coordinate of a rotated vector. -/
@[simp] theorem rot_zero_apply (a : ℝ) (v : 𝔼 2) :
    rot a v 0 = Real.cos a * v 0 - Real.sin a * v 1 := rfl

/-- The second coordinate of a rotated vector. -/
@[simp] theorem rot_one_apply (a : ℝ) (v : 𝔼 2) :
    rot a v 1 = Real.sin a * v 0 + Real.cos a * v 1 := rfl

/-- The squared norm of a vector of the plane from its coordinates. -/
theorem norm_sq_two (v : 𝔼 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Rotations preserve the norm. -/
theorem norm_rot (a : ℝ) (v : 𝔼 2) : ‖rot a v‖ = ‖v‖ := by
  have h : ‖rot a v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_two, norm_sq_two, rot_zero_apply, rot_one_apply]
    nlinarith [Real.sin_sq_add_cos_sq a]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- Rotating by `b` after `a` is rotating by `a + b`. -/
theorem rot_rot (a b : ℝ) (v : 𝔼 2) : rot b (rot a v) = rot (a + b) v := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, rot_zero_apply, rot_one_apply, Real.cos_add, Real.sin_add]
    ring
  · simp only [Fin.mk_one, rot_zero_apply, rot_one_apply, Real.cos_add, Real.sin_add]
    ring

/-- The rotation by the angle `0` is the identity. -/
theorem rot_zero (v : 𝔼 2) : rot 0 v = v := by
  ext i
  fin_cases i <;> simp

/-- The twist `v ↦ rot (t ρ(v)) v`. -/
def twistFun (t : ℝ) (v : 𝔼 2) : 𝔼 2 := rot (t * bump v) v

/-- The twist preserves the norm, hence the bump. -/
theorem bump_twistFun (t : ℝ) (v : 𝔼 2) : bump (twistFun t v) = bump v := by
  simp only [bump, twistFun, norm_rot]

/-- The twists by `t` and `-t` are inverse to each other. -/
theorem twistFun_neg_twistFun (t : ℝ) (v : 𝔼 2) : twistFun (-t) (twistFun t v) = v := by
  rw [twistFun, bump_twistFun, twistFun, rot_rot, ← add_mul, add_neg_cancel, zero_mul, rot_zero]

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- The twist is smooth. -/
theorem contDiff_twistFun (t : ℝ) : ContDiff ℝ ∞ (twistFun t) := by
  have ha : ContDiff ℝ ∞ fun v : 𝔼 2 => t * bump v := contDiff_const.mul contDiff_bump
  have h0 : ContDiff ℝ ∞ fun v : 𝔼 2 => v 0 := (contDiff_piLp 2).1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun v : 𝔼 2 => v 1 := (contDiff_piLp 2).1 contDiff_id 1
  have hc := Real.contDiff_cos.comp ha
  have hs := Real.contDiff_sin.comp ha
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact (hc.mul h0).sub (hs.mul h1)
  · exact (hs.mul h0).add (hc.mul h1)

/-- The twist is the identity where `‖v‖ > 1/2`. -/
theorem twistFun_of_half_lt (t : ℝ) {v : 𝔼 2} (hv : 1 / 2 < ‖v‖) : twistFun t v = v := by
  have hb : bump v = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg v])
  rw [twistFun, hb, mul_zero, rot_zero]

/-- The twist by `t` as a permutation of `ℝ²`. -/
def twistPerm (t : ℝ) : Equiv.Perm (𝔼 2) where
  toFun := twistFun t
  invFun := twistFun (-t)
  left_inv := twistFun_neg_twistFun t
  right_inv v := by simpa using twistFun_neg_twistFun (-t) v

/-- The twist by `t` is an element of `Diff(D², ∂)`: a diffeomorphism of `ℝ²` equal to the
identity on the neighbourhood `‖v‖ > 1/2` of `ℝ² ∖ int D²`. -/
theorem twistPerm_mem (t : ℝ) : twistPerm t ∈ diffDiskBoundary 2 := by
  refine ⟨⟨⟨twistPerm t, (contDiff_twistFun t).contMDiff,
    (contDiff_twistFun (-t)).contMDiff⟩, rfl⟩, ?_⟩
  have hU : IsOpen {v : 𝔼 2 | 1 / 2 < ‖v‖} := isOpen_lt continuous_const continuous_norm
  have hs : (ball (0 : 𝔼 2) 1)ᶜ ⊆ {v : 𝔼 2 | 1 / 2 < ‖v‖} := fun v hv => by
    simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at hv
    exact lt_of_lt_of_le (by norm_num) hv
  filter_upwards [hU.mem_nhdsSet.2 hs] with v hv
  exact twistFun_of_half_lt t hv

/-- The twist by `t`, as an element of `Diff(D², ∂)`. -/
def twist (t : ℝ) : diffDiskBoundary 2 := ⟨twistPerm t, twistPerm_mem t⟩

/-- The twist by `b` after the twist by `a` is the twist by `a + b`. -/
theorem twist_mul (a b : ℝ) : twist b * twist a = twist (a + b) := by
  refine Subtype.ext (Equiv.ext fun v => ?_)
  change twistFun b (twistFun a v) = twistFun (a + b) v
  rw [twistFun, bump_twistFun, twistFun, rot_rot, twistFun, add_mul]

/-- The twist by `0` is the identity. -/
theorem twist_zero : twist 0 = 1 :=
  Subtype.ext (Equiv.ext fun v => by
    change rot (0 * bump v) v = v
    rw [zero_mul, rot_zero])

/-- The point `(1/4, 0)` of `int D²`. -/
def quarter : 𝔼 2 := WithLp.toLp 2 ![1 / 4, 0]

/-- The twist by `1` moves `(1/4, 0)` off the first axis: its second coordinate is
`sin ρ(1/4, 0) / 4 > 0`. -/
theorem twistFun_quarter_one_pos : 0 < twistFun 1 quarter 1 := by
  have hq : ‖quarter‖ ^ 2 = 1 / 16 := by
    rw [norm_sq_two]
    simp [quarter]
    norm_num
  have hb : 0 < bump quarter := Real.smoothTransition.pos_of_pos (by rw [hq]; norm_num)
  have hb1 : bump quarter ≤ 1 := Real.smoothTransition.le_one _
  have hs : 0 < Real.sin (1 * bump quarter) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
  have h0 : quarter 0 = 1 / 4 := rfl
  have h1 : quarter 1 = 0 := rfl
  rw [twistFun, rot_one_apply, h0, h1]
  nlinarith

/-- The twist by `1` is not the identity of `Diff(D², ∂)`. -/
theorem twist_one_ne_one : twist 1 ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : diffDiskBoundary 2 => (g : Equiv.Perm (𝔼 2)) quarter 1) h
  change twistFun 1 quarter 1 = quarter 1 at h1
  have h2 := twistFun_quarter_one_pos
  rw [h1] at h2
  simp [quarter] at h2

/-- The exponent of chart `i`: `0` for `false`, `1` for `true`. -/
def chartExp (i : Bool) : ℝ := if i then 1 else 0

/-- The `(D², ∂)`-bundle over `ℝ` with the two charts `false`, `true`, both over all of `ℝ`, and
transition `twist (e_j - e_i)` from chart `i` to chart `j`; the collar radius is `1/2`. -/
def twistDiskBundle : DiskBundle 𝓘(ℝ, ℝ) ℝ 2 where
  ι := Bool
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := false
  mem_baseSet_at _ := trivial
  coordChange i j _ := twist (chartExp j - chartExp i)
  coordChange_self i _ _ := by rw [sub_self, twist_zero]
  coordChange_comp i j k _ _ := by
    rw [twist_mul]
    congr 1
    ring
  contMDiffOn_coordChange i j :=
    ((contDiff_twistFun (chartExp j - chartExp i)).contMDiff.comp contMDiff_snd).contMDiffOn
  collarRadius _ := 1 / 2
  collarRadius_lt_one _ := by norm_num
  coordChange_collar i j _ _ v hv := twistFun_of_half_lt _ (by rwa [max_self] at hv)

/-- The transition of `twistDiskBundle` from chart `false` to chart `true` is `twist 1` (not the
identity: `twist_one_ne_one`). -/
theorem twistDiskBundle_coordChange :
    twistDiskBundle.coordChange false true = fun _ => twist 1 := by
  funext b
  change twist (chartExp true - chartExp false) = twist 1
  norm_num [chartExp]

/-- `stereoEquatorSymm` is a left inverse of `stereoEquator` on the open lower hemisphere. -/
theorem stereoEquatorSymm_stereoEquator {d : ℕ} (x : 𝕊 d)
    (hx : (x : 𝔼 (d + 1)) (Fin.last d) < 0) :
    EuclideanSpace.stereoEquatorSymm d (EuclideanSpace.stereoEquator d x) = x := by
  set a := (x : 𝔼 (d + 1)) (Fin.last d) with ha
  have h1a : 0 < 1 - a := by linarith
  have hx1 : ∑ i : Fin d, (x : 𝔼 (d + 1)) (Fin.castSucc i) ^ 2 + a ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (x : 𝔼 (d + 1))
    rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_castSucc] at h
    linarith
  have hy : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 = (1 - a ^ 2) / (1 - a) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [EuclideanSpace.stereoEquator, PiLp.smul_apply, smul_eq_mul,
      mul_pow, ← Finset.mul_sum, ← ha]
    rw [show ∑ i : Fin d, (x : 𝔼 (d + 1)) (Fin.castSucc i) ^ 2 = 1 - a ^ 2 by linarith,
      inv_pow, div_eq_inv_mul]
  have hne : 1 - a ≠ 0 := h1a.ne'
  have hy' : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 = (1 + a) / (1 - a) := by
    rw [hy, show 1 - a ^ 2 = (1 + a) * (1 - a) by ring, pow_two, mul_div_mul_right _ _ hne]
  have hp : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 + 1 = 2 / (1 - a) := by
    rw [hy', div_add_one hne]
    ring
  have hm : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 - 1 = 2 * a / (1 - a) := by
    rw [hy', div_sub_one hne]
    ring
  have hs : 2 / (‖EuclideanSpace.stereoEquator d x‖ ^ 2 + 1) = 1 - a := by
    rw [hp, div_div_eq_mul_div, mul_div_assoc]
    ring
  have hl : (‖EuclideanSpace.stereoEquator d x‖ ^ 2 - 1) /
      (‖EuclideanSpace.stereoEquator d x‖ ^ 2 + 1) = a := by
    rw [hp, hm, div_div_div_cancel_right₀ hne, mul_div_assoc]
    ring
  apply Subtype.ext
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp only [EuclideanSpace.stereoEquatorSymm, PiLp.toLp_apply, Fin.snoc_last]
    exact hl
  | cast j =>
    simp only [EuclideanSpace.stereoEquatorSymm, PiLp.toLp_apply, Fin.snoc_castSucc]
    rw [hs]
    simp only [EuclideanSpace.stereoEquator, PiLp.smul_apply, smul_eq_mul, ← ha]
    field_simp

/-- The identity of `Diff(D^d, ∂)` acts trivially on `S^d`. -/
theorem sphereAct_one {d : ℕ} (x : 𝕊 d) : diffDiskBoundary.sphereAct 1 x = x := by
  unfold diffDiskBoundary.sphereAct
  split_ifs with h
  · exact stereoEquatorSymm_stereoEquator x h
  · rfl

/-- The product `(D^d, ∂)`-bundle `ℝ × D^d → ℝ`: one chart, identity transitions. -/
def productDiskBundle (d : ℕ) : DiskBundle 𝓘(ℝ, ℝ) ℝ d where
  ι := Unit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := trivial
  coordChange _ _ _ := 1
  coordChange_self _ _ _ := rfl
  coordChange_comp _ _ _ _ _ := mul_one 1
  contMDiffOn_coordChange _ _ := contMDiff_snd.contMDiffOn
  collarRadius _ := 0
  collarRadius_lt_one _ := zero_lt_one
  coordChange_collar _ _ _ _ _ _ := rfl

/-- The squared norm of the stereographic image of a point of `S^d` with last coordinate `a < 1`
is `(1 + a)/(1 - a)`. -/
theorem norm_sq_stereoEquator {d : ℕ} (x : 𝕊 d) (hx : (x : 𝔼 (d + 1)) (Fin.last d) < 1) :
    ‖EuclideanSpace.stereoEquator d x‖ ^ 2 =
      (1 + (x : 𝔼 (d + 1)) (Fin.last d)) / (1 - (x : 𝔼 (d + 1)) (Fin.last d)) := by
  set a := (x : 𝔼 (d + 1)) (Fin.last d) with ha
  have h1a : 0 < 1 - a := by linarith
  have hx1 : ∑ i : Fin d, (x : 𝔼 (d + 1)) (Fin.castSucc i) ^ 2 + a ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (x : 𝔼 (d + 1))
    rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_castSucc] at h
    linarith
  have hy : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 = (1 - a ^ 2) / (1 - a) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [EuclideanSpace.stereoEquator, PiLp.smul_apply, smul_eq_mul,
      mul_pow, ← Finset.mul_sum, ← ha]
    rw [show ∑ i : Fin d, (x : 𝔼 (d + 1)) (Fin.castSucc i) ^ 2 = 1 - a ^ 2 by linarith,
      inv_pow, div_eq_inv_mul]
  rw [hy, show 1 - a ^ 2 = (1 + a) * (1 - a) by ring, pow_two, mul_div_mul_right _ _ h1a.ne']

/-- The last coordinate of `stereoEquatorSymm y` is `(‖y‖² - 1)/(‖y‖² + 1)`. -/
theorem stereoEquatorSymm_last {d : ℕ} (y : 𝔼 d) :
    (EuclideanSpace.stereoEquatorSymm d y : 𝔼 (d + 1)) (Fin.last d) =
      (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) := by
  simp only [EuclideanSpace.stereoEquatorSymm, PiLp.toLp_apply, Fin.snoc_last]

/-- `stereoEquatorSymm y` is not the north pole. -/
theorem stereoEquatorSymm_ne_northPole {d : ℕ} (y : 𝔼 d) :
    EuclideanSpace.stereoEquatorSymm d y ≠ EuclideanSpace.northPole d := by
  intro h
  have h' := congrArg (fun x : 𝕊 d => (x : 𝔼 (d + 1)) (Fin.last d)) h
  simp only [stereoEquatorSymm_last, EuclideanSpace.northPole, PiLp.single_apply,
    if_true] at h'
  rw [div_eq_one_iff_eq (by positivity)] at h'
  linarith

/-- `stereoEquator` is a left inverse of `stereoEquatorSymm`. -/
theorem stereoEquator_stereoEquatorSymm {d : ℕ} (y : 𝔼 d) :
    EuclideanSpace.stereoEquator d (EuclideanSpace.stereoEquatorSymm d y) = y := by
  have hs : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  have h1 : 1 - (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) = 2 / (‖y‖ ^ 2 + 1) := by
    field_simp
    ring
  ext i
  simp only [EuclideanSpace.stereoEquator, EuclideanSpace.stereoEquatorSymm, PiLp.smul_apply,
    PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul]
  rw [h1]
  field_simp

/-- The action of the twist by `t` on `S²`. -/
def sAct (t : ℝ) (x : 𝕊 2) : 𝕊 2 := diffDiskBoundary.sphereAct (twist t) x

/-- On the open lower hemisphere the twist acts through stereographic coordinates. -/
theorem sAct_of_neg (t : ℝ) {x : 𝕊 2} (hx : (x : 𝔼 3) (Fin.last 2) < 0) :
    sAct t x = EuclideanSpace.stereoEquatorSymm 2 (twistFun t (EuclideanSpace.stereoEquator 2 x)) :=
  if_pos hx

/-- Off the open lower hemisphere the twist acts trivially. -/
theorem sAct_of_nonneg (t : ℝ) {x : 𝕊 2} (hx : 0 ≤ (x : 𝔼 3) (Fin.last 2)) : sAct t x = x :=
  if_neg (not_lt.2 hx)

/-- The twist fixes every point of `S²` with last coordinate `> -3/5`, i.e. the points whose
stereographic image has norm `> 1/2`. -/
theorem sAct_of_gt (t : ℝ) {x : 𝕊 2} (hx : -3 / 5 < (x : 𝔼 3) (Fin.last 2)) : sAct t x = x := by
  rcases lt_or_ge ((x : 𝔼 3) (Fin.last 2)) 0 with h | h
  · rw [sAct_of_neg t h]
    have hn := norm_sq_stereoEquator x (by linarith)
    have hq : 1 / 4 < ‖EuclideanSpace.stereoEquator 2 x‖ ^ 2 := by
      rw [hn, lt_div_iff₀ (by linarith)]
      linarith
    have hv : 1 / 2 < ‖EuclideanSpace.stereoEquator 2 x‖ := by
      nlinarith [norm_nonneg (EuclideanSpace.stereoEquator 2 x)]
    rw [twistFun_of_half_lt t hv, stereoEquatorSymm_stereoEquator x h]
  · exact sAct_of_nonneg t h

/-- The twist keeps the open lower hemisphere. -/
theorem sAct_last_neg (t : ℝ) {x : 𝕊 2} (hx : (x : 𝔼 3) (Fin.last 2) < 0) :
    ((sAct t x : 𝕊 2) : 𝔼 3) (Fin.last 2) < 0 := by
  rw [sAct_of_neg t hx, stereoEquatorSymm_last, twistFun, norm_rot]
  have hn := norm_sq_stereoEquator x (by linarith)
  have h1 : ‖EuclideanSpace.stereoEquator 2 x‖ ^ 2 < 1 := by
    rw [hn, div_lt_one (by linarith)]
    linarith
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- The twists act on `S²`: twisting by `a`, then by `b`, is twisting by `a + b`. -/
theorem sAct_sAct (a b : ℝ) (x : 𝕊 2) : sAct b (sAct a x) = sAct (a + b) x := by
  rcases lt_or_ge ((x : 𝔼 3) (Fin.last 2)) 0 with h | h
  · rw [sAct_of_neg b (sAct_last_neg a h), sAct_of_neg a h, sAct_of_neg (a + b) h,
      stereoEquator_stereoEquatorSymm]
    congr 1
    exact congrArg (fun g : diffDiskBoundary 2 => (g : Equiv.Perm (𝔼 2))
      (EuclideanSpace.stereoEquator 2 x)) (twist_mul a b)
  · rw [sAct_of_nonneg a h, sAct_of_nonneg b h, sAct_of_nonneg (a + b) h]

/-- The twist by `0` acts trivially on `S²`. -/
theorem sAct_zero (x : 𝕊 2) : sAct 0 x = x := by
  rw [sAct, twist_zero]
  exact sphereAct_one x

/-- The twist fixes the north pole `∞`. -/
theorem sAct_northPole (t : ℝ) : sAct t (EuclideanSpace.northPole 2) = EuclideanSpace.northPole 2 :=
  sAct_of_nonneg t (by simp [EuclideanSpace.northPole])

/-- The twist moves no point other than `∞` to `∞`. -/
theorem sAct_ne_northPole (t : ℝ) {x : 𝕊 2} (hx : x ≠ EuclideanSpace.northPole 2) :
    sAct t x ≠ EuclideanSpace.northPole 2 := by
  rcases lt_or_ge ((x : 𝔼 3) (Fin.last 2)) 0 with h | h
  · rw [sAct_of_neg t h]
    exact stereoEquatorSymm_ne_northPole _
  · rwa [sAct_of_nonneg t h]

/-- The action of the twist on `S²` is continuous. -/
theorem continuous_sAct (t : ℝ) : Continuous (sAct t) := by
  have hl : Continuous fun x : 𝕊 2 => (x : 𝔼 3) (Fin.last 2) :=
    ((continuous_apply (Fin.last 2)).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_or_ge ((x : 𝔼 3) (Fin.last 2)) 0 with h | h
  · have hev : ∀ᶠ z : 𝕊 2 in 𝓝 x, ((z : 𝕊 2) : 𝔼 3) (Fin.last 2) < 0 :=
      hl.continuousAt.eventually (gt_mem_nhds h)
    refine ContinuousAt.congr ?_ (hev.mono fun z hz => (sAct_of_neg t hz).symm)
    have hs : ContinuousAt (fun z : 𝕊 2 => EuclideanSpace.stereoEquator 2 z) x := by
      show ContinuousAt (fun z : 𝕊 2 => (1 - (z : 𝔼 3) (Fin.last 2))⁻¹ •
        (WithLp.toLp 2 fun i : Fin 2 => (z : 𝔼 3) (Fin.castSucc i) : 𝔼 2)) x
      have hA : ContinuousAt (fun z : 𝕊 2 => (1 - (z : 𝔼 3) (Fin.last 2))⁻¹) x :=
        (continuousAt_const.sub hl.continuousAt).inv₀ (by
          simp only [Pi.sub_apply]
          linarith)
      have hB : Continuous fun z : 𝕊 2 =>
          (WithLp.toLp 2 fun i : Fin 2 => (z : 𝔼 3) (Fin.castSucc i) : 𝔼 2) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
          ((continuous_apply (Fin.castSucc i)).comp (PiLp.continuous_ofLp 2 _)).comp
            continuous_subtype_val)
      exact hA.smul hB.continuousAt
    have hsy : Continuous fun y : 𝔼 2 => EuclideanSpace.stereoEquatorSymm 2 y := by
      refine continuous_induced_rng.2 ?_
      unfold EuclideanSpace.stereoEquatorSymm
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact ((continuous_norm.pow 2).sub continuous_const).div
          ((continuous_norm.pow 2).add continuous_const)
            fun y => (by positivity : (0 : ℝ) < ‖y‖ ^ 2 + 1).ne'
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact (continuous_const.div ((continuous_norm.pow 2).add continuous_const)
          fun y => (by positivity : (0 : ℝ) < ‖y‖ ^ 2 + 1).ne').mul (by fun_prop)
    exact hsy.continuousAt.comp ((contDiff_twistFun t).continuous.continuousAt.comp hs)
  · exact continuousAt_id.congr ((hl.continuousAt.eventually
      (lt_mem_nhds (show (-3 / 5 : ℝ) < (x : 𝔼 3) (Fin.last 2) by linarith))).mono
      fun z hz => (sAct_of_gt t hz).symm)

end DiskTwist
