/-
A self-indexing function on the three-sphere with critical values `0`, `1`, `2`, `3`.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Models.FloerAnalysis.CliffordGradientField
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A self-indexing function for the Clifford torus

The odd function `turnProfile` of the cosine of an angle rises from `-1/2` to `1/2` and is, about
`±1`, an exact square of the tangent of half the angle.  With it the function `morseHeight` is
`3 / 2` exactly on the Clifford torus, increases along the field `V` of the torus off its four
zeros, and is a quadratic form in the coordinates about each of them.

## Main definitions

* `Export.CliffordMorse.turnProfile`: the function of the cosine.
* `Export.CliffordMorse.morseHeight`: the function of `ℝ⁴`.

## Main results

* `Export.CliffordMorse.morseHeight_increases`: it increases along `V`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Real Filter
open FloerAnalysis.CliffordGradient hiding height contDiff_height height_pos height_neg
  height_eq_zero height_increases

noncomputable section

namespace Export.CliffordMorse

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The weight of the second piece, `0` from `1/3` on and `1` up to `-1/3`. -/
def blend (c : ℝ) : ℝ := smoothTransition (1 / 2 - 3 / 2 * c)

/-- The piece about the cosine `1`. -/
def nearPiece (c : ℝ) : ℝ := 1 / 2 - (1 - c) / (4 * (1 + c))

/-- The piece about the cosine `-1`. -/
def farPiece (c : ℝ) : ℝ := -1 / 2 + (1 + c) / (4 * (1 - c))

/-- The function of the cosine. -/
def turnProfile (c : ℝ) : ℝ := (1 - blend c) * nearPiece c + blend c * farPiece c

/-- The weight vanishes from `1/3` on. -/
theorem blend_eq_zero {c : ℝ} (h : 1 / 3 ≤ c) : blend c = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The weight is one up to `-1/3`. -/
theorem blend_eq_one {c : ℝ} (h : c ≤ -1 / 3) : blend c = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The weight is not negative. -/
theorem blend_nonneg (c : ℝ) : 0 ≤ blend c := smoothTransition.nonneg _

/-- The weight is at most one. -/
theorem blend_le_one (c : ℝ) : blend c ≤ 1 := smoothTransition.le_one _

/-- The weight is smooth. -/
theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- From `1/3` on the profile is the piece about `1`. -/
theorem turnProfile_eq_near {c : ℝ} (h : 1 / 3 ≤ c) : turnProfile c = nearPiece c := by
  simp [turnProfile, blend_eq_zero h]

/-- Up to `-1/3` the profile is the piece about `-1`. -/
theorem turnProfile_eq_far {c : ℝ} (h : c ≤ -1 / 3) : turnProfile c = farPiece c := by
  simp [turnProfile, blend_eq_one h]

/-- The piece about `1` is smooth off `-1`. -/
theorem contDiffAt_nearPiece {c : ℝ} (h : c ≠ -1) : ContDiffAt ℝ ∞ nearPiece c :=
  contDiffAt_const.sub ((contDiffAt_const.sub contDiffAt_id).div
    (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
    (mul_ne_zero four_ne_zero fun e => h (by linarith)))

/-- The piece about `-1` is smooth off `1`. -/
theorem contDiffAt_farPiece {c : ℝ} (h : c ≠ 1) : ContDiffAt ℝ ∞ farPiece c :=
  contDiffAt_const.add ((contDiffAt_const.add contDiffAt_id).div
    (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))
    (mul_ne_zero four_ne_zero fun e => h (by linarith)))

/-- The function of the cosine is smooth on the whole line. -/
theorem contDiff_turnProfile : ContDiff ℝ ∞ turnProfile := by
  refine contDiff_iff_contDiffAt.2 fun c => ?_
  rcases le_or_gt c (-1 / 2) with h | h
  · exact (contDiffAt_farPiece (by linarith)).congr_of_eventuallyEq
      (mem_of_superset (Iio_mem_nhds (show c < -1 / 3 by linarith))
        fun x hx => turnProfile_eq_far (le_of_lt hx))
  rcases le_or_gt (1 / 2) c with h' | h'
  · exact (contDiffAt_nearPiece (by linarith)).congr_of_eventuallyEq
      (mem_of_superset (Ioi_mem_nhds (show 1 / 3 < c by linarith))
        fun x hx => turnProfile_eq_near (le_of_lt hx))
  · exact ((contDiffAt_const.sub contDiff_blend.contDiffAt).mul
      (contDiffAt_nearPiece (by linarith))).add
        (contDiff_blend.contDiffAt.mul (contDiffAt_farPiece (by linarith)))

/-- On `[-1, 1]` the values lie in `[-1/2, 1/2]`. -/
theorem abs_turnProfile_le {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) : |turnProfile c| ≤ 1 / 2 := by
  obtain ⟨h₀, h₁⟩ := hc
  have hn : -1 / 3 ≤ c → nearPiece c ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun h => by
    refine ⟨?_, ?_⟩
    · rw [nearPiece, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      linarith
    · rw [nearPiece, sub_le_self_iff]
      exact div_nonneg (by linarith) (by linarith)
  have hf : c ≤ 1 / 3 → farPiece c ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun h => by
    refine ⟨?_, ?_⟩
    · rw [farPiece, le_add_iff_nonneg_right]
      exact div_nonneg (by linarith) (by linarith)
    · rw [farPiece, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      linarith
  rw [abs_le]
  rcases le_or_gt c (-1 / 3) with h | h
  · rw [turnProfile_eq_far h]
    obtain ⟨a, b⟩ := hf (by linarith)
    constructor <;> linarith
  rcases le_or_gt (1 / 3) c with h' | h'
  · rw [turnProfile_eq_near h']
    obtain ⟨a, b⟩ := hn (by linarith)
    constructor <;> linarith
  · obtain ⟨a, b⟩ := hn h.le
    obtain ⟨a', b'⟩ := hf h'.le
    have l := blend_nonneg c
    have l' := blend_le_one c
    constructor <;> rw [turnProfile] <;> nlinarith

/-- Between `-1` and `1` the derivative is positive. -/
theorem deriv_turnProfile_pos {c : ℝ} (h₀ : -1 < c) (h₁ : c < 1) : 0 < deriv turnProfile c := by
  have hn : HasDerivAt nearPiece (1 / (2 * (1 + c) ^ 2)) c := by
    refine ((((hasDerivAt_id c).const_sub 1).div (((hasDerivAt_id c).const_add 1).const_mul 4)
      (by simp only [id_eq]; linarith)).const_sub (1 / 2)).congr_deriv ?_
    simp only [id_eq]
    have : (1 + c) ≠ 0 := by linarith
    field_simp
    ring
  have hf : HasDerivAt farPiece (1 / (2 * (1 - c) ^ 2)) c := by
    refine ((((hasDerivAt_id c).const_add 1).div (((hasDerivAt_id c).const_sub 1).const_mul 4)
      (by simp only [id_eq]; linarith)).const_add (-1 / 2)).congr_deriv ?_
    simp only [id_eq]
    have : (1 - c) ≠ 0 := by linarith
    field_simp
    ring
  have pn : 0 < 1 / (2 * (1 + c) ^ 2) := by
    have : (0 : ℝ) < 1 + c := by linarith
    positivity
  have pf : 0 < 1 / (2 * (1 - c) ^ 2) := by
    have : (0 : ℝ) < 1 - c := by linarith
    positivity
  rcases lt_or_ge c (-1 / 3) with h | h
  · rw [(hf.congr_of_eventuallyEq (mem_of_superset (Iio_mem_nhds h)
      fun x hx => turnProfile_eq_far (le_of_lt hx))).deriv]
    exact pf
  rcases lt_or_ge (1 / 3) c with h' | h'
  · rw [(hn.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds h')
      fun x hx => turnProfile_eq_near (le_of_lt hx))).deriv]
    exact pn
  have hb : HasDerivAt blend (deriv blend c) c :=
    (contDiff_blend.differentiable (by simp) c).hasDerivAt
  have hb0 : deriv blend c ≤ 0 := Antitone.deriv_nonpos
    fun x y hxy => smoothTransition.monotone (by linarith)
  have hle : farPiece c ≤ nearPiece c := by
    have : (1 + c) / (4 * (1 - c)) + (1 - c) / (4 * (1 + c)) ≤ 1 := by
      rw [div_add_div _ _ (by linarith) (by linarith),
        div_le_one (mul_pos (by linarith) (by linarith))]
      nlinarith
    rw [farPiece, nearPiece]
    linarith
  have hT : HasDerivAt turnProfile _ c := ((hb.const_sub 1).mul hn).add (hb.mul hf)
  rw [hT.deriv]
  have key : 0 < (1 - blend c) * (1 / (2 * (1 + c) ^ 2)) + blend c * (1 / (2 * (1 - c) ^ 2)) := by
    rcases (blend_nonneg c).eq_or_lt with e | e
    · rw [← e]; simpa using pn
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [blend_le_one c]) pn.le)
        (mul_pos e pf)
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hb0 (sub_nonpos.2 hle)]

/-- The part of the height near the circle `Q = 0`, for the values `p`, `q` of `P`, `Q` and the
coordinate `a`. -/
def capTerm (p q a : ℝ) : ℝ :=
  cutoff p * (1 - (p - q) / 8 - q / (4 * p) + turnProfile (a / √p))

/-- The self-indexing height. -/
def morseHeight (x : E4) : ℝ :=
  3 / 2 + (normFst x - normSnd x) / 8 + capTerm (normFst x) (normSnd x) (x 0) -
    capTerm (normSnd x) (normFst x) (x 2)

/-- The term of one circle vanishes where `P ≤ 11/20`. -/
theorem capTerm_eq_zero {p : ℝ} (h : p ≤ 11 / 20) (q a : ℝ) : capTerm p q a = 0 := by
  simp [capTerm, cutoff_eq_zero h]

/-- The term of one circle is smooth. -/
theorem contDiff_capTerm : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ => capTerm v.1 v.2.1 v.2.2 := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  rcases lt_or_ge v.1 (11 / 20) with h | h
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (mem_of_superset ((continuous_fst.tendsto v).eventually (Iio_mem_nhds h))
        fun w hw => capTerm_eq_zero (le_of_lt hw) _ _)
  · have hp : (0 : ℝ) < v.1 := lt_of_lt_of_le (by norm_num) h
    have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => w.1) v := contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => w.2.1) v := contDiffAt_fst.comp v contDiffAt_snd
    have h3 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => w.2.2) v := contDiffAt_snd.comp v contDiffAt_snd
    have hc : ContDiff ℝ ∞ cutoff :=
      smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
    exact (hc.contDiffAt.comp v h1).mul (((contDiffAt_const.sub ((h1.sub h2).div_const 8)).sub
      (h2.div (contDiffAt_const.mul h1) (by simp; linarith))).add
        (contDiff_turnProfile.contDiffAt.comp v (h3.div (h1.sqrt hp.ne') (sqrt_ne_zero'.2 hp))))

/-- The height is smooth. -/
theorem contDiff_morseHeight : ContDiff ℝ ∞ morseHeight := by
  have hc : ∀ i, ContDiff ℝ ∞ fun x : E4 => x i := fun i => contDiff_piLp_apply 2
  exact ((contDiff_const.add ((contDiff_normFst.sub contDiff_normSnd).div_const 8)).add
    (contDiff_capTerm.comp (contDiff_normFst.prodMk (contDiff_normSnd.prodMk (hc 0))))).sub
      (contDiff_capTerm.comp (contDiff_normSnd.prodMk (contDiff_normFst.prodMk (hc 2))))

/-- The cosine lies in `[-1, 1]`. -/
theorem div_sqrt_mem_Icc {p a : ℝ} (h : a ^ 2 ≤ p) : a / √p ∈ Icc (-1 : ℝ) 1 := by
  have ha : |a| ≤ √p := Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  have : |a / √p| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (sqrt_nonneg p)]
    exact div_le_one_of_le₀ ha (sqrt_nonneg p)
  exact abs_le.1 this

/-- The bracket of the part near `Q = 0` is positive where `P ≥ Q`. -/
theorem bracket_pos {p q a : ℝ} (hs : p + q = 1) (hq0 : 0 ≤ q) (hp : 1 / 2 ≤ p) (ha : a ^ 2 ≤ p) :
    0 < 1 - (p - q) / 8 - q / (4 * p) + turnProfile (a / √p) := by
  have hq : q / (4 * p) ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hψ := (abs_le.1 (abs_turnProfile_le (div_sqrt_mem_Icc ha))).1
  linarith

/-- The square of the first coordinate is at most `P`. -/
theorem sq_zero_le (x : E4) : x 0 ^ 2 ≤ normFst x := by rw [normFst]; nlinarith [sq_nonneg (x 1)]

/-- Where `P ≥ Q` the height is at least `3 / 2`, with equality only for `P = Q`. -/
theorem half_le_morseHeight {q : S3} (h : normSnd q ≤ normFst q) :
    3 / 2 ≤ morseHeight q ∧ (morseHeight q = 3 / 2 → normFst q = normSnd q) := by
  have hs := normFst_add_normSnd q
  rw [morseHeight, capTerm_eq_zero (show normSnd q ≤ 11 / 20 by linarith), sub_zero, capTerm]
  have hb := bracket_pos hs (by rw [normSnd]; positivity) (by linarith) (sq_zero_le q)
  have hc := cutoff_nonneg (normFst q)
  have hc1 := cutoff_le_one (normFst q)
  refine ⟨by nlinarith, fun e => ?_⟩
  nlinarith

/-- The exchange of the planes turns the height upside down. -/
theorem morseHeight_swap {x y : E4} (h0 : y 0 = x 2) (h1 : y 1 = x 3) (h2 : y 2 = x 0)
    (h3 : y 3 = x 1) : morseHeight y = 3 - morseHeight x := by
  have e1 : normFst y = normSnd x := by rw [normFst, normSnd, h0, h1]
  have e2 : normSnd y = normFst x := by rw [normFst, normSnd, h2, h3]
  rw [morseHeight, morseHeight, e1, e2, h0, h2]
  ring

/-- Where `P ≥ Q` the height increases along the field. -/
theorem morseHeight_increases_of_le {q : S3} (hle : normSnd q ≤ normFst q) (hq : V q ≠ 0) :
    0 < fderiv ℝ morseHeight (q : E4) (V q) := by
  have hs := normFst_add_normSnd q
  have hQ0 : 0 ≤ normSnd (q : E4) := by rw [normSnd]; positivity
  have hP : 1 / 2 ≤ normFst (q : E4) := by linarith
  have hP0 : (0 : ℝ) < normFst (q : E4) := by linarith
  have hR := sqrt_ne_zero'.2 hP0
  set x : E4 := (q : E4) with hx
  have hl : ∀ k : Fin 4, HasDerivAt (fun t : ℝ => x k + t * V x k) (V x k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (V x k)).const_add (x k)
  have hline : HasDerivAt (fun t : ℝ => x + t • V x) (V x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V x)).const_add x
  have h1 : HasDerivAt (fun t : ℝ => morseHeight (x + t • V x))
      (fderiv ℝ morseHeight x (V x)) 0 :=
    ((contDiff_morseHeight.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline
      (by simp)
  have dP : HasDerivAt (fun t : ℝ => normFst (x + t • V x)) (2 * (normSnd x * normFst x)) 0 := by
    refine ((((hl 0).pow 2).add ((hl 1).pow 2)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [normFst])
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_mul, add_zero]
    linear_combination 2 * sum_fst x
  have dQ : HasDerivAt (fun t : ℝ => normSnd (x + t • V x)) (-(2 * (normFst x * normSnd x))) 0 := by
    refine ((((hl 2).pow 2).add ((hl 3).pow 2)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [normSnd])
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_mul, add_zero]
    linear_combination 2 * sum_snd x
  have dc : HasDerivAt (fun t : ℝ => (x 0 + t * V x 0) / √(normFst (x + t • V x)))
      (speed (normFst x) * x 1 ^ 2 / √(normFst x)) 0 := by
    refine ((hl 0).div (dP.sqrt (by simp; linarith)) (by simpa using hR)).congr_deriv ?_
    simp only [zero_mul, add_zero, zero_smul]
    have hsq := Real.sq_sqrt hP0.le
    rw [V_apply_zero]
    field_simp
    linear_combination (normSnd x * x 0) * hsq
  have hcut : ContDiff ℝ ∞ cutoff :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
  have dcut : HasDerivAt (fun t : ℝ => cutoff (normFst (x + t • V x)))
      (deriv cutoff (normFst x) * (2 * (normSnd x * normFst x))) 0 :=
    ((hcut.differentiable (by simp) _).hasDerivAt).comp_of_eq 0 dP (by simp)
  have dψ : HasDerivAt
      (fun t : ℝ => turnProfile ((x 0 + t * V x 0) / √(normFst (x + t • V x))))
      (deriv turnProfile (x 0 / √(normFst x)) *
        (speed (normFst x) * x 1 ^ 2 / √(normFst x))) 0 :=
    ((contDiff_turnProfile.differentiable (by simp) _).hasDerivAt).comp_of_eq 0 dc (by simp)
  have hd4 : 4 * normFst (x + (0 : ℝ) • V x) ≠ 0 := by simp; linarith
  have dT := dcut.mul (((((dP.sub dQ).div_const 8).const_sub 1).sub
    (dQ.div (dP.const_mul 4) hd4)).add dψ)
  have hzero : ∀ᶠ t in 𝓝 (0 : ℝ), normSnd (x + t • V x) < 11 / 20 := by
    refine dQ.continuousAt.eventually (Iio_mem_nhds ?_)
    simp only [zero_smul, add_zero]
    linarith
  have h2 := (((dP.sub dQ).div_const 8).const_add (3 / 2)).add dT
  have h3 := h1.unique (h2.congr_of_eventuallyEq (hzero.mono fun t ht => by
    simp only [morseHeight]
    rw [capTerm_eq_zero ht.le]
    simp only [sub_zero, capTerm, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply]))
  rw [h3]
  simp only [zero_smul, add_zero, zero_mul, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  have hdc : 0 ≤ deriv cutoff (normFst x) := Monotone.deriv_nonneg
    fun a b hab => smoothTransition.monotone (by linarith)
  have hb := bracket_pos (q := normSnd x) hs hQ0 hP (sq_zero_le x)
  have hc0 := cutoff_nonneg (normFst x)
  have hc1 := cutoff_le_one (normFst x)
  have hturn : 0 ≤ deriv turnProfile (x 0 / √(normFst x)) *
      (speed (normFst x) * x 1 ^ 2 / √(normFst x)) := by
    rcases eq_or_ne (x 1) 0 with e | e
    · simp [e]
    · have hlt : x 0 ^ 2 < normFst x := by
        rw [normFst]; have := sq_pos_iff.2 e; linarith
      have : |x 0 / √(normFst x)| < 1 := by
        rw [abs_div, abs_of_nonneg (sqrt_nonneg _), div_lt_one (sqrt_pos.2 hP0), ← sqrt_sq_eq_abs]
        exact sqrt_lt_sqrt (sq_nonneg _) hlt
      exact mul_nonneg (deriv_turnProfile_pos (abs_lt.1 this).1 (abs_lt.1 this).2).le
        (div_nonneg (mul_nonneg (speed_nonneg _) (sq_nonneg _)) (sqrt_nonneg _))
  generalize hB : 1 - (normFst x - normSnd x) / 8 - normSnd x / (4 * normFst x) +
    turnProfile (x 0 / √(normFst x)) = B at hb ⊢
  generalize hD : deriv turnProfile (x 0 / √(normFst x)) *
      (speed (normFst x) * x 1 ^ 2 / √(normFst x)) = D at hturn ⊢
  have hq2 : (-(2 * (normFst x * normSnd x)) * (4 * normFst x) -
      normSnd x * (4 * (2 * (normSnd x * normFst x)))) / (4 * normFst x) ^ 2 =
      -(normSnd x / (2 * normFst x)) := by
    rw [show normSnd x = 1 - normFst x by linarith]
    field_simp
    ring
  rw [hq2]
  rcases hQ0.lt_or_eq with h | h
  · have key : 0 < (1 - cutoff (normFst x)) * (normFst x * normSnd x / 2) +
        cutoff (normFst x) * (normSnd x / (2 * normFst x)) := by
      rcases hc1.lt_or_eq with e | e
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by positivity))
          (mul_nonneg hc0 (by positivity))
      · rw [e]; simp only [sub_self, zero_mul, zero_add, one_mul]; positivity
    nlinarith [mul_nonneg (mul_nonneg hdc (mul_nonneg hQ0 hP0.le)) hb.le, mul_nonneg hc0 hturn]
  · have h1' : normFst x = 1 := by linarith
    have hx1 : x 1 ≠ 0 := fun e => hq (V_eq_zero_of (q := q) (by rw [← hx, ← h, mul_zero])
      (by rw [← hx, e, mul_zero]) (by rw [← hx, ← h, speed_eq_zero (by norm_num), zero_mul]))
    have hpos : 0 < D := by
      have hlt : |x 0| < 1 := by
        rw [← sqrt_one, ← sqrt_sq_eq_abs]
        refine sqrt_lt_sqrt (sq_nonneg _) ?_
        rw [normFst] at h1'
        have := sq_pos_iff.2 hx1
        linarith
      rw [← hD, h1', sqrt_one, div_one, div_one, speed_eq_inv_sqrt (by norm_num), sqrt_one,
        inv_one, one_mul]
      exact mul_pos (deriv_turnProfile_pos (abs_lt.1 hlt).1 (abs_lt.1 hlt).2) (sq_pos_iff.2 hx1)
    rw [← h, h1', cutoff_eq_one (by norm_num)]
    simp only [zero_mul, mul_zero, zero_div, sub_zero, neg_zero, zero_add, one_mul]
    linarith

/-- The height increases along the field off its zeros. -/
theorem morseHeight_increases {q : S3} (hq : V q ≠ 0) :
    0 < fderiv ℝ morseHeight (q : E4) (V q) := by
  rcases le_total (normSnd q) (normFst q) with h | h
  · exact morseHeight_increases_of_le h hq
  let L : E4 →L[ℝ] E4 := LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 2, x 3, x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  have hLapply : ∀ x, L x = !₂[x 2, x 3, x 0, x 1] := fun x => rfl
  have hmem : L q ∈ sphere (0 : E4) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
    have := Manifold.sum_sq_of_mem_sphere_fin_four q
    simp [hLapply, Fin.sum_univ_four]
    linarith
  have hV : V (L q) = -L (V q) := by
    ext i
    fin_cases i <;>
      simp [hLapply, V_apply_zero, V_apply_one, V_apply_two, V_apply_three, normFst, normSnd] <;>
      ring
  have hpos := morseHeight_increases_of_le (q := ⟨L q, hmem⟩)
    (by simpa [hLapply, normFst, normSnd] using h)
    (by
      show V (L q) ≠ 0
      rw [hV, neg_ne_zero]
      intro e
      refine hq ?_
      ext i
      fin_cases i
      · simpa [hLapply] using congrArg (fun v : E4 => v 2) e
      · simpa [hLapply] using congrArg (fun v : E4 => v 3) e
      · simpa [hLapply] using congrArg (fun v : E4 => v 0) e
      · simpa [hLapply] using congrArg (fun v : E4 => v 1) e)
  have he : morseHeight = fun x => 3 - morseHeight (L x) := funext fun x => by
    rw [morseHeight_swap (x := x) (y := L x) (by simp [hLapply]) (by simp [hLapply])
      (by simp [hLapply]) (by simp [hLapply])]
    ring
  have hd := ((contDiff_morseHeight.differentiable (by simp) _).hasFDerivAt.comp
    (q : E4) L.hasFDerivAt).const_sub (3 : ℝ)
  rw [(hd.congr_of_eventuallyEq (Eventually.of_forall fun x => congrFun he x)).fderiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply]
  change 0 < fderiv ℝ morseHeight (L q) (V (L q)) at hpos
  rw [hV, map_neg] at hpos
  exact hpos

end Export.CliffordMorse
