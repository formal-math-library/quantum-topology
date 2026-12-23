import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotTwist
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding and linking around the unit circle

The second complex coordinate of the sphere vanishes exactly on the unit circle. For loops that
follow the circle closely, its winding is the Gauss integral with the circle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Complex Real

namespace Canon.CircleSurgery

open SphereThree HopfPair

/-! ### Loops in the punctured plane -/

/-- A loop that changes sign after half a period winds. -/
lemma not_hasLogShift_zero_of_antiperiodic {f : ℝ → ℂ} (hf : ∀ t, f (t + 1 / 2) = -f t) :
    ¬ HasLogShift f 0 := by
  rintro ⟨θ, hc, he, hp⟩
  have h0 : ∀ t, f t ≠ 0 := fun t => he t ▸ Complex.exp_ne_zero _
  have hd : (fun t => θ (t + 1 / 2)) = fun t => θ t + (θ (1 / 2) - θ 0) := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun t => Subtype.ext ?_) (0 : ℝ) (by simp)
    show Complex.exp (θ (t + 1 / 2)) = Complex.exp (θ t + (θ (1 / 2) - θ 0))
    have h := hf 0
    rw [zero_add] at h
    rw [Complex.exp_add, Complex.exp_sub, he, he, he, he, hf, h]
    field_simp [h0 0]
  have e := congrFun hd (1 / 2)
  have e1 := hp 0
  norm_num at e e1
  rw [e1] at e
  have h := congrArg Complex.exp (show θ (1 / 2) = θ 0 by linear_combination (-1 / 2 : ℂ) * e)
  rw [he, he] at h
  have h2 := hf 0
  rw [zero_add] at h2
  exact h0 0 (by linear_combination (-1 / 2 : ℂ) * h + (1 / 2 : ℂ) * h2)

/-- Multiplying by a positive function does not change the winding. -/
lemma hasLogShift_pos_mul {f : ℝ → ℂ} {k : ℤ} (h : HasLogShift f k) {c : ℝ → ℝ}
    (hc : Continuous c) (hp : Function.Periodic c 1) (h0 : ∀ t, 0 < c t) :
    HasLogShift (fun t => (c t : ℂ) * f t) k :=
  h.mul_slitPlane (by fun_prop) (fun t => by simp [hp t]) fun t =>
    Complex.ofReal_mem_slitPlane.2 (h0 t)

/-! ### The second coordinate near the circle -/

/-- The angular coordinates invert the chart off the vertical axis. -/
lemma pairChart_circleTubeInverse {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < x 0 ^ 2 + x 1 ^ 2) :
    pairChart (circleTubeInverse x) = x := by
  set ρ := √(x 0 ^ 2 + x 1 ^ 2) with hρd
  have hρ : 0 < ρ := Real.sqrt_pos.2 hx
  have hr : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hx.le
  have hz : normSq (circleTubeInverse x).1 = 1 := by
    simp only [circleTubeInverse, normSq_apply, ← hρd]
    field_simp
    linear_combination -hr
  have hsq : √(1 + normSq (circleTubeInverse x).2) =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1) / (2 * ρ) := by
    rw [Real.sqrt_eq_iff_eq_sq (by linarith [normSq_nonneg (circleTubeInverse x).2])
      (by positivity)]
    simp only [circleTubeInverse, normSq_apply, ← hρd]
    field_simp
    linear_combination 4 * hr
  simp only [pairChart, hz, hsq]
  simp only [circleTubeInverse, ← hρd]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The positive factor between the second coordinate of the sphere and of the open solid
torus. -/
def wFactor (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 2 * √(x 0 ^ 2 + x 1 ^ 2) / (sqLength x + 1)

lemma wFactor_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < x 0 ^ 2 + x 1 ^ 2) : 0 < wFactor x := by
  unfold wFactor; have := sqLength_add_one_pos x; positivity

lemma continuous_wFactor : Continuous wFactor := by
  unfold wFactor
  exact Continuous.div (by fun_prop) (by unfold sqLength; fun_prop)
    fun x => (sqLength_add_one_pos x).ne'

lemma wCoord_toSphereThree {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < x 0 ^ 2 + x 1 ^ 2) :
    (toSphereThree x).wCoord = wFactor x * (circleTubeInverse x).2 := by
  have hρ := (Real.sqrt_pos.2 hx).ne'
  have hs := (sqLength_add_one_pos x).ne'
  refine Complex.ext ?_ ?_ <;>
    simp only [re_ofReal_mul, im_ofReal_mul] <;>
    simp [wCoord, toSphereThree, mk', wFactor, circleTubeInverse, sqLength] <;> field_simp

/-! ### Linking with the horizontal circle -/

/-- The Gauss integral with a loop run `k` times is `k` times the Gauss integral. -/
lemma gaussLinkingIntegral_comp_int_mul_right {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : AreDisjointLoops γ δ) (k : ℤ) :
    gaussLinkingIntegral γ (fun t => δ (k * t)) = k * gaussLinkingIntegral γ δ := by
  set J : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, GaussIntegral.density γ δ s t
  have hd : ∀ t, ∫ s in (0 : ℝ)..1, GaussIntegral.density γ (fun u => δ (k * u)) s t =
      k * J (k * t) := fun t => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp [GaussIntegral.density, deriv_comp_mul_left, Matrix.det_fin_three]
    ring
  have hJ : Function.Periodic J 1 := fun t => by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp [GaussIntegral.density, GaussIntegral.periodic_deriv h.periodic_right t,
      h.periodic_right t]
  rw [gaussLinkingIntegral_eq_density, gaussLinkingIntegral_eq_density,
    intervalIntegral.integral_congr fun t _ => hd t, intervalIntegral.integral_const_mul,
    ← smul_eq_mul (k : ℝ), intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one,
    mul_left_comm]
  congr 1
  have hJc : Continuous J := GaussIntegral.continuous_inner_integral h.contDiff_left
    h.contDiff_right h.apply_ne
  simpa [zsmul_eq_mul] using hJ.intervalIntegral_add_zsmul_eq k 0 hJc.intervalIntegrable

/-- The denominator of the chart is positive where the first coordinate does not vanish. -/
lemma pairChart_denom_pos {p : ℂ × ℂ} (hz : p.1 ≠ 0) :
    0 < √(normSq p.1 + normSq p.2) - p.2.im := by
  have h : |p.2.im| < √(normSq p.1 + normSq p.2) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [normSq_apply p.2]
    nlinarith [normSq_pos.2 hz, sq_nonneg p.2.re]
  linarith [le_abs_self p.2.im]

/-- For a loop near the horizontal circle that follows it, the Gauss integral with the circle is
its winding around the circle. -/
lemma gaussLinkingIntegral_eq_of_hasLogShift {δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : ContDiff ℝ 1 δ) (hp : Function.Periodic δ 1) (hρ : ∀ t, 0 < δ t 0 ^ 2 + δ t 1 ^ 2)
    (ha : ∀ t : ℝ, (circleTubeInverse (δ t)).1 /
      Complex.exp ((2 * π * t : ℝ) * I) ∈ slitPlane)
    {k : ℤ} (hk : HasLogShift (fun t => (circleTubeInverse (δ t)).2) k) :
    gaussLinkingIntegral horizontalCircle δ = k := by
  have hI : ContDiff ℝ 1 fun t => circleTubeInverse (δ t) := by
    have h0 : ContDiff ℝ 1 fun t => √(δ t 0 ^ 2 + δ t 1 ^ 2) :=
      ContDiff.sqrt (by fun_prop) fun t => (hρ t).ne'
    have hne : ∀ t, √(δ t 0 ^ 2 + δ t 1 ^ 2) ≠ 0 := fun t => (Real.sqrt_pos.2 (hρ t)).ne'
    have mk : ∀ {a b : ℝ → ℝ}, ContDiff ℝ 1 a → ContDiff ℝ 1 b →
        ContDiff ℝ 1 fun t => (⟨a t, b t⟩ : ℂ) := fun {a b} ha hb => by
      have e : (fun t => (⟨a t, b t⟩ : ℂ)) = fun t => ofRealCLM (a t) + ofRealCLM (b t) * I := by
        funext t; simp [Complex.ext_iff]
      rw [e]; fun_prop
    simp only [circleTubeInverse]
    exact (mk (.div (by fun_prop) h0 hne) (.div (by fun_prop) h0 hne)).prodMk
      (mk (.div (by fun_prop) h0 hne) (.div (by fun_prop) (contDiff_const.mul h0)
        fun t => mul_ne_zero two_ne_zero (hne t)))
  obtain ⟨θ, hθ, eθ, pθ⟩ := hk
  have hθd : ContDiff ℝ 1 θ := contDiff_of_exp_eq hθ hI.snd eθ
  set e : ℝ → ℂ := fun t => Complex.exp ((2 * π * t : ℝ) * I) with he
  have hec : ContDiff ℝ 1 e :=
    ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
  have hep : Function.Periodic e 1 := fun t => by
    simp only [he]; rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨1, by push_cast; ring⟩
  set L : ℝ → ℂ := fun t => Complex.log ((circleTubeInverse (δ t)).1 / e t) with hL
  have hLd : ContDiff ℝ 1 L := contDiff_iff_contDiffAt.2 fun t =>
    ((Complex.contDiffAt_log (ha t)).restrict_scalars ℝ).comp t
      (f := fun t => (circleTubeInverse (δ t)).1 / e t)
      (by simp only [div_eq_mul_inv]
          exact (hI.fst.mul (hec.inv fun _ => Complex.exp_ne_zero _)).contDiffAt)
  let F : ℝ × ℝ → ℂ × ℂ := fun q => (Complex.exp ((1 - q.1 : ℝ) * L q.2) * e q.2,
    Complex.exp ((1 - q.1 : ℝ) * θ q.2 + (q.1 : ℝ) * ((2 * π * k * q.2 : ℝ) * I)))
  have hF : ContDiff ℝ 1 F := by
    have hc : ContDiff ℝ 1 fun q : ℝ × ℝ => ((1 - q.1 : ℝ) : ℂ) :=
      ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)
    exact ((hc.mul (hLd.comp contDiff_snd)).cexp.mul (hec.comp contDiff_snd)).prodMk
      ((hc.mul (hθd.comp contDiff_snd)).add ((ofRealCLM.contDiff.comp contDiff_fst).mul
        ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const))).cexp
  have hz : ∀ q, (F q).1 ≠ 0 := fun q => mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hΔ : ContDiff ℝ 1 fun q => pairChart (F q) := by
    refine ContDiff.smul (.inv (.sub (.sqrt ?_ fun q => ?_) (imCLM.contDiff.comp hF.snd))
      fun q => (pairChart_denom_pos (hz q)).ne') ?_
    · simp only [normSq_eq_norm_sq]
      exact (hF.fst.norm_sq ℝ).add (hF.snd.norm_sq ℝ)
    · exact ne_of_gt <| lt_of_lt_of_le (normSq_pos.2 (hz q))
        (le_add_of_nonneg_right (normSq_nonneg _))
    · refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp
      exacts [reCLM.contDiff.comp hF.fst, imCLM.contDiff.comp hF.fst, reCLM.contDiff.comp hF.snd]
  have hΔ' : Continuous fun q : ℝ × ℝ => deriv (fun t => pairChart (F (q.1, t))) q.2 := by
    have e : (fun q : ℝ × ℝ => deriv (fun t => pairChart (F (q.1, t))) q.2) =
        fun q => fderiv ℝ (fun q => pairChart (F q)) q (0, 1) := by
      funext q
      exact ((hΔ.differentiable one_ne_zero (q.1, q.2)).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    rw [e]
    exact (hΔ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdis : ∀ x, AreDisjointLoops horizontalCircle fun t => pairChart (F (x, t)) := fun x =>
    { contDiff_left := contDiff_horizontalCircle
      contDiff_right := hΔ.comp (contDiff_const.prodMk contDiff_id)
      periodic_left := periodic_horizontalCircle
      periodic_right := fun t => by
        have hLp : L (t + 1) = L t := by simp [hL, hp t, hep t]
        simp only [F, hLp, hep t, pθ]
        congr 2
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨k, by push_cast; ring⟩
      apply_ne := fun s t => horizontalCircle_ne_pairChart s (Complex.exp_ne_zero _)
        (pairChart_denom_pos (hz _)) }
  have h := gaussLinkingIntegral_eq_of_homotopy (Γ := fun _ : ℝ => horizontalCircle)
    (Δ := fun x t => pairChart (F (x, t)))
      (contDiff_horizontalCircle.continuous.comp continuous_snd)
    ((contDiff_horizontalCircle.continuous_deriv le_rfl).comp continuous_snd) hΔ.continuous hΔ'
    hdis 0 1
  have e0 : (fun t => pairChart (F (0, t))) = δ := funext fun t => by
    refine Eq.trans (congrArg pairChart (Prod.ext ?_ ?_)) (pairChart_circleTubeInverse (hρ t))
    · simp only [F, hL, sub_zero, ofReal_one, one_mul]
      rw [Complex.exp_log (slitPlane_ne_zero (ha t)), div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
    · simp [F, eθ]
  have e1 : (fun t => pairChart (F (1, t))) = fun t => circleTube k (t, 1) := funext fun t => by
    simp [F, circleTube, twistCoord, he]
  rw [e0, e1, gauss_circleTube_longitude] at h
  rw [h]
  have e2 : (fun t : ℝ => pairChart (longitudePair k (1, t))) =
      fun t : ℝ => pairChart (longitudePair 1 (1, k * t)) := funext fun t => by
    simp [longitudePair, mul_assoc]
  rw [e2, gaussLinkingIntegral_comp_int_mul_right
    (areDisjointLoops_longitude 1 1) k, gauss_meridian, mul_one]

end Canon.CircleSurgery
