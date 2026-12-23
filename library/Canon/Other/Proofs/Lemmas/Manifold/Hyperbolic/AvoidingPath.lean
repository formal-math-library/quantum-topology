import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Short paths avoiding curves

Hyperbolic three-space less countably many curves has the same path metric: two points are joined
outside the curves by paths that are as short as their distance allows. Geodesics
are moved to the vertical axis and bent there; the bends that meet a given curve form a set of
dimension at most one among the complex parameters of the bend.

## Main results

* `Canon.UpperHalfSpace3.exists_path_avoiding`
-/

noncomputable section

open Real Set Topology
open scoped MatrixGroups NNReal ENNReal unitInterval

namespace Canon.UpperHalfSpace3

/-- The height at most triples within distance one. -/
theorem height_le_three_mul {p q : UpperHalfSpace3} (h : dist p q ≤ 1) :
    q.height ≤ 4 * p.height := by
  have h1 : cosh (dist p q) ≤ cosh 1 := cosh_le_cosh.2 (by
    rwa [abs_of_nonneg dist_nonneg, abs_one])
  have h2 : cosh 1 ≤ 2 := by
    have he1 : exp 1 ≤ 3 := exp_one_lt_three.le
    have he2 : exp (-1 : ℝ) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    rw [cosh_eq]
    linarith
  have := height_le p q
  nlinarith [p.height_pos]

/-- Near every point the Euclidean distance is at most a multiple of the hyperbolic one. -/
theorem exists_dist_toEuclidean_le (p : UpperHalfSpace3) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ q r : UpperHalfSpace3, dist p q ≤ 1 / 2 → dist p r ≤ 1 / 2 →
      dist q.toEuclidean r.toEuclidean ≤ C * dist q r := by
  refine ⟨8 * p.height, by linarith [p.height_pos], fun q r hq hr => ?_⟩
  have hd : dist q r ≤ 1 := by linarith [dist_triangle_left q r p]
  have hc : cosh (dist q r) - 1 ≤ dist q r ^ 2 := by
    have h1 := cosh_le_exp_half_sq (dist q r)
    have h0 : 0 ≤ dist q r ^ 2 / 2 := by positivity
    have h2 := abs_exp_sub_one_le (x := dist q r ^ 2 / 2) (by
      rw [abs_of_nonneg h0]; nlinarith [dist_nonneg (x := q) (y := r)])
    rw [abs_of_nonneg h0] at h2
    linarith [le_abs_self (exp (dist q r ^ 2 / 2) - 1)]
  have hqh := height_le_three_mul (p := p) (q := q) (by linarith)
  have hrh := height_le_three_mul (p := p) (q := r) (by linarith)
  have h2 : dist q.toEuclidean r.toEuclidean ^ 2 ≤ (8 * p.height * dist q r) ^ 2 := by
    rw [sq_dist_toEuclidean_eq]
    calc 2 * q.height * r.height * (cosh (dist q r) - 1)
        ≤ 2 * (4 * p.height) * (4 * p.height) * dist q r ^ 2 := by
          gcongr
          · exact sub_nonneg.2 (one_le_cosh _)
          · exact mul_nonneg (by linarith [p.height_pos]) (by linarith [p.height_pos])
          · exact r.height_pos.le
          · linarith [p.height_pos]
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg p.height) (sq_nonneg (dist q r))]
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (by linarith [p.height_pos]) dist_nonneg) two_ne_zero).1 h2

/-- On a vertical line the distance is the difference of the logarithms of the heights. -/
theorem dist_vertical_exp (z : ℂ) (x y : ℝ) :
    dist (⟨z, exp x, exp_pos x⟩ : UpperHalfSpace3) ⟨z, exp y, exp_pos y⟩ = |x - y| := by
  refine cosh_strictMonoOn.injOn dist_nonneg (mem_Ici.2 (abs_nonneg _)) ?_
  have hx := exp_pos x
  have hy := exp_pos y
  rw [cosh_dist, sq_dist_toEuclidean, cosh_abs, cosh_eq, neg_sub, exp_sub, exp_sub]
  field_simp
  ring

/-- At one height the distance is at most the Euclidean one divided by the height. -/
theorem dist_le_norm_sub_div (z z' : ℂ) {h : ℝ} (hh : 0 < h) :
    dist (⟨z, h, hh⟩ : UpperHalfSpace3) ⟨z', h, hh⟩ ≤ ‖z - z'‖ / h := by
  have he : dist (toEuclidean ⟨z, h, hh⟩) (toEuclidean ⟨z', h, hh⟩) = ‖z - z'‖ := by
    rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg _), sq_dist_toEuclidean, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp
    ring
  rw [dist_def, he, sqrt_mul_self hh.le]
  have hx : 0 ≤ ‖z - z'‖ / (2 * h) := by positivity
  calc 2 * arsinh (‖z - z'‖ / (2 * h)) ≤ 2 * (‖z - z'‖ / (2 * h)) := by
        gcongr
        rw [← sinh_le_sinh, sinh_arsinh]
        exact self_le_sinh_iff.2 hx
    _ = ‖z - z'‖ / h := by field_simp

/-- The point at time `τ` of the vertical segment from height one to height `exp L`, bent by `w`. -/
def bentSegment (L : ℝ) (w : ℂ) (τ : ℝ) : UpperHalfSpace3 :=
  ⟨((τ * (1 - τ) : ℝ) : ℂ) * w, exp (L * τ), exp_pos _⟩

/-- A bent segment is little longer than the straight one. -/
theorem dist_bentSegment_le (L : ℝ) (w : ℂ) {τ τ' : ℝ} (hτ : τ ∈ Icc 0 1) (hτ' : τ' ∈ Icc 0 1) :
    dist (bentSegment L w τ) (bentSegment L w τ') ≤ (|L| + ‖w‖ * exp |L|) * |τ - τ'| := by
  let m : UpperHalfSpace3 := ⟨((τ * (1 - τ) : ℝ) : ℂ) * w, exp (L * τ'), exp_pos _⟩
  refine (dist_triangle _ m _).trans ?_
  rw [add_mul]
  gcongr
  · rw [show dist (bentSegment L w τ) m = |L * τ - L * τ'| from dist_vertical_exp _ _ _,
      ← mul_sub, abs_mul]
  · refine (dist_le_norm_sub_div _ _ (exp_pos _)).trans ?_
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs]
    have h1 : |τ * (1 - τ) - τ' * (1 - τ')| ≤ |τ - τ'| := by
      rw [show τ * (1 - τ) - τ' * (1 - τ') = (τ - τ') * (1 - τ - τ') by ring, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.2 ⟨by linarith [hτ.2, hτ'.2], by linarith [hτ.1, hτ'.1]⟩)
    have h2 : exp (-|L|) ≤ exp (L * τ') := exp_le_exp.2 (by
      have : |L * τ'| ≤ |L| := by
        rw [abs_mul, abs_of_nonneg hτ'.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hτ'.2
      linarith [neg_abs_le (L * τ')])
    calc |τ * (1 - τ) - τ' * (1 - τ')| * ‖w‖ / exp (L * τ') ≤ |τ - τ'| * ‖w‖ / exp (-|L|) := by
          gcongr
      _ = ‖w‖ * exp |L| * |τ - τ'| := by rw [exp_neg, div_inv_eq_mul]; ring

/-- The bends along which a bent segment meets a given curve form a set of dimension at most
one. -/
theorem dimH_bends_le {ℓ : ℝ → UpperHalfSpace3} (hℓ : LipschitzWith 1 ℓ) {L : ℝ} (hL : L ≠ 0) :
    dimH {w : ℂ | ∃ t, ∃ τ ∈ Ioo (0 : ℝ) 1, ℓ t = bentSegment L w τ} ≤ 1 := by
  let time : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => log (v 2) / L
  let bend : EuclideanSpace ℝ (Fin 3) → ℂ := fun v =>
    (time v * (1 - time v))⁻¹ • ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)
  set O : Set ℝ := {t | time (ℓ t).toEuclidean ∈ Ioo (0 : ℝ) 1}
  have himg : {w : ℂ | ∃ t, ∃ τ ∈ Ioo (0 : ℝ) 1, ℓ t = bentSegment L w τ} ⊆
      (fun t => bend (ℓ t).toEuclidean) '' O := by
    rintro w ⟨t, τ, hτ, ht⟩
    have htime : time (ℓ t).toEuclidean = τ := by
      simp [time, ht, bentSegment, toEuclidean, mul_div_cancel_left₀ τ hL]
    refine ⟨t, show time _ ∈ _ from htime ▸ hτ, ?_⟩
    have h0 : τ * (1 - τ) ≠ 0 := mul_ne_zero hτ.1.ne' (sub_pos.2 hτ.2).ne'
    show (time _ * (1 - time _))⁻¹ • _ = w
    rw [htime, show (((ℓ t).toEuclidean 0 : ℝ) : ℂ) + ((ℓ t).toEuclidean 1 : ℝ) * Complex.I =
      (ℓ t).base by simp [toEuclidean, Complex.re_add_im], ht, Complex.real_smul]
    simp only [bentSegment]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h0, Complex.ofReal_one, one_mul]
  refine (dimH_mono himg).trans ((dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans
    ((dimH_mono (subset_univ _)).trans Real.dimH_univ.le))
  have hcd : ContDiffAt ℝ 1 bend (ℓ t).toEuclidean := by
    have hv : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin 3) => v i)
        (ℓ t).toEuclidean := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    have htc : ContDiffAt ℝ 1 time (ℓ t).toEuclidean :=
      ((hv 2).log (ℓ t).height_pos.ne').div_const L
    have hre : ∀ i : Fin 3, ContDiffAt ℝ 1
        (fun v : EuclideanSpace ℝ (Fin 3) => ((v i : ℝ) : ℂ)) (ℓ t).toEuclidean := fun i =>
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hv i)
    exact ((htc.mul (contDiffAt_const.sub htc)).inv
      (mul_ne_zero ht.1.ne' (sub_pos.2 ht.2).ne')).smul
      ((hre 0).add ((hre 1).mul contDiffAt_const))
  obtain ⟨K, V, hV, hlip⟩ := hcd.exists_lipschitzOnWith
  obtain ⟨C, hC, hle⟩ := exists_dist_toEuclidean_le (ℓ t)
  refine ⟨K * C.toNNReal, (fun s => (ℓ s).toEuclidean) ⁻¹' V ∩ Metric.ball t (1 / 2),
    mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
      ((continuous_toEuclidean.comp hℓ.continuous).continuousAt.preimage_mem_nhds hV)
      (Metric.ball_mem_nhds _ (by norm_num))), ?_⟩
  refine hlip.comp (LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_) fun s hs => hs.1
  have hball : ∀ s ∈ Metric.ball t (1 / 2), dist (ℓ t) (ℓ s) ≤ 1 / 2 := fun s hs => by
    have := hℓ.dist_le_mul t s
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans (Metric.mem_ball'.1 hs).le
  rw [Real.coe_toNNReal C hC]
  refine (hle _ _ (hball s hs.2) (hball s' hs'.2)).trans
    (mul_le_mul_of_nonneg_left ?_ hC)
  simpa using hℓ.dist_le_mul s s'

/-- Two points of the upper half-space are joined by paths that avoid countably many given curves
outside the two points and whose lengths come as near to the distance as desired. -/
theorem exists_path_avoiding {κ : Type*} [Countable κ] {ℓ : κ → ℝ → UpperHalfSpace3}
    (hℓ : ∀ i, LipschitzWith 1 (ℓ i)) (a b : UpperHalfSpace3) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Path a b, (∀ s, c s = a ∨ c s = b ∨ ∀ i t, ℓ i t ≠ c s) ∧
      eVariationOn c univ ≤ edist a b + ENNReal.ofReal ε := by
  rcases eq_or_ne a b with rfl | hab
  · refine ⟨Path.refl a, fun _ => .inl rfl, ?_⟩
    rw [eVariationOn.constant_on (by simp [Set.range_const, Set.subsingleton_singleton])]
    exact zero_le
  obtain ⟨g₁, h₁⟩ := exists_smul_eq_default a
  obtain ⟨g₂, h₂, h₂'⟩ := exists_smul_default_and_base_eq_zero (g₁ • b)
  set g := g₂ * g₁
  have hga : g • a = default := by rw [mul_smul, h₁, h₂]
  have hgb : (g • b).base = 0 := by rw [mul_smul]; exact h₂'
  set L := log (g • b).height
  have hgb' : g • b = bentSegment L 0 1 := by
    ext1
    · simp [bentSegment, hgb]
    · simp [bentSegment, L, exp_log (g • b).height_pos]
  have hL : L ≠ 0 := fun h0 => hab (MulAction.injective g (by
    show g • a = g • b
    rw [hga, hgb', h0]
    ext1 <;> simp [bentSegment, default]))
  have hdist : dist a b = |L| := by
    rw [← dist_smul g, hga, hgb',
      show (default : UpperHalfSpace3) = ⟨0, exp 0, exp_pos 0⟩ by ext1 <;> simp [default],
      show bentSegment L 0 1 = ⟨0, exp L, exp_pos L⟩ by ext1 <;> simp [bentSegment],
      dist_vertical_exp, zero_sub, abs_neg]
  -- a bend small enough that avoids all the curves
  set bad : κ → Set ℂ := fun i =>
    {w | ∃ t, ∃ τ ∈ Ioo (0 : ℝ) 1, g • ℓ i t = bentSegment L w τ}
  have hbad : dimH (⋃ i, bad i) < Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex, dimH_iUnion]
    refine (iSup_le fun i => ?_).trans_lt (by norm_num : (1 : ℝ≥0∞) < ((2 : ℕ) : ℝ≥0∞))
    exact dimH_bends_le (ℓ := fun t => g • ℓ i t) (LipschitzWith.of_dist_le_mul fun s s' => by
      rw [dist_smul]; exact (hℓ i).dist_le_mul s s') hL
  obtain ⟨w, hw, hwsmall⟩ := (dense_compl_of_dimH_lt_finrank hbad).exists_dist_lt 0
    (div_pos hε (exp_pos |L|))
  rw [dist_zero_left, lt_div_iff₀ (exp_pos _)] at hwsmall
  let P : I → UpperHalfSpace3 := fun s => g⁻¹ • bentSegment L w (s : ℝ)
  have hP : LipschitzWith (|L| + ε).toNNReal P := LipschitzWith.of_dist_le_mul fun s s' => by
    rw [Real.coe_toNNReal _ (by positivity), show dist (P s) (P s') = _ from dist_smul _ _ _]
    exact (dist_bentSegment_le L w s.2 s'.2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  let c : Path a b :=
    { toFun := P
      continuous_toFun := hP.continuous
      source' := by
        show g⁻¹ • bentSegment L w (0 : ℝ) = a
        rw [inv_smul_eq_iff, hga]
        ext1 <;> simp [bentSegment, default]
      target' := by
        show g⁻¹ • bentSegment L w (1 : ℝ) = b
        rw [inv_smul_eq_iff, hgb']
        ext1 <;> simp [bentSegment] }
  refine ⟨c, fun s => ?_, ?_⟩
  · rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · exact .inl (by rw [show s = 0 from Subtype.ext h0.symm, c.source])
    rcases eq_or_lt_of_le s.2.2 with h1 | h1
    · exact .inr (.inl (by rw [show s = 1 from Subtype.ext h1, c.target]))
    refine .inr (.inr fun i t hst => ?_)
    refine hw (mem_iUnion.2 ⟨i, t, s, ⟨h0, h1⟩, ?_⟩)
    rw [hst]
    exact smul_inv_smul g _
  · calc eVariationOn c univ = eVariationOn (P ∘ id) univ := rfl
      _ ≤ (|L| + ε).toNNReal * eVariationOn (id : I → I) univ :=
          hP.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ univ)
      _ ≤ (|L| + ε).toNNReal * 1 := by
          gcongr
          refine le_trans ?_ (eVariationOn_id_Icc 0 1).le |>.trans (by simp)
          exact eVariationOn.comp_le_of_monotoneOn (id : ℝ → ℝ) (Subtype.val : I → ℝ)
            (fun _ _ _ _ h => h) fun x _ => x.2
      _ = edist a b + ENNReal.ofReal ε := by
          rw [mul_one, edist_dist, hdist, ← ENNReal.ofReal_add (abs_nonneg _) hε.le]
          rfl

end Canon.UpperHalfSpace3

end
