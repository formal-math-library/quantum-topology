/-
The phases of normal sections near the ends of a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexLine.FromManifold
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# Phases at late times

In a tube about an end of a holomorphic curve a normal section is given by a polynomial, up to a
phase. The section and the polynomial tend to their limits exponentially, so away from the core of
the tube the phase does so as well.

## Main result

* `SeibergWitten.VortexEnd.IsTubeSection.exists_abs_deriv_le`
-/

open Complex Filter Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The derivatives of the sheets decay exponentially as well. -/
private theorem exists_exp_bounds {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets τ φ S a) (hτ : 0 < τ) : ∃ μ K S' : ℝ, 0 < μ ∧ 0 ≤ K ∧ S ≤ S' ∧
      ∀ i b, S' < b.re → ‖a i b‖ ≤ K * Real.exp (-(μ * b.re)) ∧
        ‖deriv (a i) b‖ ≤ K * Real.exp (-(μ * b.re)) := by
  obtain ⟨μ, K, S', hμ, hK, hS, h⟩ := ha.exists_norm_le hτ
  have h1 : (1 : ℝ) ≤ Real.exp μ := Real.one_le_exp hμ.le
  refine ⟨μ, K * Real.exp μ, S' + 1, hμ, by positivity, by linarith, fun i b hb => ⟨?_, ?_⟩⟩
  · refine (h i b (by linarith)).trans ?_
    gcongr
    exact le_mul_of_one_le_right hK h1
  · have h2 (c : ℂ) (hc : c ∈ closedBall b 1) : b.re - 1 ≤ c.re := by
      have h3 := (abs_le.1 ((abs_re_le_norm (c - b)).trans (mem_closedBall_iff_norm.1 hc))).1
      rw [sub_re] at h3
      linarith
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
      ((ha.differentiableOn i).diffContOnCl_ball fun c hc => ?_) fun c hc =>
        (h i c ?_).trans ?_).trans_eq (div_one _)
    · exact lt_of_lt_of_le (by linarith) (h2 c hc)
    · exact lt_of_lt_of_le (by linarith) (h2 c (sphere_subset_closedBall hc))
    · rw [mul_assoc, ← Real.exp_add]
      have := h2 c (sphere_subset_closedBall hc)
      gcongr
      nlinarith

private theorem firstValue_orbitSpinor (z : ℂ) : firstValue (orbitSpinor z) = z :=
  Complex.ext rfl (neg_neg _)

/-- The derivative of the phase of a product. -/
private theorem abs_deriv_phase_le {z : ℝ → ℂ} {θ h : ℝ → ℝ} {s : ℝ} {m : ℕ} {f : Fin m → ℝ → ℂ}
    {c : ℂ} (hθ : DifferentiableAt ℝ θ s) (hh : DifferentiableAt ℝ h s)
    (hf : ∀ j, DifferentiableAt ℝ (f j) s) (hc : c ≠ 0) (h0 : h s ≠ 0) (hf0 : ∀ j, f j s ≠ 0)
    (he : z =ᶠ[𝓝 s] fun t => exp (θ t * I) * (h t * (c * ∏ j, f j t))) :
    |deriv θ s| ≤ ‖deriv z s‖ / ‖z s‖ + ∑ j, ‖deriv (f j) s‖ / ‖f j s‖ := by
  have h1 := (hθ.hasDerivAt.ofReal_comp.mul_const I).cexp
  have h2 := hh.hasDerivAt.ofReal_comp
  have h3 : DifferentiableAt ℝ (∏ j, f j ·) s := .fun_finsetProd fun j _ => hf j
  have h4 : ∏ j, f j s ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hf0 j
  have h5 : (h s : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  have h6 : logDeriv z s = deriv θ s * I + (deriv h s / h s : ℝ) + ∑ j, logDeriv (f j) s := by
    rw [(logDeriv_congr_nhds he).eq_of_nhds, logDeriv_mul (f := fun t => exp (θ t * I)) s
      (exp_ne_zero _) (mul_ne_zero h5 (mul_ne_zero hc h4)) h1.differentiableAt
      (h2.differentiableAt.fun_mul (h3.const_mul c)), logDeriv_mul (f := fun t => (h t : ℂ)) s h5
      (mul_ne_zero hc h4) h2.differentiableAt (h3.const_mul c), logDeriv_const_mul _ _ hc,
      logDeriv_prod (fun j _ => hf0 j) fun j _ => hf j, logDeriv_apply, h1.deriv, logDeriv_apply,
      h2.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _), ofReal_div, add_assoc]
  have h7 : deriv θ s = (logDeriv z s - ∑ j, logDeriv (f j) s).im := by
    rw [h6, add_sub_cancel_right]
    simp
  rw [h7]
  refine (abs_im_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add (norm_div _ _).le
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_div _ _))))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Sections with an end change slowly at late times. -/
private theorem exists_norm_deriv_le {σ : ℝ → Y → ℍ[ℝ]} {x : Y → ℍ[ℝ]} {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) (hx : HasEnd e x fun s => σ (ς * s)) : ∃ C δ, 0 < δ ∧ ∀ s y, 0 ≤ ς * s →
      ‖deriv (fun t => σ t y) s‖ ≤ C * Real.exp (-(δ * (ς * s))) := by
  obtain ⟨δ, hδ, hx⟩ := hx
  obtain ⟨C, hC⟩ := hx [0]
  refine ⟨C, δ, hδ, fun s y hs => ?_⟩
  have h1 : pathDerivs e (fun s z => σ (ς * s) z - x z) [0] (ς * s) y =
      deriv (fun t => σ (ς * t) y - x y) (ς * s) := pathDeriv_unit_zero _ _ _
  have h2 := deriv_comp_mul_left ς (fun t => σ t y) (ς * s)
  have h3 := hC (ς * s) hs y
  rw [h1, deriv_sub_const, h2, norm_smul] at h3
  rcases hς with rfl | rfl <;> simpa using h3

/-- **The phases at late times** change slowly far from the core. -/
theorem IsTubeSection.exists_abs_deriv_le {T : LinearTube e} (hT : T.IsAdapted he u v b₀) {ν ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {m : ℕ} {a : Fin m → ℂ → ℂ} {S : ℝ}
    (ha : IsSheets T.period (ς * ν * T.period) S a) {k : ℝ} {L : Set (ℝ × ℝ × ℂ)}
    {σ σ₀ : ℝ → Y → ℍ[ℝ]} {θ h : ℝ → Y → ℝ} (hσ₀ : IsTubeSection he u T ν ς k a L σ₀ θ h)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {x : Y → ℍ[ℝ]}
    (hx : HasEnd e x fun s => σ (ς * s)) {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₂ < T.radius) :
    ∃ C δ S₀ : ℝ, 0 < δ ∧ ∀ (s : ℝ) (p : ℝ × ℂ), S₀ ≤ ς * s → r₁ ≤ ‖p.2‖ → ‖p.2‖ ≤ r₂ →
      (∀ᶠ t in 𝓝 s, (t, p) ∈ L ∧ σ₀ t (T p) = σ t (T p)) →
        |deriv (fun t => θ t (T p)) s| ≤ C * Real.exp (-(δ * (ς * s))) := by
  obtain ⟨μ, K, S', hμ, hK, hS, haK⟩ := exists_exp_bounds ha T.period_pos
  obtain ⟨c, hc, hh⟩ := hσ₀.exists_pos
  obtain ⟨D, δ, hδ, hD⟩ := exists_norm_deriv_le hς hx
  have h3 : Tendsto (fun t => K * Real.exp (-(μ * t))) atTop (𝓝 (K * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)).const_mul _
  rw [mul_zero] at h3
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 (h3.eventually_le_const (half_pos h1))
  refine ⟨|D| / (c * (r₁ / 2) ^ m) + m * (K / (r₁ / 2)), min δ μ, max S₁ (max S' 0 + 1),
    lt_min hδ hμ, fun s p hs hp hp' h4 => ?_⟩
  have hs1 : S₁ ≤ ς * s := (le_max_left _ _).trans hs
  have hs2 : max S' 0 + 1 ≤ ς * s := (le_max_right _ _).trans hs
  have hs0 : 0 ≤ ς * s := by linarith [le_max_right S' 0]
  let b (t : ℝ) : ℂ := ⟨ς * t, ς * p.1⟩
  let w : ℂ := exp (-(ν * p.1 * I)) * p.2
  have hw : ‖w‖ = ‖p.2‖ := by
    rw [norm_mul, show -(ν * p.1 * I) = ((-(ν * p.1) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  have hb : S' < (b s).re := lt_of_lt_of_le (by linarith [le_max_left S' 0]) hs2
  have hb' : HasDerivAt b ς s := by
    have h5 : b = fun t : ℝ => (ς : ℂ) * t + (ς * p.1 : ℝ) * I :=
      funext fun t => Complex.ext (by simp [b]) (by simp [b])
    rw [h5]
    simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (ς : ℂ)).add_const ((ς * p.1 : ℝ) * I)
  have hf (j) : HasDerivAt (fun t => w - a j (b t)) (-((ς : ℂ) • deriv (a j) (b s))) s :=
    ((((ha.differentiableOn j).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
      (hS.trans_lt hb))).hasDerivAt).scomp s hb').const_sub w
  have hf0 (j) : r₁ / 2 ≤ ‖w - a j (b s)‖ := by
    have h5 := norm_sub_norm_le w (a j (b s))
    have h6 := (haK j _ hb).1.trans (hS₁ _ hs1)
    rw [hw] at h5
    linarith
  have hd {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) :
      DifferentiableAt ℝ (fun t => f t (T p)) s :=
    ((hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) s
  have h5 : (fun t => firstValue (σ t (T p))) =ᶠ[𝓝 s] fun t =>
      exp (θ t (T p) * I) * (h t (T p) * (exp (k * p.1 * I) * ∏ j, (w - a j (b t)))) := by
    filter_upwards [h4] with t ht
    rw [← ht.2, hσ₀.eq_smul t p ht.1, hT.direction_eq p (hp'.trans_lt h2), smul_orbitSpinor,
      spinorSMul_orbitSpinor, firstValue_orbitSpinor]
    simp [sheetPolynomial, Polynomial.eval_prod, b, w]
  have h6 : c * (r₁ / 2) ^ m ≤ ‖firstValue (σ s (T p))‖ := by
    have h7 : ‖firstValue (σ s (T p))‖ = |h s (T p)| * ∏ j, ‖w - a j (b s)‖ := by
      refine (congrArg norm h5.self_of_nhds).trans ?_
      rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_prod,
        ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs]
    rw [h7]
    refine mul_le_mul ((hh s (T p)).trans (le_abs_self _)) ?_ (by positivity) (abs_nonneg _)
    exact (Fin.prod_const m (r₁ / 2)).symm.trans_le
      (Finset.prod_le_prod (fun _ _ => (half_pos h1).le) fun j _ => hf0 j)
  have h7 := abs_deriv_phase_le (hd hσ₀.contMDiff_phase) (hd hσ₀.contMDiff_factor)
    (fun j => (hf j).differentiableAt) (exp_ne_zero _) (hc.trans_le (hh s (T p))).ne'
    (fun j => norm_pos_iff.1 ((half_pos h1).trans_le (hf0 j))) h5
  have h8 : deriv (fun t => firstValue (σ t (T p))) s = firstValue (deriv (fun t => σ t (T p)) s) :=
    (firstValue.hasFDerivAt.comp_hasDerivAt s (hd hσ).hasDerivAt).deriv
  have hE {η : ℝ} (hη : min δ μ ≤ η) :
      Real.exp (-(η * (ς * s))) ≤ Real.exp (-(min δ μ * (ς * s))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hη hs0))
  have h9 : ‖deriv (fun t => firstValue (σ t (T p))) s‖ ≤
      |D| * Real.exp (-(min δ μ * (ς * s))) := by
    rw [h8]
    exact norm_values_le.1.trans ((hD s (T p) hs0).trans
      (mul_le_mul (le_abs_self D) (hE (min_le_left _ _)) (Real.exp_pos _).le (abs_nonneg D)))
  have h10 (j) : ‖deriv (fun t => w - a j (b t)) s‖ ≤ K * Real.exp (-(min δ μ * (ς * s))) := by
    have h11 : ‖ς‖ = 1 := by rcases hς with rfl | rfl <;> simp
    rw [(hf j).deriv, norm_neg, norm_smul, norm_real, h11, one_mul]
    exact (haK j _ hb).2.trans (mul_le_mul_of_nonneg_left (hE (min_le_right _ _)) hK)
  refine h7.trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) h9 (by positivity) h6
  · refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => div_le_div₀ (by positivity) (h10 j)
      (half_pos h1) (hf0 j)).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end SeibergWitten.VortexEnd
