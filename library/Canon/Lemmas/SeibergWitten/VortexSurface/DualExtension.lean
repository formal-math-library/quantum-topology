/-
Solutions of adjoint equations along curves, on normal fields with a larger support.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscChart
import Canon.Lemmas.SeibergWitten.VortexSurface.DualErrors

/-!
# Adjoint equations and normal fields with larger supports

A spinor on a part of a holomorphic curve is a solution of the adjoint of the linearised equation if
it is one on normal fields whose support is in this part. It is then a solution on all normal
fields. For we can multiply a normal field by a function that is zero where the spinor is zero, and
nearly one where it is not small. The function depends on the logarithm of the length of the spinor,
so its derivative times the length is small.

## Main results

* `SeibergWitten.VortexSurface.curveOperator_normalField_smul`: the linearised equation of a
  multiple of a normal field.
* `SeibergWitten.VortexSurface.IsDualSolvable.extend`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- On a ball there is a smooth function of the length that is zero at the centre, such that its
difference from one and its derivative are small in proportion to the inverse of the length. -/
private theorem exists_slow_function {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ χ 0 = 0 ∧
      ∀ x, ‖x‖ ≤ M → χ x ∈ Icc (0 : ℝ) 1 ∧ (1 - χ x) * ‖x‖ ≤ ε ∧
        ∀ h, ‖x‖ * |fderiv ℝ χ x h| ≤ ε * ‖h‖ := by
  obtain ⟨N, hN, hMN⟩ : ∃ N : ℝ, 1 ≤ N ∧ M ≤ N := ⟨max M 1, le_max_right _ _, le_max_left _ _⟩
  have hN0 : 0 < N := one_pos.trans_le hN
  obtain ⟨T, hT, hT'⟩ : ∃ T : ℝ, 0 < T ∧ 2 * (1 + N) ≤ ε * T :=
    ⟨2 * (1 + N) / ε, by positivity, by field_simp; rfl⟩
  obtain ⟨a, ha, ha1, haT⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ Real.log a = -T :=
    ⟨Real.exp (-T), Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith), Real.log_exp _⟩
  have hp (x : ℝ) : 0 < a + x ^ 2 := by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (a + N ^ 2) - Real.log a := ⟨_, rfl⟩
  have hLT : T ≤ L := by
    rw [hL, haT, sub_neg_eq_add]
    exact le_add_of_nonneg_left (Real.log_nonneg (by nlinarith))
  have hL0 : 0 < L := hT.trans_le hLT
  have hLε : 2 * (1 + N) * L⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ hL0]
    exact hT'.trans (mul_le_mul_of_nonneg_left hLT hε.le)
  refine ⟨fun x => L⁻¹ * (Real.log (a + ‖x‖ ^ 2) - Real.log a),
    contDiff_const.mul (((contDiff_const.add (contDiff_norm_sq ℝ)).log fun x => (hp _).ne').sub
      contDiff_const), by simp, fun x hx => ?_⟩
  have hx0 := norm_nonneg x
  have hxN : a + ‖x‖ ^ 2 ≤ a + N ^ 2 := by gcongr; exact hx.trans hMN
  refine ⟨⟨mul_nonneg (inv_nonneg.2 hL0.le) (sub_nonneg.2 (Real.log_le_log ha
    (le_add_of_nonneg_right (sq_nonneg _)))), (inv_mul_le_one₀ hL0).2 ?_⟩, ?_, fun h => ?_⟩
  · rw [hL]
    exact sub_le_sub_right (Real.log_le_log (hp _) hxN) _
  · -- the logarithm is at most twice the root
    have h1 : Real.log (a + N ^ 2) - Real.log (a + ‖x‖ ^ 2) ≤
        2 * (√(a + N ^ 2) / √(a + ‖x‖ ^ 2)) := by
      have h2 := Real.log_le_self (div_nonneg (Real.sqrt_nonneg (a + N ^ 2))
        (Real.sqrt_nonneg (a + ‖x‖ ^ 2)))
      rw [Real.log_div (Real.sqrt_pos.2 (hp _)).ne' (Real.sqrt_pos.2 (hp _)).ne',
        Real.log_sqrt (hp _).le, Real.log_sqrt (hp _).le] at h2
      linarith
    have h2 : ‖x‖ ≤ √(a + ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h3 : √(a + N ^ 2) ≤ 1 + N := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h4 : 1 - L⁻¹ * (Real.log (a + ‖x‖ ^ 2) - Real.log a) =
        L⁻¹ * (Real.log (a + N ^ 2) - Real.log (a + ‖x‖ ^ 2)) := by
      rw [← inv_mul_cancel₀ hL0.ne']
      nth_rewrite 2 [hL]
      ring
    refine le_trans ?_ hLε
    rw [h4, mul_assoc, mul_comm (2 * (1 + N))]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul h1 h2 hx0 (by positivity)).trans ?_)
      (inv_nonneg.2 hL0.le)
    rw [mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 (hp _)).ne']
    linarith
  · have h1 := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add a).log
      (hp _).ne').sub_const (Real.log a)).const_mul L⁻¹
    have h2 : ‖x‖ * |⟪x, h⟫| ≤ (a + ‖x‖ ^ 2) * ‖h‖ := by
      have := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x h) hx0
      nlinarith [mul_nonneg ha.le (norm_nonneg h)]
    have h3 : ‖x‖ * |L⁻¹ * ((a + ‖x‖ ^ 2)⁻¹ * (2 * ⟪x, h⟫))| ≤ ε * ‖h‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hL0), abs_of_pos (inv_pos.2 (hp _)),
        abs_of_pos two_pos]
      have h4 := mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (hp _)).2 h2)
        (by positivity : 0 ≤ 2 * L⁻¹)
      have h5 : 2 * L⁻¹ ≤ ε := le_trans (by nlinarith [inv_pos.2 hL0]) hLε
      linarith [mul_le_mul_of_nonneg_right h5 (norm_nonneg h)]
    rw [h1.fderiv]
    simpa using h3

/-- The change of the defect of an adjoint if a normal field is multiplied by `c`. -/
private theorem abs_inner_sub_le {x w η w' a : ℍ[ℝ]} {r c ε D N N' : ℝ} (hx : ‖x‖ ≤ r)
    (hw : ‖w‖ ≤ r) (hη : ‖η‖ ≤ N) (hw' : ‖w'‖ ≤ N') (hc : c ≤ 1) (h : (1 - c) * r ≤ ε)
    (ha : r * ‖a‖ ≤ D) :
    |⟪x, η⟫ - ⟪w, w'⟫ - (⟪x, c • η⟫ - ⟪w, star a * η + c • w'⟫)| ≤ ε * N + ε * N' + D * N := by
  have h1 (a b : ℍ[ℝ]) {n : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ n) : |(1 - c) * ⟪a, b⟫| ≤ ε * n := by
    have hn := (norm_nonneg _).trans hb
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hc)]
    refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm a b).trans (mul_le_mul ha hb
      (norm_nonneg _) ((norm_nonneg _).trans ha))) (sub_nonneg.2 hc)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hn
  have h2 : |⟪w, star a * η⟫| ≤ D * N := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_star, ← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ha) hη (norm_nonneg _)
      ((mul_nonneg ((norm_nonneg _).trans hw) (norm_nonneg _)).trans ha)
  rw [real_inner_smul_right, inner_add_right, real_inner_smul_right]
  refine le_of_eq_of_le ?_ ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (h1 x η hx hη) (h1 w w' hw hw'))) h2))
  ring_nf

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **The linearised equation of a multiple** of a normal field, along the curve. -/
theorem curveOperator_normalField_smul (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hd : IsRetraction e σ d foot R) {ψ : ℝ → Y → ℝ} {η : ℝ → Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ψ p.1 p.2)
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      normalField he u v σ d foot η p.1 p.2)
    {t : ℝ} {y : Y} (hηv : imQ (v t y) * η t y = η t y * imQ (direction he u y))
    (h0 : σ t y = 0) :
    curveOperator he u P B σ (normalField he u v σ d foot fun s z => ψ s z • η s z) t y =
      star (pathGradient e (fun s z => ψ (foot (s, z)).1 (foot (s, z)).2) t y) * η t y +
        ψ t y • curveOperator he u P B σ (normalField he u v σ d foot η) t y := by
  have h1 : (normalField he u v σ d foot fun s z => ψ s z • η s z) = fun s z =>
      ψ (foot (s, z)).1 (foot (s, z)).2 • normalField he u v σ d foot η s z :=
    funext₂ fun s z => (congrArg (alphaMap _ _) (smul_comm _ _ _)).trans (map_smul _ _ _)
  have h2 : normalField he u v σ d foot η t y = η t y := by
    rw [normalField, spread_of_eq_zero hd h0]
    exact (isProj_alphaMap (hv1 t y) (hn1 y)).map_id _ hηv
  rw [h1, curveOperator, pathDirac_smul (c := fun s z => ψ (foot (s, z)).1 (foot (s, z)).2)
    ((pathDeriv_comp_foot hσ hd hψ (p := (t, y)) (by simp [h0, hd.pos])).1.mdifferentiableAt
      (by simp)) (hη.mdifferentiable (by simp) _), h2, hd.eq_self (t, y) h0, normalVector_smul,
    Quaternion.star_smul, smul_mul_assoc, curveOperator, smul_sub, h2, add_sub_assoc]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Integrals over the curve of functions that are near each other. -/
theorem abs_curveIntegral_sub_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
      (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
    {f g b : ℝ → Y → ℝ} (hf : IsCurveFunction σ Ω f) (hg : IsCurveFunction σ Ω g)
    (hb : IsCurveFunction σ Ω b) {c : ℝ}
    (h : ∀ t y, σ t y = 0 → |f t y - g t y| ≤ c * b t y) :
    |curveIntegral e σ foot f - curveIntegral e σ foot g| ≤ c * curveIntegral e σ foot b := by
  have key {f g : ℝ → Y → ℝ} (hf : IsCurveFunction σ Ω f) (hg : IsCurveFunction σ Ω g)
      (h : ∀ t y, σ t y = 0 → |f t y - g t y| ≤ c * b t y) :
      curveIntegral e σ foot f - curveIntegral e σ foot g ≤ c * curveIntegral e σ foot b := by
    have h1 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc hg hb 1 c
      (h := fun t y => 1 * g t y + c * b t y) fun _ _ _ => rfl
    have h2 := curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc hf (hg.of_eq_zero hb
      (h := fun t y => 1 * g t y + c * b t y)
      ((hg.1.const_mul 1).add (hb.1.const_mul c)) fun t y h h' => by rw [h, h']; ring)
      fun t y h0 => by linarith [le_abs_self (f t y - g t y), h t y h0]
    linarith
  refine abs_le'.2 ⟨key hf hg h, ?_⟩
  rw [neg_sub]
  exact key hg hf fun t y h0 => by rw [abs_sub_comm]; exact h t y h0

/-- Solutions of the **adjoint equation** are solutions for all normal fields, if they are solutions
for normal fields whose support is in the part of the curve where the solutions live. -/
theorem IsDualSolvable.extend_of_mem (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {Z Z' : Set (ℝ × Y)} (hZ : Z ⊆ Z') (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω) {m : ℕ}
    {q : Fin m → ℝ → Y → ℍ[ℝ]}
    (hq : ∀ i, IsTestField univ (q i) ∧ ∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z') {K δ : ℝ}
    (h : IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot Z') (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') K δ) {Ω₀ Ω₁ : Set (ℝ × Y)} (hΩ₁ : IsNormalSection he u v Ω₁ σ P B)
    (hΩ₀ : ∀ p ∈ Ω₀, σ p.1 p.2 = 0 → p ∈ Ω₁) : IsDualSolvable he u v σ P B d foot q Ω₀
      (curveRegion σ d foot Z) (curveRegion σ d foot Z') K δ := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨-, -, hv, hv1, hvl, hσ, hd, hc⟩ := hS
  have hσ1 := hσ.contMDiff
  have hZΩ := hZ'.2.trans interior_subset
  intro g hg hgs hgv
  obtain ⟨w, c, hw, hws, hwc, hwK, h1⟩ := h g hg hgs hgv
  refine ⟨w, c, hw, hws, hwc, hwK, fun η w' hη hηs hηv hw' hηw => ?_⟩
  have hgZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : g t y ≠ 0) : (t, y) ∈ Z' :=
    hZ (mem_of_isTestField_spread hd hgs h0 hy)
  have hwZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : w t y ≠ 0) : (t, y) ∈ Z' :=
    mem_of_isTestField_spread hd hws h0 hy
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Y → ℍ[ℝ], ∀ t y, g t y - ∑ i, c i • q i t y = x t y :=
    ⟨_, fun _ _ => rfl⟩
  have hxt : IsTestField univ x := by
    simpa only [hx] using hg.sub (.sum fun i => (hq i).1.smul (c i))
  have hxZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : x t y ≠ 0) : (t, y) ∈ Z' := by
    by_contra h
    refine hy ?_
    rw [← hx, not_imp_comm.1 (hgZ t y h0) h, Finset.sum_eq_zero fun i _ => by
      rw [not_imp_comm.1 ((hq i).2 t y h0) h, smul_zero], sub_zero]
  simp only [hx] at h1 ⊢
  -- the two spinors as one field
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Y → SpinorPair, G = fun t y => WithLp.toLp 2 (x t y, w t y) :=
    ⟨_, rfl⟩
  have hGx (t : ℝ) (y : Y) : ‖x t y‖ ≤ ‖G t y‖ := by
    rw [hG]
    exact WithLp.norm_fst_le _ (WithLp.toLp 2 (x t y, w t y))
  have hGw (t : ℝ) (y : Y) : ‖w t y‖ ≤ ‖G t y‖ := by
    rw [hG]
    exact WithLp.norm_snd_le _ (WithLp.toLp 2 (x t y, w t y))
  have hG0 (t : ℝ) (y : Y) : G t y = 0 ↔ x t y = 0 ∧ w t y = 0 := by
    rw [hG]
    simp
  have hGt : IsTestField univ G := by
    refine ⟨?_, (hxt.2.1.union hw.2.1).of_isClosed_subset isClosed_closure
      ((closure_mono fun p hp => ?_).trans closure_union.subset), subset_univ _⟩
    · rw [hG]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
        (hxt.1.prodMk_space hw.1)
    · by_contra h
      rw [mem_union, not_or, Function.notMem_support, Function.notMem_support] at h
      exact hp ((hG0 _ _).2 h)
  have hGZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : G t y ≠ 0) : (t, y) ∈ Z' := by
    by_contra h
    exact hy ((hG0 t y).2 ⟨not_imp_comm.1 (hxZ t y h0) h, not_imp_comm.1 (hwZ t y h0) h⟩)
  -- bounds
  obtain ⟨M, hM⟩ := hGt.2.1.exists_bound_of_continuous hGt.1.continuous
  obtain ⟨N, hN⟩ := hη.2.1.exists_bound_of_continuous hη.1.continuous
  obtain ⟨N', hN'⟩ := hw'.2.1.exists_bound_of_continuous hw'.1.continuous
  obtain ⟨D, hD⟩ : ∃ D, ∀ t y k, σ t y = 0 → ‖pathDeriv e G t y (R t y (unit k))‖ ≤ D := by
    have hGk (k : Fin 4) := hGt.pathDeriv he (unit k)
    choose D hD using fun k => (hGk k).2.1.exists_bound_of_continuous (hGk k).1.continuous
    obtain ⟨D', hD'⟩ := Finite.exists_le D
    obtain ⟨r, hr⟩ := hd.exists_le []
    refine ⟨4 * D' * r, fun t y k h0 => (norm_pathDeriv_le
      (fun k => (hD k (t, y)).trans (hD' k)) _).trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
    · refine ((R t y).le_opNorm _).trans ?_
      rw [norm_unit, mul_one]
      exact hr t y (by simp [h0, hd.pos])
    · linarith [(norm_nonneg _).trans ((hD 0 (t, y)).trans (hD' 0))]
  -- a function that is one where the solutions live
  obtain ⟨b, hb, hb0, hb1⟩ : ∃ b : ℝ → Y → ℝ, IsCurveFunction σ Ω b ∧ (∀ t y, 0 ≤ b t y) ∧
      ∀ t y, σ t y = 0 → G t y ≠ 0 → b t y = 1 := by
    have h3 : IsCompact (closure ({p : ℝ × Y | σ p.1 p.2 = 0} ∩
        Function.support fun p : ℝ × Y => G p.1 p.2)) :=
      hGt.2.1.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
    obtain ⟨k, -, k1, k2, k3⟩ := exists_compact_closed_between h3 isOpen_interior
      ((closure_minimal (fun p hp => hGZ _ _ hp.1 hp.2) hZ'.1).trans hZ'.2)
    obtain ⟨b, b1, b2, b3, b4⟩ := exists_continuous_one_zero_of_isCompact h3
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 k2)
    refine ⟨fun t y => b (t, y), ⟨b.continuous, b3, (closure_minimal (fun p hp => ?_) k1).trans
      (k3.trans interior_subset)⟩, fun t y => (b4 _).1, fun t y h0 hy =>
      b1 (subset_closure ⟨h0, hy⟩)⟩
    by_contra h
    exact hp.2 (b2 fun h' => h (interior_subset h'))
  have hF {η w' : ℝ → Y → ℍ[ℝ]} (hη : IsTestField univ η) (hw' : IsTestField univ w') :
      IsCurveFunction σ Ω fun t y => ⟪x t y, η t y⟫ - ⟪w t y, w' t y⟫ :=
    isCurveFunction_inner_sub hZ'.1 hZΩ hxt.1.continuous hη.isCompactPath hw.1.continuous
      hw'.isCompactPath fun t y h0 hy =>
        ⟨.inl (not_imp_comm.1 (hxZ t y h0) hy), not_imp_comm.1 (hwZ t y h0) hy⟩
  set A := curveIntegral e σ foot fun t y => ‖g t y‖ ^ 2
  set S := curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2
  have hA : 0 ≤ A := hg.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hZ'.1
    hZΩ hgZ
  have hZη : IsClosed ({p : ℝ × Y | σ p.1 p.2 = 0} ∩ tsupport fun p : ℝ × Y =>
      spread σ d foot η p.1 p.2) :=
    (isClosed_eq hσ1.continuous continuous_const).inter (isClosed_tsupport _)
  have hηΩ := fun p (hp : p ∈ {p : ℝ × Y | σ p.1 p.2 = 0} ∩ tsupport fun p : ℝ × Y =>
      spread σ d foot η p.1 p.2) => hΩ₀ p (hηs.2.2 hp.2) hp.1
  have hηZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : η t y ≠ 0) : (t, y) ∈
      {p : ℝ × Y | σ p.1 p.2 = 0} ∩ tsupport fun p : ℝ × Y => spread σ d foot η p.1 p.2 :=
    ⟨h0, subset_tsupport _ fun h1 => hy ((spread_of_eq_zero hd h0).symm.trans h1)⟩
  have hS : 0 ≤ S := hη.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hΩ₁ hd hc hZη
    hηΩ hηZ
  have key (ε : ℝ) (hε : 0 < ε) :
      |curveIntegral e σ foot fun t y => ⟪x t y, η t y⟫ - ⟪w t y, w' t y⟫| ≤ √(δ ^ 2 * A * S) +
        ε * ((N + N' + 4 * D * N) * curveIntegral e σ foot b) := by
    obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_slow_function (E := SpinorPair) M hε
    have hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ (G p.1 p.2) :=
      hχ.comp_contMDiff hGt.1
    have h2 : IsTestField univ fun t y => χ (G t y) • η t y :=
      hη.of_eq_zero (hψ.smul hη.1) fun t y h => by rw [h, smul_zero]
    have h3 : IsTestField (curveRegion σ d foot Z')
        (spread σ d foot fun t y => χ (G t y) • η t y) := by
      refine ⟨contMDiff_spread hσ1 hd h2.1, hηs.2.1.mono fun p hp h => hp ?_,
        tsupport_spread_subset hd hσ1.continuous hZ'.1 fun t y h0 hy => hGZ t y h0 fun h => hy ?_⟩
      · exact (smul_comm _ _ _).trans ((congrArg _ h).trans (smul_zero _))
      · rw [h, hχ0, zero_smul]
    have h4 := isTestField_curveOperator hn hσ1 hσ.contMDiff_form hσ.contMDiff_spinor
      (isTestField_normalField hn hv h3)
    have h4' : IsTestField univ _ := ⟨h4.1, h4.2.1, subset_univ _⟩
    have h5 := h1 _ _ h2 h3 (fun t y => by rw [mul_smul_comm, hηv, smul_mul_assoc]) h4'
      fun _ _ _ => rfl
    have h6 : IsCurveFunction σ Ω₁ fun t y => ‖η t y‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using isCurveFunction_inner hZη hηΩ hη.1.continuous
        hη.isCompactPath fun t y h0 hy => .inl (not_imp_comm.1 (hηZ t y h0) hy)
    have h7 := curveIntegral_le hn hn1 hv hvl hv1 hΩ₁ hd hc (h6.of_eq_zero h6
      (h := fun t y => ‖χ (G t y) • η t y‖ ^ 2) (h2.1.continuous.norm.pow 2) fun t y h _ => by
        rw [norm_smul, mul_pow, h, mul_zero]) h6 fun t y _ => by
          have h8 := (hχ1 _ (hM (t, y))).1
          rw [norm_smul, mul_pow, Real.norm_of_nonneg h8.1]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h8.1 h8.2)
    have h8 := abs_curveIntegral_sub_le hn hn1 hv hvl hv1 hσ hd hc (hF hη hw') (hF h2 h4') hb
      (c := ε * (N + N' + 4 * D * N)) fun t y h0 => ?_
    · have h9 := Real.abs_le_sqrt (h5.trans (mul_le_mul_of_nonneg_left h7 (by positivity)))
      have h10 := (abs_sub_abs_le_abs_sub _ _).trans h8
      linarith
    · rcases eq_or_ne (G t y) 0 with hGy | hGy
      · have h9 := (norm_nonneg _).trans (hD t y 0 h0)
        have h10 := (norm_nonneg _).trans (hN (t, y))
        have h11 := (norm_nonneg _).trans (hN' (t, y))
        have h12 := hb0 t y
        simp only [((hG0 t y).1 hGy).1, ((hG0 t y).1 hGy).2, inner_zero_left, sub_zero, abs_zero]
        positivity
      rw [hb1 t y h0 hGy, mul_one, curveOperator_normalField_smul hn1 hv1 hσ1 hd hψ
        (isTestField_normalField hn hv hηs).1 (hηv t y) h0, ← hηw t y h0]
      obtain ⟨h9, h10, h11⟩ := hχ1 _ (hM (t, y))
      refine (abs_inner_sub_le (hGx t y) (hGw t y) (hN (t, y)) (hN' (t, y)) h9.2 h10
        (D := 4 * (ε * D)) ?_).trans_eq (by ring)
      have h12 (k : Fin 4) : ‖G t y‖ * ‖pathDeriv e (fun s z => χ (G (foot (s, z)).1
          (foot (s, z)).2)) t y (unit k) • unit k‖ ≤ ε * D := by
        have h13 := (pathDeriv_comp_foot hσ1 hd (A := fun t y => χ (G t y)) hψ (p := (t, y))
          (by simp [h0, hd.pos])).2 (unit k)
        rw [hd.eq_self (t, y) h0] at h13
        rw [norm_smul, norm_unit, mul_one, h13, pathDeriv_comp (hGt.1.mdifferentiable (by simp) _)
          (hχ.differentiable (by simp) _)]
        exact (h11 _).trans (mul_le_mul_of_nonneg_left (hD t y k h0) hε.le)
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun k _ => h12 k).trans_eq (by simp)
  have h2 := le_of_forall_pos_le_add (a := |curveIntegral e σ foot fun t y => ⟪x t y, η t y⟫ -
    ⟪w t y, w' t y⟫|) (b := √(δ ^ 2 * A * S)) fun ε hε => ?_
  · have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rwa [sq_abs, Real.sq_sqrt (by positivity)] at h3
  · obtain ⟨C, hC⟩ : ∃ C, C = (N + N' + 4 * D * N) * curveIntegral e σ foot b := ⟨_, rfl⟩
    refine (key (ε / (|C| + 1)) (by positivity)).trans (add_le_add_right ?_ _)
    rw [← hC, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
      hε.le

/-- Solutions of the adjoint equation are solutions for normal fields with support in a set on which
the curve has a normal section. -/
theorem IsDualSolvable.extend (hS : IsCurveSetting he u v Ω σ P B d foot R) {Z Z' : Set (ℝ × Y)}
    (hZ : Z ⊆ Z') (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω) {m : ℕ} {q : Fin m → ℝ → Y → ℍ[ℝ]}
    (hq : ∀ i, IsTestField univ (q i) ∧ ∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z') {K δ : ℝ}
    (h : IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot Z') (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') K δ) {Ω₀ : Set (ℝ × Y)} (hΩ₀ : IsNormalSection he u v Ω₀ σ P B) :
    IsDualSolvable he u v σ P B d foot q Ω₀ (curveRegion σ d foot Z) (curveRegion σ d foot Z') K
      δ :=
  h.extend_of_mem hS hZ hZ' hq hΩ₀ fun _ hp _ => hp

end SeibergWitten.VortexSurface
