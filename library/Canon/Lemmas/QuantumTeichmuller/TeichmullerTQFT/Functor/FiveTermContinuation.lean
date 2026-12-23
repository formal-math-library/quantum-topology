/-
The local five-term identity for every real `b + b⁻¹ > 0`.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.ParameterWeight
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.FiveSimplex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The local five-term identity continued in the parameter

Both sides of the local five-term identity are holomorphic in `b` on the right half plane: the
total rate of the three weights is homogeneous in `Re (b + b⁻¹)`, so its integrability at `b = 1`
gives locally uniform integrable bounds.  Hence the identity, known for `b > 0`, holds whenever
`b + b⁻¹ > 0`.

## Main results

* `QuantumTeichmuller.integral_fiveTerm_of_add_inv`
-/

open MeasureTheory Complex Metric Filter Topology
open QuantumTeichmuller.OrderedTriangulation
open scoped Real

noncomputable section

namespace QuantumTeichmuller

/-- The rate is linear in `Q`. -/
theorem weightRate_eq_mul_two (Q a₁ a₃ u : ℝ) :
    weightRate Q a₁ a₃ u = Q / 2 * weightRate 2 a₁ a₃ u := by
  simp only [weightRate]; ring

/-- The rate is positively homogeneous. -/
theorem weightRate_mul {s : ℝ} (hs : 0 ≤ s) (Q a₁ a₃ u : ℝ) :
    weightRate Q a₁ a₃ (s * u) = s * weightRate Q a₁ a₃ u := by
  have : max (s * u) 0 = s * max u 0 := by rw [mul_max_of_nonneg _ _ hs, mul_zero]
  simp only [weightRate, this]
  ring

/-- The rate of a positive triple of angles is not positive. -/
theorem weightRate_nonpos_of_add_le {Q a₁ a₃ : ℝ} (hQ : 0 ≤ Q) (h₃ : 0 ≤ a₃) (h : a₁ + a₃ ≤ 1)
    (u : ℝ) : weightRate Q a₁ a₃ u ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]; nlinarith
  · rw [max_eq_left hu]; nlinarith

/-- An integral of a product of continued weights of affine functions which is not zero at `b = 1`
is holomorphic on the right half plane. -/
theorem differentiableAt_integral_prod_holWeight {ι : Type*} [Fintype ι] (e : ι → ℤˣ)
    {a₁ a₃ : ι → ℝ} (g h : ι → ℝ) (x : ι → ℝ → ℝ) (hx : ∀ i, Continuous (x i))
    (h₁ : ∀ i, 0 < a₁ i) (h₃ : ∀ i, 0 ≤ a₃ i) (hsum : ∀ i, a₁ i + a₃ i ≤ 1)
    (hne : ∫ t : ℝ, ∏ i, holWeight 1 (e i) (a₁ i) (a₃ i) (g i + t * h i) (x i t) ≠ 0)
    {b₀ : ℂ} (hb : 0 < b₀.re) :
    DifferentiableAt ℂ
      (fun b => ∫ t : ℝ, ∏ i, holWeight b (e i) (a₁ i) (a₃ i) (g i + t * h i) (x i t)) b₀ := by
  have ha : ∀ i, a₁ i ≤ 1 := fun i => by linarith [h₃ i, hsum i]
  have hcont : ∀ b : ℂ, 0 < b.re →
      Continuous fun t => ∏ i, holWeight b (e i) (a₁ i) (a₃ i) (g i + t * h i) (x i t) :=
    fun b hb => continuous_finsetProd _ fun i _ =>
      continuous_holWeight hb (e i) (h₁ i) (ha i) _ (by fun_prop) (hx i)
  choose L hL0 hL using fun i => exists_abs_weightRate_add_sub_le 2 (a₁ i) (a₃ i)
  set R : ℝ → ℝ := fun t => ∑ i, weightRate 2 (a₁ i) (a₃ i) (t * h i) with hR
  have hRd : ∀ i t, |weightRate 2 (a₁ i) (a₃ i) (g i + t * h i) -
      weightRate 2 (a₁ i) (a₃ i) (t * h i)| ≤ L i * |g i| := fun i t => by
    simpa [add_comm (t * h i)] using hL i (t * h i) (g i)
  -- integrability of the rate at `b = 1`
  have hint : Integrable fun t => Real.exp (R t) := by
    choose C hC using fun i =>
      exists_norm_extWeight_bounds (b := (1 : ℂ)) (Q := 2) two_pos (by norm_num) (h₁ i)
    have h1 : Integrable fun t => ∏ i, holWeight 1 (e i) (a₁ i) (a₃ i) (g i + t * h i) (x i t) :=
      by_contra fun hn => hne (integral_undef hn)
    refine (h1.norm.const_mul (Real.exp (∑ i, (C i + L i * |g i|)))).mono'
      (Continuous.aestronglyMeasurable (Real.continuous_exp.comp (continuous_finsetSum _
        fun i _ => by unfold weightRate; fun_prop))) (Eventually.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs, Real.abs_exp, norm_prod, hR]
    rw [Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    have hw : ‖holWeight 1 (e i) (a₁ i) (a₃ i) (g i + t * h i) (x i t)‖ =
        ‖extWeight 1 2 (e i) (a₁ i) (a₃ i) ((g i + t * h i : ℝ) : ℂ) (x i t)‖ := by
      have he := tetrahedralFactor_eq_holWeight (b := (1 : ℂ)) two_pos (by norm_num) (e i) (h₁ i)
        (ha i) (a₃ i) ![x i t, 0, 0, g i + t * h i]
      rw [tetrahedralFactor_eq_extWeight two_pos (by norm_num)] at he
      simpa using (congrArg norm he).symm
    rw [hw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hC i (e i) _ (a₃ i) le_rfl (ha i) (g i + t * h i) (x i t)).1 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hRd i t)).1])
  -- bounds near `b₀`
  choose r C hr hC using fun i => exists_norm_holWeight_le hb (h₁ i) (ha i) (e i) (a₃ i)
  have hw0 := AndersenKashaev.width_pos hb
  rw [width_eq_re] at hw0
  have hcQ : ContinuousAt (fun b : ℂ => b + b⁻¹) b₀ :=
    continuousAt_id.add (continuousAt_inv₀ (AndersenKashaev.ne_zero_of_re_pos hb))
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_ball.mem_iff.1
    ((((eventually_all.2 fun i => ball_mem_nhds b₀ (hr i)).and
      (continuousAt_const.eventually_lt continuous_re.continuousAt
        (show b₀.re / 2 < b₀.re by linarith) :
        ∀ᶠ b : ℂ in 𝓝 b₀, b₀.re / 2 < b.re))).and
      ((continuousAt_const.eventually_lt (continuous_re.continuousAt.comp hcQ)
        (show (b₀ + b₀⁻¹).re / 2 < (b₀ + b₀⁻¹).re by linarith)).and
      ((continuous_re.continuousAt.comp hcQ).eventually_lt continuousAt_const
        (show (b₀ + b₀⁻¹).re < 2 * (b₀ + b₀⁻¹).re by linarith))))
  set q : ℝ := (b₀ + b₀⁻¹).re / 4
  have hq : 0 < q := by positivity
  refine AndersenKashaev.differentiableAt_integral_of_dominated hρ
    (bound := fun t => Real.exp (∑ i, (C i + 4 * q * (L i * |g i|))) * Real.exp (R (q * t)))
    (fun b hb' => (hcont b ?_).aestronglyMeasurable) ((hint.comp_mul_left' hq.ne').const_mul _)
    fun t b hb' => ⟨?_, ?_⟩
  · linarith [(hball hb').1.2]
  · exact DifferentiableAt.fun_finsetProd fun i _ => differentiableAt_holWeight
      (by linarith [(hball hb').1.2]) (e i) (h₁ i) (ha i) _ _ _
  obtain ⟨⟨hbi, -⟩, hlo, hhi⟩ := hball hb'
  simp only [Function.comp_apply] at hlo hhi
  rw [norm_prod, Real.exp_sum, hR, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ =>
    ((hC i b (hbi i)).2 _ _).trans ?_
  rw [← Real.exp_add, weightRate_eq_mul_two, mul_assoc q t (h i), weightRate_mul hq.le]
  refine Real.exp_le_exp.2 ?_
  have h0 := weightRate_nonpos_of_add_le (Q := 2) two_pos.le (h₃ i) (hsum i) (t * h i)
  have h1 := (abs_le.1 (hRd i t)).2
  have hQ2 : q ≤ (b + b⁻¹).re / 2 := by simp only [q]; linarith
  nlinarith [mul_le_mul_of_nonpos_right hQ2 h0,
    mul_le_mul_of_nonneg_left h1 (hq.le.trans hQ2),
    mul_le_mul_of_nonneg_right (show (b + b⁻¹).re / 2 ≤ 4 * q by simp only [q]; linarith)
      (mul_nonneg (hL0 i) (abs_nonneg (g i)))]

/-- Along the free variable every value of the three tetrahedra is affine. -/
theorem exists_affine_value {a a' a'' p q : Fin 5} (ha : a < a') (ha' : a' < a'')
    (hne : [a, a', a'', p, q].Nodup) {Z : Fin 5 → Fin 5 → ℝ} {Z' : ℝ → Fin 5 → Fin 5 → ℝ}
    (hZ' : ∀ t i j, Z' t i j = Z' t j i)
    (hext : ∀ t, ∀ r ∈ [a, a', a''], ∀ s ∈ [p, q], Z' t r s = Z r s)
    (ht : ∀ t, Z' t a' a'' = t) (hrow : ∀ t, ∀ r ∈ [a, a', a''], fiveForm r (Z' t) = 0) :
    ∀ r ∈ [a, a', a''], ∀ s, s ≠ r → ∃ g h : ℝ, ∀ t, Z' t r s = g + t * h := by
  obtain ⟨c1, c2, -, -⟩ := fiveCoeff_three ha ha'
  have hun : (Finset.univ : Finset (Fin 5)) = [a, a', a'', p, q].toFinset := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [List.toFinset_card_of_nodup hne]
    rfl
  have hsum : ∀ G : Fin 5 → ℝ, ∑ s, G s = G a + G a' + G a'' + G p + G q := fun G => by
    rw [hun, List.sum_toFinset G hne]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hself : ∀ r, (fiveCoeff r r : ℝ) = 0 := fun r => by simp [fiveCoeff]
  have hpq : ∀ r ∈ [a, a', a''], ∀ s ∈ [p, q], ∃ g h : ℝ, ∀ t, Z' t r s = g + t * h :=
    fun r hr s hs => ⟨Z r s, 0, fun t => by rw [hext t r hr s hs]; ring⟩
  obtain ⟨gp, k0, hp⟩ := hpq a'' (by simp) p (by simp)
  obtain ⟨gq, k1, hq⟩ := hpq a'' (by simp) q (by simp)
  obtain ⟨gp', k2, hp'⟩ := hpq a (by simp) p (by simp)
  obtain ⟨gq', k3, hq'⟩ := hpq a (by simp) q (by simp)
  have hc : ∀ {n : ℤ}, (n = 1 ∨ n = -1) → (n : ℝ) * n = 1 := by
    rintro n (rfl | rfl) <;> simp
  have e2 : ∃ g h : ℝ, ∀ t, Z' t a a'' = g + t * h := by
    refine ⟨-(fiveCoeff a'' a : ℝ) * (fiveCoeff a'' p * gp + fiveCoeff a'' q * gq),
      -(fiveCoeff a'' a : ℝ) * (fiveCoeff a'' a' + fiveCoeff a'' p * k0 + fiveCoeff a'' q * k1),
      fun t => ?_⟩
    have := hrow t a'' (by simp)
    rw [fiveForm_eq_sum, hsum, hself, hp, hq, hZ' t a'' a, hZ' t a'' a', ht] at this
    linear_combination (fiveCoeff a'' a : ℝ) * this - Z' t a a'' * hc c2
  obtain ⟨g₂, h₂, e2⟩ := e2
  have e1 : ∃ g h : ℝ, ∀ t, Z' t a a' = g + t * h := by
    refine ⟨-(fiveCoeff a a' : ℝ) *
      (fiveCoeff a a'' * g₂ + fiveCoeff a p * gp' + fiveCoeff a q * gq'),
      -(fiveCoeff a a' : ℝ) *
        (fiveCoeff a a'' * h₂ + fiveCoeff a p * k2 + fiveCoeff a q * k3), fun t => ?_⟩
    have := hrow t a (by simp)
    rw [fiveForm_eq_sum, hsum, hself, hp', hq', e2] at this
    linear_combination (fiveCoeff a a' : ℝ) * this - Z' t a a' * hc c1
  obtain ⟨g₁, h₁, e1⟩ := e1
  intro r hr s hs
  have hmem : s ∈ [a, a', a'', p, q] := by
    rw [← List.mem_toFinset, ← hun]; exact Finset.mem_univ s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hmem
  rcases hmem with h | h | h | h | h
  case inr.inr.inr.inl => exact hpq r (by simpa using hr) s (by simp [h])
  case inr.inr.inr.inr => exact hpq r (by simpa using hr) s (by simp [h])
  all_goals subst h; rcases hr with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hs
    | exact ⟨g₁, h₁, e1⟩
    | exact ⟨g₁, h₁, fun t => by rw [hZ']; exact e1 t⟩
    | exact ⟨g₂, h₂, e2⟩
    | exact ⟨g₂, h₂, fun t => by rw [hZ']; exact e2 t⟩
    | exact ⟨0, 1, fun t => by rw [ht]; ring⟩
    | exact ⟨0, 1, fun t => by rw [hZ', ht]; ring⟩

/-- **The local five-term identity** for `b + b⁻¹ = Q > 0`. -/
theorem integral_fiveTerm_of_add_inv {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (σ : ℤˣ) (a a' a'' p q : Fin 5) (ha : a < a')
    (ha' : a' < a'') (hpq : p < q) (hne : [a, a', a'', p, q].Nodup) (h34 : (p, q) ≠ (3, 4))
    (α : Fin 5 → Fin 3 → ℝ) (hpos : ∀ r j, 0 < α r j) (hsum : ∀ r, ∑ j, α r j = π)
    (h2π : fiveAngle a p q (α a) + fiveAngle a' p q (α a') + fiveAngle a'' p q (α a'') = 2 * π)
    (hedge : ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {p, q} →
      fiveAngle a i j (α a) + fiveAngle a' i j (α a') + fiveAngle a'' i j (α a'') =
        fiveAngle p i j (α p) + fiveAngle q i j (α q)) :
    let W : ℤˣ → Fin 5 → (Fin 5 → Fin 5 → ℝ) → ℂ := fun e r Z =>
      tetrahedralFactor b e (α r 0 / π) (α r 2 / π) fun k => Z r (r.succAbove k)
    let eq : Fin 5 → (Fin 5 → Fin 5 → ℝ) → Prop := fun r Z =>
      Z r (r.succAbove 0) - Z r (r.succAbove 1) + Z r (r.succAbove 2) = 0
    let d : Fin 5 → Fin 3 → ℝ := fun r j =>
      (((-σ * (-1) ^ (r : ℕ) : ℤˣ) : ℤ) : ℝ) * (α r (j + 1) - α r (j - 1))
    let D : ℝ := (6 * π)⁻¹ *
      (fiveAngle a p q (d a) + fiveAngle a' p q (d a') + fiveAngle a'' p q (d a''))
    ∀ (Z : Fin 5 → Fin 5 → ℝ) (Z' : ℝ → Fin 5 → Fin 5 → ℝ),
      (∀ i j, Z i j = Z j i) → (∀ t i j, Z' t i j = Z' t j i) →
      (∀ t, ∀ r ∈ [a, a', a''], ∀ s ∈ [p, q], Z' t r s = Z r s) →
      (∀ t, Z' t a' a'' = t) → (∀ r ∈ [p, q], eq r Z) →
      (∀ t, ∀ r ∈ [a, a', a''], eq r (Z' t)) →
      ∫ t, W (-σ * (-1) ^ (a : ℕ)) a (Z' t) * W (-σ * (-1) ^ (a' : ℕ)) a' (Z' t) *
          W (-σ * (-1) ^ (a'' : ℕ)) a'' (Z' t) =
        exp (-(π * I * D * (b + b⁻¹) ^ 2 / 4)) *
          (W (σ * (-1) ^ (p : ℕ)) p Z * W (σ * (-1) ^ (q : ℕ)) q Z) := by
  intro W eq d D Z Z' hZ hZ' hext ht hrow hrow'
  have ha3 : ∀ r, 0 < α r 0 / π ∧ 0 ≤ α r 2 / π ∧ α r 0 / π + α r 2 / π ≤ 1 ∧ α r 0 / π ≤ 1 :=
    fun r => by
      have h1 := hsum r
      rw [Fin.sum_univ_three] at h1
      refine ⟨div_pos (hpos r 0) Real.pi_pos, (div_pos (hpos r 2) Real.pi_pos).le, ?_, ?_⟩
      · rw [← add_div, div_le_one Real.pi_pos]; linarith [hpos r 1]
      · rw [div_le_one Real.pi_pos]; linarith [hpos r 1, hpos r 2]
  set H : ℂ → ℤˣ → Fin 5 → (Fin 5 → Fin 5 → ℝ) → ℂ := fun c e r Z =>
    holWeight c e (α r 0 / π) (α r 2 / π) (Z r (r.succAbove 3) - Z r (r.succAbove 2))
      (Z r (r.succAbove 0)) with hH
  have hWH : ∀ {c : ℂ} {P : ℝ}, 0 < P → c + c⁻¹ = (P : ℂ) → ∀ e r Z,
      tetrahedralFactor c e (α r 0 / π) (α r 2 / π) (fun k => Z r (r.succAbove k)) = H c e r Z :=
    fun hP hc e r Z => tetrahedralFactor_eq_holWeight hP hc e (ha3 r).1 (ha3 r).2.2.2 _ _
  set rs : Fin 3 → Fin 5 := ![a, a', a'']
  set es : Fin 3 → ℤˣ := fun i => -σ * (-1) ^ (rs i : ℕ)
  have haff := exists_affine_value ha ha' hne hZ' hext ht hrow'
  have hrs : ∀ i, rs i ∈ [a, a', a''] := fun i => by fin_cases i <;> simp [rs]
  choose g3 h3 e3 using fun i => haff (rs i) (hrs i) _ (Fin.succAbove_ne (rs i) 3)
  choose g2 h2 e2 using fun i => haff (rs i) (hrs i) _ (Fin.succAbove_ne (rs i) 2)
  choose g0 h0 e0 using fun i => haff (rs i) (hrs i) _ (Fin.succAbove_ne (rs i) 0)
  set F : ℂ → ℂ := fun c => ∫ t, ∏ i, holWeight c (es i) (α (rs i) 0 / π) (α (rs i) 2 / π)
    ((g3 i - g2 i) + t * (h3 i - h2 i)) (g0 i + t * h0 i) with hF
  set G : ℂ → ℂ := fun c => exp (-(π * I * D * (c + c⁻¹) ^ 2 / 4)) *
    (H c (σ * (-1) ^ (p : ℕ)) p Z * H c (σ * (-1) ^ (q : ℕ)) q Z) with hG
  have hFH : ∀ c, F c = ∫ t, H c (-σ * (-1) ^ (a : ℕ)) a (Z' t) *
      H c (-σ * (-1) ^ (a' : ℕ)) a' (Z' t) * H c (-σ * (-1) ^ (a'' : ℕ)) a'' (Z' t) := fun c => by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show _ = H c (es 0) (rs 0) (Z' t) * H c (es 1) (rs 1) (Z' t) * H c (es 2) (rs 2) (Z' t)
    simp only [Fin.prod_univ_three, hH, e3, e2, e0]
    ring_nf
  have hreal : ∀ x : ℝ, 0 < x → F x = G x := fun x hx => by
    have key := integral_fiveTerm x hx σ a a' a'' p q ha ha' hpq hne h34 α hpos hsum h2π hedge
      Z Z' hZ hZ' hext ht hrow hrow'
    have hc : (x : ℂ) + (x : ℂ)⁻¹ = ((x + x⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    simp only [hWH (by positivity : 0 < x + x⁻¹) hc] at key
    rw [hFH]
    exact key
  have hne1 : F 1 ≠ 0 := by
    have := hreal 1 one_pos
    rw [ofReal_one] at this
    rw [this]
    exact mul_ne_zero (exp_ne_zero _)
      (mul_ne_zero (holWeight_ne_zero _ _ _ _ _ _) (holWeight_ne_zero _ _ _ _ _ _))
  set U : Set ℂ := {c | 0 < c.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hFa : AnalyticOnNhd ℂ F U := DifferentiableOn.analyticOnNhd (fun c hc =>
    (differentiableAt_integral_prod_holWeight es (fun i => g3 i - g2 i) (fun i => h3 i - h2 i)
      (fun i t => g0 i + t * h0 i) (fun i => by fun_prop) (fun i => (ha3 _).1)
      (fun i => (ha3 _).2.1) (fun i => (ha3 _).2.2.1) hne1 hc).differentiableWithinAt) hU
  have hGa : AnalyticOnNhd ℂ G U := DifferentiableOn.analyticOnNhd (fun c hc => by
    have hne := AndersenKashaev.ne_zero_of_re_pos (show 0 < c.re from hc)
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul
      (by fun_prop (disch := assumption)) (DifferentiableAt.mul ?_ ?_)) <;>
    exact differentiableAt_holWeight hc _ (ha3 _).1 (ha3 _).2.2.2 _ _ _) hU
  have hfreq : ∃ᶠ c in 𝓝[≠] (1 : ℂ), F c = G c := by
    refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun r : ℝ => ((1 + r : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝[≠] (1 : ℂ))).frequently
        ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).mono fun r hr =>
          hreal _ (add_pos one_pos hr)).frequently
    · exact ((by fun_prop : Continuous fun r : ℝ => ((1 + r : ℝ) : ℂ)).tendsto' 0 1
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using (ne_of_gt (show (0 : ℝ) < r from hr))
  have key := hFa.eqOn_of_preconnected_of_frequently_eq hGa
    (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ U by simp [U]) hfreq (AndersenKashaev.parameter_cases hQ hb).1
  rw [hFH] at key
  simp only [W, hWH hQ hb]
  exact key

end QuantumTeichmuller

end
