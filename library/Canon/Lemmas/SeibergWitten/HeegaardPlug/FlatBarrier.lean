/-
A function on the flat ball about a zero that grows along the lines of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatJoin
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleOnLines

/-!
# A barrier in a flat ball

In the flat ball about a zero of a plug there is a function that grows along the lines towards the
zero and vanishes only on their plane. Behind the pages it is a function of the line and the time,
and in the handle it is given. Off the lines there is a wall on both sides of the plane.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_flatBarrier`: this function.
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A smooth step. -/
private theorem exists_smoothStep {a b : ℝ} (hab : a < b) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ t, χ t ∈ Icc 0 1 ∧ 0 ≤ deriv χ t) ∧ (∀ t ≤ a, χ t = 0 ∧ deriv χ t = 0) ∧
      ∀ t, b ≤ t → χ t = 1 ∧ deriv χ t = 0 := by
  have h0 (t : ℝ) : 0 ≤ Real.smoothTransition ((t - a) / (b - a)) := Real.smoothTransition.nonneg _
  have h1 (t : ℝ) : Real.smoothTransition ((t - a) / (b - a)) ≤ 1 := Real.smoothTransition.le_one _
  have h2 : Monotone fun t => Real.smoothTransition ((t - a) / (b - a)) := fun t t' h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right h a)
      (sub_nonneg.2 hab.le))
  refine ⟨fun t => Real.smoothTransition ((t - a) / (b - a)),
    Real.smoothTransition.contDiff.comp (by fun_prop),
      fun t => ⟨⟨h0 t, h1 t⟩, h2.deriv_nonneg⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have h3 : Real.smoothTransition ((t - a) / (b - a)) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_nonneg.2 hab.le))
    exact ⟨h3, IsLocalMin.deriv_eq_zero (.of_forall fun t' => h3.trans_le (h0 t'))⟩
  · have h3 : Real.smoothTransition ((t - a) / (b - a)) = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right ht a))
    exact ⟨h3, IsLocalMax.deriv_eq_zero (.of_forall fun t' => (h1 t').trans_eq h3.symm)⟩

/-- The sign of a mean of two functions. -/
private theorem joined_pos {χ a k : ℝ} (hχ : χ ∈ Icc 0 1) (ha : χ < 1 → 0 < a) (hk : 0 < k) :
    0 < (1 - χ) * a + χ * k := by
  rcases hχ.2.eq_or_lt with rfl | h
  · simpa using hk
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (ha h)) (mul_nonneg hχ.1 hk.le)

/-- The sign of the derivative in `fderiv_joined`. -/
private theorem joined_neg {χ χ' a b c dχ dχ' W U dτ dQ dk dW dU : ℝ} (hχ : χ ∈ Icc 0 1)
    (hχ' : χ' ∈ Icc 0 1) (hU : U ≤ 1) (hW : 0 ≤ W) (hdχ : 0 ≤ dχ) (hdW : dW ≤ 0) (hdτ : dτ < 0)
    (ha : χ' < 1 → 0 < a) (hb : 0 ≤ dχ' * b) (hk : 0 < χ' → dk < 0) (hdU : 0 < χ → 0 ≤ dU)
    (hQ : dQ = 0) : ((1 - χ') * a + dχ' * b + dχ * (W * (1 - U))) * dτ + (1 - χ') * c * dQ +
      χ' * dk + χ * ((1 - U) * dW - W * dU) < 0 := by
  have h1 : 0 ≤ dχ * (W * (1 - U)) := mul_nonneg hdχ (mul_nonneg hW (sub_nonneg.2 hU))
  have h2 : χ * ((1 - U) * dW - W * dU) ≤ 0 := by
    rcases hχ.1.eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos_of_le
        ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hU) hdW).trans (mul_nonneg hW (hdU h))))
  rw [hQ, mul_zero, add_zero]
  rcases hχ'.1.eq_or_lt with h | h
  · rw [← h] at ha ⊢
    have h3 := ha zero_lt_one
    have h4 : (a + dχ' * b + dχ * (W * (1 - U))) * dτ < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hdτ
    linarith
  · have h3 := mul_neg_of_pos_of_neg h (hk h)
    have h4 : 0 ≤ (1 - χ') * a := by
      rcases hχ'.2.eq_or_lt with h | h
      · rw [h, sub_self, zero_mul]
      · exact mul_nonneg (sub_nonneg.2 h.le) (ha h).le
    have h5 := mul_nonpos_of_nonneg_of_nonpos (add_nonneg (add_nonneg h4 hb) h1) hdτ.le
    linarith

/-- The derivative of a function that is joined to two others. -/
private theorem fderiv_joined {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {τ Q U k W : V → ℝ} {m e χ χ' : ℝ → ℝ} {q : V} (hτ : DifferentiableAt ℝ τ q)
    (hQ : DifferentiableAt ℝ Q q) (hU : DifferentiableAt ℝ U q) (hk : DifferentiableAt ℝ k q)
    (hW : DifferentiableAt ℝ W q) (hm : Differentiable ℝ m) (he : Differentiable ℝ e)
    (hχ : Differentiable ℝ χ) (hχ' : Differentiable ℝ χ') (v : V) :
    fderiv ℝ (fun q => (1 - χ' (τ q)) * (m (τ q) * e (Q q)) + χ' (τ q) * k q +
        χ (τ q) * (W q * (1 - U q))) q v =
      ((1 - χ' (τ q)) * (deriv m (τ q) * e (Q q)) + deriv χ' (τ q) * (k q - m (τ q) * e (Q q)) +
          deriv χ (τ q) * (W q * (1 - U q))) * fderiv ℝ τ q v +
        (1 - χ' (τ q)) * (m (τ q) * deriv e (Q q)) * fderiv ℝ Q q v + χ' (τ q) * fderiv ℝ k q v +
          χ (τ q) * ((1 - U q) * fderiv ℝ W q v - W q * fderiv ℝ U q v) := by
  have h1 {ψ : ℝ → ℝ} {u : V → ℝ} (hψ : Differentiable ℝ ψ) (hu : DifferentiableAt ℝ u q) :
      HasFDerivAt (fun q => ψ (u q)) (deriv ψ (u q) • fderiv ℝ u q) q :=
    (hψ (u q)).hasDerivAt.comp_hasFDerivAt q hu.hasFDerivAt
  have h2 := ((((h1 hχ' hτ).const_sub 1).mul ((h1 hm hτ).mul (h1 he hQ))).add
    ((h1 hχ' hτ).mul hk.hasFDerivAt)).add
      ((h1 hχ hτ).mul (hW.hasFDerivAt.mul (hU.hasFDerivAt.const_sub 1)))
  refine (congrArg (fun A : V →L[ℝ] ℝ => A v) h2.fderiv).trans ?_
  simp
  ring

/-- A wall on both sides of the plane of the lines. -/
private theorem exists_wall {s : ℝ} (hs : 0 < s) : ∃ W : ℂ × ℝ → ℝ, ContDiff ℝ ∞ W ∧
    (∀ q, 0 ≤ W q) ∧ (∀ q : ℂ × ℝ, |q.2| ≤ s / 4 → W q = 0) ∧
      (∀ q : ℂ × ℝ, s / 2 ≤ |q.2| → W q = 1) ∧ ∀ q, fderiv ℝ W q (q.1, -2 * q.2) ≤ 0 := by
  have h0 (q : ℂ × ℝ) : 16 / (3 * s ^ 2) * q.2 ^ 2 - 3⁻¹ = ((4 * |q.2| / s) ^ 2 - 1) / 3 := by
    rw [div_pow, mul_pow, sq_abs]
    field_simp
    ring
  refine ⟨fun q => Real.smoothTransition (16 / (3 * s ^ 2) * q.2 ^ 2 - 3⁻¹),
    Real.smoothTransition.contDiff.comp (by fun_prop), fun q => Real.smoothTransition.nonneg _,
      fun q hq => ?_, fun q hq => ?_, fun q => ?_⟩
  · have h1 : 4 * |q.2| / s ≤ 1 := (div_le_one hs).2 (by linarith)
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [h0]
    nlinarith [show 0 ≤ 4 * |q.2| / s by positivity]
  · have h1 : 2 ≤ 4 * |q.2| / s := (le_div_iff₀ hs).2 (by linarith)
    refine Real.smoothTransition.one_of_one_le ?_
    rw [h0]
    nlinarith
  · have h1 := (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2).const_mul (16 / (3 * s ^ 2))).sub_const
      (3⁻¹ : ℝ)
    have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (16 / (3 * s ^ 2) * q.2 ^ 2 - 3⁻¹)).hasDerivAt.comp_hasFDerivAt q h1
    refine (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A (q.1, -2 * q.2)) h2.fderiv).trans_le ?_
    have h3 := Real.smoothTransition.monotone.deriv_nonneg (x := 16 / (3 * s ^ 2) * q.2 ^ 2 - 3⁻¹)
    simpa using mul_nonneg h3 (mul_nonneg (by positivity) (mul_self_nonneg (2 * q.2)))

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B ρ r : ℝ}
  {F₀ : ExactField o} {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}

/-- **The barrier in a flat ball**: a function that grows along the lines towards the zero, and that
vanishes only on the plane of the handle. -/
theorem AlignedField.exists_flatBarrier [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    (hw : 0 < w) (hμ : 0 < μ) (hδ : 0 < δ) (hF₀ : F₀.form = F.form)
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hρ : 0 < ρ) (hN : N.HasFlatLines ρ r f)
    (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 < 1) (j : Fin g ⊕ Fin g)
    -- the coordinates of the handle
    {l : ℝ} {E : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ} (hl : 0 < l)
    (hlμ : ρ ^ 2 * l ^ 3 = μ ^ 2)
    (hE : ∀ p, ‖(E p).1‖ ^ 2 = l ^ 2 * (p 0 ^ 2 + p 1 ^ 2) ∧ (E p).2 = l * p 2 ∧
      E !₂[p 0, p 1, -2 * p 2] = ((E p).1, -2 * (E p).2))
    (hEN : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, l * ‖p‖ < 1 ∧ N.handle j p = f j (E p))
    -- the neck and its radius
    {s B' : ℝ} (hs : 1 ≤ s) (hB' : B' ≤ H.radius s) (hB : H.radius (s + 1) < B)
    (hneck : ∀ t ∈ Ioc 0 (s + 1), ∀ z : ℂ, |z.im| ≤ H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 B)
    (hD : μ / 16 ≤ N.delay j - μ * (s + 1))
    -- the function on the handle
    {M₀ : ℝ} (hM₀ : 0 < M₀) {G : EuclideanSpace ℝ (Fin 3) → ℝ} (hG : ContDiff ℝ ∞ G)
    (hG' : ∀ p, H.radius (1 / 2) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 → G p =
      (π * (p 0 ^ 2 + p 1 ^ 2) * p 2 / w) ^ 2 * (1 + 1 / (1 + (p 0 ^ 2 + p 1 ^ 2))))
    (hG0 : ∀ p, p 2 ≠ 0 → 0 < G p ∧ fderiv ℝ G p (H.vector (H.field p) p) < 0)
    -- the factor
    {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (hm' : ∀ t ∈ Ico (N.delay j - μ * s) (N.delay j),
      m t = M₀ / μ * (1 + 1 / (1 + H.radius ((N.delay j - t) / μ) ^ 2)))
    (hm0 : ∀ t < N.delay j, 0 < m t ∧ 0 < deriv m t ∧
      m t ≤ M₀ / μ * (1 + 1 / (1 + H.radius ((N.delay j - t) / μ) ^ 2)) ∧
      (t ≤ N.delay j - μ * (s + 1) → m t ≤ M₀ / μ))
    -- the square
    {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) (he' : ∀ y, e y ≤ y ^ 2 ∧ (y ≠ 0 → 0 < e y))
    (heδ : ∀ y, |y| ≤ δ / 2 → e y = y ^ 2)
    -- the time
    {τ : ℂ × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (f j).source)
    (hτ' : ∀ q ∈ (f j).source, q ≠ 0 → fderiv ℝ τ q (q.1, -2 * q.2) < 0)
    (hτN : ∀ p ∈ lineDomain δ μ (-δ) (μ / 16), τ ((f j).symm (N.line j p)) = p.2)
    {r₀ : ℝ} (hr₀ : r₀ < 1) (hτ0 : ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 → ‖q.1‖ ≤ l * B →
      μ / 16 ≤ τ q)
    -- the wall
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hls₀ : l * B ≤ s₀ / 4) (hlr₀ : l * B ≤ r₀) :
    ∃ h : ℂ × ℝ → ℝ, ContDiffOn ℝ ∞ h (f j).source ∧
      (∀ q ∈ (f j).source, τ q ≤ μ / 64 → h q = m (τ q) * e (flatArea (zeroSign j) ρ w q)) ∧
      (∀ p ∈ lineDomain (δ / 2) μ (-(δ / 2)) (N.delay j - μ / 2),
        h ((f j).symm (N.line j p)) = m p.2 * p.1.im ^ 2) ∧
      (∀ p ∈ ball 0 B', h (E p) = M₀ * μ ^ 3 * G p) ∧
      ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 →
        (q.2 ≠ 0 → 0 < h q ∧ ((∀ p ∈ closedBall 0 H.core, E p ≠ q) →
          fderiv ℝ h q (q.1, -2 * q.2) < 0)) ∧
        (s₀ ≤ |q.2| → (∀ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p ≠ f j q) →
          (μ / 32 ≤ τ q → 1 ≤ h q) ∧ (τ q ≤ μ / 32 → ∃ k, 0 ≤ k ∧ ∀ v, fderiv ℝ h q v =
            (deriv m (τ q) * e (flatArea (zeroSign j) ρ w q) + k) * fderiv ℝ τ q v +
              m (τ q) * deriv e (flatArea (zeroSign j) ρ w q) *
                fderiv ℝ (flatArea (zeroSign j) ρ w) q v)) := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have hμs : μ ≤ μ * s := le_mul_of_one_le_right hμ.le hs
  have hcore : H.core < B := (H.le_radius (s + 1) (by linarith)).trans_lt hB
  have hB0 : 0 < l * B := mul_pos hl (H.core_pos.trans hcore)
  set Q := flatArea (zeroSign j) ρ w with hQ
  have hQs : ContDiff ℝ ∞ Q := contDiff_flatArea _ _ _
  let Γ (q : ℂ × ℝ) : ℝ := M₀ * μ ^ 3 * G (E.symm q)
  have hΓs : ContDiff ℝ ∞ Γ := contDiff_const.mul (hG.comp E.symm.contDiff)
  have hΓ0 (q : ℂ × ℝ) (hq : q.2 ≠ 0) : 0 < Γ q := by
    refine mul_pos (by positivity) (hG0 _ fun h => hq ?_).1
    rw [← E.apply_symm_apply q, (hE _).2.1, h, mul_zero]
  have hmΓ (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-δ) (N.delay j))
      (hp' : p.2 ≤ N.delay j - μ / 2) :=
    hN.mul_sq_le hμ hw hf hρ hr j hl hlμ hE hEN hs hB hneck (by linarith) hM₀ hG' hm'
      (fun t ht => (hm0 t ht).2.2) hp hp'
  obtain ⟨U, k, hU, hk, hUN, hU0⟩ := hN.exists_join hμ hδ hcore hF₀ hf hρ hw hr j hm
    (fun t ht => ⟨(hm0 t ht).1, (hm0 t ht).2.1⟩) hΓs hΓ0 hmΓ
  obtain ⟨W, hW, hW0, hW1, hW2, hW3⟩ := exists_wall hs₀
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_smoothStep (by linarith : μ / 64 < μ / 32)
  obtain ⟨χ', hχ', hχI', hχ0', hχ1'⟩ := exists_smoothStep (by linarith : μ / 24 < μ / 16)
  have hτn {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (h : p.2 < μ / 16) :
      τ ((f j).symm (N.line j p)) = p.2 := hτN p ⟨⟨hp.1.1, h⟩, hp.2⟩
  have hτn' {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (h : μ / 16 ≤ p.2) :
      μ / 16 ≤ τ ((f j).symm (N.line j p)) :=
    hN.le_time hμ hδ hcore hF₀ hf hρ hw hr j hτ hτ' (by positivity) hτN hp h
  have hline {q : ℂ × ℝ} (hq : q ∈ (f j).source) :
      (∃ p ∈ lineDomain δ μ (-δ) (N.delay j), (f j).symm (N.line j p) = q) ∨
        ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p ≠ f j q := by
    by_cases h : ∃ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p = f j q
    · obtain ⟨p, hp, h⟩ := h
      exact .inl ⟨p, hp, (congrArg (f j).symm h).trans ((f j).left_inv hq)⟩
    · exact .inr fun p hp h' => h ⟨p, hp, h'⟩
  have hE' (x : EuclideanSpace ℝ (Fin 3)) : ‖(E x).1‖ ^ 2 + (E x).2 ^ 2 = (l * ‖x‖) ^ 2 := by
    rw [(hE x).1, (hE x).2.1, mul_pow l ‖x‖, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring
  have hWE {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ball 0 B) : W (E x) = 0 := by
    refine hW1 _ (le_trans ?_ hls₀)
    refine (abs_le_of_sq_le_sq ?_ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le hl.le)
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (hE' x)
  refine ⟨fun q => (1 - χ' (τ q)) * (m (τ q) * e (Q q)) + χ' (τ q) * k q + χ (τ q) *
    (W q * (1 - U q)), ?_, fun q hq hq' => ?_, fun p hp => ?_, fun p hp => ?_, fun q hq => ?_⟩
  · exact (((contDiffOn_const.sub (hχ'.comp_contDiffOn hτ)).mul ((hm.comp_contDiffOn hτ).mul
      (he.comp_contDiffOn hQs.contDiffOn))).add ((hχ'.comp_contDiffOn hτ).mul hk)).add
        ((hχ.comp_contDiffOn hτ).mul (hW.contDiffOn.mul (contDiffOn_const.sub hU)))
  · simp [(hχ0 _ hq').1, (hχ0' (τ q) (by linarith)).1]
  · have hpδ : |p.1.im| < δ / 2 := hp.2.trans_le (mul_exp_max_le (by linarith) hμ _)
    have hp' : p ∈ lineDomain δ μ (-δ) (N.delay j) := ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      hp.2.trans_le (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩
    obtain ⟨q, hq, h1, -, -, h2, h3, -⟩ := hUN p hp'
    have h4 : e (Q q) = p.1.im ^ 2 := (congrArg e h1).trans (heδ _ hpδ.le)
    have h5 (h : 0 ≤ p.2) : |p.1.im| < δ / 2 * Real.exp (-2 * p.2 / μ) := max_eq_left h ▸ hp.2
    simp only [hq, h4]
    rcases lt_or_ge p.2 (μ / 16) with h | h
    · have h6 : τ q = p.2 := hq ▸ hτn hp' h
      rcases le_or_gt p.2 (μ / 64) with h' | h'
      · simp [h6, (hχ0 _ h').1, (hχ0' p.2 (by linarith)).1]
      · obtain ⟨h7, h8⟩ := h3 (by linarith) (by linarith) (h5 (by linarith))
        rw [h6, h7, h8]
        ring
    · have h6 := (hχ1' (τ q) (hq ▸ hτn' hp' h)).1
      rcases le_or_gt p.2 (N.delay j - μ) with h' | h'
      · obtain ⟨h7, h8⟩ := h3 (by linarith) h' (h5 (by linarith))
        rw [h6, h7, h8]
        ring
      · obtain ⟨R, -, -, -, h7⟩ := hN.exists_norm_eq hμ hw hf hρ hr j hl hlμ
          (fun p => ⟨(hE p).1, (hE p).2.1⟩) hEN (by linarith) hB hneck (by linarith) hp'
        obtain ⟨-, x, hx, h8⟩ := h7 (by linarith)
        rw [h6, h2 (by linarith), ← hq, h8, hWE hx, (hmΓ p hp' hp.1.2.le).2 (by linarith), h8]
        ring
  · have hsB : H.radius s ≤ B := (H.strictMono_radius.monotone (by linarith)).trans hB.le
    have hpB := ball_subset_ball (hB'.trans hsB) hp
    have h1 : l * ‖p‖ ≤ l * B := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hpB).le hl.le
    have h2 : ‖(E p).1‖ ≤ l * ‖p‖ := le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (hE' p)) (by positivity)
    have h3 := (hχ1' (τ (E p)) (hτ0 _ ((hE' p).trans_le
      (pow_le_pow_left₀ (by positivity) (h1.trans hlr₀) 2)) (h2.trans h1))).1
    have hps : E p ∈ (f j).source := by
      rw [(hf j).source_eq]
      exact (hE' p).trans_lt (pow_lt_one₀ (by positivity) (hEN p hpB).1 two_ne_zero)
    have h4 : k (E p) = Γ (E p) := by
      rcases hline hps with ⟨p', hp', h⟩ | h
      · obtain ⟨q, hq, -, -, -, h4, -⟩ := hUN p' hp'
        rw [← h, hq]
        refine h4 (not_lt.1 fun h5 => ?_)
        obtain ⟨-, R, hR, h6, h7⟩ := hN.exists_flatPoint hf hρ hw hr j hp'
        have h8 : ‖(E p).1‖ = R := by rw [← h, h6, norm_flatPoint_fst ρ hR.le]
        have h9 := h7 l hl hlμ s (by linarith) hsB h5.le
        have h10 := mul_lt_mul_of_pos_left ((mem_ball_zero_iff.1 hp).trans_le hB') hl
        linarith
      · exact (hU0 _ hps h).2.2.1
    simp [h3, h4, hWE hpB, Γ]
  · have hqs : q ∈ (f j).source := by
      rw [(hf j).source_eq]
      exact lt_of_le_of_lt hq (pow_lt_one₀ (hB0.le.trans hlr₀) hr₀ two_ne_zero)
    have hd {u : ℂ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (f j).source) : DifferentiableAt ℝ u q :=
      (hu.contDiffAt ((f j).open_source.mem_nhds hqs)).differentiableAt (by simp)
    have hfd := fderiv_joined (hd hτ) (hd hQs.contDiffOn) (hd hU) (hd hk) (hd hW.contDiffOn)
      (hm.differentiable (by simp)) (he.differentiable (by simp)) (hχ.differentiable (by simp))
      (hχ'.differentiable (by simp))
    have h0 (h : τ q < μ / 16) : l * B < ‖q.1‖ := not_le.1 fun h' => h.not_ge (hτ0 q hq h')
    have h1 (hq0 : q.2 ≠ 0) (h : τ q < μ / 16) : 0 < deriv m (τ q) * e (Q q) ∧
        0 < m (τ q) * e (Q q) := by
      have h1 := (he' (Q q)).2 (flatArea_ne_zero hσ hρ hw (hB0.trans (h0 h)) hq0)
      obtain ⟨h2, h3, -⟩ := hm0 (τ q) (by linarith)
      exact ⟨mul_pos h3 h1, mul_pos h2 h1⟩
    have h2 (h : χ' (τ q) < 1) : τ q < μ / 16 := not_le.1 fun h' => h.ne (hχ1' _ h').1
    refine ⟨fun hq0 => ?_, fun hq0 hqN => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨h3, h4, h5, h6⟩ : 0 < k q ∧ U q ∈ Icc 0 1 ∧
          (τ q < μ / 16 → m (τ q) * Q q ^ 2 ≤ k q) ∧
          (0 < τ q → 0 ≤ fderiv ℝ U q (q.1, -2 * q.2) ∧
            (fderiv ℝ Γ q (q.1, -2 * q.2) < 0 → fderiv ℝ k q (q.1, -2 * q.2) < 0)) := by
        rcases hline hqs with ⟨p, hp, h⟩ | h
        · obtain ⟨q, h3, h4, h5, h6, -, -, h7⟩ := hUN p hp
          obtain rfl := h3.symm.trans h
          obtain ⟨h8, h9⟩ := h7 hq0
          refine ⟨h8, h5, fun h10 => ?_, fun h10 => h9 (not_le.1 fun h11 => h10.not_ge ?_)⟩
          · have h11 : p.2 < μ / 16 := not_le.1 fun h11 => h10.not_ge (h ▸ hτn' hp h11)
            have h12 : τ q = p.2 := h ▸ hτn hp h11
            have h13 : Q q = p.1.im := h4
            rw [h12, h13]
            exact h6 (by linarith)
          · rw [← h, hτn hp (h11.trans_lt (by positivity))]
            exact h11
        · obtain ⟨h3, h4, h5, h6⟩ := hU0 q hqs h
          rw [h3, h4, h5, h6]
          refine ⟨hΓ0 q hq0, ⟨le_rfl, zero_le_one⟩, fun h7 => ?_, fun _ => ⟨le_rfl, id⟩⟩
          have h8 : H.radius (1 / 2) ≤ ‖q.1‖ / l :=
            (H.strictMono_radius.monotone (by linarith)).trans
              (hB.le.trans ((le_div_iff₀' hl).2 (h0 h7).le))
          refine (mul_le_mul_of_nonneg_right ((hm0 (τ q) (by linarith)).2.2.2 (by linarith))
            (sq_nonneg _)).trans ?_
          refine le_trans ?_ (handle_eq_flatArea hμ hl hlμ hσ hE hG'
            (mul_div_cancel₀ _ hl.ne').symm h8 M₀).ge
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)
      refine ⟨?_, fun hqE => (hfd _).trans_lt (joined_neg (hχI _).1 (hχI' _).1 h4.2 (hW0 q)
        (hχI _).2 (hW3 q) (hτ' q hqs fun h => hq0 (congrArg Prod.snd h))
          (fun h => (h1 hq0 (h2 h)).1) ?_ (fun h => (h6 ?_).2 ?_) (fun h => (h6 ?_).1)
            (fderiv_flatArea_apply _ _ _ _))⟩
      · exact add_pos_of_pos_of_nonneg (joined_pos (hχI' _).1 (fun h => (h1 hq0 (h2 h)).2) h3)
          (mul_nonneg (hχI _).1.1 (mul_nonneg (hW0 q) (sub_nonneg.2 h4.2)))
      · rcases lt_or_ge (τ q) (μ / 16) with h | h
        · exact mul_nonneg (hχI' _).2 (sub_nonneg.2 ((mul_le_mul_of_nonneg_left (he' _).1
            (hm0 (τ q) (by linarith)).1.le).trans (h5 h)))
        · rw [(hχ1' _ h).2, zero_mul]
      · exact not_le.1 fun h' => h.ne' (hχ0' _ (h'.trans (by positivity))).1
      · exact fderiv_handle_neg hE hG hG0 hq0 hqE (by positivity)
      · exact not_le.1 fun h' => h.ne' (hχ0 _ (h'.trans (by positivity))).1
    · obtain ⟨h3, -, h4, -⟩ := hU0 q hqs hqN
      have h5 : q.2 ≠ 0 := abs_pos.1 (hs₀.trans_le hq0)
      simp only [(hχ1 _ h).1, hW2 q (by linarith), h3, h4]
      linarith [joined_pos (hχI' (τ q)).1 (fun h => (h1 h5 (h2 h)).2) (hΓ0 q h5)]
    · obtain ⟨h3, h4, -, -⟩ := hU0 q hqs hqN
      have h5 : fderiv ℝ W q = 0 := by
        have h5 : W =ᶠ[𝓝 q] fun _ => 1 := by
          filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds
            (show s₀ / 2 < |q.2| by linarith)] with q' hq' using hW2 q' (le_of_lt hq')
        rw [h5.fderiv_eq, fderiv_fun_const]
        rfl
      refine ⟨deriv χ (τ q), (hχI _).2, fun v => (hfd v).trans ?_⟩
      obtain ⟨h6, h7⟩ := hχ0' (τ q) (by linarith)
      rw [h6, h7, hW2 q (by linarith), h3, h4, h5]
      simp

end SeibergWitten.HeegaardPlug
