/-
Functions in the necks that fall along the static fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurve

/-!
# Functions in the necks

Lemmas only.  The static field of a generator leads the points of the generator through the necks to
the axes of the handles.  We give a function that is zero off the necks and falls along the field at
least like the square of the distance from these lines.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_neckFunction`
-/

open Complex Filter HeegaardFloer Manifold Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function that grows up to `3 / 2` and vanishes off the interval from `1 / 2` to `2`. -/
private theorem exists_neckProfile : ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ (∀ u, 0 ≤ Q u) ∧
    (∀ u, Q u ≠ 0 → u ∈ Ioo (1 / 2) 2) ∧ (∀ u ≤ 3 / 2, Q u ≤ deriv Q u) ∧
    (∃ c > 0, ∀ u ∈ Icc (3 / 4) (3 / 2), c ≤ Q u) ∧ ∃ C, ∀ u, Q u ≤ C ∧ |deriv Q u| ≤ C := by
  let Q (u : ℝ) : ℝ := expNegInvGlue (u - 1 / 2) * Real.smoothTransition (4 - 2 * u)
  have h1 (u : ℝ) : HasDerivAt Q (((u - 1 / 2)⁻¹ ^ 2 * expNegInvGlue (u - 1 / 2)) *
      Real.smoothTransition (4 - 2 * u) + expNegInvGlue (u - 1 / 2) *
        (deriv Real.smoothTransition (4 - 2 * u) * (-2))) u := by
    have h1 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (u - 1 / 2)
    have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (4 - 2 * u)
    have h3 : HasDerivAt (fun u : ℝ => 4 - 2 * u) (-2) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).const_sub 4
    simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X] at h1
    have h4 := h1.comp u ((hasDerivAt_id u).sub_const (1 / 2))
    rw [mul_one] at h4
    exact h4.mul (HasDerivAt.comp (h₂ := Real.smoothTransition) u h2.hasDerivAt h3)
  have hQ : ContDiff ℝ ∞ Q := (expNegInvGlue.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hQ0 (u : ℝ) (hu : Q u ≠ 0) : u ∈ Ioo (1 / 2) 2 := by
    by_contra h
    refine hu ?_
    rcases le_or_gt u (1 / 2) with h2 | h2
    · exact mul_eq_zero_of_left (expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h2)) _
    · have h3 : 2 ≤ u := not_lt.1 fun h3 => h ⟨h2, h3⟩
      exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith))
  have h2 : HasCompactSupport Q := .of_support_subset_isCompact isCompact_Icc
    fun u hu => Ioo_subset_Icc_self (hQ0 u hu)
  obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous hQ.continuous
  obtain ⟨C', hC'⟩ := h2.deriv.exists_bound_of_continuous (hQ.continuous_deriv (by simp))
  refine ⟨Q, hQ, fun u => mul_nonneg (expNegInvGlue.nonneg _) (Real.smoothTransition.nonneg _),
    hQ0, fun u hu => ?_, ⟨expNegInvGlue (1 / 4), expNegInvGlue.pos_of_pos (by norm_num),
      fun u hu => ?_⟩, max C C', fun u => ⟨(le_abs_self _).trans ((hC u).trans (le_max_left _ _)),
        (hC' u).trans (le_max_right _ _)⟩⟩
  · have h3 : 1 ≤ 4 - 2 * u := by linarith
    rw [(h1 u).deriv, Real.deriv_smoothTransition_of_one_le h3]
    simp only [Q, Real.smoothTransition.one_of_one_le h3, mul_one, zero_mul, mul_zero, add_zero]
    rcases le_or_gt u (1 / 2) with h4 | h4
    · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h4), mul_zero]
    · exact le_mul_of_one_le_left (expNegInvGlue.nonneg _)
        (one_le_pow₀ ((one_le_inv₀ (sub_pos.2 h4)).2 (by linarith)))
  · simp only [Q, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 - 2 * u by linarith [hu.2]),
      mul_one]
    exact expNegInvGlue.monotone (by linarith [hu.1])

/-- A periodic function that is comparable with the square of the distance from zero. -/
private theorem exists_strip_function {w b₀ : ℝ} (hw : 0 < w) (hb : 0 < b₀) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ x y (k : ℤ), Φ (x + k * w, y) = Φ (x, y)) ∧
      (∀ p, 0 ≤ Φ p) ∧ (∀ p, Φ p ≠ 0 → |p.2| ≤ 2 * b₀) ∧
      (∀ p, Φ p ≤ (2 * π ^ 2 / w ^ 2 + 1) * (p.1 ^ 2 + p.2 ^ 2)) ∧
      ∀ p : ℝ × ℝ, |p.1| ≤ w / 2 → |p.2| ≤ b₀ → 8 / w ^ 2 * p.1 ^ 2 + p.2 ^ 2 ≤ Φ p := by
  let χ (y : ℝ) := Real.smoothTransition (2 - (y / b₀) ^ 2)
  have h0 (y : ℝ) : 0 ≤ χ y := Real.smoothTransition.nonneg _
  have h1 (y : ℝ) : χ y ≤ 1 := Real.smoothTransition.le_one _
  have h2 (x : ℝ) : 0 ≤ 1 - Real.cos (2 * π * x / w) := sub_nonneg.2 (Real.cos_le_one _)
  refine ⟨fun p => χ p.2 * (1 - Real.cos (2 * π * p.1 / w) + p.2 ^ 2), ?_, fun x y k => ?_,
    fun p => mul_nonneg (h0 _) (add_nonneg (h2 _) (sq_nonneg _)), fun p hp => ?_, fun p => ?_,
    fun p hp hp' => ?_⟩
  · have h3 : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (h3.comp contDiff_snd).mul (by fun_prop)
  · have h3 : 2 * π * (x + k * w) / w = 2 * π * x / w + k * (2 * π) := by
      field_simp
    simp only [h3, Real.cos_add_int_mul_two_pi]
  · by_contra h3
    refine hp (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _)
    have h4 : 2 ≤ |p.2 / b₀| := by
      rw [abs_div, abs_of_pos hb, le_div_iff₀ hb]
      exact (not_le.1 h3).le
    rw [← sq_abs]
    nlinarith
  · have h3 := Real.one_sub_sq_div_two_le_cos (x := 2 * π * p.1 / w)
    have h4 : (2 * π * p.1 / w) ^ 2 / 2 = 2 * π ^ 2 / w ^ 2 * p.1 ^ 2 := by
      field_simp
    calc χ p.2 * (1 - Real.cos (2 * π * p.1 / w) + p.2 ^ 2)
        ≤ 1 * (1 - Real.cos (2 * π * p.1 / w) + p.2 ^ 2) := by
          gcongr
          exacts [add_nonneg (h2 _) (sq_nonneg _), h1 _]
      _ ≤ 2 * π ^ 2 / w ^ 2 * p.1 ^ 2 + p.2 ^ 2 := by linarith
      _ ≤ _ := by
        have h5 : 0 ≤ 2 * π ^ 2 / w ^ 2 := by positivity
        nlinarith [sq_nonneg p.1, mul_nonneg h5 (sq_nonneg p.2)]
  · have h3 : χ p.2 = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h4 : |p.2 / b₀| ≤ 1 := by
        rw [abs_div, abs_of_pos hb]
        exact div_le_one_of_le₀ hp' hb.le
      linarith [(sq_le_one_iff_abs_le_one _).2 h4]
    have h4 := Real.cos_le_one_sub_mul_cos_sq (x := 2 * π * p.1 / w) (by
      rw [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hw, div_le_iff₀ hw]
      calc 2 * π * |p.1| ≤ 2 * π * (w / 2) := by gcongr
        _ = π * w := by ring)
    have h5 : 2 / π ^ 2 * (2 * π * p.1 / w) ^ 2 = 8 / w ^ 2 * p.1 ^ 2 := by
      have := Real.pi_ne_zero
      field_simp
      ring
    simp only [h3]
    linarith

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **A function in the necks** that falls along a static field from the neck time `3 / 2` to the
neck time `1 / 2`, at least like the square of the distance from the line of the generator. -/
theorem AlignedField.IsGuided.exists_neckFunction [T2Space M] {N : AlignedField F A H P ν ε δ μ B}
    (hw : 0 < w) (hd : 2 < d) (hμ : 0 < μ) {η : ℝ} (hη : 0 < η) {K κ ℓ : ℝ}
    {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ} {G : ExactField o}
    (hG : let f j (_ : ℝ × ℝ) : ℂ := x' j
      N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) (fun j => (N.guide j (f j)).curve) fun j =>
        curlField (N.edgeForm η j (f j))) :
    ∃ f₂ f₃ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₂ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₃ ∧
      (∀ y, |f₂ y| ≤ f₃ y) ∧
      (∀ y, f₃ y ≠ 0 → ∃ j z t, t ∈ Ioo (N.delay j - 2 * μ) (N.delay j - μ / 2) ∧
        |z.im| ≤ η * N.height j t / 2 ∧ N.line j (z, t) = y) ∧
      ∃ k > 0, ∃ C, ∀ j z t, t ∈ Ioo 0 (N.delay j) → |z.im| ≤ η * N.height j t / 2 →
        let ξ := (N.guide j fun _ => (x' j : ℂ)).curve (0, t)
        let y := N.line j (z, t)
        let q := -(G.gradient f₂ y ⬝ᵥ G.field y)
        |(z - ξ).re| ≤ w / 2 →
          (N.delay j - 3 / 2 * μ ≤ t → k * f₃ y ≤ q) ∧
          (t ≤ N.delay j - 3 / 2 * μ → f₃ y + |q| ≤ C * ‖z - ξ‖ ^ 2) ∧
          (t ∈ Ioo (N.delay j - 3 / 2 * μ) (N.delay j - 3 / 4 * μ) → |z.im| ≤ k →
            k * ‖z - ξ‖ ^ 2 ≤ q) := by
  have hN (j) : N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j) := fun p hp =>
    hG.mem_lineDomain j p hp.1 hp.2.le
  have hh1 (j) : ContDiff ℝ ∞ (N.height j) := contDiff_neckHeight H.contDiff_stretch
  have hh0 (j t) : 0 < N.height j t := neckHeight_pos H.stretch_pos hμ.ne' t
  have hμD (j) : μ * d ≤ N.delay j := by linarith [N.lt_delay j, mul_pos hμ two_pos]
  have hμD' (j) : 4 * μ < N.delay j := by nlinarith [N.lt_delay j]
  let X (j) := stillCurve μ d (N.delay j) (x' j)
  have hX (j) : ContDiff ℝ ∞ (X j) := contDiff_stillCurve
  let v (j) (t : ℝ) := (√(N.height j t * deriv (X j) t ^ 2 + 1))⁻¹
  have hv (j) : ContDiff ℝ ∞ (v j) := contDiff_speed (hh1 j) (hh0 j)
  have hv0 (j t) : 0 < v j t := by
    have := hh0 j t
    positivity
  have hv1 (j t) : v j t ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by
    linarith [mul_nonneg (hh0 j t).le (sq_nonneg (deriv (X j) t))]))
  -- bounds below
  obtain ⟨m, hm, hmv⟩ : ∃ m > 0, ∀ j, ∀ t ∈ Icc 0 (N.delay j),
      m ≤ v j t ∧ m ≤ η * N.height j t := by
    have h1 (j) : ∃ m : Ioi (0 : ℝ), ∀ t ∈ Icc 0 (N.delay j),
        m.1 ≤ min (v j t) (η * N.height j t) := by
      obtain ⟨t₀, -, h2⟩ := isCompact_Icc.exists_isMinOn (s := Icc 0 (N.delay j))
        (f := fun t => min (v j t) (η * N.height j t)) (nonempty_Icc.2 (by linarith [hμD' j]))
          ((hv j).continuous.min (continuous_const.mul (hh1 j).continuous)).continuousOn
      exact ⟨⟨_, lt_min (hv0 j t₀) (mul_pos hη (hh0 j t₀))⟩, fun t ht => h2 ht⟩
    choose m h2 using h1
    obtain ⟨m₀, h3⟩ := Finite.exists_ge m
    exact ⟨m₀, m₀.2, fun j t ht =>
      le_min_iff.1 ((show (m₀ : ℝ) ≤ m j from h3 j).trans (h2 j t ht))⟩
  obtain ⟨Q, hQ, hQ0, hQs, hQ1, ⟨c₁, hc₁, hQ2⟩, C₁, hC₁⟩ := exists_neckProfile
  have hb : 0 < m ^ 2 / 4 := by positivity
  obtain ⟨Φ, hΦ, hΦw, hΦ0, hΦs, hΦ1, hΦ2⟩ := exists_strip_function hw hb
  let A' (j) (p : ℂ × ℝ) : ℝ × ℝ := (p.1.re - X j p.2, v j p.2 * p.1.im)
  have hA (j) : ContDiff ℝ ∞ (A' j) := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := reCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := imCLM.contDiff.comp contDiff_fst
    exact (h1.sub ((hX j).comp contDiff_snd)).prodMk (((hv j).comp contDiff_snd).mul h2)
  let f (j) (p : ℂ × ℝ) : ℝ := Q ((N.delay j - p.2) / μ) * Φ (A' j p)
  have hf (j) : ContDiff ℝ ∞ (f j) := (hQ.comp (by fun_prop)).mul (hΦ.comp (hA j))
  have hf0 (j) (p : ℂ × ℝ) (hp : p ∈ N.strip η j) (h : f j p ≠ 0) :
      p.2 ∈ Ioo (N.delay j - 2 * μ) (N.delay j - μ / 2) ∧ |p.1.im| ≤ η * N.height j p.2 / 2 := by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    have h3 := hQs _ h1
    rw [mem_Ioo, lt_div_iff₀ hμ, div_lt_iff₀ hμ] at h3
    obtain ⟨h4, h5⟩ := hmv j p.2 ⟨hp.1.1.le, hp.1.2.le⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have h6 : m * |p.1.im| ≤ m * (m / 2) := by
      calc m * |p.1.im| ≤ v j p.2 * |p.1.im| := by gcongr
        _ = |v j p.2 * p.1.im| := by rw [abs_mul, abs_of_pos (hv0 j _)]
        _ ≤ 2 * (m ^ 2 / 4) := hΦs _ h2
        _ = _ := by ring
    linarith [le_of_mul_le_mul_left h6 hm]
  have hσ (j : Fin g ⊕ Fin g) (a : ℝ) : zeroSign j * (zeroSign j * a) = a := by
    obtain h | h := zeroSign_eq j <;> simp [h]
  let C' (j) : Set (ℂ × ℝ) := {p | p.2 ∈ Icc (N.delay j - 2 * μ) (N.delay j - μ / 2) ∧
    |p.1.im| ≤ η * N.height j p.2 / 2}
  have hC' (j) : C' j ⊆ N.strip η j := fun p hp =>
    ⟨⟨by linarith [hp.1.1, hμD' j], by linarith [hp.1.2]⟩,
      hp.2.trans_lt (by linarith [mul_pos hη (hh0 j p.2)])⟩
  have hn (j) := N.isLineStrip_strip hN j
  obtain ⟨E, hE, hEn, hE0⟩ := exists_contMDiff_comp_eq (D := N.strip η) (C := C') (n := N.line)
    (g := fun j p => (-zeroSign j * f j p.2, f j p.2))
    (fun j p hp => (hn j).isLocalDiffeomorphAt (by
      obtain h | h := zeroSign_eq j <;> simp [h]) hp) (fun j => (hn j).isOpen)
    (fun i j hij => (N.disjoint hij).mono
      ((image_mono (hN i)).trans subset_union_right) ((image_mono (hN j)).trans subset_union_right))
    hC' (fun j => (hn j).isCompact_image hw.ne' (b := fun t => η * N.height j t / 2)
      (by have := (hh1 j).continuous; fun_prop) (hC' j))
    (fun j => ((contDiff_const.mul ((hf j).comp contDiff_snd)).prodMk
      ((hf j).comp contDiff_snd)).contDiffOn) (fun j s p hp => by
        have h1 : f j p = 0 := by_contra fun h => hp.2 <|
          (hf0 j p hp.1 h).imp_left fun h => Ioo_subset_Icc_self h
        simp [h1]) (fun j s p hp q hq h => by
        obtain ⟨k, rfl⟩ := ((hn j).eq_iff p q hp hq).1 h
        have h1 : f j (p.1 + k * w, p.2) = f j p := by
          have h1 := hΦw (p.1.re - X j p.2) (v j p.2 * p.1.im) k
          simp only [f, A', add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, ofReal_re,
            ofReal_im]
          rw [← h1]
          congr 3 <;> ring
        simp [h1])
  have hE2 (i) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ (E i) :=
    hE.comp (contMDiff_const.prodMk contMDiff_id)
  have hf1 (j) (p : ℂ × ℝ) : 0 ≤ f j p := mul_nonneg (hQ0 _) (hΦ0 _)
  have key (y : M) (h : E 0 y ≠ 0) : ∃ j, ∃ p ∈ C' j, N.line j p = y := by
    by_contra h1
    refine h (hE0 0 y fun h2 => h1 ?_)
    obtain ⟨j, p, hp, h3⟩ := mem_iUnion.1 h2
    exact ⟨j, p, hp, h3⟩
  have hw8 : 0 < min (8 / w ^ 2) (m ^ 2) := lt_min (by positivity) (by positivity)
  refine ⟨fun y => (E 0 y).1, fun y => (E 0 y).2, contDiff_fst.contMDiff.comp (hE2 0),
    contDiff_snd.contMDiff.comp (hE2 0), fun y => ?_, fun y hy => ?_,
    min (m / μ) (min (m ^ 2 / 4) (m * (c₁ / μ) * min (8 / w ^ 2) (m ^ 2))), by positivity,
    (C₁ + C₁ / μ) * (2 * π ^ 2 / w ^ 2 + 1), fun j z t ht hz => ?_⟩
  · by_cases h : E 0 y = 0
    · simp [h]
    · obtain ⟨j, p, hp, rfl⟩ := key y h
      have h1 : |(zeroSign j : ℝ)| = 1 := by
        obtain h | h := zeroSign_eq j <;> simp [h]
      change |(E 0 (N.line j p)).1| ≤ (E 0 (N.line j p)).2
      rw [hEn j 0 p (hC' j hp)]
      simp [abs_mul, h1, abs_of_nonneg (hf1 j p)]
  · obtain ⟨j, p, hp, rfl⟩ := key y fun h => hy (by simp [h])
    simp only [hEn j 0 p (hC' j hp)] at hy
    obtain ⟨h1, h2⟩ := hf0 j p (hC' j hp) hy
    exact ⟨j, p.1, p.2, h1, h2, rfl⟩
  intro ξ y q hξ
  have hp : (z, t) ∈ N.strip η j := ⟨ht, hz.trans_lt (by linarith [mul_pos hη (hh0 j t)])⟩
  set u := (N.delay j - t) / μ with hu
  have hq : q = v j t * (deriv Q u / μ) * Φ (A' j (z, t)) := by
    let V := curlField (N.edgeForm η j fun _ => (x' j : ℂ)) (0, z, t)
    have h1 : q = zeroSign j * fderiv ℝ (fun p => (E 0 (N.line j p)).1) (z, t) V := by
      have h1 := ((contDiff_fst.contMDiff.comp (hE2 0)).mdifferentiableAt (by simp)
        (x := N.line j (z, t))).hasMFDerivAt.comp (z, t)
          (((hn j).contMDiffAt _ hp).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 := congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L V) (mfderiv_eq_fderiv.symm.trans h1.mfderiv)
      simp only [q, y]
      rw [ExactField.gradient_dotProduct, hG.vector_field j 0 (z, t) hp]
      refine (congrArg Neg.neg (map_smul (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
        mfderiv (𝓡 3) 𝓘(ℝ) (fun y => (E 0 y).1) (N.line j (z, t))) _ _)).trans ?_
      rw [neg_smul, neg_neg]
      exact congrArg (zeroSign j * ·) h2.symm
    have h2 : (fun p => (E 0 (N.line j p)).1) =ᶠ[𝓝 (z, t)] fun p => -zeroSign j * f j p := by
      filter_upwards [(hn j).isOpen.mem_nhds hp] with p hp
      rw [hEn j 0 p hp]
    have h3 : V = (⟨v j t * deriv (X j) t, -(deriv (v j) t * z.im)⟩, v j t) :=
      curlField_cutForm_const hμ hd (hμD j) (hh1 j) (hh0 j) (r := fun t => η * N.height j t / 2)
        ((((hh1 j).differentiable (by simp) t).const_mul η).div_const 2)
        (by have := hh0 j t; positivity) hz
    have h4 {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) :
        HasFDerivAt (fun p : ℂ × ℝ => e p.2) (deriv e t • .snd ℝ ℂ ℝ) (z, t) :=
      (he.differentiable (by simp) t).hasDerivAt.comp_hasFDerivAt (z, t) hasFDerivAt_snd
    have h5 : HasFDerivAt (A' j) _ (z, t) :=
      ((reCLM.comp (.fst ℝ ℂ ℝ)).hasFDerivAt.sub (h4 (hX j))).prodMk
        ((h4 (hv j)).mul (imCLM.comp (.fst ℝ ℂ ℝ)).hasFDerivAt)
    have h6 : HasFDerivAt (f j) _ (z, t) :=
      (h4 (e := fun t => Q ((N.delay j - t) / μ)) (hQ.comp (by fun_prop))).mul
        ((hΦ.differentiable (by simp) (A' j (z, t))).hasFDerivAt.comp (z, t) h5)
    have h7 : deriv (fun t => Q ((N.delay j - t) / μ)) t = deriv Q u * (-1 / μ) := by
      have h7 : HasDerivAt (fun t => (N.delay j - t) / μ) (-1 / μ) t :=
        ((hasDerivAt_id t).const_sub _).div_const μ
      exact ((hQ.differentiable (by simp) u).hasDerivAt.comp t h7).deriv
    rw [h1, h2.fderiv_eq, (h6.const_mul (-zeroSign j)).fderiv, h3]
    have h8 : ((v j t * deriv (X j) t - deriv (X j) t * v j t,
        -(v j t * (deriv (v j) t * z.im)) + z.im * (deriv (v j) t * v j t)) : ℝ × ℝ) = 0 :=
      Prod.ext (by simp [mul_comm]) (by simp; ring)
    simp [h7, A', h8]
    linear_combination hσ j (v j t * (deriv Q u / μ) * Φ (A' j (z, t)))
  have hξ' : ξ = X j t := curve_edgeGuide (0, t)
  have hY : ‖z - ξ‖ ^ 2 = (z.re - X j t) ^ 2 + z.im ^ 2 := by
    rw [hξ', Complex.sq_norm, normSq_apply]
    simp [sq]
  have hf3 : (E 0 y).2 = Q u * Φ (A' j (z, t)) := congrArg Prod.snd (hEn j 0 (z, t) hp)
  obtain ⟨hm1, hm2⟩ := hmv j t ⟨ht.1.le, ht.2.le⟩
  have hΦ' := hΦ0 (A' j (z, t))
  have hv2 : (v j t * z.im) ^ 2 ≤ z.im ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hv0 j t).le (hv1 j t))
  simp only [hf3, hY, hq]
  refine ⟨fun h => ?_, fun _ => ?_, fun h hk => ?_⟩
  · have h1 : u ≤ 3 / 2 := (div_le_iff₀ hμ).2 (by linarith)
    calc _ ≤ m / μ * (Q u * Φ (A' j (z, t))) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg (hQ0 _) hΦ')
      _ = m * (Q u / μ) * Φ (A' j (z, t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hm1 (div_le_div_of_nonneg_right (hQ1 u h1)
        hμ.le) (div_nonneg (hQ0 u) hμ.le) (hv0 j t).le) hΦ'
  · obtain ⟨h1, h2⟩ := hC₁ u
    have h3 : |v j t * (deriv Q u / μ) * Φ (A' j (z, t))| ≤ C₁ / μ * Φ (A' j (z, t)) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (hv0 j t), abs_of_pos hμ, abs_of_nonneg hΦ']
      refine mul_le_mul_of_nonneg_right ?_ hΦ'
      exact (mul_le_of_le_one_left (by positivity) (hv1 j t)).trans
        (div_le_div_of_nonneg_right h2 hμ.le)
    have h4 : 0 ≤ C₁ := (hQ0 u).trans h1
    calc _ ≤ C₁ * Φ (A' j (z, t)) + C₁ / μ * Φ (A' j (z, t)) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hΦ') h3
      _ = (C₁ + C₁ / μ) * Φ (A' j (z, t)) := by ring
      _ ≤ (C₁ + C₁ / μ) * ((2 * π ^ 2 / w ^ 2 + 1) *
          ((z.re - X j t) ^ 2 + (v j t * z.im) ^ 2)) := by
        gcongr
        exact hΦ1 _
      _ ≤ (C₁ + C₁ / μ) * ((2 * π ^ 2 / w ^ 2 + 1) * ((z.re - X j t) ^ 2 + z.im ^ 2)) := by
        gcongr
      _ = _ := by ring
  · have h1 : u ∈ Icc (3 / 4) (3 / 2) :=
      ⟨(le_div_iff₀ hμ).2 (by linarith [h.2]), (div_le_iff₀ hμ).2 (by linarith [h.1])⟩
    have h2 := hΦ2 (A' j (z, t)) (by simpa [hξ', A'] using hξ) (by
      simp only [A', abs_mul, abs_of_pos (hv0 j t)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hv1 j t)).trans
        (hk.trans ((min_le_right _ _).trans (min_le_left _ _))))
    calc _ ≤ m * (c₁ / μ) * min (8 / w ^ 2) (m ^ 2) * ((z.re - X j t) ^ 2 + z.im ^ 2) := by
          gcongr
          exact (min_le_right _ _).trans (min_le_right _ _)
      _ = m * (c₁ / μ) * (min (8 / w ^ 2) (m ^ 2) * (z.re - X j t) ^ 2 +
          min (8 / w ^ 2) (m ^ 2) * z.im ^ 2) := by ring
      _ ≤ m * (c₁ / μ) * (8 / w ^ 2 * (z.re - X j t) ^ 2 + (v j t * z.im) ^ 2) := by
        rw [mul_pow]
        gcongr
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (pow_le_pow_left₀ hm.le hm1 2)
      _ ≤ v j t * (deriv Q u / μ) * Φ (A' j (z, t)) := by
        have h3 : c₁ / μ ≤ deriv Q u / μ :=
          div_le_div_of_nonneg_right ((hQ2 u h1).trans (hQ1 u h1.2)) hμ.le
        exact mul_le_mul (mul_le_mul hm1 h3 (by positivity) (hv0 j t).le) h2 (by positivity)
          (mul_nonneg (hv0 j t).le ((by positivity : 0 ≤ c₁ / μ).trans h3))

end SeibergWitten.HeegaardPlug
