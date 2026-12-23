/-
One-forms relative to the surface of a disc in the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedEdge

/-!
# Joined one-forms in the pages

Behind the pages there is a one-form that vanishes on the surface of a holomorphic disc near the
curves of the diagram, and does not move elsewhere. A little further inside, in the pages, it is
bounded by the square of the distance from the surface.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsJoinedForm.abs_le`: the one-form in the pages.
-/

open Complex HeegaardFloer Manifold Set Topology
open SeibergWitten.MovingPath
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The constants. -/
private theorem add_le_of_le {U D M ρ w : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) :
    3 * (U * D) + 2 * M * (U ^ 2 / ρ) + 2 * M * U ^ 2 + 20 * M * (U ^ 2 / w ^ 2) +
      M ^ 2 * (U ^ 2 / ρ ^ 2) ≤
      20 * (1 + M) ^ 2 * (1 + 1 / ρ ^ 2 + 1 / w ^ 2) * (U ^ 2 + D ^ 2) := by
  have h1 : U ^ 2 / ρ ≤ (1 + 1 / ρ ^ 2) / 2 * U ^ 2 := by
    have h1 : 1 / ρ ≤ (1 + 1 / ρ ^ 2) / 2 := by
      have := sq_nonneg (1 - 1 / ρ)
      have h2 : (1 / ρ) ^ 2 = 1 / ρ ^ 2 := by rw [div_pow, one_pow]
      linarith
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg U)
  have h2 : 3 * (U * D) ≤ 3 / 2 * (U ^ 2 + D ^ 2) := by linarith [sq_nonneg (U - D)]
  rw [div_eq_mul_one_div (U ^ 2) (w ^ 2), div_eq_mul_one_div (U ^ 2) (ρ ^ 2)]
  have hR : 0 ≤ 1 / ρ ^ 2 := by positivity
  have hW : 0 ≤ 1 / w ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 hM
  set R := 1 / ρ ^ 2
  set W := 1 / w ^ 2
  have h4 : M * (1 + R) + 2 * M + 20 * M * W + M ^ 2 * R + 3 / 2 ≤
      20 * (1 + M) ^ 2 * (1 + R + W) := by
    have := mul_nonneg hM hR
    have := mul_nonneg hM hW
    have := mul_nonneg (sq_nonneg M) hR
    have := mul_nonneg (sq_nonneg M) hW
    have := sq_nonneg M
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ U ^ 2 + D ^ 2)
  have h6 : 0 ≤ (M * (1 + R) + 2 * M + 20 * M * W + M ^ 2 * R) * D ^ 2 := by positivity
  linarith

/-- Near the edge. -/
private theorem abs_near_le {z v ξ ξ' : ℂ} {σ p q M ρ r w : ℝ} (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ)
    (hr : ρ ≤ r) (hξ : 4 * |ξ.im| ≤ ρ) (hξ' : ‖ξ'‖ ≤ M) (hp : |p| ≤ M) (hq : |q| ≤ M) :
    let χ := Real.smoothTransition (2 - (z.im / r) ^ 2)
    |χ * (z - ξ).im * ξ'.re + σ * (p * (z.im - χ * ξ.im) ^ 2 -
      q * χ * (1 - Real.cos (2 * π * (z - ξ).re / w))) + (χ * ξ.im - z.im) * v.re| ≤
        20 * (1 + M) ^ 2 * (1 + 1 / ρ ^ 2 + 1 / w ^ 2) * (‖z - ξ‖ ^ 2 + ‖v - ξ'‖ ^ 2) := by
  intro χ
  have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
  have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
  have hM : 0 ≤ M := (abs_nonneg _).trans hp
  have hU : |(z - ξ).im| ≤ ‖z - ξ‖ := abs_im_le_norm _
  have hU' : |(z - ξ).re| ≤ ‖z - ξ‖ := abs_re_le_norm _
  have hD : |(v - ξ').re| ≤ ‖v - ξ'‖ := abs_re_le_norm _
  have hv : |v.re| ≤ ‖v - ξ'‖ + M := by
    have h1 := abs_add_le (v - ξ').re ξ'.re
    rw [← add_re, sub_add_cancel] at h1
    linarith [(abs_re_le_norm ξ').trans hξ']
  refine le_trans ?_ (add_le_of_le hM hρ)
  set U := ‖z - ξ‖
  set D := ‖v - ξ'‖
  have hU0 : 0 ≤ U := norm_nonneg _
  have hD0 : 0 ≤ D := norm_nonneg _
  obtain ⟨h1, h2, h3⟩ : (1 - χ) * |z.im| ≤ 4 / 3 * U ∧ (1 - χ) * |ξ.im| ≤ U / 3 ∧
      (1 - χ) * |z.im| ≤ 16 / 9 * (U ^ 2 / ρ) := by
    rcases le_or_gt |z.im| r with h1 | h1
    · have h2 : 1 - χ = 0 := sub_eq_zero.2 (smoothTransition_eq_one h1).symm
      rw [h2, zero_mul, zero_mul]
      refine ⟨by positivity, by positivity, by positivity⟩
    · have h2 : |z.im| - |ξ.im| ≤ U := (abs_sub_abs_le_abs_sub _ _).trans (by rwa [← sub_im])
      have h3 : |z.im| ≤ 4 / 3 * U := by linarith
      have h4 (a : ℝ) (ha : 0 ≤ a) : (1 - χ) * a ≤ a := mul_le_of_le_one_left ha (by linarith)
      refine ⟨(h4 _ (abs_nonneg _)).trans h3, (h4 _ (abs_nonneg _)).trans (by linarith),
        (h4 _ (abs_nonneg _)).trans ?_⟩
      rw [← mul_div_assoc, le_div_iff₀ hρ]
      nlinarith [abs_nonneg z.im]
  have e1 : χ * (z - ξ).im * ξ'.re + σ * (p * (z.im - χ * ξ.im) ^ 2 -
      q * χ * (1 - Real.cos (2 * π * (z - ξ).re / w))) + (χ * ξ.im - z.im) * v.re =
      -(χ * ((z - ξ).im * (v - ξ').re)) + -((1 - χ) * z.im * v.re) +
        σ * (p * ((z - ξ).im + (1 - χ) * ξ.im) ^ 2) +
          -(σ * (q * χ * (1 - Real.cos (2 * π * (z - ξ).re / w)))) := by
    simp only [sub_im, sub_re]
    ring
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have t1 : |-(χ * ((z - ξ).im * (v - ξ').re))| ≤ U * D := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hχ0]
    exact (mul_le_of_le_one_left (by positivity) hχ1).trans (mul_le_mul hU hD (abs_nonneg _) hU0)
  have t2 : |-((1 - χ) * z.im * v.re)| ≤ 4 / 3 * (U * D) + 16 / 9 * M * (U ^ 2 / ρ) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hχ1)]
    have h4 := mul_le_mul_of_nonneg_left hv (by
      have := sub_nonneg.2 hχ1
      positivity : 0 ≤ (1 - χ) * |z.im|)
    have h5 := mul_le_mul_of_nonneg_right h1 hD0
    have h6 := mul_le_mul_of_nonneg_right h3 hM
    linarith
  have t3 : |σ * (p * ((z - ξ).im + (1 - χ) * ξ.im) ^ 2)| ≤ M * (16 / 9 * U ^ 2) := by
    rw [abs_mul, hσ1, one_mul, abs_mul, abs_pow]
    refine mul_le_mul hp ?_ (by positivity) hM
    have h4 := abs_add_le (z - ξ).im ((1 - χ) * ξ.im)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hχ1)] at h4
    have h5 := pow_le_pow_left₀ (abs_nonneg _) (h4.trans (show _ ≤ 4 / 3 * U by linarith)) 2
    linarith
  have t4 : |-(σ * (q * χ * (1 - Real.cos (2 * π * (z - ξ).re / w))))| ≤
      M * (20 * (U ^ 2 / w ^ 2)) := by
    rw [abs_neg, abs_mul, hσ1, one_mul, abs_mul, abs_mul, abs_of_nonneg hχ0]
    refine mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hχ1).trans hq) ?_ (abs_nonneg _) hM
    rw [abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))]
    have h4 := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (z - ξ).re / w)
    have h5 : (2 * π * (z - ξ).re / w) ^ 2 = 4 * π ^ 2 * ((z - ξ).re ^ 2 / w ^ 2) := by
      rw [div_pow, mul_pow, mul_pow]
      ring
    have h6 : (z - ξ).re ^ 2 / w ^ 2 ≤ U ^ 2 / w ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg w)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hU' 2
    have h7 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h8 : π ^ 2 * ((z - ξ).re ^ 2 / w ^ 2) ≤ 10 * (U ^ 2 / w ^ 2) :=
      mul_le_mul h7 h6 (by positivity) (by norm_num)
    linarith
  rw [e1]
  have h4 := (abs_add_three _ _ _).trans (add_le_add_three t1 t2 t3)
  have h5 := (abs_add_le _ _).trans (add_le_add h4 t4)
  refine h5.trans ?_
  have h6 : 0 ≤ M * (U ^ 2 / ρ) := by positivity
  have h7 : 0 ≤ M * U ^ 2 := by positivity
  have h8 : 0 ≤ M ^ 2 * (U ^ 2 / ρ ^ 2) := by positivity
  have h9 : 0 ≤ U * D := by positivity
  linarith

/-- Away from the edge. -/
private theorem abs_far_le {z v ξ ξ' : ℂ} {p e M ρ : ℝ} (w : ℝ) (hρ : 0 < ρ) (hz : 2 * ρ ≤ |z.im|)
    (hξ : 4 * |ξ.im| ≤ ρ) (hξ' : ‖ξ'‖ ≤ M) (hp : |p| ≤ M) (he : |e| ≤ M) :
    |p * e + -z.im * v.re| ≤
      20 * (1 + M) ^ 2 * (1 + 1 / ρ ^ 2 + 1 / w ^ 2) * (‖z - ξ‖ ^ 2 + ‖v - ξ'‖ ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hp
  have hv : |v.re| ≤ ‖v - ξ'‖ + M := by
    have h1 := abs_add_le (v - ξ').re ξ'.re
    rw [← add_re, sub_add_cancel] at h1
    linarith [(abs_re_le_norm ξ').trans hξ', abs_re_le_norm (v - ξ')]
  refine le_trans ?_ (add_le_of_le hM hρ)
  have h1 : |z.im| ≤ 8 / 7 * ‖z - ξ‖ := by
    have h1 : |z.im| - |ξ.im| ≤ ‖z - ξ‖ :=
      (abs_sub_abs_le_abs_sub _ _).trans (by rw [← sub_im]; exact abs_im_le_norm _)
    linarith
  set U := ‖z - ξ‖
  set D := ‖v - ξ'‖
  have hU0 : 0 ≤ U := norm_nonneg _
  have hD0 : 0 ≤ D := norm_nonneg _
  have h2 : ρ ≤ U := by linarith
  have h3 : |z.im| ≤ 2 * (U ^ 2 / ρ) := by
    rw [← mul_div_assoc, le_div_iff₀ hρ]
    nlinarith [abs_nonneg z.im]
  have h4 : 1 ≤ U ^ 2 / ρ ^ 2 := (one_le_div (by positivity)).2 (pow_le_pow_left₀ hρ.le h2 2)
  have t1 : |p * e| ≤ M ^ 2 * (U ^ 2 / ρ ^ 2) := by
    rw [abs_mul]
    have h5 := mul_le_mul hp he (abs_nonneg _) hM
    have h6 := le_mul_of_one_le_right (sq_nonneg M) h4
    linarith
  have t2 : |-z.im * v.re| ≤ 8 / 7 * (U * D) + 2 * M * (U ^ 2 / ρ) := by
    rw [abs_mul, abs_neg]
    have h5 := mul_le_mul_of_nonneg_left hv (abs_nonneg z.im)
    have h6 := mul_le_mul_of_nonneg_right h1 hD0
    have h7 := mul_le_mul_of_nonneg_right h3 hM
    linarith
  have h5 := (abs_add_le _ _).trans (add_le_add t1 t2)
  refine h5.trans ?_
  have h7 : 0 ≤ M * U ^ 2 := by positivity
  have h8 : 0 ≤ M * (U ^ 2 / w ^ 2) := by positivity
  have h9 : 0 ≤ U * D := by positivity
  linarith

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {r δ₁ ℓ₁ κ K C : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ}
  {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {η ℓ ℓ' δ₀ κ₀ ℓ₀ B₀ : ℝ}
  {C₀ : ℕ → ℝ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {φ' : ℝ → M → ℝ}
  {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **In the pages** a joined one-form is small near the surface. -/
theorem IsJoinedForm.abs_le (hJ : N.IsJoinedForm (N.back r ℓ' φ) B₀ η ℓ K m h β f φ' α)
    (hδ₁ : δ₁ ≤ δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hμ : 0 < μ) (hK : 0 < K) (hη : 0 < η)
    (hℓ' : 0 < ℓ') (hℓ : ℓ' < ℓ) (hεℓ : ε + 2 * ℓ < 1 / 2)
    (hD : ∀ j, N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A) (hd : 0 < d)
    (hδ₀ : δ ≤ δ₀) (hf : ∀ j, IsEdge (zeroSign j) κ₀ ℓ₀ C₀ (ν j) (f j)) (hℓ₀ : μ + ℓ < ℓ₀)
    (hκ : 0 < κ) (hηκ : ∀ j, (η * N.height j 0) ^ 2 ≤ κ) {M₀ ρ : ℝ} (hρ : 0 < ρ)
    (hηρ : ∀ j, 2 * ρ ≤ η * N.height j 0) (he : ∀ y, |y| < δ₁ → e y ≤ M₀)
    (hm : ∀ j, ∀ t ∈ Icc (-ℓ' / 2) (-ℓ' / 4), m j t / (2 * K) ≤ M₀ ∧
      |collarWeight B₀ μ d (N.delay j) (N.height j) t| ≤ M₀)
    (hξ : ∀ j s, ∀ t ∈ Icc (-ℓ' / 2) (-ℓ' / 4), 4 * |((N.guide j (f j)).curve (s, t)).im| ≤ ρ ∧
      ‖fderiv ℝ (N.guide j (f j)).curve (s, t) (1, 0)‖ ≤ M₀)
    (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Icc (-ℓ' / 2) (-ℓ' / 4)) (z v : ℂ) (hz : |z.im| < δ₁) :
    |φ' s (N.pageLine j (z, t)) +
        α s (N.pageLine j (z, t)) fun _ => N.pageVector j (z, t) (v, 0)| ≤
      20 * (1 + M₀) ^ 2 * (1 + 1 / ρ ^ 2 + 1 / w ^ 2) *
        (‖z - (N.guide j (f j)).curve (s, t)‖ ^ 2 +
          ‖v - fderiv ℝ (N.guide j (f j)).curve (s, t) (1, 0)‖ ^ 2) := by
  have hℓδ : 4 * ℓ ≤ min δ ℓ₁ := N.le_of_collar_subset hμ hd hη (by linarith) (hD j)
  have h1 := hℓδ.trans (min_le_left _ _)
  have h2 := hℓδ.trans (min_le_right _ _)
  obtain ⟨hξ1, hξ2⟩ := hξ j s t ht
  obtain ⟨hm1, hm2⟩ := hm j t ht
  have ht0 : t ∈ Ioo (-ℓ') 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm0 : 0 < m j t / (2 * K) := by
    rw [hb.factor_eq j t ht0.2.le]
    have : 0 < 4 * μ - t := by linarith [ht0.2]
    positivity
  have hp : |m j t / (2 * K)| ≤ M₀ := by rwa [abs_of_pos hm0]
  have hσ : zeroSign j = 1 ∨ zeroSign j = -1 := by cases j <;> simp [zeroSign]
  rcases lt_or_ge |z.im| (η * N.height j 0) with h3 | h3
  · have hht : collarHeight μ (N.height j) t = N.height j 0 := collarHeight_of_nonpos hμ ht0.2.le
    have hD1 : μ < N.delay j := by nlinarith [N.lt_delay j]
    have hD2 {y : ℂ} (hy : |y.im| < η * N.height j 0) : |y.im| < δ := by
      have h4 := (hD j (a := (y, t)) ⟨⟨by linarith [ht0.1], by linarith [ht0.2]⟩, by rwa [hht]⟩).2
      exact h4.trans_le (mul_exp_max_le (by linarith) hμ t)
    have h4 := N.eventually_pageLine_eq j (p := (z, t)) (hD2 h3)
      ⟨by dsimp only; linarith [ht0.1], by dsimp only; linarith [ht0.2]⟩
    have h5 := hJ.line j s (z, t)
      ⟨⟨by dsimp only; linarith [ht0.1], by dsimp only; linarith [ht0.2]⟩, by rwa [hht]⟩
      (by dsimp only; linarith [ht0.2])
    obtain ⟨h6, h7⟩ := relativeForm_eq (B₀ := B₀) (K := K) (η := η) (m := m) hP N hμ (hf j) (s := s)
      (t := t) ⟨by linarith [ht0.1], ht0.2.le⟩ ((hD2 (by
        linarith [abs_nonneg ((N.guide j (f j)).curve (s, t)).im, hηρ j])).trans_le hδ₀) z
    let D (n : ℂ × ℝ → M) : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (z, t)
    have h8 : D (N.pageLine j) = D (N.line j) := h4.mfderiv_eq
    have h9 : φ' s (N.pageLine j (z, t)) +
        α s (N.pageLine j (z, t)) (fun _ => D (N.pageLine j) (v, 0)) =
          (N.relativeForm B₀ η K (m j) j (f j) (s, z, t)).2 +
            (((N.relativeForm B₀ η K (m j) j (f j) (s, z, t)).1.1 - z.im) * v.re +
              (N.relativeForm B₀ η K (m j) j (f j) (s, z, t)).1.2 * 0) := by
      rw [h4.self_of_nhds, h8]
      exact congrArg₂ (· + ·) h5.1 (h5.2 (v, 0))
    refine (congrArg abs h9).trans_le ?_
    rw [h7, h6, mul_zero, add_zero]
    exact abs_near_le hσ hρ (by linarith [hηρ j]) hξ1 hξ2 hp hm2
  · obtain ⟨h4, -⟩ := hb.pageLine_mem hμ (by linarith) (j := j) hz ht0
    obtain ⟨h6, h7, -, -⟩ := hJ.still s _ h4 (hb.line_ne_pageLine hμ hd hℓ hεℓ hD hℓδ hF hηκ hz ht0
      h3)
    have ht1 : t ∈ Icc (-ℓ₁) (μ / 64) := ⟨by linarith [ht0.1], by linarith [ht0.2]⟩
    have h8 : h (N.pageLine j (z, t)) = _ := hb.function_page j z hz t ht1
    have h9 : β (N.pageLine j (z, t)) (fun _ => N.pageVector j (z, t) (v, 0)) = _ :=
      hb.form_pageLine hδ₁ hP (p := (z, t)) hz ht1 (v, 0)
    have h10 := abs_far_le (z := z) (v := v) (p := zeroSign j * (m j t / (2 * K))) (e := e z.im) w
      hρ ((hηρ j).trans h3) hξ1 hξ2 (by rcases hσ with h | h <;> simpa [h] using hp)
      (by rw [abs_of_nonneg (hb.sq_le_mul_square hκ hz).1]; exact he _ hz)
    rw [h6, h7, h8, h9]
    convert h10 using 3
    ring

end AlignedField

end SeibergWitten.HeegaardPlug
