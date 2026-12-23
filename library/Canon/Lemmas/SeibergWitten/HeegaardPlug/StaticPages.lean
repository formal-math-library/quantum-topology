/-
The functions of static fields near the edges of the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedPositive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLines

/-!
# Static fields in the pages

Behind the pages there are fields that follow the edges of a disc. If the edges are points, then the
fields do not move. In the pages, near the curves of the diagram, their functions grow with the
distance from the curves, up to the distance from the points.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsJoinedForm.le_mul_function`: the growth of these
  functions.
-/

open Complex HeegaardFloer Manifold Set Topology
open SeibergWitten.MovingPath
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {r δ₁ ℓ₁ κ K C : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ}
  {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {η ℓ ℓ' δ₀ B₀ M₀ : ℝ}
  {x' : Fin g ⊕ Fin g → ℝ} {φ' : ℝ → M → ℝ}
  {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **In the pages**, near the edges, the functions of static fields grow with the distance from the
curves, up to the distance from the points of the generator. -/
theorem IsJoinedForm.le_mul_function
    (hJ : N.IsJoinedForm (N.back r ℓ' φ) B₀ η ℓ K m h β (fun j _ => x' j) φ' α) (hδ₁ : δ₁ ≤ δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hμ : 0 < μ) (hK : 0 < K) (hη : 0 < η)
    (hℓ' : 0 < ℓ') (hℓ : ℓ' < ℓ) (hεℓ : ε + 2 * ℓ < 1 / 2)
    (hD : ∀ j, N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A) (hd : 0 < d)
    (hηκ : ∀ j, (η * N.height j 0) ^ 2 ≤ κ)
    (hM : ∀ j, ∀ t ∈ Ioo (-ℓ') 0, |collarWeight B₀ μ d (N.delay j) (N.height j) t| ≤ M₀)
    (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Ioo (-ℓ') 0) (z : ℂ) (hz : |z.im| < δ₁) :
    m j t / (2 * K) * e z.im - 20 * M₀ / w ^ 2 * ‖z - x' j‖ ^ 2 ≤
      zeroSign j * φ' s (N.pageLine j (z, t)) := by
  have hℓδ : 4 * ℓ ≤ min δ ℓ₁ := N.le_of_collar_subset hμ hd hη (by linarith) (hD j)
  have h1 := hℓδ.trans (min_le_left _ _)
  have h2 := hℓδ.trans (min_le_right _ _)
  have hm0 : 0 < m j t / (2 * K) := by
    rw [hb.factor_eq j t ht.2.le]
    have : 0 < 4 * μ - t := by linarith [ht.2]
    positivity
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have hM1 := hM j t ht
  have hM0 := (abs_nonneg _).trans hM1
  rcases lt_or_ge |z.im| (η * N.height j 0) with h3 | h3
  · have hht : collarHeight μ (N.height j) t = N.height j 0 := collarHeight_of_nonpos hμ ht.2.le
    have hD1 : μ < N.delay j := by nlinarith [N.lt_delay j]
    have hD2 : |z.im| < δ := by
      have h4 := (hD j (a := (z, t)) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by rwa [hht]⟩).2
      exact h4.trans_le (mul_exp_max_le (by linarith) hμ t)
    have h4 := (N.eventually_pageLine_eq j (p := (z, t)) hD2
      ⟨by dsimp only; linarith [ht.1], by dsimp only; linarith [ht.2]⟩).self_of_nhds
    have h5 := (hJ.line j s (z, t)
      ⟨⟨by dsimp only; linarith [ht.1], by dsimp only; linarith [ht.2]⟩, by rwa [hht]⟩
      (by dsimp only; linarith [ht.2])).1
    have hc : (N.guide j fun _ => (x' j : ℂ)).curve =ᶠ[𝓝 (s, t)] fun _ => (x' j : ℂ) := by
      filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds
        (show (s, t).2 ∈ Iio 0 from ht.2)] with q hq
      exact N.curve_guide hμ j _ q.1 (le_of_lt (lt_trans hq (by positivity)))
    have hc0 := hc.self_of_nhds
    obtain ⟨-, h7⟩ := relativeForm_eq (f := fun j _ => (x' j : ℂ)) (κ₀ := 0) (ℓ₀ := μ + ℓ')
      (C₀ := fun _ => |x' j|) (B₀ := B₀) (K := K) (η := η) (m := m) hP N hμ
      (isEdge_const le_rfl fun _ => abs_nonneg _) (s := s) ⟨by linarith [ht.1], ht.2.le⟩ (by
        rw [hc0, ofReal_im, abs_zero]
        exact ((abs_nonneg _).trans_lt hz).trans_le hδ₁) z
    rw [h4, h5, h7, hc0, hc.fderiv_eq, fderiv_const_apply]
    set χ := Real.smoothTransition (2 - (z.im / (η * N.height j 0 / 2)) ^ 2)
    set q := collarWeight B₀ μ d (N.delay j) (N.height j) t
    have h8 : q * χ * (1 - Real.cos (2 * π * (z - x' j).re / w)) ≤
        20 * M₀ / w ^ 2 * ‖z - x' j‖ ^ 2 := by
      have h8 := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (z - x' j).re / w)
      have h9 : (z - x' j).re ^ 2 ≤ ‖z - x' j‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) 2
      have h10 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      have h11 : 1 - Real.cos (2 * π * (z - x' j).re / w) ≤ 20 / w ^ 2 * ‖z - x' j‖ ^ 2 := by
        have h12 : (2 * π * (z - x' j).re / w) ^ 2 / 2 =
            π ^ 2 * (z - x' j).re ^ 2 * (2 / w ^ 2) := by ring
        have h13 := mul_le_mul_of_nonneg_right (mul_le_mul h10 h9 (sq_nonneg _) (by norm_num))
          (by positivity : 0 ≤ 2 / w ^ 2)
        linear_combination h8 + h12 + h13
      have h12 : q * χ ≤ M₀ := (mul_le_mul (abs_le.1 hM1).2 (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) hM0).trans_eq (mul_one _)
      linear_combination mul_le_mul h12 h11 (sub_nonneg.2 (Real.cos_le_one _)) hM0
    have h9 := mul_le_mul_of_nonneg_left (hb.square_le z.im) hm0.le
    have h10 : zeroSign j * (χ * (z - x' j).im * ((0 : ℝ × ℝ →L[ℝ] ℂ) (1, 0)).re + zeroSign j *
        (m j t / (2 * K) * (z.im - χ * (x' j : ℂ).im) ^ 2 -
          q * χ * (1 - Real.cos (2 * π * (z - x' j).re / w)))) =
        zeroSign j * zeroSign j * (m j t / (2 * K) * z.im ^ 2 -
          q * χ * (1 - Real.cos (2 * π * (z - x' j).re / w))) := by
      rw [ofReal_im, mul_zero, sub_zero, zero_apply, zero_re]
      ring
    rw [h10, hσ, one_mul]
    linarith
  · obtain ⟨h4, -⟩ := hb.pageLine_mem hμ (by linarith) (j := j) hz ht
    obtain ⟨h6, -⟩ := hJ.still s _ h4 (hb.line_ne_pageLine hμ hd hℓ hεℓ hD hℓδ hF hηκ hz ht h3)
    have h8 : h (N.pageLine j (z, t)) = _ :=
      hb.function_page j z hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [h6, h8]
    have h9 : 0 ≤ 20 * M₀ / w ^ 2 * ‖z - x' j‖ ^ 2 := by positivity
    have h10 : zeroSign j * (-(-zeroSign j * m j t * e z.im) / (2 * K)) =
        zeroSign j * zeroSign j * (m j t / (2 * K) * e z.im) := by ring
    rw [h10, hσ, one_mul]
    linarith

end SeibergWitten.HeegaardPlug.AlignedField
