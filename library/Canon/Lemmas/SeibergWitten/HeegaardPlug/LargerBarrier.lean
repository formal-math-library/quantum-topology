/-
Barriers with larger constants.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteepFactor

/-!
# Barriers with larger constants

The constant that bounds the derivatives of a barrier across the field may be made larger. So the
factor of the barrier, divided by this constant, grows as slowly as we need, compared with the size
of the handles.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsBarrier.const_mul`: a larger constant.
* `SeibergWitten.HeegaardPlug.exists_isSteepAt_of_pos`: the growth of the factor.
-/

open Complex Set Topology
open SeibergWitten.MovingPath
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Weaker conditions on the growth. -/
theorem IsSteepAt.mono {C₀ C₁ C₂ C₃ η μ t : ℝ} {ν : ℂ × ℝ → ℂ} {h p : ℝ → ℝ}
    (hp : IsSteepAt C₀ C₁ η μ ν h p t) (h₀ : C₀ ≤ C₂) (h₁ : C₃ ≤ C₁) :
    IsSteepAt C₂ C₃ η μ ν h p t :=
  ⟨hp.differentiableAt, h₁.trans hp.le_deriv, hp.mul_sq_le, fun ht => h₁.trans (hp.le_mul ht),
    fun ht => (hp.mul_le ht).trans h₀⟩

/-- The growth of a fraction of the function. -/
theorem IsSteepAt.div_const {C₀ C₁ η μ t k : ℝ} {ν : ℂ × ℝ → ℂ} {h p : ℝ → ℝ}
    (hp : IsSteepAt C₀ C₁ η μ ν h p t) (hC : 0 ≤ C₁) (hk : 1 ≤ k) :
    IsSteepAt (C₀ / k) (C₁ / k) η μ ν h (fun t => p t / k) t := by
  have hk0 : 0 < k := one_pos.trans_le hk
  have h1 : deriv (fun t => p t / k) t = deriv p t / k := deriv_div_const k
  refine ⟨hp.differentiableAt.div_const k, ?_, fun z hz => ?_, fun ht => ?_, fun ht => ?_⟩
  · rw [h1]
    exact div_le_div_of_nonneg_right hp.le_deriv hk0.le
  · rw [h1, div_pow, ← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (hp.mul_sq_le z hz) (sq_nonneg k)).trans ?_
    exact div_le_div_of_nonneg_left (hC.trans hp.le_deriv) hk0 (le_self_pow₀ hk two_ne_zero)
  · rw [h1, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hp.le_mul ht) hk0.le
  · rw [h1, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hp.mul_le ht) hk0.le

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- **A barrier with a larger constant.** -/
theorem AlignedField.IsBarrier.const_mul {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    {A : Set M} {d ε δ μ B : ℝ} {H : Handle w d} {N : AlignedField F A H P ν ε δ μ B}
    {r δ₀ δ₁ ℓ κ K C k : ℝ} {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ}
    {m : Fin g ⊕ Fin g → ℝ → ℝ} {f : M → ℝ} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hN : N.IsBarrier r δ₀ ℓ φ κ K C e m f α) (hν : ∀ j, IsSqueeze w δ₁ (P j) (ν j)) (hδ : δ ≤ δ₁)
    (hμ : 0 < μ) (hK : 0 < K) (hk : 1 ≤ k) : N.IsBarrier r δ₀ ℓ φ κ (k * K) (C / k) e m f α := by
  have hk0 : 0 < k := one_pos.trans_le hk
  refine { hN with
    turn_mul_le := fun j p hp => ?_
    le_turn_mul := fun j p hp => ?_
    sq_mul_turn_mul_le := fun j p hp => ?_
    isPositiveAt := fun x hx => ?_ }
  · have h1 := hN.turn_mul_le j p hp
    have h2 : 0 ≤ (N.turn j p).im := by
      change 0 ≤ (if p.2 < μ then ν j (p.1, p.2 / μ) else N.height j p.2 * I).im
      split_ifs
      · refine ((hν j).im_pos p.1 _ (hp.2.trans_le (le_trans ?_ hδ))).le
        have h3 : Real.exp (-2 * max p.2 0 / μ) ≤ 1 := Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (by linarith [le_max_right p.2 0]) hμ.le)
        have h4 := pos_of_mul_pos_left ((abs_nonneg _).trans_lt hp.2) (Real.exp_pos _).le
        exact mul_le_of_le_one_right h4.le h3
      · rw [im_ofReal_mul, I_im, mul_one]
        exact mul_nonneg (sq_nonneg μ) (sq_nonneg _)
    refine h1.trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (le_trans (by positivity) h1) hk
  · rw [← mul_assoc, div_mul_cancel₀ _ hk0.ne']
    exact hN.le_turn_mul j p hp
  · exact (hN.sq_mul_turn_mul_le j p hp).trans (le_mul_of_one_le_left hK.le hk)
  · have h1 := (isPositiveAt_smul_iff hK).1 (hN.isPositiveAt x hx)
    rw [isPositiveAt_smul_iff (mul_pos hk0 hK)]
    have h2 : (N.gradient f x ⬝ᵥ N.field x) ^ 2 ≤
        (N.gradient f x ⬝ᵥ N.gradient f x) * (N.field x ⬝ᵥ N.field x) := by
      simpa [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N.gradient f x) (N.field x)
    refine h1.trans ((le_mul_of_one_le_left ((sub_nonneg.2 h2).trans h1) hk).trans (le_of_eq ?_))
    ring

/-- **The factor of a barrier** grows as slowly as we need, for a larger constant. -/
theorem exists_isSteepAt_of_pos {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hν : ∀ j, IsSqueeze w δ₀ (P j) (ν j))
    {C₀ : ℝ} (hC₀ : 0 < C₀) : ∃ C₂ k₁ : ℝ, 0 < C₂ ∧ 1 ≤ k₁ ∧ ∀ d, ∀ H : Handle w d, ∀ k > 0,
      ∀ C₁ > 0, ∃ ℓ₁ > 0, ∀ᶠ μ in 𝓝[>] 0, ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L)
        (A : Set M) (ε δ B : ℝ), 0 < δ → ∀ (N : AlignedField F A H P ν ε δ μ B) (r δ₁ ℓ κ : ℝ)
        (φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M) (e : ℝ → ℝ)
        (m : Fin g ⊕ Fin g → ℝ → ℝ) (h : M → ℝ)
        (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      N.IsBarrier r δ₁ ℓ φ κ (k * μ) (C₂ * C₁) e m h β →
        ∀ η j, ∀ t ∈ Ioo (-min ℓ ℓ₁) (N.delay j - μ),
          (∀ z : ℂ, |z.im| ≤ η * collarHeight μ (N.height j) t →
            (z, t) ∈ lineDomain δ μ (-ℓ) (N.delay j - μ)) →
          IsSteepAt C₀ C₁ η μ (N.turn j) (N.height j)
            (fun t => m j t / (2 * (k₁ * (k * μ)))) t := by
  obtain ⟨C₃, C₂, hC₂, h⟩ := exists_isSteepAt (M := M) (o := o) (ι := ι) (a := a) (b := b) (c := c)
    (T := T) (L := L) hδ₀ hν
  have hk₁ : 1 ≤ max 1 (C₃ / C₀) := le_max_left _ _
  have hk₁' : C₃ / max 1 (C₃ / C₀) ≤ C₀ := by
    rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hC₀]
    exact le_max_right _ _
  generalize max 1 (C₃ / C₀) = k₁ at hk₁ hk₁'
  have hk₀ : 0 < k₁ := one_pos.trans_le hk₁
  refine ⟨C₂ * k₁, k₁, by positivity, hk₁, fun d H k hk C₁ hC₁ => ?_⟩
  obtain ⟨ℓ₁, hℓ₁, h⟩ := h d H k hk (k₁ * C₁) (by positivity)
  refine ⟨ℓ₁, hℓ₁, ?_⟩
  filter_upwards [h] with μ h thin F A ε δ B hδ N r δ₁ ℓ κ φ e m f β hN η j t ht hη
  rw [mul_assoc] at hN
  have h1 := (h thin F A ε δ B hδ N r δ₁ ℓ κ φ e m f β hN η j t ht hη).div_const (by positivity) hk₁
  rw [mul_div_cancel_left₀ _ hk₀.ne'] at h1
  have h2 : (fun t => m j t / (2 * (k * μ)) / k₁) = fun t => m j t / (2 * (k₁ * (k * μ))) := by
    funext t
    rw [div_div]
    congr 1
    ring
  rw [h2] at h1
  exact h1.mono hk₁' le_rfl

end SeibergWitten.HeegaardPlug
