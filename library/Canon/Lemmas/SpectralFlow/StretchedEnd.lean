/-
A stretched family that ends in a kernel of second order.
-/
import Canon.Lemmas.SpectralFlow.EndCrossing
import Canon.Lemmas.SpectralFlow.SimilarFamily

/-!
# The end of a stretched segment

Let `P + t • K` be orthogonal to `H` on every vector and let the common kernel of the two at
`t ∈ [0, 1]` lie in `F ⊔ G`, where `K` exchanges `F` and `G` and `R` kills `F` and is definite
on `G`. Then for small `ε` the segment of `ε⁻¹ • (P + t • K) + H + ε • R` to `t = 0` has as flow
the dimension of `F` if `R` is positive on `G`, and none if it is negative.

## Main results

* `SpectralFlow.IsStretchedEnd.exists_pos_flow`: the flow.
-/

open Module Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The hypotheses of the end of a stretched segment, with the sign `σ` of the correction. -/
structure IsStretchedEnd (P H R K : End ℝ S) (F G : Submodule ℝ S) (σ : ℝ) : Prop where
  /-- The two spaces are orthogonal. -/
  isOrtho : F ⟂ G
  /-- The two spaces have the same dimension. -/
  finrank_eq : finrank ℝ G = finrank ℝ F
  /-- The two large parts vanish on the spaces. -/
  apply_eq_zero : ∀ v ∈ F ⊔ G, P v = 0 ∧ H v = 0
  /-- The correction is symmetric. -/
  isSymmetric : R.IsSymmetric
  /-- The correction kills the kernel. -/
  apply_kernel : ∀ f ∈ F, R f = 0
  /-- The correction is bounded. -/
  exists_bound : ∃ C, ∀ v, ‖R v‖ ≤ C * ‖v‖
  /-- The correction has the sign `σ` on the second space. -/
  sign : ∃ r, 0 < r ∧ ∀ v ∈ G, r * ‖v‖ ^ 2 ≤ σ * ⟪R v, v⟫
  /-- The direction maps the kernel to the second space. -/
  apply_mem_right : ∀ f ∈ F, K f ∈ G
  /-- The direction maps the second space to the kernel. -/
  apply_mem_left : ∀ v ∈ G, K v ∈ F
  /-- The direction is injective on the kernel. -/
  injective : ∀ f ∈ F, K f = 0 → f = 0
  /-- The direction is bounded. -/
  exists_bound_direction : ∃ C, ∀ v, ‖K v‖ ≤ C * ‖v‖
  /-- The operators without correction are regular. -/
  regular : ∀ t ∈ Icc (0 : ℝ) 1, RegularOperator (P + H + t • K)
  /-- The two large parts are orthogonal. -/
  orthogonal : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ⟪P v + t • K v, H v⟫ = 0
  /-- Common kernels lie in the two spaces. -/
  kernel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, P v + t • K v = 0 → H v = 0 → v ∈ F ⊔ G

variable {P H R K : End ℝ S} {F G : Submodule ℝ S} {σ : ℝ}

/-- **The flow at the end of a stretched segment.** -/
theorem IsStretchedEnd.exists_pos_flow [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : IsStretchedEnd P H R K F G σ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ {X V : Type*} [AddCommGroup X] [Module ℝ X]
      [AddCommGroup V] [Module ℝ V] (Λ : AffineFamily X S V) (x w : X),
      (∀ t : ℝ, Λ.model (x + t • w) = ε⁻¹ • (P + t • K) + H + ε • R) →
        Λ.flow (x + w) x = if σ = 1 then (finrank ℝ F : ℤ) else 0 := by
  obtain ⟨C₀, hC₀⟩ := h.exists_bound
  obtain ⟨K₀, hK₀⟩ := h.exists_bound_direction
  obtain ⟨r, hr, hsign⟩ := h.sign
  obtain ⟨m, hm, hgap⟩ := exists_pos_le_norm_add_smul (U := F ⊔ G) h.regular hK₀
    fun t ht v hv => by
      have h1 : P v + t • K v = -H v := by
        rw [eq_neg_iff_add_eq_zero, ← hv, LinearMap.add_apply]
        abel
      have h2 : H v = 0 := by
        have := h.orthogonal t ht v
        rwa [h1, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at this
      exact h.kernel t ht v (by rw [h1, h2, neg_zero]) h2
  have hC1 : (0 : ℝ) < |C₀| + 1 := by positivity
  refine ⟨min 1 (min (m / (19 * (|C₀| + 1))) (r * m / (3 * (|C₀| + 1) ^ 2))),
    lt_min one_pos (lt_min (by positivity) (by positivity)), ?_⟩
  intro ε hε X V _ _ _ _ Λ x w hmodel
  have hε1 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
  have hεm : ε * (19 * (|C₀| + 1)) ≤ m :=
    (le_div_iff₀ (by positivity)).mp (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεr : ε * (3 * (|C₀| + 1) ^ 2) ≤ r * m :=
    (le_div_iff₀ (by positivity)).mp (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hx : Λ.model x = ε⁻¹ • P + H + ε • R := by simpa using hmodel 0
  have hlin : Λ.model.linear w = ε⁻¹ • K := by
    have h1 := Λ.model.map_vadd x w
    have h2 := hmodel 1
    rw [one_smul] at h2
    rw [vadd_eq_add, vadd_eq_add, add_comm w x, h2, hx] at h1
    linear_combination (norm := module) -h1
  have hcross : Λ.IsEndCrossing x w (ε • R) F G (ε * (|C₀| + 1)) m :=
    { isOrtho := h.isOrtho
      finrank_eq := h.finrank_eq
      apply_eq := fun v hv => by simp [hx, h.apply_eq_zero v hv]
      isSymmetric := h.isSymmetric.smul rfl
      apply_kernel := fun f hf => by simp [h.apply_kernel f hf]
      pos := mul_pos hε.1 hC1
      norm_le := fun v => by
        rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hε.1.le, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((hC₀ v).trans ?_) hε.1.le
        exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₀]) (norm_nonneg v)
      small := by nlinarith [hε.1]
      linear_mem_right := fun f hf => by
        rw [hlin]
        exact Submodule.smul_mem _ _ (h.apply_mem_right f hf)
      linear_mem_left := fun v hv => by
        rw [hlin]
        exact Submodule.smul_mem _ _ (h.apply_mem_left v hv)
      linear_injective := fun f hf h0 => by
        rw [hlin, LinearMap.smul_apply, smul_eq_zero] at h0
        exact h.injective f hf (h0.resolve_left (inv_ne_zero hε.1.ne'))
      gap := fun t ht v hv => by
        have e : Λ.model x v - (ε • R) v + t • Λ.model.linear w v =
            ε⁻¹ • (P v + t • K v) + H v := by
          simp only [hx, hlin, LinearMap.add_apply, LinearMap.smul_apply]
          module
        have e' : (P + H) v + t • K v = (P v + t • K v) + H v := by
          simp only [LinearMap.add_apply]
          abel
        rw [e]
        refine (hgap t ht v hv).trans ?_
        rw [e']
        refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
        have ho := h.orthogonal t ht v
        set a := P v + t • K v
        rw [norm_add_sq_real a, norm_add_sq_real (ε⁻¹ • a), ho, real_inner_smul_left, ho, norm_smul,
          mul_pow]
        have h1 : 1 ≤ ‖ε⁻¹‖ ^ 2 := one_le_pow₀ <| by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le)]
          exact one_le_inv₀ hε.1 |>.mpr hε1
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a‖)] }
  have hsmall : 2 * (ε * (|C₀| + 1)) ^ 2 < ε * r * m := by
    nlinarith [mul_le_mul_of_nonneg_left hεr hε.1.le, pow_pos (mul_pos hε.1 hC1) 2]
  rcases hσ with rfl | rfl
  · rw [if_pos rfl]
    refine hcross.flow_end_of_pos (mul_pos hε.1 hr) hsmall fun v hv => ?_
    rw [LinearMap.smul_apply, real_inner_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hsign v hv]) hε.1.le
  · rw [if_neg (by norm_num)]
    refine hcross.flow_end_of_neg (mul_pos hε.1 hr) hsmall fun v hv => ?_
    rw [LinearMap.smul_apply, real_inner_smul_left, mul_assoc, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [hsign v hv]) hε.1.le

end SpectralFlow

end
