/-
The Kähler metric of a potential.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FibreField
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic

/-!
# The Kähler metric of a potential

The form `ω = -ddᶜΦ` of a Kähler potential has the metric `ω(v, i w)`.  For a linear map that is
onto, each vector has a preimage that is orthogonal to the kernel, which depends continuously on the
map and on the form.

## Main definitions and results

* `KahlerPotential.metric`: the metric.
* `KahlerPotential.exists_orthogonalLift`: the orthogonal preimages.
* `KahlerPotential.IsKahlerPotential.exists_norm_sq_le`: near a point the metric is comparable with
  that of the vector space.
-/

open Function Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ}

/-- The Kähler metric of the potential `Φ`: the product `ω(v, i w)` for the form `ω = -ddᶜΦ`. -/
def metric (Φ : E → ℝ) (y v w : E) : ℝ :=
  kahlerForm Φ y v (Complex.I • w)

/-- The metric of the flat potential is the real part of the Hermitian product. -/
theorem metric_flat : metric (fun y : E => ‖y‖ ^ 2 / 4) = fun _ v w => (⟪v, w⟫_ℂ).re :=
  funext fun y => funext fun v => funext fun w => by
    rw [metric, kahlerForm_flat, EmbeddedKahler.symplecticForm, inner_smul_right]
    simp

theorem metric_add_right (hΦ : ContDiff ℝ 2 Φ) (y v w w' : E) :
    metric Φ y v (w + w') = metric Φ y v w + metric Φ y v w' := by
  simp only [metric, kahlerForm_eq hΦ, smul_add, map_add, add_apply]
  ring

theorem metric_zero_left (Φ : E → ℝ) (y w : E) : metric Φ y 0 w = 0 := by
  simp [metric, kahlerForm, liouvilleForm]

/-- The form in terms of the metric. -/
theorem kahlerForm_eq_neg_metric (hΦ : ContDiff ℝ 2 Φ) (y v w : E) :
    kahlerForm Φ y v w = -metric Φ y v (Complex.I • w) := by
  rw [metric, smul_smul, Complex.I_mul_I, neg_one_smul, kahlerForm_eq hΦ, kahlerForm_eq hΦ]
  simp only [smul_neg, map_neg, neg_apply]
  ring

theorem metric_smul_right (hΦ : ContDiff ℝ 2 Φ) (r : ℝ) (y v w : E) :
    metric Φ y v (r • w) = r * metric Φ y v w := by
  simp only [metric, kahlerForm_eq hΦ, smul_comm _ r, map_smul, smul_apply, smul_eq_mul]
  ring

/-- A vector is orthogonal to its multiple by `i`. -/
theorem metric_smul_self (hΦ : ContDiff ℝ 2 Φ) (y v : E) (z : ℂ) :
    metric Φ y v (z • v) = z.re * metric Φ y v v := by
  have h1 : z • v = z.re • v + z.im • Complex.I • v := by
    conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : metric Φ y v (Complex.I • v) = 0 := by
    rw [metric, smul_smul, Complex.I_mul_I, ← neg_eq_zero, ← kahlerForm_swap, kahlerForm_eq hΦ]
    simp
  rw [h1, metric_add_right hΦ, metric_smul_right hΦ, metric_smul_right hΦ, h2, mul_zero, add_zero]

variable [FiniteDimensional ℂ E]

/-- The form of a potential is a continuous family of bilinear forms. -/
theorem exists_continuous_kahlerForm (hΦ : ContDiff ℝ 2 Φ) :
    ∃ Ω : E → E →L[ℝ] E →L[ℝ] ℝ, Continuous Ω ∧ ∀ y v w, Ω y v w = kahlerForm Φ y v w := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let J : E →L[ℝ] E := (Complex.I • (1 : E →L[ℂ] E)).restrictScalars ℝ
  let D : E → E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ Φ)
  have hD : Continuous D := (hΦ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)
  let Ω : E → E →L[ℝ] E →L[ℝ] ℝ := fun y => (D y).flip.comp J - (D y).bilinearComp (.id ℝ E) J
  have h : ∀ y v w, Ω y v w = kahlerForm Φ y v w := fun y v w => by
    rw [kahlerForm_eq hΦ]
    rfl
  refine ⟨Ω, continuous_clm_apply.2 fun v => continuous_clm_apply.2 fun w => ?_, h⟩
  simp only [h, kahlerForm_eq hΦ]
  exact ((hD.clm_apply continuous_const).clm_apply continuous_const).sub
    ((hD.clm_apply continuous_const).clm_apply continuous_const)

/-- **Orthogonal preimages.**  For a linear map that is onto and a form that is positive on complex
lines, a vector has a preimage that pairs with the kernel to zero, and it depends continuously on
the map and the form. -/
theorem exists_orthogonalLift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (w : W) :
    ∃ R : (E →L[ℂ] W) × (E →L[ℝ] E →L[ℝ] ℝ) → E, ∀ (A : E →L[ℂ] W)
      (B : E →L[ℝ] E →L[ℝ] ℝ), Surjective A → (∀ v ≠ 0, 0 < B v (Complex.I • v)) →
        ContinuousAt R (A, B) ∧ A (R (A, B)) = w ∧ ∀ v, A v = 0 → B (R (A, B)) v = 0 := by
  obtain ⟨R, hR⟩ := SeidelSmith.exists_horizontalLift (E := E) (W := W)
  obtain ⟨U, X, hU, hKU, hX, hUX⟩ := SeidelSmith.exists_fibreField
    (Q := (E →L[ℂ] W) × (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (A := fun q => q.1)
    (Ω := fun q => q.2.1) (ℓ := fun q => q.2.2)
    (K := {q | Surjective q.1 ∧ ∀ v ≠ 0, 0 < q.2.1 v (Complex.I • v)}) contDiff_fst
    (contDiff_fst.comp contDiff_snd) (contDiff_snd.comp contDiff_snd) (fun q hq => hq.1)
    fun q hq v _ hv => hq.2 v hv
  refine ⟨fun p => R p.1 w - X (p.1, p.2, p.2 (R p.1 w)), fun A B hA hB => ?_⟩
  have hq : (A, B, B (R A w)) ∈ U := hKU ⟨hA, hB⟩
  have h1 : ContinuousAt (fun p : (E →L[ℂ] W) × (E →L[ℝ] E →L[ℝ] ℝ) => R p.1 w) (A, B) :=
    ((hR A hA).1.continuousAt.comp (x := (A, B)) continuousAt_fst).clm_apply continuousAt_const
  refine ⟨h1.sub ?_, ?_, fun v hv => ?_⟩
  · exact ContinuousAt.comp (x := (A, B)) (g := X) (hX.continuousOn.continuousAt (hU.mem_nhds hq))
      (continuousAt_fst.prodMk (continuousAt_snd.prodMk (continuousAt_snd.clm_apply h1)))
  · rw [map_sub, (hR A hA).2.1, (hUX _ hq).1, sub_zero]
  · rw [map_sub, sub_apply, (hUX _ hq).2 v hv, sub_self]

/-- Near a point the metric of a Kähler potential is comparable with that of the vector space. -/
theorem IsKahlerPotential.exists_norm_sq_le (hΦ : IsKahlerPotential Φ) (k : E) :
    ∃ C > 0, ∀ᶠ y in 𝓝 k, ∀ v, ‖v‖ ^ 2 ≤ C * metric Φ y v v := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := FiniteDimensional.proper_real E
  obtain ⟨Ω, hΩ, hΩΦ⟩ := exists_continuous_kahlerForm (contDiff_infty.1 hΦ.contDiff 2)
  have hc : Continuous fun q : E × E => Ω q.1 q.2 (Complex.I • q.2) :=
    ((hΩ.comp continuous_fst).clm_apply continuous_snd).clm_apply (continuous_snd.const_smul _)
  obtain ⟨c, hc0, hck⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    (hc.comp (Continuous.prodMk_right k)).continuousOn (a := 0) fun v hv =>
      (hΦ.pos k v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)).trans_eq (hΩΦ k v _).symm
  refine ⟨(c / 2)⁻¹, by positivity, ?_⟩
  filter_upwards [(isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually (x₀ := k)
    (P := fun y v => c / 2 < Ω y v (Complex.I • v)) fun v hv => (hc.tendsto (k, v)).eventually
      (lt_mem_nhds ((half_lt_self hc0).trans_le (hck v hv)))] with y hy v
  rw [← div_eq_inv_mul, le_div_iff₀ (half_pos hc0), metric, ← hΩΦ]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h1 := (hy (‖v‖⁻¹ • v) (by simp [norm_smul, norm_ne_zero_iff.2 hv])).le
  rw [smul_comm Complex.I] at h1
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [← mul_assoc, ← mul_inv, ← sq, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  linarith

end KahlerPotential
