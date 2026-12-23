/-
Existence, uniqueness and holomorphic dependence of solutions on the plane.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Orientation
import Canon.Lemmas.MeasurableRiemannMapping.ParameterFamily
import Canon.Lemmas.MeasurableRiemannMapping.ParameterSolution
import Canon.Lemmas.MeasurableRiemannMapping.Smoothing
import Canon.Lemmas.MeasurableRiemannMapping.Sphere
import Canon.Lemmas.MeasurableRiemannMapping.StatementBridge
import Canon.Lemmas.MeasurableRiemannMapping.Limit
import Canon.Lemmas.MeasurableRiemannMapping.Uniqueness

/-!
# Solutions of the Beltrami equation on the plane

The normalised maps of the smoothed coefficients have subsequences converging, with their
inverses, to homeomorphic solutions, and every such limit is the only normalised solution.  So
the maps themselves converge, and the holomorphic dependence passes to the limit.

## Main statements

* `MeasurableRiemann.existsUnique_solution`: existence and uniqueness on the sphere.
* `MeasurableRiemann.exists_differentiableOn_solution`: holomorphic dependence.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

/-- A weak solution stays one when the coefficient changes on a null set. -/
theorem isBeltramiSolution_congr_ae {μ ν f : ℂ → ℂ} (h : μ =ᵐ[volume] ν)
    (hf : IsBeltramiSolution μ f) : IsBeltramiSolution ν f := by
  obtain ⟨fx, fy, hx, hy, hm, heq⟩ := hf
  exact ⟨fx, fy, hx, hy, hm, (heq.and h).mono fun z hz => hz.2 ▸ hz.1⟩

variable {v : Lp ℂ ⊤ (volume : Measure ℂ)} {e : ℕ → ℂ ≃ₜ ℂ}

/-- Along any indices tending to infinity the maps of the smoothed coefficients have a
subsequence converging to a normalised solution, which is the only one. -/
theorem exists_subseq_solution (hv : ‖v‖ < 1)
    (he : ∀ n, IsNormalised ‖v‖ (e n) ∧ ContDiff ℝ (⊤ : ℕ∞) (e n) ∧
      ∀ z, wirtingerBar (e n) z = mollifyCutoff n (v : ℂ → ℂ) z * wirtinger (e n) z)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ (F : ℂ ≃ₜ ℂ) (φ : ℕ → ℕ), F 0 = 0 ∧ F 1 = 1 ∧ (∀ x, IsOrientationPreservingAt F x) ∧
      IsBeltramiSolution (v : ℂ → ℂ) F ∧
      (∀ G : ℂ ≃ₜ ℂ, G 0 = 0 → G 1 = 1 → IsBeltramiSolution (v : ℂ → ℂ) G → G = F) ∧
      ∀ z, Tendsto (fun n => e (ns (φ n)) z) atTop (𝓝 (F z)) := by
  have hcv : ∀ n, Continuous (mollifyCutoff (ns n) (v : ℂ → ℂ)) := fun n =>
    (contDiff_mollifyCutoff (locallyIntegrable_coeFn v) _).continuous
  have hbd : ∀ n z, ‖mollifyCutoff (ns n) (v : ℂ → ℂ) z‖ ≤ ‖v‖ := fun n =>
    norm_mollifyCutoff_le (ae_norm_coeFn_le v) _
  have hae : ∀ᵐ z, Tendsto (fun n => mollifyCutoff (ns n) (v : ℂ → ℂ) z) atTop (𝓝 (v z)) :=
    (ae_tendsto_mollifyCutoff (locallyIntegrable_coeFn v)).mono fun z hz => hz.comp hns
  obtain ⟨F, p, φ, hφ, hF0, hF1, hlim, hp⟩ := exists_hasWeakWirtinger_limit (norm_nonneg v) hv
    (e := fun n => e (ns n)) (fun n => (he _).1) (fun n => (hcv n).aestronglyMeasurable)
    (fun n => ae_of_all _ (hbd n)) (fun n => ae_of_all _ (he _).2.2) hae
  refine ⟨F, φ, hF0, hF1, ?_, isBeltramiSolution_of_hasWeakWirtinger
    F.continuous.locallyIntegrable hp (EventuallyEq.refl _ _), fun G h0 h1 hG => ?_,
    fun z => (hlim ‖z‖).1.tendsto_at (mem_closedBall_zero_iff.2 le_rfl)⟩
  · refine isOrientationPreservingAt_of_tendstoUniformlyOn_closedBall F.continuous F.injective
      (Eventually.of_forall fun n => ⟨(he (ns (φ n))).1.contDiff.differentiable one_ne_zero,
        (e (ns (φ n))).injective, fun z => ?_⟩) fun R => (hlim R).1
    have hdet := (he (ns (φ n))).1.det_pos hv z
    rw [det_fderiv] at hdet
    linarith
  · obtain ⟨-, q, hq⟩ := exists_hasWeakWirtinger_of_isBeltramiSolution hG
    exact eq_of_tendsto_symm (norm_nonneg v) hv (Lp.aestronglyMeasurable v)
      (fun n => hcv (φ n)) (fun n => hbd (φ n)) (ae_norm_coeFn_le v)
      (hae.mono fun z hz => hz.comp hφ.tendsto_atTop) (e := fun n => e (ns (φ n)))
      (fun n => (he _).1) (fun n => (he _).2.1) (fun n => (he _).2.2)
      (fun w => (hlim ‖w‖).2.tendsto_at (mem_closedBall_zero_iff.2 le_rfl)) h0 h1 hq
      (ae_of_all _ fun z => rfl)

/-- The maps of the smoothed coefficients converge to every normalised solution. -/
theorem tendsto_solution (hv : ‖v‖ < 1)
    (he : ∀ n, IsNormalised ‖v‖ (e n) ∧ ContDiff ℝ (⊤ : ℕ∞) (e n) ∧
      ∀ z, wirtingerBar (e n) z = mollifyCutoff n (v : ℂ → ℂ) z * wirtinger (e n) z)
    {G : ℂ ≃ₜ ℂ} (h0 : G 0 = 0) (h1 : G 1 = 1) (hG : IsBeltramiSolution (v : ℂ → ℂ) G) (z : ℂ) :
    Tendsto (fun n => e n z) atTop (𝓝 (G z)) :=
  tendsto_of_subseq_tendsto fun ns hns => by
    obtain ⟨F, φ, -, -, -, -, huniq, hlim⟩ := exists_subseq_solution hv he hns
    exact ⟨φ, by rw [huniq G h0 h1 hG]; exact hlim z⟩

/-- **Existence and uniqueness**: a measurable coefficient of essential supremum less than one
has exactly one normalised solution. -/
theorem existsUnique_solution {μ : ℂ → ℂ} (hm : AEMeasurable μ volume)
    (hμ : eLpNormEssSup μ volume < 1) :
    ∃! f : OnePoint ℂ ≃ₜ OnePoint ℂ, IsNormalisedBeltramiHomeomorph μ f := by
  have hmem : MemLp μ ⊤ volume :=
    ⟨hm.aestronglyMeasurable, by rw [eLpNorm_exponent_top]; exact hμ.trans ENNReal.one_lt_top⟩
  set v := hmem.toLp μ
  have hv : ‖v‖ < 1 := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (hμ.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hμ
  choose e he using fun n => exists_normalised_family (m := fun _ : ℂ => v) isOpen_univ
    (differentiableOn_const v) (fun _ _ => hv) n
  obtain ⟨F, φ, h0, h1, hop, hsol, huniq, -⟩ :=
    exists_subseq_solution hv (fun n => (he n).1 0 (mem_univ _)) tendsto_id
  exact existsUnique_isNormalisedBeltramiHomeomorph F h0 h1 hop
    (isBeltramiSolution_congr_ae hmem.coeFn_toLp hsol)
    fun G g0 g1 hG => huniq G g0 g1 (isBeltramiSolution_congr_ae hmem.coeFn_toLp.symm hG)

/-- **Holomorphic dependence**: the values of normalised solutions of a family of coefficients
holomorphic in `L^∞` are holomorphic. -/
theorem exists_differentiableOn_solution {Λ : Set ℂ} {m : ℂ → Lp ℂ ⊤ (volume : Measure ℂ)}
    {F : ℂ → OnePoint ℂ ≃ₜ OnePoint ℂ} (hΛ : IsOpen Λ) (hm : DifferentiableOn ℂ m Λ)
    (h1 : ∀ t ∈ Λ, ‖m t‖ < 1)
    (hF : ∀ t ∈ Λ, IsNormalisedBeltramiHomeomorph (m t : ℂ → ℂ) (F t)) (z : ℂ) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h Λ ∧
      ∀ t ∈ Λ, F t (z : OnePoint ℂ) = (h t : OnePoint ℂ) := by
  classical
  choose g hg g0 g1 _ hgs using fun t ht => isNormalisedBeltramiHomeomorph_iff.1 (hF t ht)
  choose e he hd using fun n => exists_normalised_family hΛ hm h1 n
  refine ⟨fun t => if ht : t ∈ Λ then g t ht z else 0, ?_, fun t ht => ?_⟩
  · refine differentiableOn_of_tendsto_normalised hΛ hm.continuousOn h1
      (fun n t ht => (he n t ht).1) (fun n => hd n z) fun t ht => ?_
    rw [dif_pos ht]
    exact tendsto_solution (h1 t ht) (fun n => he n t ht) (g0 t ht) (g1 t ht) (hgs t ht) z
  · simp only [dif_pos ht, ← hg t ht, onePointCongr_coe]

end MeasurableRiemann
