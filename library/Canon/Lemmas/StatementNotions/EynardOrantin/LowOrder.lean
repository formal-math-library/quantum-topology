/-
The first forms of the topological recursion on a Riemann surface.
-/
import Canon.Analysis.Complex.TopologicalRecursion.EynardOrantin
import Canon.Lemmas.StatementNotions.EynardOrantin.Chart
import Canon.Lemmas.TopologicalRecursion.Existence

/-!
# The forms of the topological recursion at the first level

## Main results

* `EynardOrantin.SpectralCurve.form_zero_three`: the form `ω^0_3` as a sum over the ramification
  points.
* `EynardOrantin.SpectralCurve.form_one_one`: the form `ω^1_1` as a sum of residues.
-/

noncomputable section

namespace EynardOrantin

open Filter TopologicalRecursion
open scoped Topology Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace SpectralCurve

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {h : ℕ} {x ℓ : X → ℂ}
  {A B : Fin h → ℝ → X} {d : ℕ} {S : SpectralCurve x ℓ A B d}

/-- At a ramification point the form `dv` is holomorphic. -/
theorem analyticAt_dv {a : X} (ha : a ∈ S.ramification) :
    AnalyticAt ℂ (chartCoeff S.dv a) (extChartAt 𝓘(ℂ) a a) := by
  obtain ⟨h1, h2⟩ := S.regular a ha
  have h3 : AnalyticAt ℂ (logDeriv (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm)) (extChartAt 𝓘(ℂ) a a) :=
    h1.deriv.div h1 (by rwa [Function.comp_apply, extChartAt_to_inv])
  refine h3.congr ?_
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a] with z hz
  exact (chartCoeff_dlog ℓ hz).symm

/-- The form `ω^0_2` at a tuple of length two. -/
theorem form_zero_two_cons {n : ℕ} (hn : n = 1) (r : Fin n → X) {q q' : X} (hr : ∀ j, r j = q') :
    S.form 0 (n + 1) (Fin.cons q r) = S.bergman q q' := by
  subst hn
  rw [form.eq_3]
  simp [← hr 0]

/-- The products of the recursion for `ω^0_3`. -/
theorem bracket_zero_three (p : Fin 2 → X) (q q' : X) :
    (∑ k : Fin (0 + 1), ∑ J : Finset (Fin 2),
      if (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = 0 ∧ J.card = 2) then 0 else
        S.form k (J.card + 1) (Fin.cons q (J.subtuple p)) *
          S.form (0 - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple p))) =
      S.bergman q (p 0) * S.bergman q' (p 1) + S.bergman q (p 1) * S.bergman q' (p 0) := by
  have h : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hmem : ∀ {J : Finset (Fin 2)} {i : Fin 2}, J = {i} → ∀ j, J.subtuple p j = p i := by
    rintro _ i rfl j
    exact congrArg p (Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl j))
  rw [Fin.sum_univ_one, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, if_pos (by decide), if_neg (by decide),
    if_neg (by decide), if_pos (by decide), zero_add, add_zero]
  congr 1
  · exact congrArg₂ _ (form_zero_two_cons rfl _ (hmem rfl))
      (form_zero_two_cons (by decide) _ (hmem (by decide)))
  · exact congrArg₂ _ (form_zero_two_cons rfl _ (hmem rfl))
      (form_zero_two_cons (by decide) _ (hmem (by decide)))

/-- A difference of values near a point, divided by the difference of the arguments to the point. -/
theorem exists_analyticAt_valueDiff {f σ : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c)
    (hσ : AnalyticAt ℂ σ c) (h0 : σ c = c) (h1 : deriv σ c = -1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F c ∧ F c = 2 * f c ∧
      ∀ᶠ z in 𝓝[≠] c, valueDiff f z (σ z) = (z - c) * F z := by
  obtain ⟨G, hG, hd, hv⟩ := exists_valueDiff_eq_sub hf
  have hG' : AnalyticAt ℂ (G ∘ σ) c := (h0.symm ▸ hG : AnalyticAt ℂ G (σ c)).comp hσ
  have hH : AnalyticAt ℂ (fun z => G z - G (σ z)) c := hG.sub hG'
  have hlim : Tendsto σ (𝓝 c) (𝓝 c) := by
    have := hσ.continuousAt.tendsto
    rwa [h0] at this
  have hder : HasDerivAt (fun z => G z - G (σ z)) (2 * f c) c := by
    have h2 : HasDerivAt G (f c) c := by
      have := hG.differentiableAt.hasDerivAt
      rwa [hd.self_of_nhds] at this
    have h3 : HasDerivAt σ (-1) c := h1 ▸ hσ.differentiableAt.hasDerivAt
    have h4 : HasDerivAt (G ∘ σ) (f c * -1) c := HasDerivAt.comp c (h0.symm ▸ h2) h3
    exact (h2.sub h4).congr_deriv (by ring)
  refine ⟨dslope (fun z => G z - G (σ z)) c, ?_, by rw [dslope_same, hder.deriv], ?_⟩
  · obtain ⟨q, hq⟩ := hH
    exact hq.has_fpower_series_dslope_fslope.analyticAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((tendsto_id.prodMk_nhds hlim).eventually hv),
    self_mem_nhdsWithin] with z hz hne
  have h5 : valueDiff f z (σ z) = G z - G (σ z) := hz
  rw [dslope_of_ne _ hne, slope_def_field, h5, h0, sub_self, sub_zero,
    mul_div_cancel₀ _ (sub_ne_zero.2 hne)]

/-- **The form `ω^0_3`**: the sum over the ramification points of the products of the Bergman
kernels, divided by `u'' v'`. -/
theorem form_zero_three (hy : ∀ a ∈ S.ramification, S.dv a ≠ 0) {p : Fin 3 → X}
    (hp : ∀ i, p i ∉ S.ramification) :
    S.form 0 3 p = ∑ a ∈ S.ramification, S.bergman (p 0) a * S.bergman (p 1) a * S.bergman (p 2) a /
      (deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) * S.dv a) := by
  rw [form.eq_4 _ _ _ _ (fun h => by omega) (fun _ h => by omega)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hσ : IsDeckInvolution (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) (S.conj a) :=
    S.isDeckInvolution_conj a ha
  set c := extChartAt 𝓘(ℂ) a a with hc
  have hB : ∀ i, AnalyticAt ℂ (chartCoeff (S.bergman (p i)) a) c := fun i =>
    S.isNormalised.analyticAt a (p i) fun e => hp i (e ▸ ha)
  obtain ⟨h0, hσa, hσ1, -, hdx, hdx0, hdx1⟩ := hσ
  have hBσ : ∀ i, AnalyticAt ℂ (fun z => chartCoeff (S.bergman (p i)) a (S.conj a z)) c := fun i =>
    (h0.symm ▸ hB i : AnalyticAt ℂ (chartCoeff (S.bergman (p i)) a) (S.conj a c)).comp hσa
  obtain ⟨N, hN, hN0, hN1⟩ := exists_analyticAt_valueDiff (hB 0) hσa h0 hσ1
  obtain ⟨Y, hY, hY0, hY1⟩ := exists_analyticAt_valueDiff (analyticAt_dv ha) hσa h0 hσ1
  obtain ⟨D, hD, hD0, hD1⟩ : ∃ D : ℂ → ℂ, AnalyticAt ℂ D c ∧ D c = deriv (chartCoeff S.du a) c ∧
      ∀ z, z ≠ c → chartCoeff S.du a z = (z - c) * D z := by
    refine ⟨dslope (chartCoeff S.du a) c, ?_, dslope_same _ _, fun z hz => ?_⟩
    · obtain ⟨q, hq⟩ := hdx
      exact hq.has_fpower_series_dslope_fslope.analyticAt
    · rw [dslope_of_ne _ hz, slope_def_field, hdx0, sub_zero, mul_div_cancel₀ _ (sub_ne_zero.2 hz)]
  have hYc : Y c ≠ 0 := by
    rw [hY0, chartCoeff_self]
    exact mul_ne_zero two_ne_zero (hy a ha)
  have hDc : D c ≠ 0 := hD0 ▸ hdx1
  have hg : AnalyticAt ℂ (fun z => -(1 / 2) * N z / (Y z * D z) * deriv (S.conj a) z *
      (chartCoeff (S.bergman (p 1)) a z * chartCoeff (S.bergman (p 2)) a (S.conj a z) +
        chartCoeff (S.bergman (p 2)) a z * chartCoeff (S.bergman (p 1)) a (S.conj a z))) c :=
    (((analyticAt_const.mul hN).div (hY.mul hD) (mul_ne_zero hYc hDc)).mul hσa.deriv).mul
      (((hB 1).mul (hBσ 2)).add ((hB 2).mul (hBσ 1)))
  have hval := (hasCircleResidue_simplePole (f := fun z => S.kernel a (p 0) z * deriv (S.conj a) z *
    (chartCoeff (S.bergman (p 1)) a z * chartCoeff (S.bergman (p 2)) a (S.conj a z) +
        chartCoeff (S.bergman (p 2)) a z * chartCoeff (S.bergman (p 1)) a (S.conj a z)))
      hg ?_).residue_eq
  · refine (residue_congr (Eventually.of_forall fun z => ?_)).trans (hval.trans ?_)
    · have hbr := fun q q' => bracket_zero_three (S := S) (Fin.tail p) q q'
      simp only [dite_eq_ite, if_true, zero_add]
      rw [funext₂ hbr]
      simp only [chartCoeff₂, chartCoeff, S.isNormalised.symm _ (Fin.tail p _)]
      simp only [Fin.tail, Fin.succ_zero_eq_one, show Fin.succ (1 : Fin 2) = 2 from rfl]
      ring
    · have hb : ∀ i, chartCoeff (S.bergman (p i)) a c = S.bergman (p i) a := fun i =>
        chartCoeff_self _ _
      have hdy : Y c = 2 * S.dv a := by rw [hY0, chartCoeff_self]
      simp only [hN0, hdy, hD0, h0, hσ1, hb]
      have := hy a ha
      field_simp
      ring
  · filter_upwards [hN1, hY1, self_mem_nhdsWithin] with z h1 h2 h3
    have h4 : z - c ≠ 0 := sub_ne_zero.2 h3
    have h5 : S.kernel a (p 0) z = -(1 / 2) * N z / (Y z * D z) / (z - c) := by
      have e1 : chartIntegral (S.bergman (p 0)) a (S.conj a z) z = (z - c) * N z := h1
      have e2 : chartIntegral S.dv a (S.conj a z) z = (z - c) * Y z := h2
      rw [kernel, e1, e2, hD1 z h3]
      by_cases hYz : Y z * D z = 0
      · rcases mul_eq_zero.1 hYz with h | h <;> simp [h]
      · have := left_ne_zero_of_mul hYz
        have := right_ne_zero_of_mul hYz
        field_simp
    rw [h5]
    ring

/-- **The form `ω^1_1`**: the residues of the kernel times the Bergman kernel at conjugate
points. -/
theorem form_one_one (S : SpectralCurve x ℓ A B d) (p : Fin 1 → X) :
    S.form 1 1 p = ∑ a ∈ S.ramification, residue (fun z => S.kernel a (p 0) z *
      deriv (S.conj a) z * chartCoeff₂ S.bergman a z (S.conj a z)) (extChartAt 𝓘(ℂ) a a) := by
  have h : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  rw [form.eq_4 _ _ _ _ (fun h => by omega) (fun _ h => by omega)]
  simp only [h, Finset.sum_singleton]
  simp [form.eq_3]

end SpectralCurve

end EynardOrantin
