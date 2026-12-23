/-
Finite parts of the forms of the topological recursion from a branchpoint.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.EvenForm
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Germ
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.LocalPath
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Odd
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.OddPrimitive

/-!
# Integrals from a branchpoint

Let both involutions of a spectral curve, the exchange of the sheets and `(m, ℓ) ↦ (1/m, 1/ℓ)`, act
as `-1` on the holomorphic forms.  Then the finite part of the integral of a form of the recursion
over a path from a branchpoint to `p` and its image is half of the integral over a path from the
other point over that of `p` to `p` and its image.

## Main result

* `TopologicalRecursion.exists_hasFinitePart_chain`
-/

noncomputable section

open Filter Set
open EynardOrantin FurtherTheory FurtherTheory.RiemannRelations Supplements.RamifiedRoot
open TopologicalRecursion.Symmetry
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} {d : ℕ}
  (S : EynardOrantin.SpectralCurve x ℓ A B d)

/-- The one-forms of the recursion have primitives near every point. -/
theorem exists_primitive_evenForm (i : S.ramification × ℕ) (b : X) : ∃ G : ℂ → ℂ,
    MeromorphicAt G (extChartAt 𝓘(ℂ) b b) ∧ ∀ᶠ p in 𝓝[≠] b, p ∈ (chartAt ℂ b).source ∧
      p ∉ S.ramification ∧ HasDerivAt G (chartCoeff (evenForm S i) b (chartAt ℂ b p))
        (chartAt ℂ b p) := by
  obtain ⟨N, k, hk⟩ := exists_evenForm_eq S i
  choose G hG h1 using fun l : ℕ =>
    exists_meromorphicAt_primitive (φ := polarForm S.bergman i.1 l) ⟨i.1, i.1.2, l, rfl⟩ b
  have h2 : Tendsto (chartAt ℂ b) (𝓝[≠] b) (𝓝[≠] (extChartAt 𝓘(ℂ) b b)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt (I := 𝓘(ℂ)) b).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) b),
      self_mem_nhdsWithin] with p h3 (h4 : p ≠ b) h5
    exact h4 ((extChartAt 𝓘(ℂ) b).injOn h3 (mem_extChartAt_source b) h5)
  refine ⟨fun w => ∑ l ∈ Finset.range N, k l * G l w,
    MeromorphicAt.fun_sum fun l _ => (MeromorphicAt.const (k l) _).fun_mul (hG l), ?_⟩
  have h3 : ∀ᶠ w in 𝓝[≠] (extChartAt 𝓘(ℂ) b b), ∀ l ∈ Finset.range N,
      HasDerivAt (G l) (chartCoeff (polarForm S.bergman i.1 l) b w) w :=
    (Finset.eventually_all _).2 fun l _ => h1 l
  filter_upwards [h2.eventually h3, h2.eventually (eventually_symm_notMem S.ramification b),
    mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) b)] with p h4 h5 h6
  have h7 : (extChartAt 𝓘(ℂ) b).symm (chartAt ℂ b p) = p := (extChartAt 𝓘(ℂ) b).left_inv h6
  have h8 : chartCoeff (evenForm S i) b (chartAt ℂ b p) = ∑ l ∈ Finset.range N,
      k l * chartCoeff (polarForm S.bergman i.1 l) b (chartAt ℂ b p) := by
    simp only [chartCoeff, hk _ h5, Finset.sum_mul, mul_assoc]
  rw [h7] at h5
  exact ⟨by simpa using h6, h5, h8 ▸ HasDerivAt.fun_sum fun l hl => (h4 l hl).const_mul (k l)⟩

variable {S} {γ : ℝ → X} {z : ℝ → ℂ}

/-- The root of the integral of `du` from a ramification point is a multiple of the square root
coordinate there. -/
theorem exists_eq_rootParam (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0) (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    ∃ r ≠ 0, ∀ᶠ s in 𝓝[>] 0, chartAt ℂ (γ 0) (γ s) = rootParam S ⟨γ 0, h0⟩ (r * z s) := by
  set a : S.ramification := ⟨γ 0, h0⟩
  obtain ⟨φ, hφ, hφ0, hφ1, -, h2⟩ := exists_localInverse (analyticAt_rootParam S a)
    (deriv_rootParam_zero S a ▸ one_ne_zero)
  rw [rootParam_zero] at hφ hφ0 hφ1 h2
  obtain ⟨κ, hκ, h3⟩ := exists_rootCoeff_du S a
  have h4 : Tendsto φ (𝓝 (extChartAt 𝓘(ℂ) a.1 a.1)) (𝓝 0) := by
    simpa only [hφ0] using hφ.continuousAt.tendsto
  have h5 : ∀ᶠ w in 𝓝 (extChartAt 𝓘(ℂ) (γ 0) (γ 0)), chartCoeff S.du (γ 0) w =
      κ * φ w * deriv φ w := by
    filter_upwards [h4.eventually h3, h2.eventually_nhds, hφ.eventually_analyticAt,
      h4.eventually (analyticAt_rootParam S a).eventually_analyticAt] with w e1 e2 e3 e4
    have h6 := (e4.differentiableAt.hasDerivAt.comp w e3.differentiableAt.hasDerivAt).unique
      ((hasDerivAt_id w).congr_of_eventuallyEq e2)
    rw [rootCoeff, e2.self_of_nhds] at e1
    linear_combination deriv φ w * e1 - chartCoeff S.du (γ 0) w * h6
  obtain ⟨r, hr, h6⟩ := exists_eq_mul_coordinate hγ hφ hφ0
    (by rw [hφ1, deriv_rootParam_zero, inv_one]; exact one_ne_zero) hκ h5 h1 hz one_ne_zero
    (by simpa only [one_mul] using hz2)
  refine ⟨r⁻¹, inv_ne_zero hr, ?_⟩
  filter_upwards [h6, ((tendsto_chart_nhdsNE hγ h1).mono_right nhdsWithin_le_nhds).eventually h2]
    with s h7 h8
  rw [h7, inv_mul_cancel_left₀ hr, h8]

/-- The integral of a one-form of the recursion near a point. -/
theorem integralAlong_evenForm_eq_sub {i : S.ramification × ℕ} {b : X} {G : ℂ → ℂ} {c : ℝ → X}
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (h : ∀ t, c t ∈ (chartAt ℂ b).source ∧ c t ∉ S.ramification ∧
      HasDerivAt G (chartCoeff (evenForm S i) b (chartAt ℂ b (c t))) (chartAt ℂ b (c t))) :
    integralAlong (evenForm S i) c = G (chartAt ℂ b (c 1)) - G (chartAt ℂ b (c 0)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_comp_chart hc (h t).1 (h t).2.2)
    (continuousOn_evenForm S i hc fun t _ => (h t).2.1).intervalIntegrable

variable {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {σ j : X → X} {δ : ℝ → X}

/-- The integral of a one-form of the recursion over the image of a path under the exchange of the
sheets. -/
theorem integralAlong_evenForm_comp (hη : IsPeriodData A B η τ) (hj : IsSheetInvolution x j)
    (hjη : ActsAsNeg η j) (i : S.ramification × ℕ) (hi : j i.1 = i.1) {c : ℝ → X}
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (h : ∀ t ∈ Icc (0 : ℝ) 1, c t ∉ S.ramification) :
    integralAlong (evenForm S i) (j ∘ c) = -integralAlong (evenForm S i) c := by
  rw [integralAlong, integralAlong, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  refine (formAlong_comp_map hj.contMDiff (evenForm S i) hc.continuous.continuousAt
    ((contDiffAt_chart hc t).differentiableAt one_ne_zero)).trans ?_
  rw [formAlong, pullForm_evenForm hη hj.contMDiff hj.involutive hjη i hi
    (hj.eventually_rootParam i.1 hi) (ne_of_mem_of_not_mem i.1.2 (h t ht)).symm, neg_mul]
  rfl

/-- **The finite part of the integral of a one-form of the recursion** over a path `γ` from a
ramification point and its image under the involution `σ` of the curve.  It is half of the integral
over a path `δ` between the points over that of `γ 1` and its image.  Here `Φ` is a primitive of the
form plus its pull-back under `σ`, in integrals over paths. -/
theorem exists_hasFinitePart_chain (hη : IsPeriodData A B η τ) (hσ : IsInversion x ℓ σ)
    (hj : IsSheetInvolution x j) (hjη : ActsAsNeg η j) (hjS : ∀ a ∈ S.ramification, j a = a)
    (h0 : γ 0 ∈ S.ramification) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t)
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (hδ0 : δ 0 = j (γ 1)) (hδ1 : δ 1 = γ 1)
    (hδS : ∀ s ∈ Icc (0 : ℝ) 1, δ s ∉ S.ramification) (i : S.ramification × ℕ) {Φ : X → ℂ}
    (hΦ : ∀ c : ℝ → X, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c → (∀ t ∈ Icc (0 : ℝ) 1, c t ∉ S.ramification) →
      integralAlong (evenForm S i) c + integralAlong (evenForm S i) (σ ∘ c) = Φ (c 1) - Φ (c 0)) :
    ∃ c₁ c₂, HasFinitePart z (formAlong (evenForm S i) γ) c₁ ∧
      HasFinitePart z (formAlong (evenForm S i) (σ ∘ γ)) c₂ ∧
        c₁ + c₂ = (integralAlong (evenForm S i) δ + integralAlong (evenForm S i) (σ ∘ δ)) / 2 := by
  set a : S.ramification := ⟨γ 0, h0⟩
  set e := extChartAt 𝓘(ℂ) (γ 0)
  have hσ1 {c : ℝ → X} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (σ ∘ c) :=
    ((contMDiff_real hσ.contMDiff).of_le le_top).comp hc
  have hj1 {c : ℝ → X} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (j ∘ c) :=
    ((contMDiff_real hj.contMDiff).of_le le_top).comp hc
  -- the function `Φ + Φ ∘ j` is constant along paths
  have hΨ : ∀ c : ℝ → X, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c →
      (∀ t ∈ Icc (0 : ℝ) 1, c t ∉ S.ramification) →
        Φ (c 1) + Φ (j (c 1)) = Φ (c 0) + Φ (j (c 0)) := fun c hc hcS => by
    have e1 := hΦ c hc hcS
    have e2 := hΦ (j ∘ c) (hj1 hc) fun t ht h => hcS t ht (by
      have := hjS _ h
      rw [Function.comp_apply, hj.involutive] at this
      exact this ▸ h)
    have e3 : σ ∘ j ∘ c = j ∘ σ ∘ c := congrArg (· ∘ c) (hj.comp_comm hσ hjS a)
    rw [e3, integralAlong_evenForm_comp hη hj hjη i (hjS _ i.1.2) hc hcS,
      integralAlong_evenForm_comp hη hj hjη i (hjS _ i.1.2) (hσ1 hc) fun t ht h =>
        hcS t ht ((involution_mem_ramification hσ).1 h)] at e2
    simp only [Function.comp_apply] at e2
    linear_combination -e1 - e2
  -- primitives of the form near the ramification point and near its image
  obtain ⟨G, hG, h2⟩ := exists_primitive_evenForm S i (γ 0)
  obtain ⟨G', hG', h3⟩ := exists_primitive_evenForm S i (σ (γ 0))
  have hσt : Tendsto σ (𝓝[≠] (γ 0)) (𝓝[≠] (σ (γ 0))) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ.contMDiff.continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun p hp => hσ.involutive.injective.ne hp⟩
  have h4 := (eventually_exists_path (γ 0) (h2.and (hσt.eventually h3))).curry
  set K : X → ℂ := fun p => G (chartAt ℂ (γ 0) p) + G' (chartAt ℂ (σ (γ 0)) (σ p)) with hK
  have h5 : ∀ᶠ p in 𝓝[≠] (γ 0), ∀ᶠ q in 𝓝[≠] (γ 0),
      Φ q - K q = Φ p - K p ∧ Φ q + Φ (j q) = Φ p + Φ (j p) := by
    filter_upwards [h4] with p hp
    filter_upwards [hp] with q ⟨c, hc, hc0, hc1, hcP⟩
    have e1 := hΦ c hc fun t _ => (hcP t).1.2.1
    rw [integralAlong_evenForm_eq_sub hc fun t => (hcP t).1,
      integralAlong_evenForm_eq_sub (hσ1 hc) fun t => (hcP t).2] at e1
    have e2 := hΨ c hc fun t _ => (hcP t).1.2.1
    simp only [Function.comp_apply, hc0, hc1] at e1 e2
    refine ⟨?_, e2⟩
    simp only [hK]
    linear_combination -e1
  -- the coordinate along the path
  have h6 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs h
    exact h1 s hs (h ▸ h0)
  have hz0 : Tendsto z (𝓝[>] 0) (𝓝[≠] 0) :=
    (exists_coordinate (η := S.du) hγ (S.isDeckInvolution_conj _ h0) h6 hz one_ne_zero
      (by simpa only [one_mul] using hz2)).1
  obtain ⟨r, hr, h7⟩ := exists_eq_rootParam hγ h0 h6 hz hz2
  have hγ0 : Tendsto γ (𝓝[>] 0) (𝓝[≠] (γ 0)) := tendsto_nhdsWithin_iff.2
    ⟨hγ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, h6⟩
  have hr0 : Tendsto (fun w => r * w) (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw =>
      mul_ne_zero hr hw⟩
    exact (Continuous.tendsto' (by fun_prop) _ _ (mul_zero r)).mono_left nhdsWithin_le_nhds
  have hψ : AnalyticAt ℂ (fun w => rootParam S a (r * w)) 0 :=
    AnalyticAt.fun_comp (g := rootParam S a) (f := fun w => r * w)
      (by rw [mul_zero]; exact analyticAt_rootParam S a) (by fun_prop)
  have hψ0 : rootParam S a (r * 0) = e (γ 0) := by rw [mul_zero, rootParam_zero]
  have hq : Tendsto (fun w => e.symm (rootParam S a (r * w))) (𝓝[≠] 0) (𝓝[≠] (γ 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h8 := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) (γ 0)).tendsto
      rw [extChartAt_to_inv] at h8
      exact h8.comp ((tendsto_rootParam S a).comp (hr0.mono_right nhdsWithin_le_nhds))
    · filter_upwards [hr0.eventually (eventually_rootParam_notMem S a)] with w hw h8
      exact hw (h8 ▸ h0)
  have h8 : ∀ᶠ w in 𝓝[≠] 0, chartAt ℂ (γ 0) (e.symm (rootParam S a (r * w))) =
      rootParam S a (r * w) := by
    filter_upwards [((tendsto_rootParam S a).comp (hr0.mono_right nhdsWithin_le_nhds)).eventually
      (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) (γ 0))] with w hw using e.right_inv hw
  have h9 : ∀ᶠ p in 𝓝[≠] (γ 0), inCharts σ (γ 0) (chartAt ℂ (γ 0) p) =
      chartAt ℂ (σ (γ 0)) (σ p) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) (γ 0))]
      with p hp
    exact congrArg (fun q => chartAt ℂ (σ (γ 0)) (σ q)) (e.left_inv hp)
  have hG1 : MeromorphicAt (fun w => G (rootParam S a (r * w))) 0 :=
    MeromorphicAt.comp_analyticAt (f := G) (by rwa [hψ0]) hψ
  have hG2 : MeromorphicAt (fun w => G' (inCharts σ (γ 0) (rootParam S a (r * w)))) 0 := by
    have h10 : AnalyticAt ℂ (fun w => inCharts σ (γ 0) (rootParam S a (r * w))) 0 :=
      AnalyticAt.fun_comp (g := inCharts σ (γ 0))
        (hψ0.symm ▸ analyticAt_inCharts hσ.contMDiff (γ 0)) hψ
    refine MeromorphicAt.comp_analyticAt (f := G') ?_ h10
    rw [hψ0, inCharts_self]
    exact hG'
  -- the finite parts exist
  obtain ⟨c₁, hc₁⟩ := exists_hasFinitePart (F := fun s => G (chartAt ℂ (γ 0) (γ s))) hz0
    (continuousOn_evenForm S i hγ h1) hG1 (by
      filter_upwards [hγ0.eventually h2, h7] with s h10 h11
      exact ⟨hasDerivAt_comp_chart hγ h10.1 h10.2.2, congrArg G h11⟩)
  obtain ⟨c₂, hc₂⟩ := exists_hasFinitePart
    (F := fun s => G' (chartAt ℂ (σ (γ 0)) (σ (γ s)))) hz0
    (continuousOn_evenForm S i (hσ1 hγ) fun s hs h => h1 s hs
      ((involution_mem_ramification hσ).1 h)) hG2 (by
      filter_upwards [hγ0.eventually (hσt.eventually h3), h7, hγ0.eventually h9] with s h10 h11 h12
      exact ⟨hasDerivAt_comp_chart (hσ1 hγ) h10.1 h10.2.2, by rw [← h12, h11]⟩)
  -- along the path the function `Φ` is meromorphic in the coordinate
  obtain ⟨s, hs, hs1⟩ := ((hγ0.eventually h5).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  have hk : Φ (γ 1) + Φ (j (γ 1)) = Φ (γ s) + Φ (j (γ s)) := by
    have h10 := hΨ (fun t => γ (s + (1 - s) * t)) (hγ.comp
      (ContDiff.contMDiff (by fun_prop))) fun t ht => h1 _ ⟨?_, ?_⟩
    · simpa using h10
    · nlinarith [hs1.1, hs1.2, ht.1]
    · nlinarith [hs1.1, hs1.2, ht.2]
  have h10 := HasFinitePart.add_eq_of_primitive (R := S.ramification)
    (G := fun w => Φ (e.symm (rootParam S a (r * w)))) (k := Φ (γ 1) + Φ (j (γ 1)))
    hγ h1 hΦ hc₁ hc₂ ?_ ?_ ?_
  · refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
    rw [h10, hΦ δ hδ hδS, hδ0, hδ1]
    ring
  · refine ((hG1.fun_add hG2).fun_add (MeromorphicAt.const (Φ (γ s) - K (γ s)) 0)).congr ?_
    filter_upwards [hq.eventually hs, h8, hq.eventually h9] with w e1 e2 e3
    rw [e2] at e3
    have e4 := e1.1
    simp only [hK, e2, ← e3] at e4
    simp only [hK]
    linear_combination -e4
  · filter_upwards [hq.eventually hs, hr0.eventually (mem_nhdsWithin_of_mem_nhds
      (hj.eventually_rootParam a (hjS _ h0)))] with w e1 e2
    have e3 : j (e.symm (rootParam S a (r * w))) = e.symm (rootParam S a (-(r * w))) := e2
    rw [mul_neg, ← e3, e1.2, hk]
  · filter_upwards [h7, hγ0.eventually (mem_nhdsWithin_of_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) (γ 0)))] with s e1 e2
    rw [← e1]
    exact congrArg Φ (e.left_inv e2).symm

end TopologicalRecursion

end
