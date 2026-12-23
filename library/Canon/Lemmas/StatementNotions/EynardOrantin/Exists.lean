/-
Existence of spectral curves.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.StatementNotions.EynardOrantin.Chart
import Canon.Lemmas.StatementNotions.EynardOrantin.Plane
import Canon.Lemmas.StatementNotions.EynardOrantin.Polynomial
import Canon.Analysis.Complex.TopologicalRecursion.EynardOrantin
import Canon.Lemmas.TopologicalRecursion.DeckInvolution
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Existence of spectral curves

## Main result

* `EynardOrantin.nonempty_spectralCurve_iff`: two meromorphic functions that separate points and a
  symplectic basis of cycles define a spectral curve if `du` has simple zeros, at which `v` is
  regular and `dv` is not zero.
-/

noncomputable section

namespace EynardOrantin

open Filter TopologicalRecursion
open scoped Topology Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A meromorphic function with a derivative other than zero is analytic. -/
theorem analyticAt_of_deriv_ne_zero {f : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt f a)
    (h : deriv f a ≠ 0) :
    AnalyticAt ℂ f a :=
  hf.analyticAt (differentiableAt_of_deriv_ne_zero h).continuousAt

/-- The coefficient of `du = d(log x) / c` is a multiple of a logarithmic derivative. -/
theorem chartCoeff_du (x : X → ℂ) (a : X) {c : ℂ} : chartCoeff (fun p => dlog x p / c) a
    =ᶠ[𝓝 (extChartAt 𝓘(ℂ) a a)] fun z => logDeriv (x ∘ (extChartAt 𝓘(ℂ) a).symm) z / c := by
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a] with z hz
  have h := chartCoeff_dlog x hz
  rw [chartCoeff] at h ⊢
  rw [div_mul_eq_mul_div, h]

/-- It is meromorphic. -/
theorem meromorphicAt_du {x : X → ℂ} {a : X} {c : ℂ}
    (hx : MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a)) :
    MeromorphicAt (chartCoeff (fun p => dlog x p / c) a) (extChartAt 𝓘(ℂ) a a) :=
  ((hx.deriv.div hx).div (.const c _)).congr (mem_nhdsWithin_of_mem_nhds (chartCoeff_du x a).symm)

/-- Near each point the form `du` has no other zero, unless it vanishes near this point. -/
theorem eventually_not_pos {x : X → ℂ} {a : X} {c : ℂ}
    (hx : MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a))
    (ha : meromorphicOrderAt (chartCoeff (fun p => dlog x p / c) a) (extChartAt 𝓘(ℂ) a a) ≠ ⊤) :
    ∀ᶠ q in 𝓝[≠] a, ¬ 0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / c) q)
      (extChartAt 𝓘(ℂ) q q) := by
  have h1 : Tendsto (extChartAt 𝓘(ℂ) a) (𝓝[≠] a) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt a).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) a)] with q hq hqs h
    exact hq ((extChartAt 𝓘(ℂ) a).injOn hqs (mem_extChartAt_source a) h)
  have h2 := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (meromorphicAt_du hx)).1 ha
  filter_upwards [h1.eventually h2, h1.eventually hx.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) a)] with q hq hqx hqs h
  have h3 : (extChartAt 𝓘(ℂ) a).symm (extChartAt 𝓘(ℂ) a q) = q := (extChartAt 𝓘(ℂ) a).left_inv hqs
  rw [chartCoeff, h3] at hq
  have h4 : dlog x q / c ≠ 0 := left_ne_zero_of_mul hq
  have h5 : (extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q q) ∈ (extChartAt 𝓘(ℂ) a).source := by
    rwa [extChartAt_to_inv]
  have h6 : AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) := by
    have h7 := analyticAt_transition (mem_extChartAt_target q) h5
    refine (AnalyticAt.comp (g := x ∘ (extChartAt 𝓘(ℂ) a).symm) ?_ h7).congr ?_
    · rwa [Function.comp_apply, extChartAt_to_inv]
    · filter_upwards [eventually_transition (mem_extChartAt_target q) h5] with w hw
      exact congrArg x hw
  have h7 : AnalyticAt ℂ (logDeriv (x ∘ (extChartAt 𝓘(ℂ) q).symm)) (extChartAt 𝓘(ℂ) q q) :=
    h6.deriv.div h6 fun h => h4 (by rw [dlog, logDeriv_apply, h, div_zero, zero_div])
  refine h4 ?_
  rw [← (meromorphicOrderAt_pos_iff ((h7.div_const (c := c)).congr (chartCoeff_du x q).symm)).1 h,
    chartCoeff_self]

/-- If the zeros of `du` are simple, there are finitely many. -/
theorem finite_zeros [CompactSpace X] {x : X → ℂ} {c : ℂ}
    (hx : ∀ a, MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a))
    (h : ∀ a, 0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / c) a) (extChartAt 𝓘(ℂ) a a) →
      deriv (chartCoeff (fun p => dlog x p / c) a) (extChartAt 𝓘(ℂ) a a) ≠ 0) :
    {a | 0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / c) a)
      (extChartAt 𝓘(ℂ) a a)}.Finite := by
  by_contra hinf
  obtain ⟨a, ha⟩ := Set.Infinite.exists_accPt_principal hinf
  refine (accPt_iff_frequently_nhdsNE.1 ha) ((eventually_not_pos (hx a) fun ht => ?_).mono
    fun q hq => hq)
  have h1 := h a (ht ▸ WithTop.top_pos)
  have h2 := analyticAt_of_deriv_ne_zero (meromorphicAt_du (hx a)) h1
  rw [h2.meromorphicOrderAt_eq, ENat.map_eq_top_iff, analyticOrderAt_eq_top] at ht
  exact h1 (by rw [EventuallyEq.deriv_eq ht, deriv_const])

omit [RiemannSurface X] in
/-- Where the logarithmic derivative of a function is not zero, its derivative is not. -/
theorem deriv_ne_zero_of_dlog {f : X → ℂ} {a : X} (h : dlog f a ≠ 0) :
    deriv (f ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ≠ 0 := fun h0 =>
  h (by rw [dlog, logDeriv_apply, h0, zero_div])

/-- At a ramification point `dv` is not zero. -/
theorem SpectralCurve.dv_ne_zero [CompactSpace X] [ConnectedSpace X] {g d : ℕ} {x ℓ : X → ℂ}
    {A B : Fin g → ℝ → X} (S : SpectralCurve x ℓ A B d) {a : X} (ha : a ∈ S.ramification) :
    S.dv a ≠ 0 :=
  div_ne_zero (S.deriv_ne_zero a ha) (by
    rw [Function.comp_apply, extChartAt_to_inv]
    exact (S.regular a ha).2)

omit [RiemannSurface X] in
/-- A meromorphic function without removable singularities is regular where it is not zero. -/
theorem exists_regular_of_ne_zero {f : X → ℂ} {a : X}
    (hf : MeromorphicNFAt (f ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a)) (h : f a ≠ 0) :
    ∃ a, AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ f a ≠ 0 :=
  ⟨a, hf.meromorphicOrderAt_nonneg_iff_analyticAt.1 (hf.meromorphicOrderAt_eq_zero_iff.2 (by
    rwa [Function.comp_apply, extChartAt_to_inv])).ge, h⟩

/-- Two meromorphic functions that separate all but finitely many points, the second of them not
the zero function, and a symplectic basis of cycles define a spectral curve if and only if `du` has
simple zeros, at which `v` is regular and `dv` is not zero. -/
theorem nonempty_spectralCurve_iff [CompactSpace X] [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ}
    {A B : Fin g → ℝ → X} {d : ℕ} (hAB : IsMarking A B)
    (hm : ∀ a, MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧
      MeromorphicAt (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a))
    (hi : ∃ s : Set X, s.Finite ∧ Set.InjOn (fun a => (x a, ℓ a)) sᶜ)
    (hℓ : ∃ a, AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ ℓ a ≠ 0) :
    Nonempty (SpectralCurve x ℓ A B d) ↔ ∀ a,
      0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / d) a) (extChartAt 𝓘(ℂ) a a) →
        deriv (chartCoeff (fun p => dlog x p / d) a) (extChartAt 𝓘(ℂ) a a) ≠ 0 ∧
          AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ ℓ a ≠ 0 ∧
            dlog ℓ a ≠ 0 := by
  refine ⟨fun ⟨S⟩ a ha => ?_, fun h => ?_⟩
  · rw [← S.mem_ramification] at ha
    exact ⟨(S.isDeckInvolution_conj a ha).2.2.2.2.2.2, (S.regular a ha).1, (S.regular a ha).2,
      S.dv_ne_zero ha⟩
  have hfin := finite_zeros (fun a => (hm a).1) fun a ha => (h a ha).1
  have hmem : ∀ a, a ∈ hfin.toFinset ↔
      0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / d) a) (extChartAt 𝓘(ℂ) a a) :=
    fun a => hfin.mem_toFinset
  obtain ⟨K, hK⟩ := FurtherTheory.Marking.exists_isNormalised hAB
  have hσ : ∀ a, ∃ σ, a ∈ hfin.toFinset →
      IsDeckInvolution (chartCoeff (fun p => dlog x p / d) a) (extChartAt 𝓘(ℂ) a a) σ := fun a => by
    by_cases ha : a ∈ hfin.toFinset
    · have h0 := (hmem a).1 ha
      have h1 := analyticAt_of_deriv_ne_zero (meromorphicAt_du (hm a).1) (h a h0).1
      obtain ⟨σ, hσ⟩ := exists_isDeckInvolution h1 ((meromorphicOrderAt_pos_iff h1).1 h0) (h a h0).1
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨id, fun h => absurd h ha⟩
  choose σ hσ using hσ
  exact ⟨{
    meromorphic := hm
    exists_finite_injOn := hi
    exists_irreducible := exists_irreducible (fun a => (hm a).1) fun a => (hm a).2
    exists_regular := hℓ
    isMarking := hAB
    bergman := K
    isNormalised := hK
    ramification := hfin.toFinset
    mem_ramification := hmem
    conj := σ
    isDeckInvolution_conj := hσ
    regular := fun a ha => ⟨(h a ((hmem a).1 ha)).2.1, (h a ((hmem a).1 ha)).2.2.1⟩
    deriv_ne_zero := fun a ha => deriv_ne_zero_of_dlog (h a ((hmem a).1 ha)).2.2.2 }⟩

end EynardOrantin

open EynardOrantin TopologicalRecursion in
/-- The exponent `d` of a spectral curve with `u = (log x) / d` is not zero: otherwise `du` is zero,
and it has zeros that are not simple. -/
theorem Supplements.ExponentialCurve.exponent_ne_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {g d : ℕ}
    {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} (S : SpectralCurve x ℓ A B d) : d ≠ 0 := by
  rintro rfl
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  have h : chartCoeff (fun p => dlog x p / (0 : ℕ)) a = fun _ => 0 := funext fun z => by
    simp [chartCoeff]
  refine (S.isDeckInvolution_conj a ((S.mem_ramification a).2 ?_)).2.2.2.2.2.2 ?_
  · rw [h, meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)]
    exact WithTop.top_pos
  · rw [h, deriv_const]
