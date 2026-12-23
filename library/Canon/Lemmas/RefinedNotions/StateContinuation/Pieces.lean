import Canon.Lemmas.RefinedNotions.StateContinuation.PhaseIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Continuation of phase integrals by splitting the functions

Let every function of a phase integral be a sum of pieces that decay on larger regions of
parameters.  Then the integral continues analytically to all parameters from which, for each choice
of pieces, some translation of the contour leads into the regions of these pieces.

## Main definitions

* `RefinedNotions.StateContinuation.IsMovable`: these parameters.

## Main results

* `RefinedNotions.StateContinuation.exists_continuation`
-/

noncomputable section

open Complex MeasureTheory Filter Topology Finset
open scoped Real

namespace RefinedNotions.StateContinuation

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For each choice `q` of pieces a translation of the contour leads from the parameters `(p, h)`
into the regions of these pieces. -/
def IsMovable (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u : ι → E →ₗ[ℝ] ℝ) (D : ι → κ → Set (ℝ × ℝ))
    (p h : ι → ℝ) : Prop :=
  ∀ q : ι → κ, ∃ (ρ : E) (p' : ι → ℝ), (∀ r, ∑ i, p' i * u i r = -(β r ρ + β ρ r)) ∧
    ∀ i, (p i + p' i, h i + u i ρ) ∈ D i (q i)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {u : ι → E →ₗ[ℝ] ℝ} {g : ι → κ → ℂ → ℂ}
  {D : ι → κ → Set (ℝ × ℝ)}

/-- A phase integral is the sum over the choices of pieces. -/
theorem phaseIntegral_eq_sum [DecidableEq ι] (hu : ∀ r, (∀ i, u i r = 0) → r = 0)
    (hg : ∀ i j, HasDecay (D i j) (g i j)) {f : ι → ℂ → ℂ} {p h : ι → ℝ}
    (hd : ∀ i j, (p i, h i) ∈ D i j)
    (hfg : ∀ i, ∀ x : ℝ, f i (x + h i * I) = ∑ j, g i j (x + h i * I)) :
    phaseIntegral μ β u f (fun i => p i) (fun i => h i) =
      ∑ q : ι → κ, phaseIntegral μ β u (fun i => g i (q i)) (fun i => p i) (fun i => h i) := by
  simp only [phaseIntegral]
  rw [← integral_finsetSum _ fun q _ => integrable_phaseIntegrand μ β hu
    (fun i => hg i (q i)) fun i => hd i (q i)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have h1 : ∀ i, factor (f i) (p i) (h i) (u i r) =
      ∑ j, factor (g i j) (p i) (h i) (u i r) := fun i => by
    simp only [factor, hfg, mul_sum]
  simp only [phaseIntegrand, h1]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]

/-- The integral after the translation `ρ` of the contour, with the factor that belongs to it. -/
def movedIntegral (u : ι → E →ₗ[ℝ] ℝ) (f : ι → ℂ → ℂ) (ρ : E) (p' p h : ι → ℝ) : ℂ :=
  exp ((∑ i, p i * u i ρ - β ρ ρ : ℝ) * I) *
    phaseIntegral μ β u f (fun i => (p i + p' i : ℝ)) (fun i => (h i + u i ρ : ℝ))

/-- The translated integral does not depend on the translation. -/
theorem movedIntegral_eq {f : ι → ℂ → ℂ} {D : ι → Set (ℝ × ℝ)}
    (hu : ∀ r, (∀ i, u i r = 0) → r = 0) (hf : ∀ i, HasDecay (D i) (f i))
    (hD : ∀ i, Convex ℝ (D i)) {ρ₁ ρ₂ : E} {p₁ p₂ p h : ι → ℝ}
    (h₁ : ∀ r, ∑ i, p₁ i * u i r = -(β r ρ₁ + β ρ₁ r))
    (h₂ : ∀ r, ∑ i, p₂ i * u i r = -(β r ρ₂ + β ρ₂ r))
    (hd₁ : ∀ i, (p i + p₁ i, h i + u i ρ₁) ∈ D i) (hd₂ : ∀ i, (p i + p₂ i, h i + u i ρ₂) ∈ D i) :
    movedIntegral μ β u f ρ₁ p₁ p h = movedIntegral μ β u f ρ₂ p₂ p h := by
  have h3 := phaseIntegral_add μ β hu hf hD (ρ := ρ₂ - ρ₁) (p' := fun i => p₂ i - p₁ i)
    (fun r => by
      simp only [sub_mul, sum_sub_distrib, h₁, h₂, map_sub, LinearMap.sub_apply]
      ring) (p := fun i => (p i + p₁ i : ℝ)) (h := fun i => (h i + u i ρ₁ : ℝ))
    (by simpa only [ofReal_re] using hd₁) fun i => by
      convert hd₂ i using 1
      simp
  rw [movedIntegral, h3, movedIntegral, ← mul_assoc, ← exp_add]
  congr 1
  · rw [← add_mul]
    congr 2
    have h4 := h₁ (ρ₂ - ρ₁)
    simp only [map_sub, LinearMap.sub_apply] at h4 ⊢
    have h5 : ∑ i, (p i + p₁ i) * (u i ρ₂ - u i ρ₁) =
        ∑ i, p i * u i ρ₂ - ∑ i, p i * u i ρ₁ + ∑ i, p₁ i * (u i ρ₂ - u i ρ₁) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h6 : ∑ i, p i * u i ρ₁ - β ρ₁ ρ₁ + (∑ i, (p i + p₁ i) * (u i ρ₂ - u i ρ₁) -
        (β ρ₂ ρ₂ - β ρ₁ ρ₂ - (β ρ₂ ρ₁ - β ρ₁ ρ₁))) = ∑ i, p i * u i ρ₂ - β ρ₂ ρ₂ := by
      rw [h5, h4]
      ring
    exact_mod_cast h6
  · congr 1
    · funext i
      push_cast
      ring
    · funext i
      push_cast
      simp

/-- The translated integral is analytic along segments of parameters and translations. -/
theorem analyticAt_movedIntegral {f : ι → ℂ → ℂ} {D : ι → Set (ℝ × ℝ)}
    (hu : ∀ r, (∀ i, u i r = 0) → r = 0) (hf : ∀ i, HasDecay (D i) (f i)) {ρ ρ' : E}
    {p' p'' p₀ p₁ h₀ h₁ : ι → ℝ} {s : ℝ} (hd : ∀ i, (p₀ i + s * p₁ i + (p' i + s * p'' i),
      h₀ i + s * h₁ i + u i (ρ + s • ρ')) ∈ D i) :
    AnalyticAt ℝ (fun s : ℝ => movedIntegral μ β u f (ρ + s • ρ') (fun i => p' i + s * p'' i)
      (fun i => p₀ i + s * p₁ i) (fun i => h₀ i + s * h₁ i)) s := by
  let P : ℂ → ι → ℂ := fun s i => p₀ i + s * p₁ i + (p' i + s * p'' i)
  let H : ℂ → ι → ℂ := fun s i => h₀ i + s * h₁ i + (u i ρ + s * u i ρ')
  let G : ℂ → ℂ := fun s => exp ((∑ i, (p₀ i + s * p₁ i) * (u i ρ + s * u i ρ') -
    (β ρ ρ + s * (β ρ ρ' + β ρ' ρ) + s ^ 2 * β ρ' ρ')) * I) * phaseIntegral μ β u f (P s) (H s)
  have hre : ∀ (s : ℂ) i, ((P s i).re, (H s i).re) =
      (p₀ i + s.re * p₁ i + (p' i + s.re * p'' i), h₀ i + s.re * h₁ i + u i (ρ + s.re • ρ')) :=
    fun s i => by simp [P, H]
  have hG : AnalyticAt ℂ G s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have h1 : ∀ᶠ s' : ℂ in 𝓝 (s : ℂ), ∀ i, ((P s' i).re, (H s' i).re) ∈ D i := by
      refine eventually_all.2 fun i => ContinuousAt.eventually_mem ?_ ((hf i).isOpen.mem_nhds ?_)
      · exact Continuous.continuousAt (by fun_prop)
      · rw [hre]
        exact hd i
    filter_upwards [h1] with s' hs'
    exact DifferentiableAt.mul (by fun_prop)
      (differentiableAt_phaseIntegral μ β hu hf (by fun_prop) (by fun_prop) hs')
  refine (hG.restrictScalars.comp_of_eq (ofRealCLM.analyticAt s) rfl).congr
    (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, ofRealCLM_apply, G, P, H, movedIntegral, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  push_cast
  congr 3
  ring

omit [Fintype κ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Along a segment the translations may be chosen affine in the parameter. -/
theorem IsMovable.exists_segment {β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {p₀ h₀ p₁ h₁ : ι → ℝ}
    (H₀ : IsMovable β u D p₀ h₀) (hopen : ∀ i j, IsOpen (D i j)) (hD : ∀ i j, Convex ℝ (D i j))
    (H₁ : IsMovable β u D p₁ h₁) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (q : ι → κ) :
    ∃ (ρ ρ' : E) (p' p'' : ι → ℝ), ∀ᶠ s in 𝓝 s,
      (∀ r, ∑ i, (p' i + s * p'' i) * u i r = -(β r (ρ + s • ρ') + β (ρ + s • ρ') r)) ∧
      ∀ i, (p₀ i + s * (p₁ i - p₀ i) + (p' i + s * p'' i),
        h₀ i + s * (h₁ i - h₀ i) + u i (ρ + s • ρ')) ∈ D i (q i) := by
  obtain ⟨ρ₀, p₀', h1, h2⟩ := H₀ q
  obtain ⟨ρ₁, p₁', h3, h4⟩ := H₁ q
  refine ⟨ρ₀, ρ₁ - ρ₀, p₀', fun i => p₁' i - p₀' i, Eventually.and (Eventually.of_forall
    fun s r => ?_) (eventually_all.2 fun i => ?_)⟩
  · simp only [add_mul, sum_add_distrib, h1, mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, h3,
      map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul]
    ring
  · refine ContinuousAt.eventually_mem ?_ ((hopen i (q i)).mem_nhds ?_)
    · simp only [map_add, map_smul, smul_eq_mul]
      fun_prop
    · convert hD i (q i) (h2 i) (h4 i) (sub_nonneg.2 hs.2) hs.1 (by ring) using 1
      simp only [map_add, map_smul, map_sub, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk,
        Prod.mk.injEq]
      constructor <;> ring

/-- **Continuation of a phase integral** to all parameters from which every choice of pieces is
moved into its region by a translation of the contour. -/
theorem exists_continuation (hu : ∀ r, (∀ i, u i r = 0) → r = 0)
    (hg : ∀ i j, HasDecay (D i j) (g i j)) (hD : ∀ i j, Convex ℝ (D i j)) :
    ∃ W : (ι → ℝ) → (ι → ℝ) → ℂ,
      (∀ (f : ι → ℂ → ℂ) (p h : ι → ℝ), (∀ i j, (p i, h i) ∈ D i j) →
        (∀ i, ∀ x : ℝ, f i (x + h i * I) = ∑ j, g i j (x + h i * I)) →
          W p h = phaseIntegral μ β u f (fun i => p i) (fun i => h i)) ∧
      ∀ p₀ h₀ p₁ h₁, IsMovable β u D p₀ h₀ → IsMovable β u D p₁ h₁ →
        AnalyticOnNhd ℝ (fun s : ℝ => W (fun i => p₀ i + s * (p₁ i - p₀ i))
          (fun i => h₀ i + s * (h₁ i - h₀ i))) (Set.Icc 0 1) := by
  classical
  let W : (ι → κ) → (ι → ℝ) → (ι → ℝ) → ℂ := fun q p h =>
    if H : ∃ ρp : E × (ι → ℝ), (∀ r, ∑ i, ρp.2 i * u i r = -(β r ρp.1 + β ρp.1 r)) ∧
      ∀ i, (p i + ρp.2 i, h i + u i ρp.1) ∈ D i (q i) then
        movedIntegral μ β u (fun i => g i (q i)) H.choose.1 H.choose.2 p h else 0
  have hW : ∀ q ρ p' p h, (∀ r, ∑ i, p' i * u i r = -(β r ρ + β ρ r)) →
      (∀ i, (p i + p' i, h i + u i ρ) ∈ D i (q i)) →
        W q p h = movedIntegral μ β u (fun i => g i (q i)) ρ p' p h := fun q ρ p' p h h1 h2 => by
    have H : ∃ ρp : E × (ι → ℝ), (∀ r, ∑ i, ρp.2 i * u i r = -(β r ρp.1 + β ρp.1 r)) ∧
      ∀ i, (p i + ρp.2 i, h i + u i ρp.1) ∈ D i (q i) := ⟨(ρ, p'), h1, h2⟩
    simp only [W, dif_pos H]
    exact movedIntegral_eq μ β hu (fun i => hg i (q i)) (fun i => hD i (q i)) H.choose_spec.1 h1
      H.choose_spec.2 h2
  refine ⟨fun p h => ∑ q, W q p h, fun f p h hd hfg => ?_, fun p₀ h₀ p₁ h₁ H₀ H₁ s hs => ?_⟩
  · rw [phaseIntegral_eq_sum μ β hu hg hd hfg]
    refine sum_congr rfl fun q _ => ?_
    rw [hW q 0 0 p h (by simp) (by simpa using fun i => hd i (q i))]
    simp [movedIntegral]
  · refine Finset.analyticAt_fun_sum _ fun q _ => ?_
    obtain ⟨ρ, ρ', p', p'', hev⟩ := H₀.exists_segment (fun i j => (hg i j).isOpen) hD H₁ hs q
    refine (analyticAt_movedIntegral μ β hu (fun i => hg i (q i)) hev.self_of_nhds.2).congr ?_
    filter_upwards [hev] with s' hs'
    exact (hW q _ _ _ _ hs'.1 hs'.2).symm

end RefinedNotions.StateContinuation

end
