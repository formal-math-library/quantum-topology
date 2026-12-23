/-
Holomorphic forms from products with meromorphic functions, and forms with prescribed zeros.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries.Family

/-!
# Forms with prescribed zeros

A product of a meromorphic function with a holomorphic form that has no poles is a holomorphic
form.  For lengths `A` of polar parts either some pairing-free polar parts attain the full length
at a chosen point, or some form vanishes to the order `A` at the other points and to exactly one
less at the chosen one.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A product of a function with a form that has no poles is, next to every point, a holomorphic
form. -/
theorem exists_form_eventuallyEq_mul {q : X → ℂ} (hq : RiemannSurface.MeromorphicOn q univ)
    {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ RiemannSurface.holomorphicOneForms X)
    (ho : ∀ y, 0 ≤ RiemannSurface.order q y +
      meromorphicOrderAt (θ ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩) (chartAt ℂ y y)) :
    ∃ Ω ∈ RiemannSurface.holomorphicOneForms X, ∀ e : atlas ℂ X, ∀ z ∈ e.1.target,
      Ω e =ᶠ[𝓝[≠] z] fun w => q (e.1.symm w) * θ e w := by
  set u : atlas ℂ X → ℂ → ℂ := fun e w => q (e.1.symm w) * θ e w
  have hu : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target,
      MeromorphicAt (u e) z ∧ 0 ≤ meromorphicOrderAt (u e) z := by
    intro e z hz
    obtain ⟨hm, hord⟩ := meromorphicAt_of_mem_atlas hq e hz
    have hθm := (analyticAt_coefficient hθ e hz).meromorphicAt
    refine ⟨hm.mul hθm, ?_⟩
    set φ : atlas ℂ X := ⟨chartAt ℂ (e.1.symm z), chart_mem_atlas ℂ _⟩
    have hzs : z ∈ (e.1.symm.trans φ.1).source := by
      simp [hz, φ, mem_chart_source ℂ (e.1.symm z)]
    refine le_of_le_of_eq (ho (e.1.symm z)) ((meromorphicOrderAt_mul hm hθm).trans ?_).symm
    rw [hord, meromorphicOrderAt_coefficient hθ φ e hzs]
    rfl
  have hspec : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target,
      AnalyticAt ℂ (extendedValue e.1.target (u e)) z ∧
        extendedValue e.1.target (u e) =ᶠ[𝓝[≠] z] u e := fun e z hz =>
    extendedValue_spec e.1.open_target (fun z hz => (hu e z hz).1) (fun z hz => (hu e z hz).2) hz
  refine ⟨fun e => extendedValue e.1.target (u e), fun e e' =>
    ⟨fun z hz => (hspec e z hz).1.differentiableAt.differentiableWithinAt,
      fun z hz => if_neg hz, fun z hz => ?_⟩, fun e z hz => (hspec e z hz).2⟩
  set τ := e'.1.symm.trans e.1
  have hz' : z ∈ e'.1.target ∧ τ z ∈ e.1.target := by
    simp only [τ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_apply] at hz ⊢
    exact ⟨hz.1, e.1.map_source hz.2⟩
  have hτ : AnalyticAt ℂ τ z :=
    (differentiableOn_transition e e').analyticAt (τ.open_source.mem_nhds hz)
  have hleft := (hspec e' z hz'.1).1.continuousAt
  have hright : ContinuousAt (fun w => extendedValue e.1.target (u e) (τ w) * deriv τ w) z :=
    (ContinuousAt.comp (hspec e (τ z) hz'.2).1.continuousAt hτ.continuousAt).mul
      hτ.deriv.continuousAt
  have hτne : Tendsto τ (𝓝[≠] z) (𝓝[≠] τ z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hτ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (τ.open_source.mem_nhds hz)]
      with w hw hws h
    exact hw (τ.injOn hws hz (mem_singleton_iff.1 h))
  refine tendsto_nhds_unique (hleft.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
    ((hright.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))).congr' ?_)
  filter_upwards [(hspec e' z hz'.1).2, hτne.eventually (hspec e (τ z) hz'.2).2,
    mem_nhdsWithin_of_mem_nhds (τ.open_source.mem_nhds hz)] with w h1 h2 hw
  rw [h1, h2]
  simp only [τ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage] at hw
  have hτw : e.1.symm (τ w) = e'.1.symm w := by simp [τ, e.1.left_inv hw.2]
  simp only [u, hτw, mul_assoc]
  exact congrArg _ ((hθ e e').2.2 w (by simp [hw.1, hw.2])).symm

variable [CompactSpace X]

/-- Either polar parts free of pairings attain the full length at a point, or a form vanishes to
one less than the length there and to the full lengths at the other points. -/
theorem exists_sharp_or_exists_form {s : Finset X} {A : X → ℕ} (x : s) (j : Fin (A x))
    (hj : (j : ℕ) + 1 = A x) :
    (∃ v, principalPairing s A v = 0 ∧ v ⟨x, j⟩ ≠ 0) ∨
      ∃ θ : RiemannSurface.holomorphicOneForms X,
        (∀ y : s, y ≠ x → ((A y : ℤ) : WithTop ℤ) ≤
          meromorphicOrderAt (θ.1 ⟨chartAt ℂ y.1, chart_mem_atlas ℂ y.1⟩) (chartAt ℂ y.1 y.1)) ∧
        meromorphicOrderAt (θ.1 ⟨chartAt ℂ x.1, chart_mem_atlas ℂ x.1⟩) (chartAt ℂ x.1 x.1) =
          (((j : ℕ) : ℤ) : WithTop ℤ) := by
  classical
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  have hmem : LinearMap.proj (⟨x, j⟩ : Σ y : s, Fin (A y)) ∈
      (LinearMap.ker (principalPairing s A)).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun v hv => h v (LinearMap.mem_ker.1 hv)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨L, hL⟩ := hmem
  set θ := (Module.evalEquiv ℂ (RiemannSurface.holomorphicOneForms X)).symm L
  have hcoef : ∀ k : (Σ y : s, Fin (A y)),
      taylorCoefficient k.1.1 k.2 θ = if k = ⟨x, j⟩ then 1 else 0 := fun k => by
    rw [Module.apply_evalEquiv_symm_apply]
    have := LinearMap.congr_fun hL (Pi.single k (1 : ℂ))
    simpa [principalPairing, Fintype.linearCombination_apply_single, Pi.single_apply,
      eq_comm] using this
  have hθ : ∀ y : s, AnalyticAt ℂ (θ.1 ⟨chartAt ℂ y.1, chart_mem_atlas ℂ y.1⟩)
      (chartAt ℂ y.1 y.1) := fun y => analyticAt_coefficient θ.2 _ (mem_chart_target ℂ y.1)
  have hzero : ∀ k : (Σ y : s, Fin (A y)), k ≠ ⟨x, j⟩ → iteratedDeriv k.2
      (θ.1 ⟨chartAt ℂ k.1.1, chart_mem_atlas ℂ k.1.1⟩) (chartAt ℂ k.1.1 k.1.1) = 0 := fun k hk => by
    simpa [taylorCoefficient, hk, Nat.factorial_ne_zero] using hcoef k
  refine ⟨θ, fun y hy => ?_, ?_⟩
  · have hle := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := A y) (hθ y)).2
      fun i hi => hzero ⟨y, ⟨i, hi⟩⟩ fun h => hy (congrArg Sigma.fst h)
    rw [(hθ y).meromorphicOrderAt_eq]
    revert hle
    cases analyticOrderAt (θ.1 ⟨chartAt ℂ y.1, chart_mem_atlas ℂ y.1⟩) (chartAt ℂ y.1 y.1) <;>
      simp
  · have heq : analyticOrderAt (θ.1 ⟨chartAt ℂ x.1, chart_mem_atlas ℂ x.1⟩) (chartAt ℂ x.1 x.1) =
        ((j : ℕ) : ℕ∞) := by
      rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf := hθ x)]
      refine ⟨fun i hi => hzero ⟨x, ⟨i, by omega⟩⟩ fun h => ?_, ?_⟩
      · have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
        simp only at this
        omega
      · intro h0
        have := hcoef ⟨x, j⟩
        simp [taylorCoefficient, h0] at this
    rw [(hθ x).meromorphicOrderAt_eq, heq]
    rfl

end StableMappingClass.Moduli
