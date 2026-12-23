/-
The derivative of the frame exponent along a motion of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.DualLoops
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.FrameDerivative
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Periods
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface

/-!
# The variation of the frame exponent

Along a motion with expansions `ℓ` of a smooth path of pointed curves the exponent comparing the
frames of two Lagrangian subgroups `L`, `L'` has the derivative `(1 / 6) ∑ Res ((S_L' - S_L) ℓ)`.
The periods of the forms normalised on `L` vary by Rauch's formula, and the eigenvalue `1` of
`R⁻¹ R̄` has constant multiplicity, as the pairing of the two subgroups is constant; so the frame
argument is continuous.

## Main results

* `FarTopology.ConformalBlocks.hasDerivAt_frameExponent_periods`: the derivative.
* `FarTopology.ConformalBlocks.hasDerivAt_of_isFrameExponent`: the same for the exponents.
-/

open Set Filter AlgebraicTopology BordismB StableMappingClass.Moduli
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace FarTopology.ConformalBlocks

open FrameCocycle

variable {T : MarkedSurface}

variable {m : ℕ} {c : ℝ → PointedCurve T m} {t : ℝ}

/-- **The variation of the frame exponent**: along a motion with expansions `ℓ` the exponent of
the periods over a basis of `L'` of a smooth family of holomorphic forms with unit periods on a
basis of `L` has the derivative `(1 / 6) ∑ Res ((S_L' - S_L) ℓ)`. -/
theorem hasDerivAt_frameExponent_periods (hc : PointedCurve.IsSmoothPath c)
    {V : ∀ y : T.surface.carrier, TangentSpace (𝓡 2) y} {ℓ : PointIndex T m → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion c t V ℓ)
    {L L' : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)}
    (hL : T.surface.IsCupLagrangian L) (hL' : T.surface.IsCupLagrangian L') {n : ℕ}
    {a b : Fin n → singularCohomologyB ℤ T.surface.carrier ℤ 1}
    (hal : LinearIndependent ℤ a) (ha : Submodule.span ℤ (range a) = L)
    (hbl : LinearIndependent ℤ b) (hb : Submodule.span ℤ (range b) = L')
    {γ δ : Fin n → ℝ → T.surface.carrier}
    (hγ : ∀ i, IsDualLoop T.surface (a i) (γ i) ∧
      range (γ i) ⊆ (range fun k => (c t).point k)ᶜ)
    (hδ : ∀ i, IsDualLoop T.surface (b i) (δ i) ∧
      range (δ i) ⊆ (range fun k => (c t).point k)ᶜ)
    {Ω : Fin n → ℝ → CovectorField T.surface.carrier} (hΩ : ∀ j, IsSmoothFormFamilyAt (Ω j) t)
    (hhol : ∀ j, ∀ᶠ τ in 𝓝 t,
      letI := (c τ).complexStructure.chartedSpace
      Ω j τ ∈ holomorphicForms T.surface.carrier)
    (hunit : ∀ i j, ∀ᶠ τ in 𝓝 t, pathIntegral (Ω j τ) (γ i) = if i = j then 1 else 0)
    {σ σ' : PointIndex T m → LaurentSeries ℂ}
    (hσ : ∀ i,
      letI := (c t).complexStructure.chartedSpace
      IsProjectiveConnectionSeries T.surface L ((c t).point i) ((c t).insertion.coord i) (σ i))
    (hσ' : ∀ i,
      letI := (c t).complexStructure.chartedSpace
      IsProjectiveConnectionSeries T.surface L' ((c t).point i) ((c t).insertion.coord i) (σ' i)) :
    HasDerivAt (fun τ => frameExponent (Matrix.of fun i j => pathIntegral (Ω j τ) (δ i)))
      ((1 / 6 : ℂ) * ∑ i, ((σ' i - σ i) * ℓ i).coeff (-1)) t := by
  set R : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun τ => Matrix.of fun i j => pathIntegral (Ω j τ) (δ i)
  have hhΩ : ∀ j y, IsHolomorphicFamilyNear c (Ω j) t y := fun j y =>
    (hΩ j).isHolomorphicFamilyNear (hhol j) y
  have hfamN : ∀ j, ∀ y ∉ range fun i => (c t).point i, IsHolomorphicFamilyNear c (Ω j) t y :=
    fun j y _ => hhΩ j y
  have hspec : ∀ᶠ τ in 𝓝 t, (R τ).det ≠ 0 ∧
      (∀ z ∈ (conjRatio (R τ)).charpoly.roots, ‖z‖ = 1) ∧
      (conjRatio (R τ)).charpoly.rootMultiplicity 1 =
        n - (toComplex (Matrix.of fun i j => (T.cupForm (a j) (b i) : ℝ))).rank := by
    filter_upwards [eventually_all.2 hhol,
      eventually_all.2 fun i => eventually_all.2 (hunit i)] with τ hτ hu
    let := (c τ).complexStructure.chartedSpace
    obtain ⟨g, per, hp⟩ := exists_isPeriodMap (c τ).complexStructure
    exact hp.ratio_spec hL hL' hal ha hbl hb (fun i => (hγ i).1) (fun i => (hδ i).1) hτ hu
  -- the periods are differentiable at the times near `t`
  have hd : ∀ i j, HasDerivAt (fun τ => R τ i j)
      (pathIntegral (formVariation (Ω j) t V) (δ i)) t := fun i j =>
    hasDerivAt_pathIntegral_family (hfamN j) hV (hδ i).1.1 (hδ i).1.2.1 (hδ i).2
  have hcont : ∀ᶠ τ in 𝓝 t, ContinuousAt R τ := by
    have h : ∀ i j, ∀ᶠ τ in 𝓝 t, ContinuousAt (fun τ => R τ i j) τ := fun i j =>
      (hΩ j).eventually_continuousAt_pathIntegral (hδ i).1.1
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (h i)] with τ hτ
    exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => hτ i j
  have hroot := hspec.mono fun τ h => h.2.1
  refine (FrameCocycle.hasDerivAt_frameExponent hd hspec.self_of_nhds.1 hroot
    (continuousAt_frameArgument hcont.self_of_nhds hspec.self_of_nhds.1 hroot
      (hspec.mono fun τ h => h.2.2) hcont)).congr_deriv ?_
  let := (c t).complexStructure.chartedSpace
  have := (c t).complexStructure.isRiemannSurface
  have hC := (c t).complexStructure.hasRegularCharts
  set x : PointIndex T m → T.surface.carrier := fun i => (c t).point i
  have hx : ∀ i, x i ∈ ((c t).insertion.coord i).source := fun i => ((c t).insertion.2 i).2.1
  choose f hf hf0 using fun j i => IsHolomorphicFormOn.exists_isFormExpansion
    (η := Ω j t) (hhol j).self_of_nhds isOpen_univ ((c t).insertion.2 i).1 (hx i) (mem_univ _)
    ((c t).insertion.2 i).2.2
  choose d hd' hd0 using fun j i =>
    exists_isFormExpansion_formVariation hc i (hhΩ j (x i)) hV (hf j i)
  exact trace_inv_mul_eq_sum_residues hC (c t).complexStructure.contMDiffOn_chart
    (x := x) (c t).insertion.point_injective (fun i => ((c t).insertion.2 i).1) hx
    (fun i => ((c t).insertion.2 i).2.2)
    (fun θ hθ h => eq_zero_of_hasZeroPeriods_compl (c t).complexStructure hL (finite_range x) hθ h)
    ha (fun k => hb ▸ Submodule.subset_span (mem_range_self k)) hγ hδ
    (fun j => (hhol j).self_of_nhds)
    (fun k j => (hunit k j).self_of_nhds) (fun k j => rfl) hspec.self_of_nhds.1
    (fun j => isHolomorphicFormOn_formVariation (hfamN j) hV)
    (fun k j => (hasDerivAt_pathIntegral_family (hfamN j) hV (hγ k).1.1 (hγ k).1.2.1
      (hγ k).2).unique ((hasDerivAt_const t _).congr_of_eventuallyEq (hunit k j)))
    (fun k j => rfl) hf (fun j i => ⟨hd' j i, hd0 j i⟩) hσ hσ'

/-- **The variation of the exponents** of `L` and `L'`: where smooth families of holomorphic forms
with unit periods on every basis of `L` exist. -/
theorem hasDerivAt_of_isFrameExponent (hc : PointedCurve.IsSmoothPath c)
    {V : ∀ y : T.surface.carrier, TangentSpace (𝓡 2) y} {ℓ : PointIndex T m → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion c t V ℓ)
    {L L' : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)}
    (hL : T.surface.IsCupLagrangian L) (hL' : T.surface.IsCupLagrangian L') {Λ : ℝ → ℂ}
    (hΛ : ∀ τ,
      letI := (c τ).complexStructure.chartedSpace
      IsFrameExponent T.surface L L' (Λ τ))
    (hfam : ∀ (n : ℕ) (a : Fin n → singularCohomologyB ℤ T.surface.carrier ℤ 1)
      (γ : Fin n → ℝ → T.surface.carrier), LinearIndependent ℤ a →
      Submodule.span ℤ (range a) = L → (∀ i, IsDualLoop T.surface (a i) (γ i)) →
      ∃ Ω : Fin n → ℝ → CovectorField T.surface.carrier, (∀ j, IsSmoothFormFamilyAt (Ω j) t) ∧
        (∀ j, ∀ᶠ τ in 𝓝 t,
          letI := (c τ).complexStructure.chartedSpace
          Ω j τ ∈ holomorphicForms T.surface.carrier) ∧
        ∀ i j, ∀ᶠ τ in 𝓝 t, pathIntegral (Ω j τ) (γ i) = if i = j then 1 else 0)
    {σ σ' : PointIndex T m → LaurentSeries ℂ}
    (hσ : ∀ i,
      letI := (c t).complexStructure.chartedSpace
      IsProjectiveConnectionSeries T.surface L ((c t).point i) ((c t).insertion.coord i) (σ i))
    (hσ' : ∀ i,
      letI := (c t).complexStructure.chartedSpace
      IsProjectiveConnectionSeries T.surface L' ((c t).point i) ((c t).insertion.coord i) (σ' i)) :
    HasDerivAt Λ ((1 / 6 : ℂ) * ∑ i, ((σ' i - σ i) * ℓ i).coeff (-1)) t := by
  obtain ⟨-, -, -, n, -, ⟨a, b, γ₀, δ₀, -, hal, ha, hbl, hb, hloop, -, -⟩, -⟩ := hΛ t
  have hfin := finite_range fun k => (c t).point k
  choose γ hγ using fun i => (hloop i).1.exists_compl hfin
  choose δ hδ using fun i => (hloop i).2.exists_compl hfin
  obtain ⟨Ω, hΩ, hhol, hunit⟩ := hfam n a γ hal ha fun i => (hγ i).1
  refine (hasDerivAt_frameExponent_periods hc hV hL hL' hal ha hbl hb hγ hδ hΩ hhol hunit hσ hσ'
    ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_all.2 hhol, eventually_all.2 fun i => eventually_all.2 (hunit i)]
    with τ hτ hu
  let := (c τ).complexStructure.chartedSpace
  exact (hΛ τ).eq_frameExponent
    ⟨a, b, γ, δ, fun j => Ω j τ, hal, ha, hbl, hb, fun i => ⟨(hγ i).1, (hδ i).1⟩, hτ,
      fun i j => ⟨hu i j, rfl⟩⟩

end FarTopology.ConformalBlocks

end
