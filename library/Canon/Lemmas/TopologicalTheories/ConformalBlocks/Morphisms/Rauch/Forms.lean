/-
Holomorphic forms off finitely many points: removable singularities and periods.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.LoopsAvoid
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Closed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Velocity

/-!
# Holomorphic forms off finitely many points

A form holomorphic off finitely many points whose coefficient extends holomorphically at each of
them is a holomorphic form there too, and as holomorphic forms are closed their periods depend
linearly on the class of the loop.

## Main results

* `FarTopology.ConformalBlocks.exists_mem_holomorphicForms_eq_off`: removable singularities.
* `FarTopology.ConformalBlocks.hasZeroPeriods_of_span`: periods on a spanning family.
-/

open Set Filter StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

section Extension

variable {X : Type*} [TopologicalSpace X] [T1Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- **Removable singularities.**  A form holomorphic off finitely many points, near each of them
the multiple of the differential of a coordinate by a function of it holomorphic there, agrees off
them with a holomorphic form. -/
theorem exists_mem_holomorphicForms_eq_off (hC : HasRegularCharts X) (Q : Finset X)
    {η : CovectorField X} (hη : IsHolomorphicFormOn η (Q : Set X)ᶜ)
    (hnear : ∀ x ∈ Q, ∃ (ξ : OpenPartialHomeomorph X ℂ) (A : ℂ → ℂ),
      ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ x ∈ ξ.source ∧ AnalyticAt ℂ A (ξ x) ∧
        ∀ᶠ y in 𝓝[≠] x, ∀ v, η y v = A (ξ y) * coordinateDifferential ξ y v) :
    ∃ w ∈ holomorphicForms X, ∀ y ∉ Q, w y = η y := by
  classical
  choose ξ A hξ hx hA hn using hnear
  let w : CovectorField X := fun y =>
    if h : y ∈ Q then A y h (ξ y h y) • coordinateDifferential (ξ y h) y else η y
  refine ⟨w, isHolomorphicFormOn_of_locally hC fun x _ => ?_, fun y hy => dif_neg hy⟩
  have hU : IsOpen (Q : Set X)ᶜ := Q.finite_toSet.isClosed.isOpen_compl
  by_cases hxQ : x ∈ Q
  · refine ⟨ξ x hxQ, hξ x hxQ, hx x hxQ, A x hxQ, hA x hxQ, ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.1 ((hn x hxQ).and
      (eventually_notMem_of_finite Q.finite_toSet x))] with y hy v
    by_cases hyx : y = x
    · subst hyx
      simp only [w, dif_pos hxQ]
      rfl
    · obtain ⟨h1, h2⟩ := hy hyx
      simp only [w, dif_neg (show y ∉ Q from h2)]
      exact h1 v
  · have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
    obtain ⟨g, hg, he⟩ := hη.exists_analyticAt hU hφ ⟨mem_chart_source ℂ x, hxQ⟩
    refine ⟨chartAt ℂ x, hφ, mem_chart_source ℂ x, g, hg, ?_⟩
    filter_upwards [he, hU.mem_nhds hxQ] with y hy (hyU : y ∉ Q) v
    simp only [w, dif_neg hyU]
    exact hy v

end Extension

section Periods

open AlgebraicTopology

variable {S : BordismB.ClosedOrientedManifold 2} [ChartedSpace ℂ S.carrier]
  [RiemannSurface S.carrier]

omit [ChartedSpace ℂ S.carrier] [RiemannSurface S.carrier] in
/-- The integral of a combination of forms continuous along the path. -/
theorem pathIntegral_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (η : ι → CovectorField S.carrier)
    {γ : ℝ → S.carrier}
    (h : ∀ i ∈ s, Continuous fun t => η i (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) :
    pathIntegral (∑ i ∈ s, a i • η i) γ = ∑ i ∈ s, a i * pathIntegral (η i) γ := by
  simp only [pathIntegral, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun i hi =>
    ((h i hi).const_mul (a i)).intervalIntegrable 0 1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Finset.sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- A holomorphic form without periods on a spanning family of `L` has none on any loop dual to a
class of `L`. -/
theorem hasZeroPeriods_of_span (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    {g : CovectorField S.carrier} (hg : g ∈ holomorphicForms S.carrier)
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} {ι : Type*}
    {a : ι → singularCohomologyB ℤ S.carrier ℤ 1} (ha : Submodule.span ℤ (range a) = L)
    {γ : ι → ℝ → S.carrier} (hγ : ∀ i, IsDualLoop S (a i) (γ i))
    (h0 : ∀ i, pathIntegral g (γ i) = 0) (U : Set S.carrier) : HasZeroPeriods S g U L := by
  intro b hb δ hδ _
  have hcl := isClosedField_of_mem_holomorphicForms hC hs hg
  rw [hcl.pathIntegral_eq_periodMap hδ]
  have hle : L ≤ LinearMap.ker hcl.periodMap := by
    rw [← ha, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 ((hcl.pathIntegral_eq_periodMap (hγ i)).symm.trans (h0 i))
  exact LinearMap.mem_ker.1 (hle hb)

end Periods

end FarTopology.ConformalBlocks

end
