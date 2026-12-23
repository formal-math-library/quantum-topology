/-
Classes of the space of framed curves are detected on the orbits of complex structures.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.HasTransitions
import Canon.Lemmas.StableMappingClass.Recon.Structures.MarkCoordinatesExistence
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.SmallLifts

/-!
# Injectivity on framed curves

For a capped surface of genus `G` with `n` discs the map from the orbits of families of complex
structures to the space of framed curves is injective in complex cohomology: the space is a
manifold with coordinates at the marks near compact sets, its small smooth simplices lift, and
two lifts have one orbit.  Through the model of the
group by the orbits its classes inject into those of the mapping class group.

## Main results

* `StableMappingClass.Recon.injective_cohomologyMap_orbitsToSing`: injectivity on the orbits.
* `StableMappingClass.Recon.injective_groupClass_orbitsToSing`: injectivity into the group.
-/

open CategoryTheory Set Function HigherBord AlgebraicTopology
open StableMappingClass.Classifying StableMappingClass.Moduli
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] {o' : Manifold.Orientation (𝓡 2) X}
  {G n : ℕ} {κ : QuantumRep.Capping S X n} {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map) (hgen : Surface.genus X = G) (hst : 3 ≤ 2 * G + n)
  {Y : Type} [TopologicalSpace Y] (e : FramedModuli G n ≃ₜ Y)
  (hcont : ∀ (l : ℕ) (g : X → ExtSimplex l → PlaneForm) (hg : (metricClass g₀).good l g),
    Continuous (orbitPoint κ o' hgen hst hg))
  (hn : 0 < n) (hX : Surface.IsOfType X G 0 0)

include hn hX in
/-- **Classes of framed curves are detected on the orbits.** -/
theorem injective_cohomologyMap_orbitsToSing (k : ℕ) :
    Injective fun x : singularCohomologyB ℂ Y ℂ k => cohomologyMap ℂ
      (orbitsToSing κ hg₀ hκ hgen hst (e : C(FramedModuli G n, Y)) hcont) k
      (simplicialClassOfDegree k x) := by
  have hg : 2 < 2 * G + n := by omega
  let := framedChartedSpace hn hg
  have := isManifold_framedModuli hn hg
  have := FramedModuli.t2Space hn hg
  refine fun x y h => sub_eq_zero.1 ?_
  refine eq_zero_of_cohomologyMap_orbitsToSing_eq_zero hg₀ hκ hgen hst e hn
    (hasTransitions hn hg (hasRigidSlices_succ hn hg)) (hasSmallLifts hn hg hX hg₀ fun K hK =>
      exists_markCoordinates hn hg (hasRigidSlices hg) (hasRigidSlices_succ hn hg) hK) ?_
  rw [map_sub, map_sub]
  exact sub_eq_zero.2 h

include hn hX in
/-- **Classes of framed curves inject into those of the group** modelled by the orbits. -/
theorem injective_groupClass_orbitsToSing {H : Type} [Group H]
    {f : metricOrbits o κ hg₀ ⟶ barSSet H} (hf : ∀ k, Bijective (cohomologyMap ℂ f k)) (k : ℕ) :
    Injective fun a : singularCohomologyB ℂ Y ℂ k =>
      groupClass hf (orbitsToSing κ hg₀ hκ hgen hst (e : C(FramedModuli G n, Y)) hcont) k
        (ComplexCohomology.of k a) := fun a b h => by
  refine injective_cohomologyMap_orbitsToSing hg₀ hκ hgen hst e hcont hn hX k ?_
  have h' := (modelEquiv hf k).symm.injective h
  have hof : ∀ x : singularCohomologyB ℂ Y ℂ k,
      simplicialClass k (ComplexCohomology.of k x) = simplicialClassOfDegree k x := fun x =>
    congrArg (simplicialClassOfDegree k) (DirectSum.component.lof_self ℂ k x)
  simpa only [LinearMap.comp_apply, hof] using h'

end StableMappingClass.Recon
