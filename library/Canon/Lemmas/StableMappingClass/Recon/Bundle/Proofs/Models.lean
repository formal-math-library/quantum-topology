/-
The models of the groups of the bundles of a moving point.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Invariance
import Canon.Lemmas.StableMappingClass.GroupCompletion.Cohomology
import Canon.Lemmas.StableMappingClass.Recon.Bridge.StrictSquare
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Fibre
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.Marking

/-!
# The bundles of a moving point as models of the groups of the surface word

When the families of diffeomorphisms and the lifted simplices fill, the orbits of families of
metrics and the total spaces of the two bundles have the cohomology of the stabiliser of the
surface word and of its extensions by the surface group and by the free group, with the
projections lying exactly over the projection of the groups, the inclusion of the bordered
surface closing the surface, the section of the point and the fibres the two inclusions.

## Main results

* `StableMappingClass.Recon.exists_models`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Set Filter Topology
open Function HigherBord
open StableMappingClass.Classifying
open FundamentalGroup (circleLoop fromPath)
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (FreeOver SurfaceBundle toClosed)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] (κ : QuantumRep.Capping S X 1) {g : ℕ}
  {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
  (hκ1 : κ.disc 0 (Surface.circlePlane 1) = κ.map (c 1))
  (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
  (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
  {p : X} (δ : Path p (κ.map (c 1)))
  {g₀ : MetricField X} (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  [PreconnectedSpace X] {o' : Manifold.Orientation (𝓡 2) X} (hκ : o.Preserves o' κ.map)
  (hne : (range κ.map)ᶜ.Nonempty) (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map) (hx₀ : c 1 ∈ (𝓡∂ 2).boundary S)
  (hδ : ∀ t, δ t ∈ closure (range κ.map)ᶜ)
  (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)

include hci hcr hκ1 hμ in
/-- **The bundles as models.** -/
theorem exists_models (k : Type) [Field k] [PathConnectedSpace S] [PathConnectedSpace X]
    (hfill : FillsDiffeoFamilies o) (hX : SSet.trivialFibrations (toUnit (PathCover p)))
    (hS : SSet.trivialFibrations (toUnit (PathCover (c 1))))
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx₀ μ φ) :
    ∃ (ν : FundamentalGroup X p ≃* surfaceGroup g)
      (eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
        SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))))
      (eB : (borderedPoint κ hg₀ hκ hne hx₀).bundleGroup ≃*
        FreeOver (MonoidHom.id (wordStabilizer g)))
      (fQ : metricOrbits o κ hg₀ ⟶ barSSet (Surface.Mod o (∅ : Set S)))
      (fC : (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶
        barSSet (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup)
      (fU : (borderedPoint κ hg₀ hκ hne hx₀).total ⟶
        barSSet (borderedPoint κ hg₀ hκ hne hx₀).bundleGroup),
      ((metricAction κ hg₀ hκ hne).freeQuotient.IsClassifying fQ ∧
        (cappedPoint κ hg₀ hκ hne hp hcap).lifted.freeQuotient.IsClassifying fC ∧
        (borderedPoint κ hg₀ hκ hne hx₀).lifted.freeQuotient.IsClassifying fU) ∧
      (∀ n, Bijective (cohomologyMap k (fQ ≫ barMap E.toMonoidHom) n) ∧
        Bijective (cohomologyMap k (fC ≫ barMap eC.toMonoidHom) n) ∧
        Bijective (cohomologyMap k (fU ≫ barMap eB.toMonoidHom) n)) ∧
      ((fC ≫ barMap eC.toMonoidHom) ≫ barMap SemidirectProduct.rightHom =
          (cappedPoint κ hg₀ hκ hne hp hcap).proj ≫ fQ ≫ barMap E.toMonoidHom ∧
        (fU ≫ barMap eB.toMonoidHom) ≫ barMap SemidirectProduct.rightHom =
          (borderedPoint κ hg₀ hκ hne hx₀).proj ≫ fQ ≫ barMap E.toMonoidHom) ∧
      (∀ n, cohomologyMap k ((pointInclusion κ hg₀ hκ hne hp hcap hx₀ δ hδ).totalMap ≫
          fC ≫ barMap eC.toMonoidHom) n =
        cohomologyMap k ((fU ≫ barMap eB.toMonoidHom) ≫
          barMap (toClosed (MonoidHom.id (wordStabilizer g)))) n) ∧
      (∀ n, cohomologyMap k ((cappedPoint κ hg₀ hκ hne hp hcap).baseSection ≫
          fC ≫ barMap eC.toMonoidHom) n =
        cohomologyMap k ((fQ ≫ barMap E.toMonoidHom) ≫ barMap SemidirectProduct.inr) n) ∧
      (∀ fY, (PathCover.action p).freeQuotient.IsClassifying fY → ∀ e n,
        cohomologyMap k ((cappedPoint κ hg₀ hκ hne hp hcap).fibreInclusion e ≫
            fC ≫ barMap eC.toMonoidHom) n =
          cohomologyMap k ((fY ≫ barMap ν.toMonoidHom) ≫ barMap SemidirectProduct.inl) n) ∧
      ∀ w φ, eC ⟨inclusionHom κ δ w, φ⟩ = ⟨PresentedGroup.mk {surfaceRelator g} (μ w), E φ⟩ ∧
        eB ⟨w, φ⟩ = ⟨μ w, E φ⟩ := by
  obtain ⟨ν, eC, eB, ⟨hCr, hCs, hCl⟩, hBr, hinc, hval⟩ :=
    exists_modelIsos κ hci hcr hκ1 μ hμ δ hg₀ hκ hne hp hcap hx₀ hδ E hE
  have hM := trivialFibrations_toUnit_metricClass hg₀
  have hK : SSet.trivialFibrations (toUnit (metricAction κ hg₀ hκ hne).kernel) :=
    trivialFibrations_kernel_of_fills hfill _ rfl HEq.rfl
  obtain ⟨fQ, hfQ, hfQ'⟩ := (metricAction κ hg₀ hκ hne).exists_classifyingMap hM hK
  obtain ⟨fC, hfC, hCsq⟩ :=
    (cappedPoint κ hg₀ hκ hne hp hcap).exists_classifyingMap_over hfQ
  obtain ⟨fU, hfU, hBsq⟩ := (borderedPoint κ hg₀ hκ hne hx₀).exists_classifyingMap_over hfQ
  have bij : ∀ {Z : SSet.{0}} {G H : Type} [Group G] [Group H] {f : Z ⟶ barSSet G} (e : G ≃* H),
      SSet.trivialFibrations f → ∀ n, Bijective (cohomologyMap k (f ≫ barMap e.toMonoidHom) n) :=
    fun e hf n => bijective_cohomologyMap_comp_barMap
      (IsHomologyIso.bijective_cohomologyMap (isHomologyIso_of_trivialFibrations k hf) n) e
  exact ⟨ν, eC, eB, fQ, fC, fU, ⟨hfQ, hfC, hfU⟩, fun n =>
    ⟨bij E hfQ' n, bij eC ((cappedPoint κ hg₀ hκ hne hp hcap).trivialFibrations_of_isClassifying
      hM hK hX hfC) n, bij eB
        ((borderedPoint κ hg₀ hκ hne hx₀).trivialFibrations_of_isClassifying hM hK hS hfU) n⟩,
    ⟨comp_barMap_square hCr hCsq, comp_barMap_square hBr hBsq⟩,
    cohomologyMap_model_natural hinc.symm
      ((pointInclusion κ hg₀ hκ hne hp hcap hx₀ δ hδ).nonempty_homotopy hfU hfC),
    cohomologyMap_model_natural hCs.symm
      ((cappedPoint κ hg₀ hκ hne hp hcap).nonempty_homotopy_baseSection hfC hfQ),
    fun fY hfY e => cohomologyMap_model_natural hCl.symm
      ((cappedPoint κ hg₀ hκ hne hp hcap).nonempty_homotopy_fibre e hfY hfC), hval⟩

end StableMappingClass.Recon
