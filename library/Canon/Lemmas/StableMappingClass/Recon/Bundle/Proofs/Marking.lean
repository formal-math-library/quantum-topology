/-
The groups of the bundles of a moving point in the model of the surface word.
-/
import Canon.Lemmas.StableMappingClass.Closing.Bridge.Proofs.CappedAction
import Canon.Lemmas.StableMappingClass.Kappa.SplitChains
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.Surface

/-!
# The groups of the bundles in the model

Let a disc cap a surface with one boundary circle, and let a marking read the mapping class group
as the stabiliser of the surface word.  Then the loops of the capped surface at a point of the
disc have a marking in which the groups of the two bundles of a moving point are the extensions
of the stabiliser by the surface group and by the free group, the inclusion is the map closing
the surface, and the inclusions and projections correspond.

## Main results

* `StableMappingClass.Recon.exists_cappedMarking`: the marking at the point.
* `StableMappingClass.Recon.exists_modelIsos`: the isomorphisms of groups.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open FundamentalGroup (circleLoop fromPath fundamentalGroupMulEquivOfPath)
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (pointedAct FreeOver SurfaceBundle toClosed)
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

omit [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
include hci hcr hκ1 hμ in
/-- **The marking at a point joined to the boundary**: the inclusion is the passage to the surface
group. -/
theorem exists_cappedMarking [PathConnectedSpace S] :
    ∃ ν : FundamentalGroup X p ≃* surfaceGroup g,
      ∀ w, ν (inclusionHom κ δ w) = PresentedGroup.mk {surfaceRelator g} (μ w) := by
  obtain ⟨cκ, hcκi, hcκr, hcκ⟩ := exists_boundaryCircle κ
  have h1 : cκ 1 = c 1 := κ.injective_map ((hcκ 1).trans hκ1)
  have hD : IsOpenEmbedding (κ.disc 0) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (κ.contMDiff_disc 0).continuous
      (κ.injective_disc 0) (Manifold.isOpenMap_of_bijective_mfderiv
        ((κ.contMDiff_disc 0).of_le (by simp)) (κ.bijective_mfderiv_disc 0))
  obtain ⟨μ₀, hμ₀⟩ := exists_mulEquiv_presentedGroup_of_disc hD
    ⟨κ.map, κ.contMDiff_map.continuous⟩
    (κ.contMDiff_map.continuous.isClosedEmbedding κ.injective_map).isEmbedding (range_map_eq κ)
    cκ hcκ h1 μ hμ fun H _ f => ⟨fun hf => apply_circleLoop_eq_one_of_range_subset hci rfl h1
      (by rw [hcr, hcκr]) f hf, fun hf => apply_circleLoop_eq_one_of_range_subset hcκi h1 rfl
      (by rw [hcr, hcκr]) f hf⟩
  refine ⟨(fundamentalGroupMulEquivOfPath δ).trans μ₀, fun w => ?_⟩
  rw [← hμ₀]
  refine congrArg μ₀ ?_
  have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply δ.symm
    (FundamentalGroup.map ⟨κ.map, κ.contMDiff_map.continuous⟩ (c 1) w)
  rwa [Path.symm_symm] at h

variable {g₀ : MetricField X} (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  [PreconnectedSpace X] {o' : Manifold.Orientation (𝓡 2) X} (hκ : o.Preserves o' κ.map)
  (hne : (range κ.map)ᶜ.Nonempty) (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map) (hx₀ : c 1 ∈ (𝓡∂ 2).boundary S)
  (hδ : ∀ t, δ t ∈ closure (range κ.map)ᶜ)
  (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)

omit [CompactSpace X] in
include hci hcr hκ1 hμ in
/-- **The groups of the bundles in the model.** -/
theorem exists_modelIsos [PathConnectedSpace S]
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx₀ μ φ) :
    ∃ (ν : FundamentalGroup X p ≃* surfaceGroup g)
      (eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
        SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))))
      (eB : (borderedPoint κ hg₀ hκ hne hx₀).bundleGroup ≃*
        FreeOver (MonoidHom.id (wordStabilizer g))),
      (SemidirectProduct.rightHom.comp eC.toMonoidHom =
          E.toMonoidHom.comp SemidirectProduct.rightHom ∧
        eC.toMonoidHom.comp SemidirectProduct.inr = SemidirectProduct.inr.comp E.toMonoidHom ∧
        eC.toMonoidHom.comp SemidirectProduct.inl = SemidirectProduct.inl.comp ν.toMonoidHom) ∧
      SemidirectProduct.rightHom.comp eB.toMonoidHom =
        E.toMonoidHom.comp SemidirectProduct.rightHom ∧
      eC.toMonoidHom.comp (pointInclusion κ hg₀ hκ hne hp hcap hx₀ δ hδ).hom =
        (toClosed (MonoidHom.id (wordStabilizer g))).comp eB.toMonoidHom ∧
      ∀ w φ, eC ⟨inclusionHom κ δ w, φ⟩ = ⟨PresentedGroup.mk {surfaceRelator g} (μ w), E φ⟩ ∧
        eB ⟨w, φ⟩ = ⟨μ w, E φ⟩ := by
  obtain ⟨ν, hν⟩ := exists_cappedMarking κ hci hcr hκ1 μ hμ δ
  have hsurj : Surjective (inclusionHom κ δ) := fun y => by
    obtain ⟨v, hv⟩ := PresentedGroup.mk_surjective _ (ν y)
    exact ⟨μ.symm v, ν.injective (by rw [hν, μ.apply_symm_apply, hv])⟩
  have hB : ∀ φ w, μ (boundaryAction (o := o) hx₀ φ w) = (E φ : MulAut _) (μ w) := fun φ w => by
    rw [hE]
    show _ = μ (boundaryAction (o := o) hx₀ φ (μ.symm (μ w)))
    rw [μ.symm_apply_apply]
  have hC : ∀ φ y, ν ((cappedPoint κ hg₀ hκ hne hp hcap).hom φ y) =
      pointedAct g (E φ) (ν y) := fun φ y => by
    obtain ⟨w, rfl⟩ := hsurj y
    rw [hν, Kappa.pointedAct_mk, ← hB, ← hν]
    exact congrArg ν (DFunLike.congr_fun
      (inclusionHom_equivariant κ hκ hp hcap hx₀ δ hδ φ) w).symm
  let eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))) :=
    SemidirectProduct.congr ν E fun φ => MulEquiv.ext fun y => hC φ y
  let eB : (borderedPoint κ hg₀ hκ hne hx₀).bundleGroup ≃*
      FreeOver (MonoidHom.id (wordStabilizer g)) :=
    SemidirectProduct.congr μ E fun φ => MulEquiv.ext fun w => hB φ w
  refine ⟨ν, eC, eB, ⟨rfl, ?_, ?_⟩, rfl, ?_, fun w φ => ⟨SemidirectProduct.ext (hν w) rfl, rfl⟩⟩
  · exact MonoidHom.ext fun φ => SemidirectProduct.ext (map_one ν) rfl
  · exact MonoidHom.ext fun y => SemidirectProduct.ext rfl (map_one E)
  · exact MonoidHom.ext fun z => SemidirectProduct.ext (hν z.left) rfl

end StableMappingClass.Recon
