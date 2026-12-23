/-
Elementary properties of refinements and open maps of conically smooth stratified spaces.
-/
import Canon.Lemmas.Topology.Conical.Locus
import Canon.Topology.Stratified.Conical.Refinement

/-!
# Immersions of strata

Whether a map immerses strata may be checked in one chart through each point of the space, and it
does not depend on the charts used. So identities and isomorphisms are refinements, and
refinements and open maps compose.

## Main results

* `Topology.ImmersesStrata.of_forall_exists`, `Topology.ImmersesStrata.injective`.
* `Topology.ImmersesStrata.comp`, `Topology.IsRefinement.comp`,
  `Topology.IsOpenStratifiedMorphism.comp`.
* `Topology.isRefinement_id`, `Topology.isRefinement_of_inverse`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

variable {X Y Z : ConicallySmoothStratifiedSpace} {f : X.carrier → Y.carrier}

/-- Two charts centred at the same point differ along their cone-loci by a map with injective
derivative. -/
theorem exists_injective_transition
    {φ ψ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)
    (hψ : ψ ∈ X.charts) {p₀ : EuclideanSpace ℝ (Fin φ.dim)} {q₀ : EuclideanSpace ℝ (Fin ψ.dim)}
    (h₀ : φ.map (p₀, OpenCone.apex) = ψ.map (q₀, OpenCone.apex)) :
    ∃ (h : EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin ψ.dim))
      (D : EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim)),
      h p₀ = q₀ ∧ (∀ᶠ p in 𝓝 p₀, φ.map (p, OpenCone.apex) = ψ.map (h p, OpenCone.apex)) ∧
        HasFDerivAt h D p₀ ∧ Function.Injective D := by
  obtain ⟨h, D, hp, he, hD⟩ := isConicallySmoothMap_id.exists_hasFDerivAt hφ hψ h₀
  obtain ⟨k, D', -, hke, hD'⟩ := isConicallySmoothMap_id.exists_hasFDerivAt hψ hφ h₀.symm
  refine ⟨h, D, hp, he, hD, injective_of_eventually_leftInverse hD (hp ▸ hD') ?_⟩
  filter_upwards [he, hD.continuousAt.eventually (hp ▸ hke)] with p hp' hq
  exact congrArg Prod.fst ((X.str.isOpenEmbedding_map hφ).injective (hp'.trans hq)).symm

/-- To immerse the strata it is enough to do so at one chart centred at each point. -/
theorem ImmersesStrata.of_forall_exists
    (hf : ∀ x, ∃ φ ∈ X.charts, ∃ p₀ : EuclideanSpace ℝ (Fin φ.dim),
      φ.map (p₀, OpenCone.apex) = x ∧ ∃ ψ ∈ Y.charts,
        ∃ (h : EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin ψ.dim))
          (D : EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim)),
          (∀ᶠ p in 𝓝 p₀, f (φ.map (p, OpenCone.apex)) = ψ.map (h p, OpenCone.apex)) ∧
            HasFDerivAt h D p₀ ∧ Function.Injective D) :
    ImmersesStrata f := by
  intro τ hτ p
  obtain ⟨φ, hφ, p₀, hp₀, ψ, hψ, h, D, he, hD, hi⟩ := hf (τ.map (p, OpenCone.apex))
  obtain ⟨k, D', hk, hke, hD', hi'⟩ := exists_injective_transition hτ hφ hp₀.symm
  subst hk
  refine ⟨ψ, hψ, h ∘ k, D.comp D', ?_, hD.comp p hD', hi.comp hi'⟩
  filter_upwards [hke, hD'.continuousAt.eventually he] with v hv hw
  exact (congrArg f hv).trans hw

/-- In any pair of centred charts the derivative of a map which immerses strata is injective. -/
theorem ImmersesStrata.injective (hf : ImmersesStrata f)
    {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)
    {ψ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} (hψ : ψ ∈ Y.charts)
    {p₀ : EuclideanSpace ℝ (Fin φ.dim)}
    {h : EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin ψ.dim)}
    {D : EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim)}
    (he : ∀ᶠ p in 𝓝 p₀, f (φ.map (p, OpenCone.apex)) = ψ.map (h p, OpenCone.apex))
    (hD : HasFDerivAt h D p₀) : Function.Injective D := by
  obtain ⟨χ, hχ, k, D', hke, hD', hi⟩ := hf φ hφ p₀
  obtain ⟨T, DT, -, hTe, hDT, hiT⟩ :=
    exists_injective_transition hχ hψ (hke.self_of_nhds.symm.trans he.self_of_nhds)
  have heq : h =ᶠ[𝓝 p₀] T ∘ k := by
    filter_upwards [he, hke, hD'.continuousAt.eventually hTe] with p hp hq hr
    exact congrArg Prod.fst ((Y.str.isOpenEmbedding_map hψ).injective
      (hp.symm.trans (hq.trans hr)))
  rw [hD.unique ((hDT.comp p₀ hD').congr_of_eventuallyEq heq)]
  exact hiT.comp hi

theorem ImmersesStrata.comp {g : Y.carrier → Z.carrier} (hg : ImmersesStrata g)
    (hf : ImmersesStrata f) : ImmersesStrata (g ∘ f) := by
  intro φ hφ p₀
  obtain ⟨ψ, hψ, h, D, heq, hD, hinj⟩ := hf φ hφ p₀
  obtain ⟨χ, hχ, k, D', heq', hD', hinj'⟩ := hg ψ hψ (h p₀)
  refine ⟨χ, hχ, k ∘ h, D'.comp D, ?_, hD'.comp p₀ hD, hinj'.comp hinj⟩
  filter_upwards [heq, hD.continuousAt.eventually heq'] with p hp hp'
  exact (congrArg g hp).trans hp'

/-- Refinements compose. -/
theorem IsRefinement.comp {g : Y.carrier → Z.carrier} (hg : IsRefinement g) (hf : IsRefinement f) :
    IsRefinement (g ∘ f) :=
  ⟨hg.1.comp hf.1, hg.2.1.comp hf.2.1, hg.2.2.comp hf.2.2⟩

/-- Open maps compose. -/
theorem IsOpenStratifiedMorphism.comp {g : Y.carrier → Z.carrier}
    (hg : IsOpenStratifiedMorphism g) (hf : IsOpenStratifiedMorphism f) :
    IsOpenStratifiedMorphism (g ∘ f) :=
  ⟨hg.1.comp hf.1, hg.2.1.comp hf.2.1, hg.2.2.comp hf.2.2⟩

/-- A conically smooth map with a conically smooth inverse is a refinement. -/
theorem isRefinement_of_inverse (hf : IsConicallySmoothMap f) {g : Y.carrier → X.carrier}
    (hg : IsConicallySmoothMap g) (hl : Function.LeftInverse g f)
    (hr : Function.RightInverse g f) : IsRefinement f := by
  obtain ⟨F, hF⟩ := hf.1
  obtain ⟨G, hG⟩ := hg.1
  refine ⟨hf, (Homeomorph.mk ⟨f, g, hl, hr⟩ (hF ▸ F.toContinuousMap.continuous)
    (hG ▸ G.toContinuousMap.continuous)).isHomeomorph, fun φ hφ p₀ => ?_⟩
  obtain ⟨ψ, hψ, q₀, hq₀⟩ := Y.str.exists_locus_chart (f (φ.map (p₀, OpenCone.apex)))
  obtain ⟨h, D, hh, he, hD⟩ := hf.exists_hasFDerivAt hφ hψ hq₀.symm
  obtain ⟨k, D', -, hke, hD'⟩ := hg.exists_hasFDerivAt hψ hφ
    (q₀ := p₀) ((congrArg g hq₀).trans (hl _))
  refine ⟨ψ, hψ, h, D, he, hD, injective_of_eventually_leftInverse hD (hh ▸ hD') ?_⟩
  filter_upwards [he, hD.continuousAt.eventually (hh ▸ hke)] with p hp hq
  exact congrArg Prod.fst ((X.str.isOpenEmbedding_map hφ).injective
    (((hl _).symm.trans (congrArg g hp)).trans hq)).symm

/-- The identity is a refinement. -/
theorem isRefinement_id : IsRefinement (id : X.carrier → X.carrier) :=
  isRefinement_of_inverse isConicallySmoothMap_id isConicallySmoothMap_id (fun _ => rfl)
    fun _ => rfl

end Topology
