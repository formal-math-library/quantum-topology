/-
Isotopies of systems of circles are realised by the diagram they start from.
-/
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.Slides.RealisedSystems

/-!
# Realised isotopies

An isotopy of a system of circles of a balanced diagram extends to an isotopy of compact support of
the surface; undoing it carries the end of the isotopy back to the circles of the diagram.  So
the end is realised by the diagram itself.

## Main results

* `Sutured.BalancedDiagram.realises_of_isSmoothCircleIsotopy`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology FloerAnalysis

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {fam oth : ∀ E : BalancedDiagram γ, Fin E.size → Circle → E.Surface}

/-- **An isotopy of a system is realised** by the diagram where it starts. -/
theorem realises_of_isSmoothCircleIsotopy {D : BalancedDiagram γ} {n : ℕ}
    {δ : Fin n → Circle → D.Surface} (hfam : Slides.IsCompleteSystem (fam D))
    (hδ : Slides.IsCompleteSystem δ) (h : IsSmoothCircleIsotopy ∅ (fam D) δ) :
    Realises fam oth D δ := by
  have := D.t2Space_surface
  have := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨F, hF, h0, h1, hall⟩ := h
  -- the track of the circles lies in the interior of a compact set
  have hQ : IsCompact (⋃ i, F i '' (Icc 0 1 ×ˢ univ)) := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_univ).image (hF i).continuous
  obtain ⟨L, hL, hQL⟩ := exists_compact_superset hQ
  have hiso : IsSmoothCircleIsotopy (interior L)ᶜ (fam D) δ := ⟨F, hF, h0, h1, fun t ht =>
    ⟨fun i => ⟨((hall t ht).1 i).1, disjoint_compl_right_iff_subset.2 <| by
      rintro _ ⟨u, rfl⟩
      exact hQL (mem_iUnion.2 ⟨i, (t, u), ⟨ht, mem_univ u⟩, rfl⟩)⟩, (hall t ht).2⟩⟩
  obtain ⟨A, hA, hA', hA0, hfix, hrange⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy
    isOpen_interior.isClosed_compl hL (by rw [compl_compl]; exact interior_subset) hiso
  let Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ :=
    ⟨A, hA, hA', hA0, fun t z hz => hfix t z fun hzi => hz (interior_subset hzi)⟩
  -- the isotopy numbers the circles
  have hinj : ∀ {k : ℕ} {c : Fin k → Circle → D.Surface}, Slides.IsCompleteSystem c →
      Injective fun i => range (c i) := fun {k c} hc i j hij => by
    by_contra hne
    exact disjoint_left.1 (hc.disjoint hne) (mem_range_self 1)
      ((congrArg ((c i 1) ∈ ·) hij).mp (mem_range_self 1))
  have hinj' : Injective fun i => A 1 '' range (fam D i) := fun i j hij =>
    hinj hfam ((A 1).injective.image_injective hij)
  let σ : Fin D.size ≃ Fin n := (Equiv.ofInjective _ hinj').trans
    ((Equiv.setCongr hrange).trans (Equiv.ofInjective _ (hinj hδ)).symm)
  have hσ : ∀ i, range (δ (σ i)) = A 1 '' range (fam D i) := fun i => by
    show (fun j => range (δ j)) ((Equiv.ofInjective _ (hinj hδ)).symm
      ((Equiv.setCongr hrange) (Equiv.ofInjective _ hinj' i))) = _
    exact (Equiv.apply_ofInjective_symm (hinj hδ) _).trans rfl
  refine ⟨D, .refl, rfl, ⟨Equiv.refl _, fun i => rfl⟩, L, hL, Φ.inv, σ, fun i => ?_⟩
  rw [hσ, image_image (Φ.inv.map 1) (A 1)]
  simp [Φ, Isotopy.AmbientIsotopy.inv]

end Sutured.BalancedDiagram

end
