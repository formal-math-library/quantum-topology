/-
Products of the states of two parts of a closed manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DenseTensor
import Canon.Lemmas.QuantisationTheory.BVBFV.PartStates

/-!
# Products of the states of two parts of a closed manifold

Two smooth injective maps of closed oriented manifolds with complementary images, which preserve
the orientations, make the last manifold the disjoint union of the first two.  The tensor product
of states makes its states the completed tensor product of those of the two parts.

## Main results

* `FieldTheoryResults.BVBFV.IsDenseTensorProduct.of_bijOn`: factors identified with others.
* `QuantisationTheory.BVBFV.isDenseTensorProduct_tensorState_parts`: **the states on a disjoint
  union are the completed tensor product** of the states on its two parts.
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

/-- A dense tensor product of spaces of functions is one of spaces identified with them. -/
theorem FieldTheoryResults.BVBFV.IsDenseTensorProduct.of_bijOn {X₁ X₂ Y₁ Y₂ X : Type}
    {H₁ : Submodule (LaurentSeries ℂ) (X₁ → LaurentSeries ℂ)}
    {H₂ : Submodule (LaurentSeries ℂ) (X₂ → LaurentSeries ℂ)}
    {K₁ : Submodule (LaurentSeries ℂ) (Y₁ → LaurentSeries ℂ)}
    {K₂ : Submodule (LaurentSeries ℂ) (Y₂ → LaurentSeries ℂ)}
    {H : Submodule (LaurentSeries ℂ) (X → LaurentSeries ℂ)}
    {μ : (Y₁ → LaurentSeries ℂ) → (Y₂ → LaurentSeries ℂ) → X → LaurentSeries ℂ}
    (h : IsDenseTensorProduct K₁ K₂ H μ)
    {e₁ : (X₁ → LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] Y₁ → LaurentSeries ℂ} (h₁ : BijOn e₁ H₁ K₁)
    {e₂ : (X₂ → LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] Y₂ → LaurentSeries ℂ} (h₂ : BijOn e₂ H₂ K₂) :
    IsDenseTensorProduct H₁ H₂ H fun f g => μ (e₁ f) (e₂ g) := by
  refine ⟨fun f hf g hg => ?_, fun k f g hf hg hind hsum i => ?_, fun F hF S ε hε => ?_⟩
  · obtain ⟨hm, hl, hr⟩ := h.1 _ (h₁.mapsTo hf) _ (h₂.mapsTo hg)
    refine ⟨hm, fun f' hf' a => ?_, fun g' hg' a => ?_⟩
    · simpa only [map_add, map_smul] using hl _ (h₁.mapsTo hf') a
    · simpa only [map_add, map_smul] using hr _ (h₂.mapsTo hg') a
  · refine h₂.injOn (hg i) H₂.zero_mem ?_
    rw [map_zero]
    refine h.2.1 k (e₁ ∘ f) (fun i => e₂ (g i)) (fun i => h₁.mapsTo (hf i))
      (fun i => h₂.mapsTo (hg i)) (hind.map ?_) hsum i
    refine Submodule.disjoint_def.2 fun x hx hx0 => h₁.injOn ?_ H₁.zero_mem ?_
    · exact Submodule.span_le.2 (range_subset_iff.2 hf) hx
    · rw [map_zero]
      exact hx0
  · obtain ⟨k, f, g, hf, hg, hd⟩ := h.2.2 F hF S ε hε
    choose f' hf' hf'' using fun i => h₁.surjOn (hf i)
    choose g' hg' hg'' using fun i => h₂.surjOn (hg i)
    exact ⟨k, f', g', hf', hg', by simpa only [hf'', hg''] using hd⟩

namespace QuantisationTheory.BVBFV

open FieldTheoryResults.BVBFV PartInclusion

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N₁ N₂ N : Type}
  [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁] [IsManifold (𝓡 n) ∞ N₁]
  [T2Space N₁] [CompactSpace N₁]
  [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂] [IsManifold (𝓡 n) ∞ N₂]
  [T2Space N₂] [CompactSpace N₂]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N]
  {ι : Type} {a₁ : Set N₁} {a₂ : Set N₂} {aPart : Set N}
  {oN₁ : Manifold.Orientation (𝓡 n) N₁} {oN₂ : Manifold.Orientation (𝓡 n) N₂}
  {oN : Manifold.Orientation (𝓡 n) N}
  {j₁ : N₁ → N} (hj₁ : ContMDiff (𝓡 n) (𝓡 n) ∞ j₁) (hinj₁ : Injective j₁)
  (ho₁ : oN₁.Preserves oN j₁) (ha₁ : a₁ = j₁ ⁻¹' aPart)
  {j₂ : N₂ → N} (hj₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ j₂) (hinj₂ : Injective j₂)
  (ho₂ : oN₂.Preserves oN j₂) (ha₂ : a₂ = j₂ ⁻¹' aPart)

include hinj₁ ho₁ hinj₂ ho₂ in
/-- If the states on two parts, as functionals of the fields on the whole, multiply to a completed
tensor product, so do the states of the parts. -/
theorem isDenseTensorProduct_tensorState_of_mul (hA : IsClopen aPart)
    (h : IsDenseTensorProduct (supportedStates ι Empty aPart Empty.elim oN (range j₁))
      (supportedStates ι Empty aPart Empty.elim oN (range j₂))
      (stateSpace ι aPart Empty Empty.elim oN) mul) :
    IsDenseTensorProduct (stateSpace ι a₁ Empty Empty.elim oN₁)
      (stateSpace ι a₂ Empty Empty.elim oN₂) (stateSpace ι aPart Empty Empty.elim oN)
      (tensorState (restrictionMap j₁ hj₁ ha₁ (fun r => r.elim) fun r => r.elim)
        (restrictionMap j₂ hj₂ ha₂ (fun r => r.elim) fun r => r.elim)) :=
  ((h.of_bijOn
    (e₁ := ⟨⟨comap (restrictionParts j₁ hj₁ ha₁ (fun r => r.elim) fun r => r.elim), comap_add _⟩,
      comap_smul _⟩)
    ((bijOn_comap_restrictionMap hj₁ hinj₁ ho₁ ha₁ hA).congr fun _ hf =>
      comap_restrictionMap _ _ _ _ _ hf.1)
    (e₂ := ⟨⟨comap (restrictionParts j₂ hj₂ ha₂ (fun r => r.elim) fun r => r.elim), comap_add _⟩,
      comap_smul _⟩)
    ((bijOn_comap_restrictionMap hj₂ hinj₂ ho₂ ha₂ hA).congr fun _ hf =>
      comap_restrictionMap _ _ _ _ _ hf.1)).congr
    fun _ hf _ hg => (tensorState_restrictionMap _ _ _ _ _ _ _ _ _ _ hf.1 hg.1).symm)

include hinj₁ ho₁ hinj₂ ho₂ in
/-- **The states on a disjoint union are the completed tensor product** of the states on its two
parts, by the tensor product of states. -/
theorem isDenseTensorProduct_tensorState_parts [Fintype ι] (hn : 1 ≤ n) (hA : IsClopen aPart)
    (hrange : range j₂ = (range j₁)ᶜ) :
    IsDenseTensorProduct (stateSpace ι a₁ Empty Empty.elim oN₁)
      (stateSpace ι a₂ Empty Empty.elim oN₂) (stateSpace ι aPart Empty Empty.elim oN)
      (tensorState (restrictionMap j₁ hj₁ ha₁ (fun r => r.elim) fun r => r.elim)
        (restrictionMap j₂ hj₂ ha₂ (fun r => r.elim) fun r => r.elim)) :=
  isDenseTensorProduct_tensorState_of_mul hj₁ hinj₁ ho₁ ha₁ hj₂ hinj₂ ho₂ ha₂ hA (hrange ▸
    Union.isDenseTensorProduct_supportedStates hn oN hA (isClopen_range hj₁ fun x =>
      (frameSign_mfderiv_of_preservesAt (ho₁ x)).1))

end QuantisationTheory.BVBFV

end
