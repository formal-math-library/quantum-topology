/-
Gluing a disc on the boundary circle is an isomorphism on homology in a range.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.Torus
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryMarking
import Canon.Lemmas.StableMappingClass.Closing.Bridge.DiscModel
import Canon.Lemmas.StableMappingClass.Closing.Bridge.Proofs.CappedAction

/-!
# The capping step

Let `S₀` be obtained from `S` of type `(g, 1)` by gluing on a disc.  In a marking in which the
boundary is the relator, the mapping class group of `S` is the disc group of one hole, that of
`S₀` is the closed group and the induced homomorphism is the passage from the one to the other;
if that passage is a bijection on `H_i`, so is the induced homomorphism.

## Main results

* `StableMappingClass.Assembly.isIso_map_capping`: the step.
-/

open Set Function CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Assembly

open Surface Surface.Johnson FundamentalGroup GroupStability

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₀]
  [IsManifold (𝓡 2) ∞ S₀] {o₀ : Manifold.Orientation (𝓡 2) S₀} {g : ℕ}

/-- **The capping step**, given the markings and the step for the groups of the model. -/
theorem isIso_map_capping (hS : IsOfType S g 1 0) (hg : 2 ≤ g) (hS₀ : IsOfType S₀ g 0 0)
    {e : S → S₀} (he : IsGluingOn o o₀ e 0 1)
    (hbS : ∀ (c : C(Circle, S)) (hc : range c = (𝓡∂ 2).boundary S)
      (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g)) (ε : ℤˣ), Injective c →
      μ (circleClass c) = surfaceRelator g ^ (ε : ℤ) →
      (markedAction (o := o) (hc.subset (mem_range_self 1)) μ).range = wordStabilizer g)
    {φ : Mod o (∅ : Set S) →* Mod o₀ (∅ : Set S₀)} (hφ : IsExtensionHom o o₀ e φ) {i : ℕ}
    (hb : Bijective (trivialMap (Closing.discOut g 0).rangeRestrict i)) :
    IsIso (groupHomology.map (A := Rep.trivial ℤ (Mod o (∅ : Set S)) ℤ)
      (B := Rep.trivial ℤ (Mod o₀ (∅ : Set S₀)) ℤ) φ (𝟙 _) i) := by
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨c, hci, hc⟩ := exists_boundaryCircle_of_isOfType o hS
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci fun z => hc.subset (mem_range_self z)
  have hx : c 1 ∈ (𝓡∂ 2).boundary S := hc.subset (mem_range_self 1)
  obtain ⟨E, hE⟩ := Closing.exists_discEquiv (markedAction (o := o) hx μ)
    ((MulAut.congr μ).injective.comp (injective_boundaryAction hS hg hx))
    (hbS c hc μ 1 hci (by simpa using hμ))
  obtain ⟨E₀, hE₀⟩ := exists_mulEquiv_closedGroup hS hS₀ (by omega) he hci hc hx μ hμ E hE hφ
  exact isIso_map_of_intertwine φ (Closing.discOut g 0).rangeRestrict E E₀
    (fun x => Subtype.ext (hE₀ x)) i hb

end StableMappingClass.Assembly
