/-
Gluing on a torus with two boundary circles is an isomorphism on homology in a range.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.BoundaryCircle
import Canon.Lemmas.StableMappingClass.Assembly.Range
import Canon.Lemmas.StableMappingClass.Assembly.Transfer
import Canon.Lemmas.StableMappingClass.BirmanCraggs.BoundaryCircle
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BasedCapping
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Kernel
import Canon.Lemmas.StableMappingClass.Gluing.Compatible

/-!
# The torus step

Let `S₁` be obtained from `S` of type `(g, 1)` by gluing on a torus with two boundary circles.  If
markings identify the mapping class groups of the two with the stabilisers of the relators and
adding a handle is a bijection on `H_i`, then the induced homomorphism is an isomorphism there.

## Main results

* `StableMappingClass.Assembly.exists_wordEquiv`: a marking gives the stabiliser of the relator.
* `StableMappingClass.Assembly.isIso_map_torus`: the step.
-/

open Set Function CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Assembly

open Surface Surface.Johnson Boundaries FundamentalGroup GroupStability

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {o' : Manifold.Orientation (𝓡∂ 2) X} {g : ℕ}

/-- In genus at least two a marking whose action has the stabiliser of the relator as image
identifies the mapping class group with it. -/
theorem exists_wordEquiv (hS : IsOfType S g 1 0) (hg : 2 ≤ g) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hrange : (markedAction (o := o) hx₀ μ).range = wordStabilizer g) :
    ∃ E : Mod o (∅ : Set S) ≃* wordStabilizer g, ∀ x, (E x).1 = markedAction hx₀ μ x :=
  have := hS.compactSpace
  ⟨(MonoidHom.ofInjective (f := markedAction (o := o) hx₀ μ)
    ((MulAut.congr μ).injective.comp (injective_boundaryAction hS hg hx₀))).trans
      (MulEquiv.subgroupCongr hrange), fun _ => rfl⟩

/-- **The torus step**, given the markings and the step for the stabilisers. -/
theorem isIso_map_torus (hS : IsOfType S g 1 0) (hg : 2 ≤ g) (hX : IsOfType X (g + 1) 1 0)
    {e : S → X}
    (he : IsGluingOn o o' e 1 2)
    (hbS : ∀ (c : C(Circle, S)) (hc : range c = (𝓡∂ 2).boundary S)
      (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g)) (ε : ℤˣ), Injective c →
      μ (circleClass c) = surfaceRelator g ^ (ε : ℤ) →
      (markedAction (o := o) (hc.subset (mem_range_self 1)) μ).range = wordStabilizer g)
    (hbX : ∀ (c : C(Circle, X)) (hc : range c = (𝓡∂ 2).boundary X)
      (μ : FundamentalGroup X (c 1) ≃* FreeGroup (Fin (g + 1) ⊕ Fin (g + 1))) (ε : ℤˣ),
      Injective c → μ (circleClass c) = surfaceRelator (g + 1) ^ (ε : ℤ) →
      (markedAction (o := o') (hc.subset (mem_range_self 1)) μ).range = wordStabilizer (g + 1))
    {φ : Mod o (∅ : Set S) →* Mod o' (∅ : Set X)} (hφ : IsExtensionHom o o' e φ) {i : ℕ}
    (hb : Bijective (trivialMap (Handles.stabExt (backEmb g)) i)) :
    IsIso (groupHomology.map (A := Rep.trivial ℤ (Mod o (∅ : Set S)) ℤ)
      (B := Rep.trivial ℤ (Mod o' (∅ : Set X)) ℤ) φ (𝟙 _) i) := by
  obtain ⟨c, hci, hc⟩ := exists_boundaryCircle_of_isOfType o hS
  obtain ⟨c', hci', hc'⟩ := exists_boundaryCircle_of_isOfType o' hX
  obtain ⟨μ, μ', ε, hμ, hμ', hcomm⟩ := exists_markedAction_extension hS hX he c hci hc c' hci' hc'
  obtain ⟨E, hE⟩ := exists_wordEquiv hS hg _ μ (hbS c hc μ ε hci hμ)
  obtain ⟨E', hE'⟩ :=
    exists_wordEquiv hX (by omega) _ μ' (hbX c' hc' μ' 1 hci' (by simpa using hμ'))
  exact isIso_map_of_intertwine φ (Handles.stabExt (backEmb g)) E E'
    (fun x => Subtype.ext ((hE' _).trans ((hcomm φ hφ x).trans
      (congrArg (Handles.ext (backEmb g)) (hE x).symm)))) i hb

end StableMappingClass.Assembly
