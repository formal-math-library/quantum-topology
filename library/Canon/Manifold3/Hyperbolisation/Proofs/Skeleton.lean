/-
The assembly of the hyperbolisation theorem from the layers of its proof.
-/
import Canon.Lemmas.Manifold3.Pattern.Decomposition
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.Hyperbolisation.Proofs.FibredDescent

/-!
# Assembly of the hyperbolisation theorem

The proof of hyperbolisation has four layers: the decomposition into patterned pieces along a
hierarchy of a manifold which has at least three boundary tori or no class with finitely generated
kernel, the gluing step of the induction over that decomposition, the descent from a finite cover
with three boundary tori for the other manifolds, and the endgame, which builds the hyperbolic
structure from a discrete faithful representation.  The last two are proved; this file combines
them with the first two.

## Main definitions

* `Hyperbolic.HasKleinianRepresentation`: a discrete faithful orientation-preserving
  representation.

## Main results

* `Manifold3.carriesFiniteVolumeStructure_of_layers`: the hyperbolic structure from them.
-/

open TopManifold Hyperbolic
open scoped Manifold ContDiff

open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

noncomputable section

/-- The group has a faithful representation by orientation-preserving isometries of hyperbolic
space in which only finitely many elements move a point by a bounded distance. -/
def Hyperbolic.HasKleinianRepresentation (G : Type*) [Group G] : Prop :=
  ∃ ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace), Function.Injective ρ ∧
    ρ.range ≤ orientationPreserving ∧
    ∀ (p : UpperHalfSpace) (r : ℝ), {g | dist (ρ g p) p ≤ r}.Finite

namespace Manifold3

/-- A realised piece has a Kleinian representation. -/
theorem Pattern.Realisation.hasKleinianRepresentation {G : Type} [Group G] {F : Type}
    [MulAction G F] {D : SimpleGraph F} {σ : F → F → F → SignType}
    (R : Pattern.Realisation G D σ) :
    HasKleinianRepresentation G :=
  ⟨R.φ, R.injective, R.orientation, R.finite_dist⟩

/-- A group with a decomposition into patterned pieces has a Kleinian representation once the
gluing step holds. -/
theorem Pattern.Decomposes.hasKleinianRepresentation (hstep : Pattern.GluingStep) {G : Type}
    [Group G] {F : Type} [MulAction G F] {D : SimpleGraph F} {σ : F → F → F → SignType}
    (h : Pattern.Decomposes G F D σ) :
    HasKleinianRepresentation G :=
  (h.nonempty_realisation hstep).elim fun R => R.hasKleinianRepresentation

/-- **Assembly.**  A manifold as in the hyperbolisation theorem with no boundary group of finite
index is hyperbolic of finite volume, given the gluing step and the decomposition of the manifolds
that have at least three boundary tori or no class with finitely generated kernel. -/
theorem carriesFiniteVolumeStructure_of_layers
    (hcut : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N →
      ((∃ (k : ℕ) (_ : BoundaryTori N k), 3 ≤ k) ∨
        ∀ φ : FundamentalGroup N x →* Multiplicative ℤ, Function.Surjective φ → ¬ φ.ker.FG) →
      ∃ (F : Type) (_ : MulAction (FundamentalGroup N x) F) (D : SimpleGraph F)
        (σ : F → F → F → SignType), Pattern.Decomposes (FundamentalGroup N x) F D σ)
    (hstep : Pattern.GluingStep)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (htori : HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K)
    (hvb : ¬ IsVirtuallyBoundary M) :
    CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ := by
  obtain ⟨ρ, h₁, h₂, h₃⟩ : HasKleinianRepresentation (FundamentalGroup M x) := by
    by_cases hfg : ∃ φ : FundamentalGroup M x →* Multiplicative ℤ,
        Function.Surjective φ ∧ φ.ker.FG
    · obtain ⟨φ, hφ, hφfg⟩ := hfg
      refine exists_representation_of_fg_ker
        (fun N' _ _ _ _ _ _ _ hor₁ hirr₁ htori₁ hne₁ hinj₁ y₁ hperiph₁ hvb₁ hk => ?_)
        hor hirr htori hne hinj x hperiph hvb hφ hφfg
      obtain ⟨F, inst, D, σ, hD⟩ :=
        hcut N' hor₁ hirr₁ htori₁ hne₁ hinj₁ y₁ hperiph₁ hvb₁ (Or.inl hk)
      exact hD.hasKleinianRepresentation hstep
    · obtain ⟨F, inst, D, σ, hD⟩ := hcut M hor hirr htori hne hinj x hperiph hvb
        (Or.inr fun φ hφ hφfg => hfg ⟨φ, hφ, hφfg⟩)
      exact hD.hasKleinianRepresentation hstep
  exact carriesFiniteVolumeStructure_of_discreteFaithful hor hirr htori hne hinj x hperiph hvb ρ
    h₁ h₂ h₃

end Manifold3

end
