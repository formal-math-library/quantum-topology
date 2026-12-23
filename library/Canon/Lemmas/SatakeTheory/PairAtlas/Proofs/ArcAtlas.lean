import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcResidues
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopBundles

/-!
# Atlases by arcs

A bundle with a frame on the disc at a point of the curve is changed by the translates of `t^l` by
arcs in the unipotent radical. These bundles may be an atlas of `Bun_{N,F}`, on which a character is
the residue of arcs.

## Main definitions

* `SatakeTheory.HeckeSlices.IsArcAtlas`: atlases by arcs.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent
open PositiveGradedBialgebra

namespace SatakeTheory.HeckeSlices

variable {k : Type u} [Field k] [IsAlgClosed k] {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} {x : specOver (.of k k) ⟶ X} {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {E₁ : SchemeTorsor (hopfGroup k H) (X ⊗ specOver (.of k k))}

/-- A point of `Bun_{N,F}` over a polynomial algebra is an atlas by the arcs to the order `ν`, whose
loops change the bundle of `σ`, and its fibres are affine spaces of dimension `N`; the character `ψ`
is there the residue of order `μ`. -/
structure IsArcAtlas (σ : DiscFrame hV hs hx E₁) (a : P.simpleRoots → H ⧸ P.radical) (μ ν : Λ →+ ℤ)
    (N : ℕ) (ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory)
    (y : BunUnipotentPoint P.toBorelTorus X F) : Prop where
  exists_iso : ∃ n : ℕ, Nonempty (y.borel.algebra ≅ .of k (MvPolynomial (Fin n) k))
  exists_arc : ∃ u : Points k (H ⧸ P.radical) (PowerSeries y.borel.algebra),
    IsUniversalArc P.radicalGrading ν u ∧ IsLoopBundle σ y.groupPoint (P.arcLoop ν u) ∧
      lineValue ψ y = arcResidue a μ u
  exists_coproduct (b : BunUnipotentPoint P.toBorelTorus X F) :
    ∃ (c : BunUnipotentPoint P.toBorelTorus X F) (m₁ : b ⟶ c) (m₀ : y ⟶ c)
      (x : Fin N → c.borel.algebra), IsFreeExtension m₁.borel.map x ∧
        ∀ {z : BunUnipotentPoint P.toBorelTorus X F} (f₁ : b ⟶ z) (f₀ : y ⟶ z),
          ∃! t : c ⟶ z, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀

end SatakeTheory.HeckeSlices
