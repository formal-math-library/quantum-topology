import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DeformationValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ActionIsomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceWindow

/-!
# Crystals on lattices with the values of a crystal on bundles

A bundle with a frame on the disc at a point is modified there by loops.  A crystal on the product
of the parameters of the bundle and the lattices of a level has the values of a crystal on bundles
if it is, at each lattice of a loop, the value of the latter at the modified bundle, smooth locally.

## Main definition

* `SatakeTheory.HeckeSlices.HasSourceValues`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack LanglandsStatement.PuncturedDiscData
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.OpenWindow SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx b.torsor) {ρ : MatrixRealisation k H} {N : ℕ}
  {L : StackLine (bunStack X (hopfGroup k H))} {A : Type u} [CommRing A] [Algebra k A]
  {F : Transforms.Crystals (squareRootGerbe L)} (ν : A →ₐ[k] End F)
  {T : Transforms.Crystals (schemePoints (sliceAmbient b ρ N))} (τ : A →ₐ[k] End T)

/-- **A crystal on lattices has the values of a crystal on bundles** at the modifications of a
framed bundle. -/
def HasSourceValues : Prop :=
  ∀ ⦃Q : CommAlgCat.{u} k⦄, Algebra.FiniteType k Q → _root_.IsReduced Q →
    ∀ (M : Modification Q (oneTuple x) b.torsor) (h : IsLoopClass ρ N (modificationClass σ M))
      (p : PrimeSpectrum Q),
    ∃ (w : (squareRootGerbe L).obj) (m : bunPoint Q M.source ⟶ w.point),
      (BunPoint.Hom.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (BunPoint.Hom.map m).hom.toRingHom) ∧
      ActionIso (mapAction (Crystals.pull (schemeMap (S := pointSpec w)
          (testHom (BunPoint.Hom.map m) ≫
            prod.lift (testHom (CommAlgCat.ofHom M.map)) (classWindow h)))) τ)
        (mapAction (atPoint (BasedFunctor.id _) w) ν)

end SatakeTheory.HeckeSlices

end
