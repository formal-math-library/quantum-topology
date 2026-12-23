import Canon.LanglandsStatement.Satake.IntersectionCohomology
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.MainEquivalence.Levels.RelativeLifting
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetWindows
import Canon.MainEquivalence.ChangedBundle

/-!
# Crystals given by a half-twisted crystal along loops

Let `P` be a chart of the stack of bundles on a curve with square roots, with a point of the curve
and a section of the bundle on the disc there.  On this chart a value of a Hecke functor is the
direct image of a crystal `E` on the pairs of a lattice and a point of the chart.  At a loop `g` the
crystal `E` is the value of the half-twisted crystal at the bundle changed by `g`, multiplied with a
crystal at the lattice of the inverse loop.

## Main definitions

* `SatakeTheory.MainEquivalence.IsOrbitCrystal`: crystals that are invertible on an open orbit.
* `SatakeTheory.MainEquivalence.HasLoopValues`: crystals given along loops.
* `SatakeTheory.MainEquivalence.StaysVersal`: charts that stay versal after a change by a loop.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}

/-- A crystal on the lattices of level `N` lives on the Schubert variety of `l` and is **invertible
on its open orbit**. -/
structure IsOrbitCrystal {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ) (J : SchemeCrystals (ρ.latticeAmbient N k)) :
    Prop where
  vanishesOff : vanishesOff _ (ρ.schubertVariety T N l) J
  isUnit {B : CommAlgCat.{u} k} [_root_.IsReduced B] (v : testScheme B ⟶ ρ.latticeAmbient N k) :
    Set.range v.left ⊆ ρ.schubertCell T N l →
      IsUnit (toSkeleton ((toSheafColours _).obj ((schemeInverse v).obj J)))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FinitePresentation k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {P : SquareRootPoint L} {x : testScheme P.point.algebra ⟶ X} (σ : PointSection P.point x)
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- A crystal `E` on pairs of a lattice and a point of a chart **is given by `F` along loops**: at a
loop it is the value of `F` at a root of the bundle changed by this loop, multiplied with the
crystal `J` at the inverse loop. -/
def HasLoopValues (J : SchemeCrystals (ρ.latticeAmbient N k)) {A : Type u} [CommRing A]
    [Algebra k A] {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme P.point.algebra)}
    (γ : A →ₐ[k] End E) {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (α : A →ₐ[k] End ((ofHalfTwisted L).obj F)) : Prop :=
  ∀ {B : CommAlgCat.{u} k} [_root_.IsReduced B] (g : LoopGroup k H B) (hg : HasLevel ρ N g)
    (hg' : HasLevel ρ N g⁻¹) {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] (t : B ⟶ .of k K)
    (z : P.point.algebra ⟶ .of k K),
    ∃ (w : SquareRootPoint L) (ρ' : B ⟶ w.point.algebra) (σ' : P.point.algebra ⟶ w.point.algebra)
      (e : w.point.algebra ⟶ .of k K), ρ' ≫ e = t ∧ σ' ≫ e = z ∧
      (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth ∧
      IsChangedBy hV hs hx σ σ' ((loopGroupPresheaf k H).map ρ' g) ∧
      ∃ i : (toSheafColours _).obj ((schemeInverse
          (lift (testHom ρ' ≫ loopPointOver hg) (testHom σ'))).obj E) ≅
        (colourPullback ((Prestack.schemeDeRham k).map (testHom ρ'))).obj
          ((toSheafColours _).obj ((schemeInverse (loopPointOver hg')).obj J)) ⊗
        (toSheafColours _).obj ((Joint.chartRestriction (X := squareRootGerbe L) w).obj
          ((ofHalfTwisted L).obj F)),
        ∀ r, (toSheafColours _).map ((schemeInverse
            (lift (testHom ρ' ≫ loopPointOver hg) (testHom σ'))).map (γ r)) ≫ i.hom =
          i.hom ≫ _ ◁ (toSheafColours _).map
            ((Joint.chartRestriction (X := squareRootGerbe L) w).map (α r))

variable (ρ N) in
/-- A chart **stays versal**: changed by any loop of level `N` it is smooth over the stack of
bundles, relative to the parameters of the loop. -/
def StaysVersal : Prop :=
  ∀ {B : CommAlgCat.{u} k} [_root_.IsReduced B] (g : LoopGroup k H B), HasLevel ρ N g →
    ∀ {Q : BunPoint X (hopfGroup k H)} (ρ' : B ⟶ Q.algebra) (σ' : P.point.algebra ⟶ Q.algebra),
      (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth →
      IsChangedBy hV hs hx σ σ' ((loopGroupPresheaf k H).map ρ' g) →
        HasRelativeLifting (W := bunStack X (hopfGroup k H)) (w := Q) ρ'

end SatakeTheory.MainEquivalence

end
