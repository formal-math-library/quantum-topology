import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationPrestack
import Canon.Lemmas.SatakeTheory.Existence.ReachedSteps
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelLoci

/-!
# Spaces over operations whose restrictions are loci of labelled points

Let the points of a space over the operations have labelled points of a curve, disjoint for
different clusters.  The space restricts to loci when along every map of operations whose labels
reach those of the whole, and which keeps the Hecke inputs, the points over the start are the points
over the end whose labels agree as in the start and are disjoint for its clusters.

## Main definitions

* `SatakeTheory.IsPointTransport`: a map of the points over two operations that is transport.
* `SatakeTheory.LabelledSpace`: such spaces.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
open LanglandsStatement.FactorisationOperation (labelMap colour Label)

noncomputable section

namespace SatakeTheory

section

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {V : SSet.{u + 1}} {ω : V ⟶ nerve (Operation π)} {a : V ⟶ animatedAlgebras k}

/-- A map of the points over two operations is *transport* along a map of operations when a path
over this map, constant in the algebras, leads from every point to its image. -/
def IsPointTransport (hV : leftFibrations (lift ω a)) {ρ σ : Operation π} (f : ρ ⟶ σ)
    (h : operationPrestack ω a hV ρ ⟶ operationPrestack ω a hV σ) : Prop :=
  ∃ L : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ V,
    L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
      L ≫ a = fst _ _ ≫ operationPoints.base ω a ρ ∧ ι₀ ≫ L = pullback.snd _ _ ∧
        ι₁ ≫ L = Prestack.Hom.points h ≫ pullback.snd _ _

end

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}

/-- Labelled points of `X` on a space over the operations, such that restriction along maps of
operations is restriction to loci of labelled points. -/
structure LabelledSpace (X : Over (Spec (CommRingCat.of k)))
    (hV : leftFibrations (lift ω a)) where
  /-- Prestacks in groupoids with labelled points. -/
  prestack (σ : FactorisationOperation.{u + 1}) : ClassicalPrestack k
  labels (σ : FactorisationOperation.{u + 1}) : PointLabels X (prestack σ) (Label σ)
  /-- The space lies over them. -/
  map (σ : FactorisationOperation.{u + 1}) :
    operationPrestack ω a hV σ ⟶ ClassicalPrestack.deRham (prestack σ)
  mem_locus (σ : FactorisationOperation.{u + 1}) (b : (prestack σ).obj) :
    b ∈ (labels σ).locus ⊥ (colour σ).cluster
  exists_transport {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ} (hf : ReachesSteps f) :
    ∃ (h : operationPrestack ω a hV ρ ⟶ operationPrestack ω a hV σ)
      (w : operationPrestack ω a hV ρ ⟶ (labels σ).part (Setoid.ker (labelMap f))
        ((colour ρ).cluster.comap (labelMap f)) (map σ)),
      IsPointTransport hV f h ∧ Prestack.IsPointwiseEquivalence w ∧
        w ≫ Prestack.subprestackMap _ _ = h

end SatakeTheory

end
