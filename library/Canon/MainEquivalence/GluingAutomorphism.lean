import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Automorphisms of bundles glued by a point of the group

Let a torsor on a curve be glued from trivial torsors over two charts. Its automorphisms over a ring
of parameters are the pairs of points of the group over the charts that carry the gluing to itself.

## Main definitions

* `MainEquivalence.GluingAutomorphism`: such pairs.
* `MainEquivalence.GluingAutomorphism.map`: change of the parameters.
* `MainEquivalence.GluingAutomorphism.IsUniversal`: the pair of which all others are images.
* `MainEquivalence.constantPoint`: points of the group over the field as points over algebras.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  HopfAlgebra LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- A point of the group over the field as a point over an algebra. -/
def constantPoint (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k H) (R : Type u)
    [CommRing R] [Algebra k R] : Points k H R :=
  pointsMap k H (Algebra.ofId k R) (Points.ofAlgHom k H
    (algHomEquivSpec.symm (toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫ z)))

/-- **Automorphisms of a glued bundle** over a ring of parameters: points of the group over the two
charts that carry the gluing to itself. -/
@[ext]
structure GluingAutomorphism (γ : Points k H C.A) (R : Type u) [CommRing R] [Algebra k R] where
  /-- The point over the first chart. -/
  fst : Points k H (R ⊗[k] C.A₀)
  /-- The point over the second chart. -/
  snd : Points k H (R ⊗[k] C.A₁)
  comm : pointsMap k H (Algebra.TensorProduct.includeRight : C.A →ₐ[k] R ⊗[k] C.A) γ *
      pointsMap k H ((C.res₁ R).restrictScalars k) snd =
    pointsMap k H ((C.res₀ R).restrictScalars k) fst *
      pointsMap k H (Algebra.TensorProduct.includeRight : C.A →ₐ[k] R ⊗[k] C.A) γ

namespace GluingAutomorphism

variable {γ : Points k H C.A} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R']

/-- Change of the parameters. -/
def map (θ : R →ₐ[k] R') (u : GluingAutomorphism γ R) : GluingAutomorphism γ R' where
  fst := pointsMap k H (Algebra.TensorProduct.map θ (.id k C.A₀)) u.fst
  snd := pointsMap k H (Algebra.TensorProduct.map θ (.id k C.A₁)) u.snd
  comm := by
    have h := congrArg (pointsMap k H (Algebra.TensorProduct.map θ (.id k C.A))) u.comm
    have e : (Algebra.TensorProduct.map θ (.id k C.A)).comp Algebra.TensorProduct.includeRight =
      (Algebra.TensorProduct.includeRight : C.A →ₐ[k] R' ⊗[k] C.A) := AlgHom.ext fun a => by simp
    have e₀ : (Algebra.TensorProduct.map θ (.id k C.A)).comp ((C.res₀ R).restrictScalars k) =
        ((C.res₀ R').restrictScalars k).comp (Algebra.TensorProduct.map θ (.id k C.A₀)) :=
      Algebra.TensorProduct.ext' fun _ _ => rfl
    have e₁ : (Algebra.TensorProduct.map θ (.id k C.A)).comp ((C.res₁ R).restrictScalars k) =
        ((C.res₁ R').restrictScalars k).comp (Algebra.TensorProduct.map θ (.id k C.A₁)) :=
      Algebra.TensorProduct.ext' fun _ _ => rfl
    simpa only [map_mul, pointsMap_pointsMap_apply, e, e₀, e₁] using h

/-- **The universal automorphism**: each automorphism is its image under one map of the
parameters. -/
def IsUniversal (U : GluingAutomorphism γ R) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra k S] (u : GluingAutomorphism γ S),
    ∃! θ : R →ₐ[k] S, U.map θ = u

end GluingAutomorphism

end MainEquivalence

end
