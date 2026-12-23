import Canon.Lemmas.MainEquivalence.Irregular.JetBase
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegral
import Canon.Lemmas.MainEquivalence.Irregular.UnipotentPoint
import Canon.Lemmas.SatakeTheory.Unique.Values.JetArcs

/-!
# Whittaker coefficients in two steps

A Whittaker coefficient is the integral, against a character of the unipotent group `N`, of inner
integrals over the loops in `N` that are `1` at `t = 0`.  At all the bundles that jets of arcs make,
the inner integrals are modules on a space with an action of the group.

## Main definitions

* `SatakeTheory.MainEquivalence.jetIntegral`: the inner integrals.
* `SatakeTheory.MainEquivalence.unipotentIntegral`: the outer integral.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra TensorProduct SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (derivedPullback directImage exponentialTwist)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R : CommAlgCat.{u} k} (m : ℕ) {C : Type*} [Category* C] (M : LoopValues k H R C)
  {ι Λ Y : Type u} [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y) (b : D.P.Base)

/-- **The inner integrals**: over the orbit of `t ^ μ` under the arcs in `N` that are `1` at
`t = 0`, at the bundles changed by all jets of arcs. -/
def jetIntegral [Finite ι] [Algebra.Smooth k H] [Algebra.Smooth k (jetBase H R m)] (μ : Y) :
    C ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k (jetBase H R m))) :=
  M.orbitIntegral D b (fun _ => -1) μ (ofBase H R m).hom
    (ArcGroup.toLoopGroup k H _ (jetArc (ofJets H R m)))

/-- **The Whittaker integral** over the translates by the unipotent radical. -/
def unipotentIntegral {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    {A : RightComodule k H R} (hA : A.IsAlgebraCoaction) :
    DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k R)) :=
  derivedPullback ((Algebra.TensorProduct.map (AlgHom.id k R)
      (unipotentPoint D b).val.ofConv).comp hA.algHom) ⋙
    exponentialTwist (k := k) (1 ⊗ₜ unipotentCharacter D b) ⋙
      directImage Algebra.TensorProduct.includeLeft

end SatakeTheory.MainEquivalence
