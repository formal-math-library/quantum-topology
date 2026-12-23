import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.InfinityCat.BaseProductFibres
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.PerfectEquivalences

/-!
# Local systems that split off the classifying stack are perfect

Local systems equivalent over animated algebras to `(J × O) × Z`, for perfect Artin stacks `J`, `O`
and `Z`, form a perfect Artin stack, as products and equivalences keep perfect Artin stacks.

## Main results

* `LanglandsSpectral.RK1.isPerfectArtinStack_localSystems_of_split`
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat
open LanglandsStatement

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Z J O : Prestack k}

/-- **Split local systems form a perfect Artin stack.** -/
theorem isPerfectArtinStack_localSystems_of_split (hZ : Prestack.IsPerfectArtinStack Z)
    (hJ : Prestack.IsPerfectArtinStack J) (hO : Prestack.IsPerfectArtinStack O)
    {Ψ : baseProd (baseProd J.obj O.obj) Z.obj ⟶ (LanglandsStatement.localSystems X Z).obj}
    (hΨ : IsEquivalenceOver (baseProd (baseProd J.obj O.obj) Z.obj).hom
      (LanglandsStatement.localSystems X Z).obj.hom Ψ.left) :
    Prestack.IsPerfectArtinStack (LanglandsStatement.localSystems X Z) := by
  have := animatedAlgebras.quasicategory k
  have h := isPerfectArtinStack_prod_of_perfect (isPerfectArtinStack_prod_of_perfect hJ hO) hZ
  have : Quasicategory (baseProd (baseProd J.obj O.obj) Z.obj).left :=
    quasicategory_of_leftFibrations (Prestack.prod (Prestack.prod J O) Z).property
  have : Quasicategory (LanglandsStatement.localSystems X Z).obj.left :=
    quasicategory_of_leftFibrations (LanglandsStatement.localSystems X Z).property
  exact isPerfectArtinStack_of_equivalence
    (ObjectProperty.homMk Ψ : Prestack.prod (Prestack.prod J O) Z ⟶
      LanglandsStatement.localSystems X Z)
    hΨ.isEquivalence h

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
