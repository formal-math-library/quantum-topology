import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearInverseImage
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegral

/-!
# Algebras that act on crystals act on their orbit integrals

## Main results

* `SatakeTheory.MainEquivalence.LoopValues.exists_algHom_orbitIntegral`: the action on the cohomology.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedCategory DerivedGeometry HopfAlgebra
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor.Joint (directImage)

namespace SatakeTheory.MainEquivalence.LoopValues

variable {k H R₀ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R₀] [Algebra k R₀]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C] {M : LoopValues k H R₀ C} {ι : Type u}
  [Finite ι] {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  (b : D.P.Base) (m : ι → ℤ) (ν : Y) {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]
  (φ : R₀ →ₐ[k] S) (g : LoopGroup k H S)

/-- **An algebra that acts on a crystal acts on the cohomology of its orbit integrals**, if the
complexes are linear in the crystal. -/
theorem exists_algHom_orbitIntegral
    (hM : ∀ {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] (φ : R₀ →ₐ[k] S)
      (g : LoopGroup k H S), (M.obj φ g).Additive ∧ (M.obj φ g).Linear k)
    {K : Type*} [Semiring K] [Algebra k K] {N : C} (α : K →ₐ[k] End N) (n : ℤ) :
    ∃ β : K →ₐ[k] End ((homologyFunctor _ n).obj ((M.orbitIntegral D b m ν φ g).obj N)),
      ∀ a, β a = (homologyFunctor _ n).map ((M.orbitIntegral D b m ν φ g).map (α a)) := by
  let f := IsScalarTower.toAlgHom k S (MvPolynomial (D.OrbitIndex b m ν) S)
  let F := M.obj (f.comp φ) (pointsMap k H (mapCoeffAlgHom f) g * D.orbitPoint b m ν S)
  obtain ⟨_, _⟩ : F.Additive ∧ F.Linear k := hM _ _
  have := StatementNotions.WebsterWilliamson.linear_homologyFunctor (R := k)
    (C := ModuleCat.{u} (differentialOperators k S)) n
  exact ⟨((F ⋙ directImage f ⋙ homologyFunctor _ n).mapEndAlgHom N).comp α, fun _ => rfl⟩

end SatakeTheory.MainEquivalence.LoopValues

end
