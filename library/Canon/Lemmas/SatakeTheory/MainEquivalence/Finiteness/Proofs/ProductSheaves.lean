import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.ExteriorSums
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.FiniteModules

/-!
# Noetherian sheaves on products with affine schemes

-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick Functor.LaxMonoidal Functor.OplaxMonoidal
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours linearColours
  linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S Y : Prestack k}
  {R : Type u} [CommRing R] [Algebra k R] {ρ : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S))}
  {z : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z)
  (hO : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)))
  (hρ : Function.Surjective ρ)

include hz in
/-- Direct images along the projection from the product with an affine scheme. -/
theorem exists_adjunction_prodSnd (Y : Prestack k) :
    ∃ P, Nonempty (pullbackColourMap hm (prod.snd S Y) ⊣ P) := by
  obtain ⟨G, adj, hG⟩ :=
    exists_cocontinuous_pushforward_prodSnd hm (isPerfectArtinStack_of_isStronglyInitial hz) Y
  obtain ⟨P, ⟨a⟩, -⟩ := exists_adjunction_homotopyColours (C := qcohMonoidal hm Y)
    (D := qcohMonoidal hm (prod S Y)) (isSymMonFunctor_pullback hm (prod.snd S Y)) adj
  exact ⟨P, ⟨a⟩⟩

include hz hO hρ in
/-- **The structure sheaf of a product** with an affine noetherian scheme is noetherian. -/
theorem noetherianSheaves_unit_prod [IsNoetherianRing R]
    {c : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c)
    {B : Type*} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    {β : B →ₐ[k] (End (𝟙_ (ColoursQCoh hm Y)))ᵐᵒᵖ} (hβ : Function.Surjective β)
    (hfin : ∀ m : ℤ, Module.Finite (End (𝟙_ (ColoursQCoh hm Y)))ᵐᵒᵖ
      (𝟙_ (ColoursQCoh hm Y) ⟶ (𝟙_ (ColoursQCoh hm Y))⟦m⟧)) :
    noetherianSheaves hm (prod S Y) (𝟙_ _) := fun m => by
  let := linearProd Y ρ
  have := isScalarTower_linearProd Y ρ
  obtain ⟨P, ⟨adj⟩⟩ := exists_adjunction_prodSnd (hm := hm) hz Y
  let L := pullbackColourMap hm (prod.snd S Y)
  have := hfin m
  have := isNoetherian_hom_map (R := R) (N := (𝟙_ (ColoursQCoh hm Y))⟦m⟧) L hβ
    (span_range_map_prodSnd hz hO hρ adj (factorsFiniteSums_unit hc))
  exact isNoetherian_hom_of_full (𝟭 _) (A := L.obj (𝟙_ _)) (X := L.obj ((𝟙_ _)⟦m⟧))
    (Functor.Monoidal.εIso L).symm
    ((L.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso (Functor.Monoidal.εIso L).symm)

end SatakeTheory

end
