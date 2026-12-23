import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ColourSums
import Canon.Lemmas.MainEquivalence.LinearFunctions.Coordinates

/-!
# Coordinates of affine spaces

Let `g` be an affine map of prestacks from the spectrum of an algebra to that of a field.  If the
functions on the source are polynomials, the variables are coordinates for `g`.

## Main results

* `MainEquivalence.exists_basis_multiset`: monomials are a basis of the polynomials.
* `MainEquivalence.hasCoordinates_of_algEquiv`: coordinates of an affine space.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

/-- **Monomials** are a basis of the polynomials. -/
theorem exists_basis_multiset (k J : Type*) [CommRing k] :
    ∃ b : Module.Basis (Multiset J) k (MvPolynomial J k),
      ∀ l : List J, b l = (l.map MvPolynomial.X).prod := by
  classical
  refine ⟨(MvPolynomial.basisMonomials J k).reindex Multiset.toFinsupp.symm.toEquiv, fun l => ?_⟩
  rw [Module.Basis.reindex_apply, MvPolynomial.coe_basisMonomials]
  change MvPolynomial.monomial (Multiset.toFinsupp (l : Multiset J)) 1 = _
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
      List.map_cons, List.prod_cons, ← ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z P : Prestack k} {g : Z ⟶ P}

omit [Quasicategory (DGAlgebra k)] in
/-- Pullbacks of scalars are scalars. -/
theorem pullFunction_algebraMap (g : Z ⟶ P) (a : k) :
    pullFunction g (algebraMap k _ a) = algebraMap k _ a := by
  have h : (hoPull g).map (a • 𝟙 (SatakeTheory.CoarseFunctor.unitObject P)) = a • 𝟙 _ := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, End.one_def, pullFunction,
    pullSection, h, Linear.comp_smul, Linear.smul_comp, Category.comp_id, eqToHom_trans]
  rfl

variable {S : ColoursQCoh hm Z ⥤ ColoursQCoh hm P} (adj : pullbackColourMap hm g ⊣ S)

include adj in
/-- **Functions that are polynomials** are coordinates. -/
theorem hasCoordinates_of_basis {y : (dgPoints P : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (hyk : IsOverResolution y (CommAlgCat.of k k)) {x : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) {A : CommAlgCat.{u} k} (hxA : IsOverResolution x A) {J : Type*}
    [Small.{u} (Multiset J)]
    {X : J → End (SatakeTheory.CoarseFunctor.unitObject Z)}
    (e : Module.Basis (Multiset J) k (End (SatakeTheory.CoarseFunctor.unitObject Z)))
    (he : ∀ l : List J, e l = (l.map X).prod) :
    HasCoordinates (pullbackColourMap hm g) fun j => colourFunction hm Z (X j) := by
  let F := pullbackColourMap hm g
  let β := adj.counit.app (𝟙_ (ColoursQCoh hm Z))
  have hβ : ∀ N, Function.Bijective fun φ : N ⟶ S.obj (𝟙_ _) => F.map φ ≫ β := fun N =>
    (congrArg Function.Bijective (funext fun φ => adj.homEquiv_counit _ _ φ)).mp
      (adj.homEquiv N (𝟙_ _)).symm.bijective
  let r : (𝟙_ _ ⟶ S.obj (𝟙_ _)) →+ End (𝟙_ (ColoursQCoh hm Z)) :=
    AddMonoidHom.mk' (fun φ => ε F ≫ F.map φ ≫ β) fun φ ψ => by
      rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
  have hr : Function.Bijective r :=
    (Functor.Monoidal.εIso F).symm.homFromEquiv.bijective.comp (hβ (𝟙_ _))
  choose t ht using fun s : Multiset J => hr.2 (colourFunction hm Z (e s))
  refine ⟨S.obj (𝟙_ _), β, t, hβ, ?_, fun l => ?_⟩
  · obtain ⟨z, hz, hzA⟩ := exists_isStronglyInitial_discreteVertex hx hxA
    refine nonempty_isColimit_of_isOverResolution hy hyk
      (fun n hn => subsingleton_unit_shift_hom_pushforward hz hzA adj hn) ?_
    refine (Function.Bijective.of_comp_iff' hr _).1 ((congrArg Function.Bijective
      (funext fun c => ?_)).mp ((colourFunction hm Z).bijective.comp e.repr.symm.bijective))
    refine (congrArg (colourFunction hm Z) (e.repr_symm_apply c)).trans ?_
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    refine Eq.trans (Finsupp.sum_congr fun s _ => ?_) (map_finsuppSum r _ _).symm
    have h₁ := colourFunction_pullFunction hm g (algebraMap k _ (c s))
    rw [pullFunction_algebraMap] at h₁
    rw [Algebra.smul_def, Algebra.commutes, map_mul, h₁, ← ht, End.mul_def]
    change (ε F ≫ F.map _ ≫ η F) ≫ ε F ≫ F.map _ ≫ β = ε F ≫ F.map (_ ≫ _) ≫ β
    simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, F.map_comp]
  · have h := ht l
    rw [he, map_list_prod, List.map_map] at h
    exact ((Iso.inv_comp_eq (Functor.Monoidal.εIso F).symm).1 h)

include adj in
/-- **Coordinates of an affine space** over the field. -/
theorem hasCoordinates_of_algEquiv {y : (dgPoints P : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (hyk : IsOverResolution y (CommAlgCat.of k k)) {x : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) {A : CommAlgCat.{u} k} (hxA : IsOverResolution x A) {J : Type*}
    [Small.{u} (Multiset J)]
    (χ : MvPolynomial J k ≃ₐ[k] End (SatakeTheory.CoarseFunctor.unitObject Z)) :
    HasCoordinates (pullbackColourMap hm g) fun j =>
      colourFunction hm Z (χ (MvPolynomial.X j)) := by
  obtain ⟨b, hb⟩ := exists_basis_multiset k J
  refine hasCoordinates_of_basis adj hy hyk hx hxA (b.map χ.toLinearEquiv) fun l =>
    (congrArg χ (hb l)).trans ((map_list_prod χ _).trans ?_)
  rw [List.map_map]
  rfl

end MainEquivalence
