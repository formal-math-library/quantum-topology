import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.MainEquivalence.Punctured.UnimodularSolutions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PuncturedCoefficients

/-!
# Images from the complement of the zero section

A crystal on a vector bundle of rank `n` whose homology is its value at zero, and zero there, is
bounded by `a`.  Then its image from the complement of the zero section to the base is bounded by
`a + 1 - n`.

## Main results

* `MainEquivalence.isLE_of_isUniversalArrowTo`: for complexes of modules over the operators.
* `MainEquivalence.isLE_inv_of_isUniversalArrowTo`: for crystals, and for their translates
  `MainEquivalence.isLE_inv_of_isUniversalArrowTo_shift`.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry AlgebraicGeometry Opposite
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (derivedPullback moduleCrystal derivedPullbackCompModuleCrystal)

/-- Universal arrows to a composite that equivalences identify with another one. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.exists_inv {B C D B' C' D' : Type*} [Category* B]
    [Category* C] [Category* D] [Category* B'] [Category* C'] [Category* D'] {F : D ⥤ B} {G : B ⥤ C}
    {F' : D' ⥤ B'} {G' : B' ⥤ C'} {H : D' ⥤ C'} {U : D ⥤ D'} {V : B ⥤ B'} {W : C ⥤ C'}
    [U.IsEquivalence] [W.IsEquivalence] (s : F ⋙ V ≅ U ⋙ F') (s' : G ⋙ W ≅ V ⋙ G')
    (h : H = F' ⋙ G') {M : B} {E : D'} {u : G'.obj (V.obj M) ⟶ H.obj E}
    (hu : H.IsUniversalArrowTo u) :
    ∃ η : G.obj M ⟶ (F ⋙ G).obj (U.inv.obj E), (F ⋙ G).IsUniversalArrowTo η := by
  subst h
  let e : (F ⋙ G) ⋙ W ≅ U ⋙ F' ⋙ G' := isoWhiskerLeft F s' ≪≫ isoWhiskerRight s G'
  let c : U.obj (U.inv.obj E) ≅ E := U.asEquivalence.counitIso.app E
  let v : W.obj (G.obj M) ⟶ (U ⋙ F' ⋙ G').obj (U.inv.obj E) :=
    s'.hom.app M ≫ u ≫ (F' ⋙ G').map c.inv
  obtain ⟨η, hη⟩ := W.map_surjective (v ≫ e.inv.app (U.inv.obj E))
  refine ⟨η, (map_equivalence_iff e η).1 ?_⟩
  rw [hη, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact (precomp_iff (s'.hom.app M) _).2 ((postcomp_iff c.inv u).2 hu)

/-- A functor that commutes with shifts is as bijective on the maps out of a translate. -/
theorem CategoryTheory.Functor.bijective_map_shift {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] {X Y : C} (r : ℤ)
    (h : Function.Bijective (F.map : (X ⟶ Y⟦-r⟧) → _)) :
    Function.Bijective (F.map : (X⟦r⟧ ⟶ Y) → _) := by
  let c : Y⟦-r⟧⟦r⟧ ≅ Y := shiftNegShift Y r
  let c' : (F.obj (Y⟦-r⟧))⟦r⟧ ≅ F.obj Y := ((F.commShiftIso r).app _).symm ≪≫ F.mapIso c
  have h₁ : Function.Bijective fun g : X ⟶ Y⟦-r⟧ => g⟦r⟧' ≫ c.hom :=
    c.homToEquiv.bijective.comp
      ⟨(shiftFunctor C r).map_injective, (shiftFunctor C r).map_surjective⟩
  have h₂ : Function.Bijective fun g : F.obj X ⟶ F.obj (Y⟦-r⟧) =>
      (F.commShiftIso r).hom.app X ≫ g⟦r⟧' ≫ c'.hom :=
    ((F.commShiftIso r).app X).homFromEquiv.symm.bijective.comp (c'.homToEquiv.bijective.comp
      ⟨(shiftFunctor D r).map_injective, (shiftFunctor D r).map_surjective⟩)
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_)) (h₂.comp h)
  simp [c']

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R A : CommAlgCat.{u} k} [Algebra.Smooth k R] [Algebra.Smooth k A] {p : R ⟶ A} {n : ℕ}
  {x : Fin n → A} (hx : BunUnipotent.IsFreeExtension p x) {z : A ⟶ R}
  {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
  (hK : ∀ N : DerivedCategory (ModuleCat.{u} (differentialOperators k R)),
    Function.Bijective ((derivedPullback z.hom).map : (K ⟶ (derivedPullback p.hom).obj N) → _))
  (h₀ : Limits.IsZero ((derivedPullback z.hom).obj K)) {a : ℤ} (ha : K.IsLE a)

include hx hK h₀ ha

/-- **Images from the complement of the zero section** are bounded above. -/
theorem isLE_of_isUniversalArrowTo
    {E : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    {u : (derivedPullback (IsScalarTower.toAlgHom k A (UnimodularCover x))).obj K ⟶
      (derivedPullback p.hom ⋙ derivedPullback (IsScalarTower.toAlgHom k A _)).obj E}
    (hu : (derivedPullback p.hom ⋙ derivedPullback _).IsUniversalArrowTo u) :
    E.IsLE (a + 1 - n) := by
  refine (DerivedCategory.TStructure.t.isLE_iff_orthogonal _ (a + 2 - n) (by omega) E).2
    fun Y f hY => (hu Y).1 ?_
  have h : (Y⟦a + 2 - n⟧).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_shift Y (a + 2 - n) _ 0 (by omega)
  let i := (derivedPullback p.hom).mapIso (shiftShiftNeg Y (a + 2 - n)).symm ≪≫
    ((derivedPullback p.hom).commShiftIso (-(a + 2 - n))).app _
  have key := eq_zero_of_isZero_derivedPullback hx hK h₀ ha h (l := -(a + 2 - n)) (by omega)
    (u ≫ (derivedPullback _).map ((derivedPullback p.hom).map f ≫ i.hom))
  rw [Functor.map_comp, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero] at key
  exact key.trans ((congrArg (u ≫ ·) (Functor.map_zero _ _ _)).trans Limits.comp_zero).symm

/-- The same for crystals. -/
theorem isLE_inv_of_isUniversalArrowTo {E : SchemeCrystals ((algSpec (.of k)).obj (op R))}
    {u : (schemeInverse (unimodularMap x)).obj ((moduleCrystal k A).obj K) ⟶
      (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map p.op)).obj E}
    (hu : (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map p.op)).IsUniversalArrowTo u) :
    ((moduleCrystal k R).inv.obj E).IsLE (a + 1 - n) := by
  have := Algebra.Smooth.comp k A (UnimodularCover x)
  obtain ⟨η, hη⟩ := Functor.IsUniversalArrowTo.exists_inv
    (derivedPullbackCompModuleCrystal p.hom) (derivedPullbackCompModuleCrystal
      (IsScalarTower.toAlgHom k A (UnimodularCover x))) (schemeInverse_comp _ _) hu
  exact isLE_of_isUniversalArrowTo hx hK h₀ ha hη

/-- The same for translates of a complex. -/
theorem isLE_inv_of_isUniversalArrowTo_shift (r : ℤ)
    {E : SchemeCrystals ((algSpec (.of k)).obj (op R))}
    {u : (schemeInverse (unimodularMap x)).obj ((moduleCrystal k A).obj (K⟦r⟧)) ⟶
      (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map p.op)).obj E}
    (hu : (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map p.op)).IsUniversalArrowTo u) :
    ((moduleCrystal k R).inv.obj E).IsLE (a - r + 1 - n) := by
  refine isLE_inv_of_isUniversalArrowTo hx (fun N => Functor.bijective_map_shift _ r ?_)
    (((shiftFunctor _ r).map_isZero h₀).of_iso (((derivedPullback z.hom).commShiftIso r).app K))
    (DerivedCategory.TStructure.t.isLE_shift K a r (a - r) (by omega)) hu
  let i := ((derivedPullback p.hom).commShiftIso (-r)).app N
  refine (Function.Bijective.of_comp_iff _ i.homToEquiv.bijective).1 (Eq.mp (congrArg _
    (funext fun f => ?_)) (((derivedPullback z.hom).mapIso i).homToEquiv.bijective.comp (hK _)))
  exact (Functor.map_comp _ _ _).symm

end MainEquivalence

end
