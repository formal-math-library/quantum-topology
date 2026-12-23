import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.CouniversalMates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ConservativeProduct
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres

/-!
# Couniversal arrows over charts

Let `S` be an affine prestack and `E` a dualisable sheaf on `S × Z`.  An arrow from the tensor
product of `E` with the pullback of a sheaf `A` on `Z` is couniversal if arrows `Y ⟶ A` are the same
as arrows from the tensor product of `E` with the pullback of `Y`.  Then it stays couniversal after
pullback along any map to `Z`, for example a chart.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.pullbackSndSquare`: the square of pullbacks.
* `SatakeTheory.CoarseFunctor.keepsCounits_pullbackSndSquare`: it keeps couniversal arrows.
* `SatakeTheory.CoarseFunctor.bijective_restrict_couniversal`: tensor products.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral LanglandsSpectral.RankOne Simplicial SSet Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Square

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']

/-- Two isomorphisms of functors whose components are identifications of objects, combined. -/
theorem eq_symm_trans_of_eqToHom {P Q R : C ⥤ D} {a : P ≅ Q} {b : P ≅ R} {e : Q ≅ R}
    (ha : ∀ M, ∃ p, a.hom.app M = eqToHom p) (hb : ∀ M, ∃ p, b.hom.app M = eqToHom p)
    (he : ∀ M, ∃ p, e.hom.app M = eqToHom p) : e = a.symm ≪≫ b := by
  ext M
  obtain ⟨_, ha⟩ := ha M
  obtain ⟨_, hb⟩ := hb M
  obtain ⟨_, he⟩ := he M
  rw [← cancel_epi (a.hom.app M), Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Iso.hom_inv_id_app_assoc, ha, hb, he, eqToHom_trans]

/-- A square keeps the couniversal arrows to an object where its exchange map is invertible. -/
theorem keepsCounits_of_isIso_exchangeMap {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {F' : C' ⥤ D'}
    {G' : D' ⥤ C'} (adj' : F' ⊣ G') {s : C ⥤ C'} {t : D ⥤ D'} {θ : F ⋙ t ≅ s ⋙ F'} {V : D}
    (h : IsIso (adj.exchangeMap adj' θ.inv V)) : KeepsCounits θ V := by
  refine (keepsCouniversal_iff_isIso_mate adj adj' θ V).2 ?_
  simpa [Adjunction.exchangeMap, mateEquiv, Adjunction.homEquiv_unit] using h

/-- Squares that keep couniversal arrows keep them for tensor products with a dualisable object. -/
theorem bijective_whiskerLeft_of_keepsCounits [MonoidalCategory D] [BraidedCategory D]
    [MonoidalCategory D'] [BraidedCategory D'] {P : C ⥤ D} {P' : C' ⥤ D'} {s : C ⥤ C'} {t : D ⥤ D'}
    [t.Braided] {σ : s ⋙ P' ≅ P ⋙ t} (hσ : ∀ V, KeepsCounits σ.symm V) (E E' : D)
    [ExactPairing E E'] {A : C} {N : D} {e : E ⊗ P.obj A ⟶ N}
    (he : ∀ Y, Function.Bijective fun f : Y ⟶ A => E ◁ P.map f ≫ e) (Y : C') :
    Function.Bijective fun f : Y ⟶ s.obj A =>
      t.obj E ◁ (P'.map f ≫ σ.hom.app A) ≫ μ t _ _ ≫ t.map e := by
  have he' (Y) : Function.Bijective fun f : Y ⟶ A => P.map f ▷ E ≫ (β_ _ E).hom ≫ e := by
    refine (congrArg Function.Bijective (funext fun f => ?_)).mp
      ((β_ _ E).symm.homFromEquiv.bijective.comp (he Y))
    exact (BraidedCategory.braiding_naturality_left_assoc _ E e).symm
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    ((β_ _ _).homFromEquiv.bijective.comp (KeepsCounits.comp (couniversal_tensorRight E E' N)
      (keepsCouniversal_commTensorRight t E E' N) (hσ _) _ he' Y))
  simp

end Square

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {S W Z : Prestack k}

/-- The square of pullbacks of a product with a map. -/
def pullbackSndSquare (s : W ⟶ Z) :
    pullbackColourMap hm s ⋙ pullbackColourMap hm (prod.snd S W) ≅
      pullbackColourMap hm (prod.snd S Z) ⋙ pullbackColourMap hm (prod.map (𝟙 S) s) :=
  (pullbackColourMapOfEq hm rfl).symm ≪≫ pullbackColourMapOfEq hm (prod.map_snd (𝟙 S) s)

variable {hm} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) (s : W ⟶ Z)

include hw

/-- **The square of pullbacks** of a product of an affine prestack with a map keeps couniversal
arrows. -/
theorem keepsCounits_pullbackSndSquare (V : ColoursQCoh hm (prod S Z)) :
    KeepsCounits (pullbackSndSquare (S := S) hm s).symm V := by
  have ha (Y : Prestack k) : IsAffineMorphism (Hom.points (prod.snd S Y)) :=
    isAffineMorphism_points_of_dgPointsMap _
      (LanglandsTheory.isAffineMorphism_dgPointsMap_prodSnd hw Y)
  have hp (Y : Prestack k) : leftFibrations (Hom.points (prod.snd S Y)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (LanglandsTheory.isPullback_points_prodSnd S Y).flip S.property
  obtain ⟨e, -, he, h⟩ := exists_baseChangeSquare hm (prod.snd S Z) (hp Z) (ha Z) s
    (prod.map_snd (𝟙 S) s) (Tori.isPullback_prodMap_id S s)
  obtain rfl : e = pullbackSndSquare hm s :=
    eq_symm_trans_of_eqToHom (exists_pullbackColourMapOfEq_app hm _)
      (exists_pullbackColourMapOfEq_app hm _) he
  obtain ⟨Γ, adj, -⟩ := exists_affineProjection hm (prod.snd S Z) (hp Z) (ha Z)
  obtain ⟨Γ', adj', -⟩ := exists_affineProjection hm (prod.snd S W) (hp W) (ha W)
  exact keepsCounits_of_isIso_exchangeMap adj adj' (h adj adj' V)

/-- **Couniversal arrows over charts**: an arrow out of the tensor product of a dualisable sheaf
with a pulled back one stays couniversal after pullback. -/
theorem bijective_restrict_couniversal {E : ColoursQCoh hm (prod S Z)}
    (hE : toSkeleton E ∈ dualisableClasses (prod S Z)) {A : ColoursQCoh hm Z}
    {N : ColoursQCoh hm (prod S Z)} {e : E ⊗ (pullbackColourMap hm (prod.snd S Z)).obj A ⟶ N}
    (he : ∀ Y, Function.Bijective fun f : Y ⟶ A =>
      E ◁ (pullbackColourMap hm (prod.snd S Z)).map f ≫ e) (Y : ColoursQCoh hm W) :
    Function.Bijective fun f : Y ⟶ (pullbackColourMap hm s).obj A =>
      (pullbackColourMap hm (prod.map (𝟙 S) s)).obj E ◁
          ((pullbackColourMap hm (prod.snd S W)).map f ≫ (pullbackSndSquare hm s).hom.app A) ≫
        μ (pullbackColourMap hm (prod.map (𝟙 S) s)) _ _ ≫
          (pullbackColourMap hm (prod.map (𝟙 S) s)).map e := by
  obtain ⟨O, E', ⟨_⟩, h⟩ := hE
  obtain ⟨i⟩ := Quotient.exact h
  let _ : ExactPairing E E' := exactPairingCongrLeft i.symm
  exact bijective_whiskerLeft_of_keepsCounits (keepsCounits_pullbackSndSquare hw s) E E' he Y

end SatakeTheory.CoarseFunctor

end
