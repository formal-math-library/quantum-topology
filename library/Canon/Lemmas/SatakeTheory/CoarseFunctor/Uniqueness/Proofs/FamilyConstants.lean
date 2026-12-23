import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.ExteriorConstants
import Canon.Lemmas.SatakeTheory.Tori.Mates.TensorFamilies

/-!
# Constants of the modules of a family

Let the modules of a family be sheaves on a prestack `W`, on which sheaves on `T` act by exterior
products with values in sheaves on the product `Z` of `W` with `T`.  Then the arrows between values
at shifts of the structure sheaf that are given by arrows of modules come from couniversal arrows,
and the pullback of a module to `Z` is the value of a shift of the structure sheaf at a shift of the
module.

## Main results

* `SatakeTheory.CoarseFunctor.hasConstants_exteriorProducts`: the constants.
* `SatakeTheory.CoarseFunctor.nonempty_shiftedValue_iso`: the values of shifts.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W T Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T}
  -- exterior products of modules `A` on `W` with sheaves on `T`
  {A N : SSet.{u + 1}} {ιA : A ⟶ (QCoh W : SSet.{u + 1})} {ιN : N ⟶ (QCoh Z : SSet.{u + 1})}
  {m : (QCoh Z : SSet.{u + 1}) ⊗ (QCoh Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
  (hm' : (qcohMonoidal hm Z).IsTensorProduct m) {b : (QCoh T : SSet.{u + 1}) ⊗ A ⟶ N}
  (hb : b ≫ ιN = lift (fst _ _ ≫ underlyingPullback p) (snd _ _ ≫ ιA ≫ underlyingPullback w) ≫ m)
  {U : ColoursQCoh hm T ⥤ ((truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory}
  (hU : U ⋙ hoToColours hm T ≅ 𝟭 _)

include hm' hb hU

/-- Exterior products, read in the monoidal homotopy categories. -/
theorem nonempty_hoExteriorProduct_iso :
    Nonempty (U.prod (𝟭 _) ⋙ hoPair _ _ ⋙ mapHo b ⋙ mapHo ιN ⋙ hoToColours hm Z ≅
      (𝟭 _).prod (mapHo ιA ⋙ hoToColours hm W) ⋙
        (pullbackColourMap hm p).prod (pullbackColourMap hm w) ⋙ tensor _) := by
  obtain ⟨t⟩ := nonempty_hoPair_tensor_iso hm' (underlyingPullback p) (ιA ≫ underlyingPullback w)
  have hb' : mapHo b ⋙ mapHo ιN = mapHo
      (lift (fst _ _ ≫ underlyingPullback p) (snd _ _ ≫ ιA ≫ underlyingPullback w) ≫ m) := by
    rw [← hb]
    exact (mapHo_comp b ιN).symm
  let π : U ⋙ hoPullback p ⋙ hoToColours hm Z ≅ pullbackColourMap hm p :=
    Functor.isoWhiskerLeft U (Tori.hoToColoursSquare hm p) ≪≫
      Functor.isoWhiskerRight hU (pullbackColourMap hm p)
  let δ : mapHo (ιA ≫ underlyingPullback w) ⋙ hoToColours hm Z ≅
      (mapHo ιA ⋙ hoToColours hm W) ⋙ pullbackColourMap hm w :=
    eqToIso (congrArg (· ⋙ hoToColours hm Z) (mapHo_comp ιA (underlyingPullback w))) ≪≫
      Functor.isoWhiskerLeft (mapHo ιA) (Tori.hoToColoursSquare hm w)
  exact ⟨Functor.isoWhiskerLeft (U.prod (𝟭 _) ⋙ hoPair _ _) (Functor.isoWhiskerRight (eqToIso hb')
    (hoToColours hm Z)) ≪≫ Functor.isoWhiskerLeft (U.prod (𝟭 _)) t.symm ≪≫
      Functor.isoWhiskerRight (NatIso.prod π δ) (tensor _)⟩

variable [(mapHo ιN).Full] [(mapHo ιN).Faithful]
  -- the action of sheaves on the modules of a family
  {C D : Type*} [Category* C] [Category* D] {i : ((truncation 2).obj A).HomotopyCategory ⥤ C}
  {M : ((truncation 2).obj N).HomotopyCategory ⥤ D}
  {R : ((truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory × C ⥤ D}
  (γ : hoPair _ _ ⋙ mapHo b ⋙ M ≅ (𝟭 _).prod i ⋙ R)

include γ

/-- **Exterior products in families have constants.** -/
theorem hasConstants_exteriorProducts [(mapHo ιA).Full] [(mapHo ιA).Faithful] [i.IsEquivalence]
    [M.Full] [M.Faithful] (hT : IsUniversallyLeftAdjointable (toPoint T))
    (hZ : IsIso (prod.lift w p)) {K : ((truncation 2).obj A).HomotopyCategory}
    (hK : ∀ B, ∃ (c : ColoursQCoh hm (point k)) (θ : (pullbackColourMap hm (toPoint W)).obj c ⊗
        (hoToColours hm W).obj ((mapHo ιA).obj K) ⟶ (hoToColours hm W).obj ((mapHo ιA).obj B)),
      ∀ V, Function.Bijective fun φ : V ⟶ c => (pullbackColourMap hm (toPoint W)).map φ ▷ _ ≫ θ)
    (n : ℤ) (y : C) :
    HasConstants (pullbackColourMap hm (toPoint T)) (U.prod (𝟭 _) ⋙ R) (i.obj K)
      ((𝟙_ (ColoursQCoh hm (point k)))⟦n⟧) y := by
  have hE (Y : Prestack k) : (hoToColours hm Y).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  obtain ⟨t⟩ := nonempty_hoExteriorProduct_iso hm' hb hU
  let I := mapHo ιA ⋙ hoToColours hm W
  let hI : I.FullyFaithful := (Functor.FullyFaithful.ofFullyFaithful (mapHo ιA)).comp
    (Functor.FullyFaithful.ofFullyFaithful (hoToColours hm W))
  have := hI.full
  have := hI.faithful
  let I' := mapHo ιN ⋙ hoToColours hm Z
  let hI' : I'.FullyFaithful := (Functor.FullyFaithful.ofFullyFaithful (mapHo ιN)).comp
    (Functor.FullyFaithful.ofFullyFaithful (hoToColours hm Z))
  have := hI'.full
  have := hI'.faithful
  have h := ((hasConstants_prod_comp_iff I).2
    (exists_hasConstants hT hZ (hK (i.objPreimage y)) n)).of_iso t.symm
  have h' := (hasConstants_comp_iff (R := U.prod (𝟭 _) ⋙ hoPair _ _ ⋙ mapHo b) I').1 h
  have h₁ := ((hasConstants_comp_iff M).2 h').of_iso (Functor.isoWhiskerLeft (U.prod (𝟭 _)) γ)
  exact ((hasConstants_prod_comp_iff (R := U.prod (𝟭 _) ⋙ R) i).1 h₁).of_iso_right
    (i.objObjPreimageIso y)

/-- **The value of a shift of the structure sheaf** at the opposite shift of a module. -/
theorem nonempty_shiftedValue_iso {J : A ⟶ N} (hJ : J ≫ ιN = ιA ≫ underlyingPullback w)
    {B B' : ((truncation 2).obj A).HomotopyCategory} {n : ℤ}
    (e : (hoToColours hm W).obj ((mapHo ιA).obj B') ≅
      ((hoToColours hm W).obj ((mapHo ιA).obj B))⟦-n⟧) :
    Nonempty ((U.prod (𝟭 _) ⋙ R).obj ((pullbackColourMap hm (toPoint T)).obj
      ((𝟙_ (ColoursQCoh hm (point k)))⟦n⟧), i.obj B') ≅ M.obj ((mapHo J).obj B)) := by
  have hE : (hoToColours hm Z).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Z)
  obtain ⟨t⟩ := nonempty_hoExteriorProduct_iso hm' hb hU
  let I' := mapHo ιN ⋙ hoToColours hm Z
  let hI' : I'.FullyFaithful := (Functor.FullyFaithful.ofFullyFaithful (mapHo ιN)).comp
    (Functor.FullyFaithful.ofFullyFaithful (hoToColours hm Z))
  let V := (pullbackColourMap hm (toPoint T)).obj ((𝟙_ (ColoursQCoh hm (point k)))⟦n⟧)
  obtain ⟨s⟩ := nonempty_value_shift_iso (hm := hm) (w := w) (p := p)
    ((hoToColours hm W).obj ((mapHo ιA).obj B)) n
  have hJ' : mapHo J ⋙ mapHo ιN = mapHo ιA ⋙ mapHo (underlyingPullback w) := by
    rw [← mapHo_comp, hJ, mapHo_comp]
  let δ : (pullbackColourMap hm w).obj ((hoToColours hm W).obj ((mapHo ιA).obj B)) ≅
      I'.obj ((mapHo J).obj B) := ((Tori.hoToColoursSquare hm w).app ((mapHo ιA).obj B)).symm ≪≫
    (hoToColours hm Z).mapIso (eqToIso (Functor.congr_obj hJ' B).symm)
  let f : I'.obj ((mapHo b).obj ((hoPair _ _).obj (U.obj V, B'))) ≅ I'.obj ((mapHo J).obj B) :=
    t.app (V, B') ≪≫ (tensorLeft ((pullbackColourMap hm p).obj V)).mapIso
      ((pullbackColourMap hm w).mapIso e) ≪≫ s ≪≫ δ
  exact ⟨(γ.app (U.obj V, B')).symm ≪≫ M.mapIso (hI'.preimageIso f)⟩

end SatakeTheory.CoarseFunctor
