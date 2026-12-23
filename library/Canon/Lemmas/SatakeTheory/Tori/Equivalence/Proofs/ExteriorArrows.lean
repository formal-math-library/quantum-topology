import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Layout
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows
import Canon.Lemmas.SatakeTheory.CrystalMaps.FieldSums
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantPullback
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.KeptUniversal
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Universal arrows out of exterior products

Let `T` be a universally left adjointable prestack, for example the de Rham prestack of a power of a
proper curve.  Exterior products with a sheaf `K` on `W` carry universal arrows to sheaves from the
point to universal arrows for pullback along `W × T ⟶ W`.  Let `Φ` and `F` be left adjoints on the
sheaves on `W × T` and on `W` that commute with this pullback.  If `Φ` keeps the exterior products
with test objects `K`, these detect isomorphisms and the pullbacks of test objects have no new
endomorphisms, then `Φ` carries all universal arrows to universal arrows.

## Main results

* `SatakeTheory.exists_exteriorSquare`: exterior products of universal arrows.
* `SatakeTheory.isUniversalArrowTo_map_of_exterior`: all universal arrows.
-/

noncomputable section

universe w u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory Functor.LaxMonoidal
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsTheory CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory

section Shifts

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  [HasCoproducts.{w} C] {O : C} {K : Type*} [Field K] {ρ : K →+* End O}
  (hρ : Function.Bijective ρ) (hc : factorsFiniteSums.{w} C O)
  (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)

include hρ hc hgen hO in
/-- Every object is a coproduct of shifts of a compact generator with a field as endomorphisms. -/
theorem exists_isColimit_shifts [LocallySmall.{w} C] (V : C) :
    ∃ (J : Type w) (n : J → ℤ) (i : ∀ j, O⟦n j⟧ ⟶ V), Nonempty (IsColimit (Cofan.mk V i)) := by
  let : ∀ n : ℤ, Module K (O⟦n⟧ ⟶ V) := fun n => scalarModule ρ n V
  let b := fun n : ℤ => Module.Free.chooseBasis K (O⟦n⟧ ⟶ V)
  have : ∀ n, Small.{w} (Module.Free.ChooseBasisIndex K (O⟦n⟧ ⟶ V)) := fun n =>
    small_of_injective (b n).injective
  exact ⟨Σ n, Shrink.{w} (Module.Free.ChooseBasisIndex K (O⟦n⟧ ⟶ V)), fun j => j.1, _,
    nonempty_isColimit_of_basis hρ hc hgen hO fun n => (b n).reindex (equivShrink _)⟩

end Shifts

variable {k : Type u} [Field k] [CharZero k]

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {W T : Prestack k}

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh hasShiftColours
  commShiftPullback commShiftRightColours

/-- **Sheaves on the point** are coproducts of shifts of the unit. -/
theorem exists_isColimit_unitShifts (V : ColoursQCoh hm (point k)) :
    ∃ (J : Type u) (n : J → ℤ) (i : ∀ j, (𝟙_ (ColoursQCoh hm (point k)))⟦n j⟧ ⟶ V),
      Nonempty (IsColimit (Cofan.mk V i)) := by
  obtain ⟨O, hO, _, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ := exists_scalars_structureSheaf_point hm
  let E := hoToColours hm (point k)
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm (point k))
  let : E.CommShift ℤ := (chosenColours hm (point k)).commShift
  obtain ⟨e⟩ : Nonempty (E.obj O ≅ 𝟙_ _) := hO ▸ nonempty_objColour_iso_unit
    (C := qcohMonoidal hm (point k)) ((isUnitVertex_structureSheaf (point k)).isUnitObject
      (isSymmetricMonoidal_qcohProj hm (point k)))
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm (point k)))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh (point k))
  obtain ⟨J, n, i, ⟨hi⟩⟩ := exists_isColimit_shifts hρ hc hgen hsh (E.objPreimage V)
  let a (j) := ((E.commShiftIso (n j)).app O ≪≫ (shiftFunctor _ (n j)).mapIso e).symm
  obtain ⟨h⟩ := nonempty_isColimit_cofan_of_iso a (isColimitCofanMkObjOfIsColimit E _ i hi)
  exact ⟨J, n, fun j => ((a j).hom ≫ E.map (i j)) ≫ (E.objObjPreimageIso V).hom,
    ⟨h.ofIsoColimit (Cofan.ext (E.objObjPreimageIso V) fun _ => rfl)⟩⟩

/-- **Exterior products with a sheaf carry universal arrows to universal ones.** -/
theorem exists_exteriorSquare (hT : IsUniversallyLeftAdjointable (toPoint T))
    (K : ColoursQCoh hm W) :
    ∃ i : pullbackColourMap hm (toPoint T) ⋙ pullbackColourMap hm (prod.snd W T) ⋙
        tensorRight ((pullbackColourMap hm (prod.fst W T)).obj K) ≅
      (pullbackColourMap hm (toPoint W) ⋙ tensorRight K) ⋙ pullbackColourMap hm (prod.fst W T),
      ∀ {V M} {u : M ⟶ (pullbackColourMap hm (toPoint T)).obj V},
        (pullbackColourMap hm (toPoint T)).IsUniversalArrowTo u →
          (pullbackColourMap hm (prod.fst W T)).IsUniversalArrowTo
            ((pullbackColourMap hm (prod.snd W T) ⋙
              tensorRight ((pullbackColourMap hm (prod.fst W T)).obj K)).map u ≫ i.hom.app V) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square
    (toPoint_ext (prod.snd W T ≫ toPoint T) (prod.fst W T ≫ toPoint W))
  let Q := pullbackColourMap hm (prod.fst W T)
  let e' : pullbackColourMap hm (toPoint T) ⋙ pullbackColourMap hm (prod.snd W T) ≅
    pullbackColourMap hm (toPoint W) ⋙ Q := e
  refine ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e' (tensorRight (Q.obj K)) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (pullbackColourMap hm (toPoint W))
      (Functor.Monoidal.commTensorRight Q K) ≪≫ (Functor.associator _ _ _).symm,
    fun {V M u} hu => ?_⟩
  have h := isUniversalArrowTo_pullback_tensor hT T.property (isPullback_points_prodSnd W T)
    (fun A => ⟨_, he A⟩) hu K
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc] at h
  simpa using h

/-- The exterior products of sheaves on `T` with a sheaf on `W` of a given class. -/
abbrev exteriorWith (W T : Prestack k) (c : SheafClasses W) :
    hoFunctor.obj (QCoh T : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh (prod W T) : SSet.{u + 1}) :=
  hoPullback (prod.snd W T) ⋙ Tori.tensorClass (pullbackClass (prod.fst W T) c)

variable (hm T) in
/-- Exterior products in the monoidal homotopy categories. -/
theorem nonempty_exteriorWith_iso (y : (QCoh W : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (exteriorWith W T (sheafClass y) ⋙ hoToColours hm (prod W T) ≅
      hoToColours hm T ⋙ pullbackColourMap hm (prod.snd W T) ⋙ tensorRight
        ((pullbackColourMap hm (prod.fst W T)).obj ((hoToColours hm W).obj (hoObj y)))) := by
  obtain ⟨D, hD⟩ := exists_tensorProduct (qcohMonoidal hm (prod W T))
  obtain ⟨i⟩ := Tori.nonempty_twist_iso_tensorClass hm hD
    ((underlyingPullback (prod.fst W T)).app _ y)
  obtain ⟨j⟩ := nonempty_tensorRight_iso (C := qcohMonoidal hm (prod W T)) hD
    ((underlyingPullback (prod.fst W T)).app _ y)
  rw [← pullbackClass_sheafClass] at i
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (hoPullback (prod.snd W T))
    (Functor.isoWhiskerRight i.symm _ ≪≫ j.symm ≪≫ Functor.isoWhiskerLeft _
      ((tensoringRight _).mapIso ((Tori.hoToColoursSquare hm (prod.fst W T)).app (hoObj y)))) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Tori.hoToColoursSquare hm (prod.snd W T)) _ ≪≫ Functor.associator _ _ _⟩

/-- **Universal arrows are kept**, if this can be seen on exterior products with test objects. -/
theorem isUniversalArrowTo_map_of_exterior (hT : IsUniversallyLeftAdjointable (toPoint T))
    {S : Set ((QCoh W : SSet.{u + 1}) _⦋0⦌)}
    (hS : ∀ y ∈ S, ∀ n : ℤ, ∃ y' ∈ S,
      Nonempty (((hoToColours hm W).obj (hoObj y))⟦n⟧ ≅ (hoToColours hm W).obj (hoObj y')))
    (hdet : ∀ {M N : hoFunctor.obj (QCoh (prod W T) : SSet.{u + 1})} (f : M ⟶ N), (∀ y ∈ S, ∀ z,
      Function.Bijective fun g : (exteriorWith W T (sheafClass y)).obj z ⟶ M => g ≫ f) → IsIso f)
    [(hoPullback (prod.fst W T)).Faithful]
    (hr : ∀ y ∈ S, ∀ g : (hoPullback (prod.fst W T)).obj (hoObj y) ⟶
      (hoPullback (prod.fst W T)).obj (hoObj y), ∃ h, (hoPullback (prod.fst W T)).map h = g)
    {F : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh W : SSet.{u + 1})}
    [F.IsLeftAdjoint] {Φ : hoFunctor.obj (QCoh (prod W T) : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh (prod W T) : SSet.{u + 1})} [Φ.IsLeftAdjoint]
    (α : hoPullback (prod.fst W T) ⋙ Φ ≅ F ⋙ hoPullback (prod.fst W T))
    (hF : ∀ y ∈ S, Nonempty (F.obj (hoObj y) ≅ hoObj y))
    (hΦ : ∀ y ∈ S, Nonempty (exteriorWith W T (sheafClass y) ⋙ Φ ≅
      exteriorWith W T (sheafClass y)))
    {M : hoFunctor.obj (QCoh (prod W T) : SSet.{u + 1})} {N : hoFunctor.obj (QCoh W : SSet.{u + 1})}
    {u : M ⟶ (hoPullback (prod.fst W T)).obj N}
    (hu : (hoPullback (prod.fst W T)).IsUniversalArrowTo u) :
    (hoPullback (prod.fst W T)).IsUniversalArrowTo (Φ.map u ≫ α.hom.app N) := by
  have hU : ∀ Z : Prestack k, (hoToColours hm Z).IsEquivalence := fun Z =>
    isEquivalence_underlyingToColours (qcohMonoidal hm Z)
  refine Functor.IsUniversalArrowTo.map_of_detecting
    (z := fun p : S × hoFunctor.obj (QCoh T : SSet.{u + 1}) =>
      (exteriorWith W T (sheafClass p.1.1)).obj p.2) α (Adjunction.ofIsLeftAdjoint F)
    (Adjunction.ofIsLeftAdjoint Φ) (fun f hf => hdet f fun y hy z => hf ⟨⟨y, hy⟩, z⟩)
    (fun ⟨⟨y, hy⟩, z⟩ => ?_) hu
  let K := (hoToColours hm W).obj (hoObj y)
  let P := pullbackColourMap hm (toPoint T)
  let A := pullbackColourMap hm (toPoint W)
  have : P.IsRightAdjoint := isRightAdjoint_colourPullback hm hT
  have hL := (Adjunction.ofIsRightAdjoint P).isUniversalArrowTo_unit ((hoToColours hm T).obj z)
  obtain ⟨a⟩ := nonempty_exteriorWith_iso hm T y
  obtain ⟨t⟩ := hΦ y hy
  obtain ⟨s, hs⟩ := exists_exteriorSquare hT K
  obtain ⟨r, hr'⟩ := Functor.IsUniversalArrowTo.exists_iso_of_equivalences
    (hoToColours hm (prod W T)) (hoToColours hm W) (hoToColours hm T)
    (Tori.hoToColoursSquare hm (prod.fst W T)) a s
  let R : ColoursQCoh hm (point k) ⥤ hoFunctor.obj (QCoh W : SSet.{u + 1}) :=
    (A ⋙ tensorRight K) ⋙ (hoToColours hm W).inv
  obtain ⟨J, n, c, ⟨hc⟩⟩ := exists_isColimit_unitShifts
    (P.leftAdjoint.obj ((hoToColours hm T).obj z))
  have : PreservesColimitsOfShape (Discrete J) (hoPullback (prod.fst W T)) :=
    preservesCoproducts_hoFunctor_underlyingPullback (prod.fst W T) J
  have : PreservesColimitsOfShape (Discrete J) R := by
    have := Tori.preservesCoproducts_pullbackColourMap (hq := hm) (toPoint W) J
    have := Tori.preservesCoproducts_tensorLeft K J
    have : PreservesColimitsOfShape (Discrete J) (tensorRight K) :=
      preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _)
    exact comp_preservesColimitsOfShape _ _
  refine ⟨_, (exteriorWith W T (sheafClass y)).mapIso
    ((hoToColours hm T).asEquivalence.unitIso.app z), _, _, hr' (hs hL),
    Functor.IsUniversalArrowTo.map_of_isColimit α r
      (Functor.isoWhiskerLeft (hoToColours hm T).inv t) hc (fun j f => ?_) (hr' (hs hL))⟩
  obtain ⟨y', hy', ⟨m⟩⟩ := hS y hy (n j)
  obtain ⟨φ⟩ := hF y' hy'
  let κ : R.obj ((𝟙_ _)⟦n j⟧) ≅ hoObj y' := (hoToColours hm W).inv.mapIso
    (whiskerRightIso ((A.commShiftIso (n j)).app _ ≪≫
      (shiftFunctor _ (n j)).mapIso (Functor.Monoidal.εIso A).symm) _ ≪≫
        ((tensorRight K).commShiftIso (n j)).app _ ≪≫ (shiftFunctor _ (n j)).mapIso (λ_ _) ≪≫ m) ≪≫
    ((hoToColours hm W).asEquivalence.unitIso.app _).symm
  exact Functor.exists_iso_of_endomorphisms (hr y' hy') κ (F.mapIso κ ≪≫ φ) f

end SatakeTheory
