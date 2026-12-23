import Canon.Lemmas.LanglandsSpectral.SL.ExtendableStrict
import Canon.Lemmas.MainEquivalence.Deformations.ClassOperators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SplitThickening

/-!
# Operators that give the classes of first-order deformations

Let `f : O ⟶ Z` be a map from a split first-order thickening.  The inverse image of a sheaf on the
product of `Z` with a prestack `Y` is a deformation of its restriction to the closed subspace.  An
operator on the sheaf, with coefficients in a sheaf `t` on `Z`, and one map `κ` of the restriction
of `t` give the class of this deformation for all products, crystals and representations at once.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SplitThickening.GivesClassOver`: the operator gives the class.
* `SatakeTheory.MainEquivalence.SplitThickening.exists_givesClassOver`: representations.
* `SatakeTheory.MainEquivalence.SplitThickening.givesClassOver_zero`: sheaves from `Y`.
* `SatakeTheory.MainEquivalence.SplitThickening.GivesClassOver.tensor`: tensor products.
* `SatakeTheory.MainEquivalence.SplitThickening.GivesClassOver.map`: restriction to `Y' ⟶ Y`.
* `SatakeTheory.MainEquivalence.SplitThickening.GivesClassOver.of_universal`: integrals over `Y`.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
open Functor.OplaxMonoidal LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.MainEquivalence.SplitThickening

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap pushLax pushProdLax

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O Z : Prestack k} (D : SplitThickening hm O)
  (f : O ⟶ Z) {t : ColoursQCoh hm Z}
  (κ : (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).obj t ⟶ D.triangle.degree)

/-- The map of coefficients on the product with a prestack. -/
def coefficients (Y : Prestack k) :
    (pullbackColourMap hm (prod.map f (𝟙 Y)) ⋙ pullbackColourMap hm (D.inclProd Y)).obj
      ((pullbackColourMap hm (prod.fst Z Y)).obj t) ⟶ (D.triangleProd Y).degree :=
  (pullbackColourMap hm (D.inclProd Y)).map
      ((pullbackSquare hm (prod.map_fst f (𝟙 Y)).symm).hom.app t) ≫
    (D.square Y).hom.app _ ≫ (pullbackColourMap hm (prod.fst D.closed Y)).map κ ≫
      (D.degreeIso Y).hom

/-- Maps of coefficients restrict. -/
theorem coefficients_map {Y Y' : Prestack k} (g : Y' ⟶ Y) :
    (pullbackColourMap hm (D.inclProd Y')).map ((pullbackColourMap hm (prod.map f (𝟙 Y'))).map
        ((pullbackColourMapOfEq hm (prodMap_id_fst Z g)).hom.app t)) ≫
      (pullbackColourMap hm (D.inclProd Y')).map
        ((pullbackSquare hm (prodMap_square f g)).hom.app _) ≫ (D.mapSquare g).hom.app _ ≫
        (pullbackColourMap hm (prod.map (𝟙 D.closed) g)).map (D.coefficients f κ Y) ≫
          (pullbackColourMap hm (prod.map (𝟙 D.closed) g)).map (D.degreeIso Y).inv ≫
            (pullbackColourMapOfEq hm (prodMap_id_fst D.closed g)).inv.app D.triangle.degree ≫
              (D.degreeIso Y').hom = D.coefficients f κ Y' :=
  coefficients_comp (pullbackSquare hm (prod.map_fst f (𝟙 Y)).symm)
    (pullbackSquare hm (prod.map_fst f (𝟙 Y')).symm) (pullbackSquare hm (prodMap_square f g))
    (D.square Y) (D.square Y') (D.mapSquare g) (pullbackColourMapOfEq hm (prodMap_id_fst Z g))
    (pullbackColourMapOfEq hm (prodMap_id_fst D.closed g)) (pullbackSquare_hom_app hm _)
    (pullbackSquare_hom_app hm _) (pullbackSquare_hom_app hm _) (pullbackSquare_hom_app hm _)
    (pullbackSquare_hom_app hm _) (pullbackSquare_hom_app hm _)
    (exists_pullbackColourMapOfEq_app hm _) (exists_pullbackColourMapOfEq_app hm _) κ
    (D.degreeIso Y) (D.degreeIso Y')

/-- An operator on a sheaf on the product of `Z` with `Y` **gives the class** of its inverse image
to the thickening. -/
def GivesClassOver (Y : Prestack k) {M : ColoursQCoh hm (prod Z Y)}
    (θ : M ⟶ M ⊗ (pullbackColourMap hm (prod.fst Z Y)).obj t) : Prop :=
  GivesClass (D.triangleProd Y) (D.constants Y) (pullbackColourMap hm (prod.map f (𝟙 Y)))
    (D.coefficients f κ Y) θ

variable {D f κ} {Y : Prestack k}

/-- Operators that give classes restrict along maps of the second factor. -/
theorem GivesClassOver.map {Y' : Prestack k} {g : Y' ⟶ Y} {a : prod Z Y' ⟶ prod Z Y}
    (ha : a = prod.map (𝟙 Z) g) {M : ColoursQCoh hm (prod Z Y)}
    {θ : M ⟶ M ⊗ (pullbackColourMap hm (prod.fst Z Y)).obj t} (h : D.GivesClassOver f κ Y θ)
    (e : (pullbackColourMap hm a).obj ((pullbackColourMap hm (prod.fst Z Y)).obj t) =
      (pullbackColourMap hm (prod.fst Z Y')).obj t) :
    D.GivesClassOver f κ Y' (withCoefficients (pullbackColourMap hm a) θ (eqToHom e)) := by
  subst ha
  obtain ⟨p, hp⟩ := exists_pullbackColourMapOfEq_app hm (prodMap_id_fst Z g) t
  have h' := (GivesClass.baseChange (pullbackSquare hm (prodMap_square f g)) (D.mapSquare g)
    (D.isBaseChange_map g) (D.exists_constants_iso g) h).map_coefficients
      (Iso.inv_hom_id_app (pullbackColourMapOfEq hm (prodMap_id_fst Z g)) t)
      (D.coefficients_map f κ g)
  rw [Category.assoc, LanglandsSpectral.inv_app_eq_eqToHom hp] at h'
  exact h'

/-- **The Leibniz rule.** -/
theorem GivesClassOver.tensor {M N : ColoursQCoh hm (prod Z Y)}
    {θ : M ⟶ M ⊗ (pullbackColourMap hm (prod.fst Z Y)).obj t}
    {θ' : N ⟶ N ⊗ (pullbackColourMap hm (prod.fst Z Y)).obj t} (h : D.GivesClassOver f κ Y θ)
    (h' : D.GivesClassOver f κ Y θ') : D.GivesClassOver f κ Y (leibniz (𝟙 M) θ (𝟙 N) θ') :=
  GivesClass.tensor (D.isDerivation_triangleProd Y) h h'

/-- The coefficients of an operator may be mapped to other ones. -/
theorem givesClassOver_comp_whiskerLeft {t' : ColoursQCoh hm Z} (r : t ⟶ t')
    {κ' : (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).obj t' ⟶ D.triangle.degree}
    {M : ColoursQCoh hm (prod Z Y)}
    (θ : M ⟶ M ⊗ (pullbackColourMap hm (prod.fst Z Y)).obj t) :
    D.GivesClassOver f κ' Y (θ ≫ M ◁ (pullbackColourMap hm (prod.fst Z Y)).map r) ↔
      D.GivesClassOver f ((pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).map r ≫ κ') Y θ :=
  (givesClass_comp_whiskerLeft _ θ).trans (iff_of_eq (congrArg (fun κ => GivesClass
    (D.triangleProd Y) (D.constants Y) (pullbackColourMap hm (prod.map f (𝟙 Y))) κ θ)
      (map_comp_coefficients (pullbackSquare hm (prod.map_fst f (𝟙 Y)).symm) (D.square Y) r κ'
        (D.degreeIso Y).hom)))

variable (D f κ) in
/-- **Sheaves from the second factor** have constant inverse images. -/
theorem givesClassOver_zero (P : ColoursQCoh hm Y) :
    D.GivesClassOver f κ Y (M := (pullbackColourMap hm (prod.snd Z Y)).obj P) 0 :=
  givesClass_zero (a := (pullbackColourMap hm (prod.snd D.base Y)).obj P)
    ((pullbackSquare hm ((prod.map_snd f (𝟙 Y)).trans
      (prod.map_snd D.retraction (𝟙 Y)).symm)).app P)

variable (hY : IsUniversallyLeftAdjointable (prod.fst Z Y))

include hY

/-- **Integrals over the second factor.** -/
theorem GivesClassOver.of_universal {M : ColoursQCoh hm (prod Z Y)} {N : ColoursQCoh hm Z}
    {m : M ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj N}
    (hM : (pullbackColourMap hm (prod.fst Z Y)).IsUniversalArrowTo m)
    {θ' : M ⟶ M ⊗ (pullbackColourMap hm (prod.fst Z Y)).obj t} (h : D.GivesClassOver f κ Y θ')
    {θ : N ⟶ N ⊗ t} (hθ : m ≫ (pullbackColourMap hm (prod.fst Z Y)).map θ ≫ δ _ N t =
      θ' ≫ m ▷ (pullbackColourMap hm (prod.fst Z Y)).obj t) :
    GivesClass D.triangle (pullbackColourMap hm D.retraction) (pullbackColourMap hm f) κ θ := by
  have := fun B A => D.isIso_projectionMap B A
  have := fun B A => D.isIso_projectionMap_prod Y B A
  refine GivesClass.of_universal (pullbackSquare hm (prod.map_fst f (𝟙 Y)).symm) (D.square Y)
    (D.isBaseChange_triangleProd Y) (fun a => ?_) (fun {W} a b hab => ?_) h hθ
  · exact ⟨(pullbackColourMap hm (prod.fst D.base Y)).obj a,
      ⟨((pullbackSquare hm (prod.map_fst D.retraction (𝟙 Y)).symm).app a).symm⟩⟩
  · have hO := isUniversallyLeftAdjointable_prodFst_of_hom hY f
    refine (isUniversalArrowTo_prodMap hm hO D.incl (isUniversalArrowTo_prodMap hm hY f hM) W).1 ?_
    exact (Category.assoc _ _ _).trans (hab.trans (Category.assoc _ _ _).symm)

variable (D f)

/-- Maps to the degree of the product come from maps of coefficients. -/
theorem exists_coefficients {M : ColoursQCoh hm (prod Z Y)}
    {τ : M ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj t}
    (hτ : (pullbackColourMap hm (prod.fst Z Y)).IsUniversalArrowTo τ)
    (a : (pullbackColourMap hm (prod.map f (𝟙 Y)) ⋙ pullbackColourMap hm (D.inclProd Y)).obj M ⟶
      (D.triangleProd Y).degree) :
    ∃ κ, (pullbackColourMap hm (prod.map f (𝟙 Y)) ⋙ pullbackColourMap hm (D.inclProd Y)).map τ ≫
      D.coefficients f κ Y = a := by
  have hO := isUniversallyLeftAdjointable_prodFst_of_hom hY f
  obtain ⟨κ, hκ⟩ := (isUniversalArrowTo_prodMap hm hO D.incl
    (isUniversalArrowTo_prodMap hm hY f hτ) _).2 (a ≫ (D.degreeIso Y).inv)
  refine ⟨κ, ?_⟩
  rw [← cancel_mono (D.degreeIso Y).inv, ← hκ]
  simp [coefficients]

/-- **One map of coefficients gives the classes of all representations.** -/
theorem exists_givesClassOver [IsAlgClosed k] {B : Type*} [Category* B] [Abelian B] [Linear k B]
    [TensorCat.IsSemisimple B] [∀ X Y : B, Module.Finite k (X ⟶ Y)] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B]
    (hB : ∀ M : B, ∃ M', Nonempty (ExactPairing M M')) {W : B ⥤ ColoursQCoh hm (prod Z Y)}
    [W.Braided] [W.Additive] {Q V₀ V₀' : B} [ExactPairing V₀ V₀'] {w : ∀ V, V ⟶ V ⊗ Q}
    {j : Q ⟶ V₀' ⊗ V₀} (h : ∀ (S : B) (θ : NaturalDerivation (𝟭 B) S) (V : B),
      θ.app V = w V ≫ V ◁ (j ≫ (tensorLeftHomEquiv V₀ V₀ V₀' S).symm (θ.app V₀)))
    {τ : W.obj Q ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj t}
    (hτ : (pullbackColourMap hm (prod.fst Z Y)).IsUniversalArrowTo τ) :
    ∃ κ, ∀ V, D.GivesClassOver f κ Y (withCoefficients W (w V) τ) := by
  have := fun B A => D.isIso_projectionMap_prod Y B A
  obtain ⟨a, ha⟩ := exists_givesClass (T := D.triangleProd Y) (R := D.constants Y)
    (J := pullbackColourMap hm (prod.map f (𝟙 Y))) (D.isDerivation_triangleProd Y) (k := k) hB h
    (W := W)
  obtain ⟨κ, hκ⟩ := D.exists_coefficients f hY hτ a
  exact ⟨κ, fun V => ha hκ V⟩

end SatakeTheory.MainEquivalence.SplitThickening

end
