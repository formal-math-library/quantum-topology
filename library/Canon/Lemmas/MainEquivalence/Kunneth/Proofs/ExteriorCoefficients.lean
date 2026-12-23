import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.FactorCoefficients
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductSquares
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProjectionFormula
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal

/-!
# Coefficients of exterior products

A sheaf `ε` with a dual gives coefficients: the maps from `ε` are the direct images of the tensor
products with the dual.  Let `ε` live on a space over the first factor of a product.  Then, by base
change and the projection formula, the coefficient of an exterior product in the first factor is the
tensor product of the coefficient of the first factor with the second one.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exteriorCoefficientIso`: coefficients of exterior products in monoidal
  categories.
* `SatakeTheory.MainEquivalence.nonempty_dualCoefficient_iso`: maps from a sheaf with a dual.
* `SatakeTheory.MainEquivalence.nonempty_comp_factorCoefficient_iso`: those of half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry LanglandsSpectral LanglandsStatement LanglandsTheory.Hecke
  LanglandsSpectral.RankOne
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section General

variable {S S' C P : Type*} [Category* S] [Category* S'] [Category* C] [Category* P]
  [MonoidalCategory S] [MonoidalCategory S'] [BraidedCategory S'] [MonoidalCategory C]
  {q₁ : S ⥤ S'} [q₁.Monoidal] {q₂ : C ⥤ S'} [q₂.Monoidal] {R : S' ⥤ C} (adj : q₂ ⊣ R)
  [∀ M N, IsIso (adj.projectionMapRight M N)] {Γ : S ⥤ P} {π : P ⥤ C} (b : Γ ⋙ π ≅ q₁ ⋙ R)
  (y : C) (e : S)

/-- Direct images of exterior products with `y`, tensored with `e` on the first factor. -/
def exteriorPushIso : q₁ ⋙ MonoidalCategory.tensorLeft (q₂.obj y) ⋙ tensorRight (q₁.obj e) ⋙ R ≅
    tensorRight e ⋙ Γ ⋙ π ⋙ tensorRight y :=
  have a' : MonoidalCategory.tensorLeft (q₂.obj y) ⋙ tensorRight (q₁.obj e) ≅
      tensorRight (q₁.obj e) ⋙ MonoidalCategory.tensorLeft (q₂.obj y) :=
    NatIso.ofComponents fun M => α_ (q₂.obj y) M (q₁.obj e)
  have a : MonoidalCategory.tensorLeft (q₂.obj y) ⋙ tensorRight (q₁.obj e) ≅
      tensorRight (q₁.obj e) ⋙ tensorRight (q₂.obj y) :=
    a' ≪≫ Functor.isoWhiskerLeft _ (BraidedCategory.tensorLeftIsoTensorRight (q₂.obj y))
  Functor.isoWhiskerLeft q₁ (Functor.isoWhiskerRight a R) ≪≫
    Functor.isoWhiskerLeft (q₁ ⋙ tensorRight (q₁.obj e)) (projectionFormulaIso adj (Iso.refl _)) ≪≫
    Functor.isoWhiskerRight (Functor.Monoidal.commTensorRight q₁ e) (R ⋙ tensorRight y) ≪≫
    Functor.isoWhiskerLeft (tensorRight e) (Functor.isoWhiskerRight b.symm (tensorRight y))

variable {T B A A₀ A' V : Type*} [Category* T] [Category* B] [Category* A] [Category* A₀]
  [Category* A'] [Category* V] [MonoidalCategory T] {t : T ⥤ S'} [t.Monoidal] {P₁ : B ⥤ T}
  {P₂ : C ⥤ T} {r : B ⥤ S} {I : A₀ ⥤ T} {J : A ⥤ B} {E : A' ⥤ C} [E.Full] [E.Faithful] {U : V ⥤ P}
  {l : A ⥤ A₀} {κ : A₀ ⥤ A'} {c : A ⥤ V} {v : V ⥤ A'}
  (i : l ⋙ I ≅ J ⋙ P₁ ⋙ MonoidalCategory.tensorLeft (P₂.obj y)) (a₁ : P₁ ⋙ t ≅ r ⋙ q₁)
  (a₂ : t.obj (P₂.obj y) ≅ q₂.obj y) (e₁ : κ ⋙ E ≅ I ⋙ t ⋙ tensorRight (q₁.obj e) ⋙ R)
  (e₂ : c ⋙ U ≅ J ⋙ r ⋙ tensorRight e ⋙ Γ) (e₃ : v ⋙ E ≅ U ⋙ π ⋙ tensorRight y)

include adj b

/-- **Coefficients of exterior products.**  Let `c` and `κ` be direct images of tensor products with
`e`, from the first factor and from the product.  Then `κ` takes the exterior products with `y` to
products of `y` with the values of `c`. -/
def exteriorCoefficientIso : l ⋙ κ ≅ c ⋙ v :=
  have j : MonoidalCategory.tensorLeft (P₂.obj y) ⋙ t ≅
      t ⋙ MonoidalCategory.tensorLeft (q₂.obj y) :=
    (Functor.Monoidal.commTensorLeft t _).symm ≪≫
      Functor.isoWhiskerLeft t ((tensoringLeft _).mapIso a₂)
  Functor.fullyFaithfulCancelRight E (Functor.isoWhiskerLeft l e₁ ≪≫
    Functor.isoWhiskerRight i (t ⋙ tensorRight (q₁.obj e) ⋙ R) ≪≫
    Functor.isoWhiskerLeft (J ⋙ P₁) (Functor.isoWhiskerRight j (tensorRight (q₁.obj e) ⋙ R)) ≪≫
    Functor.isoWhiskerLeft J (Functor.isoWhiskerRight a₁
      (MonoidalCategory.tensorLeft (q₂.obj y) ⋙ tensorRight (q₁.obj e) ⋙ R)) ≪≫
    Functor.isoWhiskerLeft (J ⋙ r) (exteriorPushIso adj b y e) ≪≫
    Functor.isoWhiskerRight e₂.symm (π ⋙ tensorRight y) ≪≫ Functor.isoWhiskerLeft c e₃.symm)

end General

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Maps from a sheaf with a dual** are direct images of tensor products with the dual. -/
theorem nonempty_dualCoefficient_iso {Y Z : Prestack k} {f : Z ⟶ Y}
    {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {Ψ : (QCoh Y : SSet.{u + 1}) ⟶ QCoh Z}
    (hΨ : IsTensorWith x (underlyingPullback f) Ψ) {A : SSet.{u + 1}} (hA : IsStableCategory A)
    {Q : A ⟶ QCoh Z} {κ : A ⟶ QCoh Y} (hκ : IsRightAdjointOn Ψ Q κ)
    {R : ColoursQCoh hm Z ⥤ ColoursQCoh hm Y} (adj : pullbackColourMap hm f ⊣ R)
    (y : ColoursQCoh hm Z) [ExactPairing ((sheafToColours hm Z).obj (hoObj x)) y] :
    Nonempty (StableHomotopy.map hA (isStableCategory_qcoh Y) κ ⋙ CoarseFunctor.toColours hm Y ≅
      StableHomotopy.map hA (isStableCategory_qcoh Z) Q ⋙ CoarseFunctor.toColours hm Z ⋙
        tensorRight y ⋙ R) := by
  obtain ⟨i⟩ := nonempty_toColours_iso_of_isTensorWith hm hΨ
  obtain ⟨ε, hε⟩ := exists_bijective_map_of_isRightAdjointOn hA (isStableCategory_qcoh Y)
    (isStableCategory_qcoh Z) hκ
  let T := pullbackColourMap hm f ⋙ tensorRight ((sheafToColours hm Z).obj (hoObj x))
  let ε' : (StableHomotopy.map hA (isStableCategory_qcoh Y) κ ⋙ CoarseFunctor.toColours hm Y) ⋙ T ⟶
      StableHomotopy.map hA (isStableCategory_qcoh Z) Q ⋙ CoarseFunctor.toColours hm Z :=
    Functor.whiskerLeft (StableHomotopy.map hA (isStableCategory_qcoh Y) κ) i.inv ≫
      Functor.whiskerRight ε (CoarseFunctor.toColours hm Z)
  exact _root_.MainEquivalence.nonempty_iso_comp_rightAdjoint ε' (fun N M =>
    (couniversal_iff_of_equivalences i.symm (ε.app M)).2 (fun N => hε N M) N)
      (adj.comp (tensorRightAdjunction _ y))

variable {X Y W Z : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {x : ((squareRootGerbe L).prod (squareRootGerbe M)).toBasedCategory ⥤ᵇ
    (squareRootGerbe L₀).toBasedCategory}
  {ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
  {ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Coefficients in the first factor of an exterior product** are products of the coefficients of
the first factor and the second factor. -/
theorem nonempty_comp_factorCoefficient_iso
    (hZ : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra Z.deRham)) (hε : IsDualisable (qcohProj Z.deRham) ε)
    {Ψ : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) ⟶
      QCoh (Z.prod (squareRootGerbe M)).deRham}
    (hΨ : IsTensorWith ((underlyingPullback (deRhamMap (prodFst Z (squareRootGerbe M)))).app _ ε)
      (underlyingPullback (deRhamMap (prodSnd Z (squareRootGerbe M)))) Ψ)
    {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted M}
    (hκ : IsRightAdjointOn Ψ ((halfTwisted L₀).ι ≫ underlyingPullback
      (deRhamMap ((timesMap ρ (squareRootGerbe M)).comp x))) (κ ≫ (halfTwisted M).ι))
    {Ψ₁ : (QCoh (point k) : SSet.{u + 1}) ⟶ QCoh Z.deRham}
    (hΨ₁ : IsTensorWith ε (underlyingPullback (toPoint Z.deRham)) Ψ₁)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hc : IsRightAdjointOn Ψ₁ ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap ρ)) c)
    {y : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) _⦋0⦌}
    {v : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted M}
    (hv : IsTensorWith y (underlyingPullback (toPoint _)) (v ≫ (halfTwisted M).ι))
    {l : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      StableHomotopy (isStableCategory_halfTwisted L₀)}
    (i : l ⋙ onRootPairs hm x ≅ (ofHalfTwisted L ⋙ CoarseFunctor.toColours hm _ ⋙
      pullbackColourMap hm (deRhamMap (prodFst _ _))) ⋙ MonoidalCategory.tensorLeft
        ((pullbackColourMap hm (deRhamMap (prodSnd _ _))).obj
          ((sheafToColours hm _).obj (hoObj y)))) :
    Nonempty (l ⋙ StableHomotopy.map _ (isStableCategory_halfTwisted M) κ ≅
      StableHomotopy.map _ (isStableCategory_qcoh (point k)) c ⋙ StableHomotopy.map _ _ v) := by
  let G := squareRootGerbe L
  let G' := squareRootGerbe M
  let q₁ : (Z.prod G').deRham ⟶ Z.deRham := deRhamMap (prodFst Z G')
  let q₂ : (Z.prod G').deRham ⟶ G'.deRham := deRhamMap (prodSnd Z G')
  let P₁ : (G.prod G').deRham ⟶ G.deRham := deRhamMap (prodFst G G')
  let P₂ : (G.prod G').deRham ⟶ G'.deRham := deRhamMap (prodSnd G G')
  let t : (Z.prod G').deRham ⟶ (G.prod G').deRham := deRhamMap (timesMap ρ G')
  have hq : IsIso (prod.lift q₁ q₂) := LanglandsTheory.isIso_deRhamProdComparison Z G'
  obtain ⟨ε', ⟨p⟩⟩ := (isDualisable_iff_exactPairing (C := qcohMonoidal hm Z.deRham)).1 hε
  obtain ⟨Γ, adjΓ, R, adj, hR, ⟨b⟩⟩ := exists_productSquare_of_hasCompactUnits hq hZ
  let p' : ExactPairing ((CoarseFunctor.toColours hm Z.deRham ⋙ pullbackColourMap hm q₁).obj
      (hoObj ε)) ((pullbackColourMap hm q₁).obj ε') :=
    Functor.Monoidal.mapExactPairing (pullbackColourMap hm q₁)
      ((sheafToColours hm Z.deRham).obj (hoObj ε)) ε'
  let p'' : ExactPairing ((sheafToColours hm _).obj (hoObj ((underlyingPullback q₁).app _ ε)))
      ((pullbackColourMap hm q₁).obj ε') :=
    exactPairingCongrLeft ((toColoursPull hm q₁).app (hoObj ε))
  obtain ⟨e₁⟩ := nonempty_dualCoefficient_iso hm hΨ (isStableCategory_halfTwisted L₀) hκ adj
    ((pullbackColourMap hm q₁).obj ε')
  obtain ⟨e₂⟩ := nonempty_dualCoefficient_iso hm hΨ₁ (isStableCategory_halfTwisted L) hc adjΓ ε'
  obtain ⟨e₃⟩ := nonempty_toColours_iso_of_isTensorWith hm hv
  rw [StableHomotopy.map_comp (hD := isStableCategory_halfTwisted M) κ,
    StableHomotopy.map_comp (hD := isStableCategory_qcoh _) (halfTwisted L₀).ι] at e₁
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _) (halfTwisted L).ι] at e₂
  rw [StableHomotopy.map_comp (hD := isStableCategory_halfTwisted M) v] at e₃
  have w : t ≫ deRhamMap x = deRhamMap ((timesMap ρ G').comp x) :=
    LanglandsTheory.deRhamMap_comp_eq _ _
  have w₁ : t ≫ P₁ = q₁ ≫ deRhamMap ρ :=
    (LanglandsTheory.deRhamMap_comp_eq _ _).trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm
  have w₂ : t ≫ P₂ = q₂ := LanglandsTheory.deRhamMap_comp_eq _ _
  let a₀ : (ofHalfTwisted L₀ ⋙ hoPull (deRhamMap ((timesMap ρ G').comp x))) ⋙
      CoarseFunctor.toColours hm _ ≅ onRootPairs hm x ⋙ pullbackColourMap hm t :=
    Functor.isoWhiskerLeft (ofHalfTwisted L₀)
      (toColoursPull hm (deRhamMap ((timesMap ρ G').comp x)) ≪≫
        Functor.isoWhiskerLeft (CoarseFunctor.toColours hm _) (pullbackColourMapOfEq hm w))
  let a₁ : pullbackColourMap hm P₁ ⋙ pullbackColourMap hm t ≅
      pullbackColourMap hm (deRhamMap ρ) ⋙ pullbackColourMap hm q₁ :=
    (pullbackColourMapOfEq hm w₁).symm ≪≫ pullbackColourMapOfEq hm rfl
  let a₄ : (ofHalfTwisted L ⋙ hoPull (deRhamMap ρ)) ⋙ CoarseFunctor.toColours hm _ ≅
      (ofHalfTwisted L ⋙ CoarseFunctor.toColours hm _) ⋙ pullbackColourMap hm (deRhamMap ρ) :=
    Functor.isoWhiskerLeft (ofHalfTwisted L) (toColoursPull hm (deRhamMap ρ))
  let cy : ColoursQCoh hm G'.deRham := (sheafToColours hm G'.deRham).obj (hoObj y)
  let J : StableHomotopy (isStableCategory_halfTwisted L) ⥤ ColoursQCoh hm G.deRham :=
    ofHalfTwisted L ⋙ CoarseFunctor.toColours hm _
  let E : StableHomotopy (isStableCategory_halfTwisted M) ⥤ ColoursQCoh hm G'.deRham :=
    ofHalfTwisted M ⋙ CoarseFunctor.toColours hm _
  let i' : l ⋙ onRootPairs hm x ≅ J ⋙ pullbackColourMap hm P₁ ⋙
    MonoidalCategory.tensorLeft ((pullbackColourMap hm P₂).obj cy) := i
  let e₁' : StableHomotopy.map _ (isStableCategory_halfTwisted M) κ ⋙ E ≅
      onRootPairs hm x ⋙ pullbackColourMap hm t ⋙
        tensorRight ((pullbackColourMap hm q₁).obj ε') ⋙ R :=
    e₁ ≪≫ Functor.isoWhiskerRight a₀ (tensorRight ((pullbackColourMap hm q₁).obj ε') ⋙ R)
  let e₂' : StableHomotopy.map _ (isStableCategory_qcoh (point k)) c ⋙
      CoarseFunctor.toColours hm _ ≅ J ⋙ pullbackColourMap hm (deRhamMap ρ) ⋙ tensorRight ε' ⋙ Γ :=
    e₂ ≪≫ Functor.isoWhiskerRight a₄ (tensorRight ε' ⋙ Γ)
  let e₃' : StableHomotopy.map _ (isStableCategory_halfTwisted M) v ⋙ E ≅
      CoarseFunctor.toColours hm _ ⋙ pullbackColourMap hm (toPoint G'.deRham) ⋙ tensorRight cy := e₃
  let a₂ : (pullbackColourMap hm t).obj ((pullbackColourMap hm P₂).obj cy) ≅
      (pullbackColourMap hm q₂).obj cy := (pullbackColourMapOfEq hm w₂).symm.app cy
  exact ⟨exteriorCoefficientIso (J := J) (E := E) adj b cy ε' i' a₁ a₂ e₁' e₂' e₃'⟩

end SatakeTheory.MainEquivalence

end
