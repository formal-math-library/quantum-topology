import Canon.Lemmas.MainEquivalence.Contraction.Proofs.TorsionCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme
import Canon.Lemmas.SatakeTheory.DerivedFoundations.QuotientPrestacks

/-!
# Crystals carried by a map, on smooth charts

A crystal on a prestack in groupoids is carried by a map if it has no arrows to crystals that vanish
along the map. On a smooth chart it then has no arrows to complexes on which functions are locally
nilpotent whose common zeros the map does not meet.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsCarriedBy`: carried crystals.
* `SatakeTheory.MainEquivalence.IsCarriedBy.eq_zero`: arrows on a chart.
-/

noncomputable section

universe u

open CategoryTheory DerivedCategory DerivedGeometry Limits Opposite
open AlgebraicGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Frame SatakeTheory.CoarseFunctor.Joint
open LanglandsStatement (schemeDeRham)

namespace SatakeTheory.CoarseFunctor

/-- Pullback of crystals to a retract. -/
theorem underlyingPullback_comp_eq_id {k : Type u} [Field k] [CharZero k]
    {P Q : ClassicalPrestack k} {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {G : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}
    (h : F.comp G = BasedFunctor.id _) :
    underlyingPullback (deRhamMap G) ≫ underlyingPullback (deRhamMap F) = 𝟙 _ :=
  (Prestack.underlyingPullback_comp _ _).symm.trans ((congrArg (fun H =>
    underlyingPullback (deRhamMap H)) h).trans (Prestack.underlyingPullback_id _))

variable {k : Type u} [Field k] (X : ClassicalPrestack k) (b : X.obj)

/-- The universal point of the chart of a point. -/
abbrev universalPoint : (elementsPrestack X (coyoneda.obj (op b))).obj := ⟨b, 𝟙 b⟩

/-- The points of the scheme of a point, as maps out of the universal point of its chart. -/
theorem pointFunctor_comp_chartToScheme :
    (pointFunctor (elementsPrestack X (coyoneda.obj (op b)))
      (𝟙 (pointSpec (universalPoint X b)))).comp (chartToScheme X b) =
        BasedFunctor.id (schemePointsPrestack (pointSpec b)).toBasedCategory := by
  have : (schemePointsPrestack (pointSpec b)).p.Faithful :=
    inferInstanceAs (CategoryOfElements.π _).Faithful
  refine DerivedFoundations.basedFunctor_ext fun y => ?_
  let z := (sliceSection (elementsPrestack X (coyoneda.obj (op b)))
    (𝟙 (pointSpec (universalPoint X b)))).obj y
  have h : z.1.2 = z.2.down.1 := z.2.down.2.symm.trans (Category.id_comp _)
  exact (congrArg (fun f : b ⟶ z.1.1 => (⟨X.p.obj z.1.1, (algSpec (CommRingCat.of k)).map
    (X.p.map f).op ≫ 𝟙 (pointSpec b)⟩ :
      ((Scheme.schemePoints (CommRingCat.of k)).obj (pointSpec b)).Elements)) h).trans
    (Functor.congr_obj (sliceSection_comp (elementsPrestack X (coyoneda.obj (op b)))
      (𝟙 (pointSpec (universalPoint X b)))) y)

variable [CharZero k]

/-- A crystal on the scheme of a point is the restriction of its pullback to the chart. -/
theorem chartToScheme_comp_pointRestriction :
    underlyingPullback (deRhamMap (chartToScheme X b)) ≫
      pointRestriction (elementsPrestack X (coyoneda.obj (op b))) (universalPoint X b) = 𝟙 _ :=
  underlyingPullback_comp_eq_id (pointFunctor_comp_chartToScheme X b)

end SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X W : ClassicalPrestack k}

/-- A crystal is *carried* by a map if it has no arrows to crystals that vanish along the map. -/
def IsCarriedBy (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (N : StableHomotopy (isStableCategory_qcoh X.deRham)) : Prop :=
  ∀ Z, IsZero ((StableHomotopy.map (isStableCategory_qcoh X.deRham)
      (isStableCategory_qcoh W.deRham)
      (underlyingPullback (deRhamMap F))).obj Z) → ∀ f : N ⟶ Z, f = 0

variable {F : W.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {N : StableHomotopy (isStableCategory_qcoh X.deRham)} (hN : IsCarriedBy F N) {b : X.obj}
  (hb : ∀ x : X.obj, ∃ (d : X.obj) (m : x ⟶ d) (n : b ⟶ d), (X.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hN hb

/-- **Carried crystals stay carried on smooth charts.** -/
theorem IsCarriedBy.elementsProj : IsCarriedBy (LanglandsSpectral.sliceMap F b)
    ((StableHomotopy.map _ (isStableCategory_qcoh _)
      (underlyingPullback (deRhamMap (elementsProj X (coyoneda.obj (op b)))))).obj N) := by
  intro I hI f
  have := quasicategory_dgAlgebra k
  have w₀ := (LanglandsSpectral.deRhamMap_sliceMap_comp F b).symm
  obtain ⟨M, ε, h₁, h₂⟩ := exists_couniversal_of_leftFibration
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj X _))
    (hasPointwisePushforward_elementsProj X hb)
    (Prestack.isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap
      (LanglandsSpectral.isPullback_pointsMap_sliceMap F b).flip w₀).flip w₀.symm)
    w₀.symm I
  have hM : IsZero ((StableHomotopy.map (isStableCategory_qcoh X.deRham)
      (isStableCategory_qcoh W.deRham) (underlyingPullback (deRhamMap F))).obj M) :=
    (IsZero.iff_id_eq_zero _).2 ((h₂ _).1 (hI.eq_of_tgt _ _))
  have h : Subsingleton (N ⟶ M) := ⟨fun g h => (hN M hM g).trans (hN M hM h).symm⟩
  exact (@Function.Surjective.subsingleton _ _ _ h (h₁ N).2).elim _ _

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k (X.p.obj b)]

/-- **Carried crystals have no arrows to torsion complexes** on a smooth chart, if the map misses
the common zeros of the functions that act locally nilpotently. -/
theorem IsCarriedBy.eq_zero {ι : Type*} {x : ι → X.p.obj b}
    (hF : ∀ (a : W.obj) (n : b ⟶ F.obj a), (Ideal.span (Set.range x)).map (X.p.map n).hom = ⊤)
    {Z : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj b)))}
    (hZ : ∀ j, powerTorsion (mulOperator (x j) : differentialOperators k (X.p.obj b)) Z)
    (f : (chartComplex b).obj N ⟶ Z) : f = 0 := by
  let Y := elementsPrestack X (coyoneda.obj (op b))
  let w : Y.obj := universalPoint X b
  have : Algebra.Smooth k (Y.p.obj w) := inferInstanceAs (Algebra.Smooth k (X.p.obj b))
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj b))) ⥤
      StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b))) :=
    moduleCrystal k (X.p.obj b)
  have : E.IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj b)
  let P := StableHomotopy.map (isStableCategory_qcoh (schemeDeRham (pointSpec b)))
    (isStableCategory_qcoh Y.deRham) (underlyingPullback (deRhamMap (chartToScheme X b)))
  have hP : P ⋙ chartRestriction w = 𝟭 _ :=
    (StableHomotopy.map_comp _ _).symm.trans ((congrArg (StableHomotopy.map _ _)
      (chartToScheme_comp_pointRestriction X b)).trans
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)))
  have e : (chartComplex w).obj (P.obj (E.obj Z)) ≅ Z :=
    (toComplex w).mapIso (eqToIso (Functor.congr_obj hP (E.obj Z))) ≪≫
      (E.asEquivalence.unitIso.app Z).symm
  have h₀ := isZero_pullback_of_powerTorsion (LanglandsSpectral.sliceMap F b) (w := w) (x := x)
    (fun a => ⟨⟨a.2, Category.id_comp _⟩, hF a.1 a.2⟩) (M := P.obj (E.obj Z))
    fun j => (powerTorsion _).prop_of_iso e.symm (hZ j)
  have h₁ := hN.elementsProj hb _ h₀
  have : P.IsEquivalence := isEquivalence_sheafPullback_chartToScheme X b
  have h₂ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh Y.deRham) (areNaturallyEquivalent_chartToScheme X b)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h₂
  obtain ⟨i⟩ := h₂
  let c : E.obj ((chartComplex b).obj N) ≅ (chartRestriction b).obj N :=
    E.asEquivalence.counitIso.app _
  exact E.map_injective (P.map_injective ((cancel_epi (P.mapIso c ≪≫ i.app N).inv).1
    ((h₁ _).trans (h₁ _).symm)))

end SatakeTheory.MainEquivalence

end
