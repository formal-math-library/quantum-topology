import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SpecFunctors
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.TensorTwist
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.ShiftedInverses

/-!
# The exponential crystal of a sum

On the spectrum of a smooth algebra the exponential crystal of a sum of two functions is the product
of the exponential crystals of the functions.

## Main results

* `MainEquivalence.VacuumUnique.isTensorWith_exponential`: the product.
* `MainEquivalence.VacuumUnique.IsShiftedInverse.exterior`: shifted inverses.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry LanglandsStatement
open AlgebraicGeometry (algSpec)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf isStableCategory_qcoh)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Frame
  SatakeTheory.CoarseFunctor.Joint

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [CharZero k]

/-- The product of a crystal with the exponential of a function is a twist at all smooth points. -/
theorem nonempty_chartComplex_of_isTensorWith [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {X : ClassicalPrestack k}
    (g : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {a b : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorWith ((underlyingPullback (deRhamMap g)).app _ e)
      (SSet.const a : Δ[0] ⟶ QCoh X.deRham) (SSet.const b)) (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] : Nonempty ((chartComplex w).obj (hoObj b) ≅
      (exponentialTwist (lineValue g w)).obj ((chartComplex w).obj (hoObj a))) := by
  have h' := h.nonempty_chartComplex_iso he g w (stdSimplex.obj₀Equiv.symm 0)
  rwa [SSet.const_app_vertex, SSet.const_app_vertex] at h'

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- The algebra of the universal point is smooth. -/
local instance : Algebra.Smooth k ((schemePointsPrestack (specScheme k R)).p.obj
    (specPoint (𝟙 (specScheme k R)))) :=
  inferInstanceAs (Algebra.Smooth k R)

/-- Crystals on a spectrum with the same complex at the universal point. -/
theorem nonempty_iso_of_chartComplex [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {a b : (QCoh (schemePointsPrestack (specScheme k R)).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : Nonempty ((chartComplex (specPoint (𝟙 (specScheme k R)))).obj (hoObj a) ≅
      (chartComplex (specPoint (𝟙 (specScheme k R)))).obj (hoObj b))) :
    Nonempty (hoObj a ≅ hoObj b) := by
  have := (isStableCategory_qcoh (schemePointsPrestack (specScheme k R)).deRham).quasicategory
  obtain ⟨i⟩ := h
  let S := algSpec (CommRingCat.of k)
  let F := BasedFunctor.id (schemePointsPrestack (specScheme k R)).toBasedCategory
  let e : S.obj (op ((schemePointsPrestack (specScheme k R)).p.obj (F.obj (specPoint (𝟙 _))))) ⟶
    specScheme k R := 𝟙 (specScheme k R)
  have : IsIso e := IsIso.id (specScheme k R)
  have hi := areNaturallyEquivalent_deRhamMap_pointFunctor F e
    ((Category.comp_id _).trans (S.map_id _))
  have hj (x : (QCoh (schemePointsPrestack (specScheme k R)).deRham : SSet.{u + 1}) _⦋0⦌) :
      Nonempty (hoObj x ≅
        hoObj ((pointRestriction _ (specPoint (𝟙 (specScheme k R)))).app _ x)) := by
    have h := nonempty_hoObj_iso_of_areNaturallyEquivalent hi x
    rw [show deRhamMap F = 𝟙 _ from rfl, Prestack.underlyingPullback_id] at h
    exact h
  obtain ⟨ja⟩ := hj a
  obtain ⟨jb⟩ := hj b
  exact ⟨ja ≪≫ (toComplex (specPoint (𝟙 (specScheme k R)))).preimageIso i ≪≫ jb.symm⟩

variable {f f₁ f₂ : (schemePointsPrestack (specScheme k R)).toBasedCategory ⥤ᵇ
    (affineLine k).toBasedCategory}
  {e e₁ e₂ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The exponential crystal of a sum** is the product. -/
theorem isTensorWith_exponential (he : IsExponentialCrystal e) (he₁ : IsExponentialCrystal e₁)
    (he₂ : IsExponentialCrystal e₂) (hf : lineValue f₁ (specPoint (𝟙 (specScheme k R))) +
      lineValue f₂ (specPoint (𝟙 _)) = lineValue f (specPoint (𝟙 _))) :
    IsTensorWith ((underlyingPullback (deRhamMap f₂)).app _ e₂)
      (SSet.const ((underlyingPullback (deRhamMap f₁)).app _ e₁) :
        Δ[0] ⟶ QCoh (schemePointsPrestack (specScheme k R)).deRham)
      (SSet.const ((underlyingPullback (deRhamMap f)).app _ e)) := by
  have (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  let w := specPoint (𝟙 (specScheme k R))
  obtain ⟨z, hz⟩ := exists_isTensorWith_const ((underlyingPullback (deRhamMap f₁)).app _ e₁)
    ((underlyingPullback (deRhamMap f₂)).app _ e₂)
  refine isTensorWith_const_congr hz ⟨.refl _⟩ ⟨.refl _⟩ (nonempty_iso_of_chartComplex ?_)
  obtain ⟨i⟩ := nonempty_chartComplex_of_isTensorWith f he (isTensorWith_structureSheaf _) w
  obtain ⟨i₁⟩ := nonempty_chartComplex_of_isTensorWith f₁ he₁ (isTensorWith_structureSheaf _) w
  obtain ⟨i₂⟩ := nonempty_chartComplex_of_isTensorWith f₂ he₂ hz w
  rw [← hf] at i
  exact ⟨i₂ ≪≫ (exponentialTwist _).mapIso i₁ ≪≫ (exponentialTwistAdd _ _).app _ ≪≫ i.symm⟩

section Exterior

variable {k : Type u} [Field k] {A A₁ A₂ : CommAlgCat.{u} k} (β : A₁ ⟶ A)

/-- The universal point of a spectrum. -/
abbrev universalPoint (A : CommAlgCat.{u} k) :
    (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op A))).obj :=
  specPoint (𝟙 ((algSpec (CommRingCat.of k)).obj (op A)))

/-- The value of a function at the image of the universal point. -/
theorem lineValue_specMap (γ : (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj
      (op A₁))).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) :
    lineValue ((specMap β).comp γ) (universalPoint A) =
      β.hom (lineValue γ (universalPoint A₁)) := by
  let g : universalPoint A₁ ⟶ (specMap β).obj (universalPoint A) :=
    CategoryOfElements.homMk _ _ β (show (algSpec (CommRingCat.of k)).map β.op ≫ 𝟙 _ = 𝟙 _ ≫ _ from
      (Category.comp_id _).trans (Category.id_comp _).symm)
  exact (map_lineValue γ g).symm

variable {β} {β₂ : A₂ ⟶ A}

/-- **The exterior product of shifted inverses** of the exponentials of two functions is one for the
sum of the functions. -/
theorem IsShiftedInverse.exterior [CharZero k] [Algebra.Smooth k A]
    {γ : (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op A))).toBasedCategory ⥤ᵇ
      (affineLine k).toBasedCategory}
    {γ₁ : (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op A₁))).toBasedCategory ⥤ᵇ
      (affineLine k).toBasedCategory}
    {γ₂ : (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op A₂))).toBasedCategory ⥤ᵇ
      (affineLine k).toBasedCategory}
    (hγ : β.hom (lineValue γ₁ (universalPoint A₁)) + β₂.hom (lineValue γ₂ (universalPoint A₂)) =
      lineValue γ (universalPoint A))
    {e e₁ e₂ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    (he₁ : IsExponentialCrystal e₁) (he₂ : IsExponentialCrystal e₂) {d₁ d₂ : ℤ}
    {y₁ : (QCoh (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op A₁))).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hy₁ : IsShiftedInverse ((underlyingPullback (deRhamMap γ₁)).app _ e₁) d₁ y₁)
    {y₂ : (QCoh (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op A₂))).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hy₂ : IsShiftedInverse ((underlyingPullback (deRhamMap γ₂)).app _ e₂) d₂ y₂)
    {y : (QCoh (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op A))).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hy : IsTensorWith ((underlyingPullback (deRhamMap (specMap β))).app _ y₁)
      (SSet.const ((underlyingPullback (deRhamMap (specMap β₂))).app _ y₂) : Δ[0] ⟶
        QCoh (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op A))).deRham)
      (SSet.const y)) :
    IsShiftedInverse ((underlyingPullback (deRhamMap γ)).app _ e) (d₁ + d₂) y := by
  rw [← lineValue_specMap β γ₁, ← lineValue_specMap β₂ γ₂] at hγ
  have t := isTensorWith_exponential (R := A) he he₁ he₂ hγ
  rw [← pullback_twist, ← pullback_twist] at t
  have := quasicategory_dgAlgebra k
  exact (hy₁.pullback (deRhamMap (specMap β))).tensor (hy₂.pullback (deRhamMap (specMap β₂))) t
    (hy.comm (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _))

end Exterior

end MainEquivalence.VacuumUnique

end
