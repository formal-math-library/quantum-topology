import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.CommutingRepresentations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.OnePointTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles

/-!
# Coefficients of degree two commute

Vector bundles on the de Rham space of a curve have no cohomology in degree four.  So two maps to
the unit, shifted by two, commute on all operators that a natural derivation of representations
gives on the values at one point of the curve.

## Main results

* `SatakeTheory.MainEquivalence.NaturalDerivation.ReachesLieAlgebra.coefficientsCommute_of_shift`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry DerivedGeometry.Prestack SatakeTheory.Tori InfinityCat LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Shifts

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S Y Y' : Prestack k}

/-- Tensor products of shifts of the unit. -/
theorem nonempty_shift_tensor_iso {L L' : ColoursQCoh hm S} {m n p : ℤ} (h : n + m = p)
    (l : L ≅ (𝟙_ _)⟦m⟧) (l' : L' ≅ (𝟙_ _)⟦n⟧) :
    Nonempty (L' ⊗ L ≅ (𝟙_ (ColoursQCoh hm S))⟦p⟧) :=
  ⟨whiskerLeftIso L' l ≪≫ ((tensorLeft L').commShiftIso m).app (𝟙_ _) ≪≫
    (shiftFunctor _ m).mapIso (ρ_ L' ≪≫ l') ≪≫ ((shiftFunctorAdd' _ n m p h).app _).symm⟩

/-- Inverse images of shifts of the unit. -/
theorem nonempty_pullback_shift_unit_iso (f : Y ⟶ S) (n : ℤ) :
    Nonempty ((pullbackColourMap hm f).obj ((𝟙_ _)⟦n⟧) ≅ (𝟙_ (ColoursQCoh hm Y))⟦n⟧) :=
  ⟨((pullbackColourMap hm f).commShiftIso n).app (𝟙_ _) ≪≫
    (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso (pullbackColourMap hm f)).symm⟩

/-- Along isomorphisms of prestacks, vector bundles have no maps of a degree if this holds for the
other prestack. -/
theorem subsingleton_hom_of_isIso (e : Y' ⟶ Y) [IsIso e] {n : ℤ}
    (h : ∀ K : ColoursQCoh hm Y, toSkeleton K ∈ bundleClasses Y → Subsingleton (K ⟶ (𝟙_ _)⟦n⟧))
    {K M : ColoursQCoh hm Y'} (hK : toSkeleton K ∈ bundleClasses Y') (i : M ≅ (𝟙_ _)⟦n⟧) :
    Subsingleton (K ⟶ M) := by
  obtain ⟨j⟩ := nonempty_pullback_shift_unit_iso (hm := hm) (inv e) n
  obtain ⟨f, -, -⟩ := exists_colourPullback_id (IsIso.hom_inv_id e)
  have : (pullbackColourMap hm (inv e)).Faithful := Functor.Faithful.of_comp_iso f
  have := h _ (toSkeleton_colourPullback (inv e) K ▸ pullbackClass_mem_bundleClasses (inv e) hK)
  have h' : Function.Injective fun a : K ⟶ M =>
      (pullbackColourMap hm (inv e)).map a ≫ (pullbackColourMap hm (inv e)).map i.hom ≫ j.hom :=
    fun a b hab => (pullbackColourMap hm (inv e)).map_injective ((cancel_mono _).1 hab)
  exact h'.subsingleton

end Shifts

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback
  hasShiftColours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W S : Prestack k} [IsAlgClosed k] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] [TensorCat.IsSemisimple (FDComod.{u, u} k Hd)]
  {V : FDComod.{u, u} k Hd ⥤ sheafColours W} [V.Braided] [V.Additive] {Q : FDComod.{u, u} k Hd}
  {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q} {T : sheafColours (localSystems X W)}
  {γ : (ColourProduct.pointValues X V).obj Q ⟶ (colourPullback (forgetTuple X W PUnit)).obj T}
  {σ : S ⟶ localSystems X W} {L L' : ColoursQCoh hm S}

/-- **Coefficients of degree two commute on representations** if vector bundles have no cohomology
in degree four. -/
theorem NaturalDerivation.ReachesLieAlgebra.coefficientsCommute_of_shift (hw : w.ReachesLieAlgebra)
    {η : classifyingPoints k Hd ⟶ W.obj} (hη : IsClassifyingStack k Hd η)
    (hQ : IsRepresentationClass η (SatakeTheory.degreeZero Q) (toSkeleton (V.obj Q)))
    (h : ∀ K : ColoursQCoh hm (prod S (schemeDeRham X)), toSkeleton K ∈ bundleClasses _ →
      Subsingleton (K ⟶ (𝟙_ _)⟦(4 : ℤ)⟧)) (l : L ≅ (𝟙_ _)⟦(2 : ℤ)⟧) (l' : L' ≅ (𝟙_ _)⟦(2 : ℤ)⟧)
    (κ : (pullbackColourMap hm σ).obj T ⟶ L) (κ' : (pullbackColourMap hm σ).obj T ⟶ L')
    (U : FDComod.{u, u} k Hd) :
    CoefficientsCommute (pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X PUnit))))
      (withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) (productCoefficients σ κ _)
        (productCoefficients σ κ' _) := by
  have := isIso_entryPoint X
  have : IsIso (prod.map (𝟙 S) (entryPoint X PUnit.unit.{u + 1})) :=
    ⟨prod.map (𝟙 S) (inv (entryPoint X PUnit.unit)), by
      simp [prodMap_comp_prodMap, prod.map_id_id], by simp [prodMap_comp_prodMap, prod.map_id_id]⟩
  have hK : toSkeleton ((pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X PUnit)))).obj
      ((ColourProduct.pointValues X V).obj Q)) ∈ bundleClasses _ :=
    toSkeleton_colourPullback _ ((ColourProduct.pointValues X V).obj Q) ▸
      pullbackClass_mem_bundleClasses _ (toSkeleton_colourPullback _ (V.obj Q) ▸
        pullbackClass_mem_bundleClasses _ (mem_bundleClasses_of_isRepresentationClass hη hQ))
  obtain ⟨i⟩ := nonempty_shift_tensor_iso (show (2 : ℤ) + 2 = 4 by norm_num) l l'
  obtain ⟨j⟩ := nonempty_pullback_shift_unit_iso (hm := hm) (prod.fst S (tuplesDeRham X PUnit)) 4
  have := subsingleton_hom_of_isIso (prod.map (𝟙 S) (entryPoint X PUnit.unit.{u + 1})) h hK
    ((pullbackColourMap hm _).mapIso i ≪≫ j)
  exact hw.coefficientsCommute (fun a => Subsingleton.elim _ _) κ κ' U

end SatakeTheory.MainEquivalence
