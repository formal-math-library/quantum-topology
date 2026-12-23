import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.CovectorExistence
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.ProductModules

/-!
# Finitely generated cohomology of crystals on charts

Let `e` be an exact functor from sheaves on a quasi-smooth stack `Y` to crystals that preserves
coproducts, and let `S` be an affine scheme with noetherian functions `R`.  If `e` is bounded above
and keeps compact objects compact on a chart with operators `D`, then the cohomology on the chart of
the value at the direct image of a noetherian sheaf on `S × Y` is finitely generated over `R ⊗ D`.

## Main results

* `SatakeTheory.MainEquivalence.finite_chartCohomology`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne TensorProduct
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped ModuleCat
open SatakeTheory.CoarseFunctor.Joint (chartCohomology chartRestriction chartAction chartModule
  chartComplex toComplex linear_chartCohomology nonempty_chartModule_shift_iso finite_chartModule)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor LanglandsTheory

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours linearColours
  linear_pullbackColourMap TensorProduct.Algebra.module

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {w : X.obj} [Algebra.Smooth k (X.p.obj w)]

/-- The cohomology modules on a chart preserve coproducts. -/
instance preservesCoproducts_chartCohomology (i : ℤ) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (chartCohomology w i) := by
  have : PreservesColimitsOfShape (Discrete J) (chartRestriction w) :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _)
      (preservesSmallColimits_underlyingPullback_field _) J
  exact inferInstanceAs (PreservesColimitsOfShape (Discrete J)
    (chartRestriction w ⋙ toComplex w ⋙ DerivedCategory.homologyFunctor _ i))

variable (w) in
/-- The cohomology modules of translates. -/
theorem nonempty_chartCohomology_shift_iso (F : StableHomotopy (isStableCategory_qcoh X.deRham))
    (n i : ℤ) :
    Nonempty ((chartCohomology w i).obj (F⟦n⟧) ≅ (chartCohomology w (n + i)).obj F) := by
  obtain ⟨a⟩ := nonempty_chartModule_shift_iso w (F⟦n⟧) i
  obtain ⟨b⟩ := nonempty_chartModule_shift_iso w F (n + i)
  exact ⟨a.symm ≪≫ (chartModule w).mapIso ((shiftFunctorAdd _ n i).app F).symm ≪≫ b⟩

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {S Y : Prestack k} {R : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R]
  {ρ : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S))} {z : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
  (hz : IsStronglyInitial z)
  (hO : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)))
  (hρ : Function.Surjective ρ) {P : ColoursQCoh hm (prod S Y) ⥤ ColoursQCoh hm Y} [P.Additive]
  [P.Linear k] (adj : pullbackColourMap hm (prod.snd S Y) ⊣ P)
  {V : ColoursQCoh hm Y ⥤ StableHomotopy (isStableCategory_qcoh X.deRham)} [V.CommShift ℤ]
  [V.IsTriangulated] [V.Linear k] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) V] {n : ℕ}
  (c : CoordinateSystem k (X.p.obj w) (Fin n)) (i : ℤ)

include hz hO hρ adj in
/-- **Finitely generated cohomology on charts** of the values at direct images of noetherian
sheaves. -/
theorem finite_chartCohomology {ι : Type} [Finite ι] {y : ι → Y.points _⦋0⦌}
    (hY : IsPerfectArtinStack Y) (hYq : IsQuasiSmoothStack Y) (hy : ∀ i, IsSmoothPoint Y (y i))
    (hg : IsGenerating hm fun i => pointSlice.toBase Y (y i))
    (hV : ∀ K, factorsFiniteSums.{u} (ColoursQCoh hm Y) K →
      factorsFiniteSums.{u} _ ((chartRestriction w).obj (V.obj K)))
    {b : ℤ} (hb : ∀ N, connectiveColours hm Y N → ∀ m > b,
      IsZero ((chartCohomology w m).obj (V.obj N)))
    {E : ColoursQCoh hm (prod S Y)}
    (hE : ∀ i, noetherianSheaves hm (prod S (pointSlice Y (y i)))
      ((pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y (y i)))).obj E))
    (hE' : ∀ i, ∃ l : ℤ, ∀ m < l, ∀ f : (𝟙_ (ColoursQCoh hm (prod S (pointSlice Y (y i)))))⟦m⟧ ⟶
      (pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y (y i)))).obj E, f = 0)
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} (α : R →ₐ[k] End F)
    (j : V.obj (P.obj E) ≅ F) (hj : letI := linearProd Y ρ
      ∀ r : R, V.map (P.map (r • 𝟙 E)) ≫ j.hom = j.hom ≫ α r) :
    letI := ModuleCat.actionModule (chartAction α c i)
    haveI := ModuleCat.isScalarTower_actionModule (chartAction α c i)
    haveI := ModuleCat.smulCommClass_actionModule (chartAction α c i)
    Module.Finite (R ⊗[k] differentialOperators k (X.p.obj w)) ((chartCohomology w i).obj F) := by
  have := linear_chartCohomology i c
  have : IsNoetherianRing (R ⊗[k] X.p.obj w) := Algebra.FiniteType.isNoetherianRing R _
  have : IsNoetherianRing (R ⊗[k] differentialOperators k (X.p.obj w)) :=
    isNoetherianRing_iff.2 ((c.differentialFrame.withCoefficients
      c.differentialFrame_coeff_algebraMap R).isNoetherian_of_finite _)
  let H := V ⋙ chartCohomology w i
  have hfin (K) (hK : factorsFiniteSums.{u} (ColoursQCoh hm Y) K) :
      Module.Finite (differentialOperators k (X.p.obj w)) (H.obj K) := by
    obtain ⟨a⟩ := nonempty_chartModule_shift_iso w (V.obj K) i
    have := (finite_chartModule w c (hV _ hK)).1 i
    exact Module.Finite.equiv a.toLinearEquiv
  have hvan : ∃ b : ℤ, ∀ N, connectiveColours hm Y N → ∀ n, b ≤ n → IsZero (H.obj (N⟦n⟧)) := by
    refine ⟨b + 1 - i, fun N hN n hn => ?_⟩
    obtain ⟨a⟩ := nonempty_chartCohomology_shift_iso w (V.obj N) n i
    exact (hb N hN (n + i) (by lia)).of_iso
      ((chartCohomology w i).mapIso ((V.commShiftIso n).app _) ≪≫ a)
  have := finite_productValues_of_noetherianSheaves hz hO hρ adj H hY hYq hy hg hfin hvan hE hE'
  let := linearProd Y ρ
  have (Z : ColoursQCoh hm (prod S Y)) : IsScalarTower k R (End Z) :=
    isScalarTower_linearProd Y ρ Z Z
  exact ModuleCat.finite_of_tensorValues (H := P ⋙ H) (X := E) (chartAction α c i)
    ((chartCohomology w i).mapIso j) fun r => ((chartCohomology w i).map_comp _ _).symm.trans
      ((congrArg (chartCohomology w i).map (hj r)).trans ((chartCohomology w i).map_comp _ _))

end SatakeTheory.MainEquivalence

end
