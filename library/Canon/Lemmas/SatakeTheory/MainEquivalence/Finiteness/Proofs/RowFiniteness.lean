import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.HalfTwistedFiniteness
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.RowActions
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineDirectImages
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineSheaves

/-!
# Finitely generated cohomology at direct images from products with affine schemes

Let `S` be an affine scheme with noetherian functions `R`, and let `Y` be a quasi-smooth stack with
smooth generators.  Let `e` be left adjoint to a functor from half-twisted crystals to sheaves on
`Y`, and bounded above.  The values of `e` at the direct images of noetherian sheaves on `S × Y`
have cohomology modules on charts that are finitely generated over the operators and `R`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.coloursPushIso`: direct images in the monoidal homotopy categories.
* `SatakeTheory.MainEquivalence.finite_chartCohomology_push`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne TensorProduct
  CategoryTheory.Triangulated.CompactThick LanglandsStatement ClassicalLanglands
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped ModuleCat
open AlgebraicGeometry (Spec IsSmoothProjectiveCurve)
open SatakeTheory.CoarseFunctor.Joint (chartCohomology chartRestriction chartAction)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor LanglandsTheory

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours linearColours
  linear_pullbackColourMap TensorProduct.Algebra.module

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

section Unit

variable {S : Prestack k} {A : CommAlgCat.{u} k} {x : S.points _⦋0⦌} (hx : IsStronglyInitial x)
  (hA : S.proj.app _ x =
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))

include hx hA in
/-- Functions on an affine scheme have degree zero. -/
theorem subsingleton_unit_shift {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)) := by
  have h := subsingleton_unitObject_shift hx hA (neg_ne_zero.2 hn)
  let T := toColours hm S
  let : T.CommShift ℤ := (chosenColours hm S).commShift
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm S
  let e : (unitObject S ⟶ (unitObject S)⟦-n⟧) ≃ (𝟙_ (ColoursQCoh hm S) ⟶ (𝟙_ _)⟦-n⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful T).homEquiv.trans
      (u.homCongr ((T.commShiftIso (-n)).app _ ≪≫ (shiftFunctor _ (-n)).mapIso u))
  exact (((shiftEquiv (ColoursQCoh hm S) n).toAdjunction.homEquiv _ _).trans e.symm).subsingleton

end Unit

variable (hm) in
/-- Direct images of sheaves are those in the monoidal homotopy categories. -/
def coloursPushIso {Z Y : Prestack k}
    (P : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh Y)) :
    toColours hm Z ⋙ ((toColours hm Z).inv ⋙ P ⋙ toColours hm Y) ⋙ (toColours hm Y).inv ≅ P :=
  Functor.isoWhiskerRight (toColours hm Z).asEquivalence.unitIso.symm
      (P ⋙ toColours hm Y ⋙ (toColours hm Y).inv) ≪≫
    Functor.isoWhiskerLeft P (toColours hm Y).asEquivalence.unitIso.symm

/-- Linear functors on sheaves are linear on the monoidal homotopy categories. -/
theorem linear_sheafCrystals {W : ClassicalPrestack k} {L : StackLine W} {Y : Prestack k}
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_halfTwisted L)}
    [(e ⋙ StableHomotopy.map _ (isStableCategory_qcoh (squareRootGerbe L).deRham)
      (halfTwisted L).ι).Linear k] : (sheafCrystals hm e).Linear k := by
  have : (toColours hm Y).asEquivalence.functor.Additive :=
    inferInstanceAs (toColours hm Y).Additive
  have : (toColours hm Y).asEquivalence.functor.Linear k :=
    inferInstanceAs ((toColours hm Y).Linear k)
  have : (toColours hm Y).asEquivalence.inverse.Linear k := inferInstance
  exact inferInstanceAs (((toColours hm Y).asEquivalence.inverse ⋙ e ⋙ StableHomotopy.map _
    (isStableCategory_qcoh (squareRootGerbe L).deRham) (halfTwisted L).ι).Linear k)

variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {L : StackLine (bunStack C (hopfGroup k H))} {w : (squareRootGerbe L).obj}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
  (hw : (squareRootGerbe L).HasInfinitesimalLifting w) {Y : Prestack k}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh Y} (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_halfTwisted L)}
  (a : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh Y) c)
  [(e ⋙ StableHomotopy.map _ (isStableCategory_qcoh (squareRootGerbe L).deRham)
    (halfTwisted L).ι).Linear k]
  {S : Prestack k} {R : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R]
  {x : S.points _⦋0⦌} (hx : IsStronglyInitial x) (hR : S.proj.app _ x =
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k R)))
  (f : R ≃ₐ[k] End (unitObject S))
  {push : StableHomotopy (isStableCategory_qcoh (prod S Y)) ⥤
    StableHomotopy (isStableCategory_qcoh Y)} (adj : hoPull (prod.snd S Y) ⊣ push)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {n : ℕ} (t : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin n)) (i : ℤ)

include hG hw hc a hx hR adj in
/-- **Finitely generated cohomology** of the values at direct images of coherent sheaves. -/
theorem finite_chartCohomology_push (hY : IsPerfectArtinStack Y) (hYq : IsQuasiSmoothStack Y)
    (hg : HasSmoothGenerators hm Y)
    {b : ℤ} (he : ∀ M, connectiveHo Y M → ∀ m > b, IsZero ((chartCohomology w m).obj
      ((StableHomotopy.map _ (isStableCategory_qcoh (squareRootGerbe L).deRham)
        (halfTwisted L).ι).obj (e.obj M))))
    {E : StableHomotopy (isStableCategory_qcoh (prod S Y))}
    (hE : ∀ y, IsSmoothPoint Y y → noetherianSheaves hm (prod S (pointSlice Y y))
      ((pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj
        ((toColours hm _).obj E)))
    (hE' : ∀ y, IsSmoothPoint Y y → ∃ l : ℤ, ∀ m < l,
      ∀ f : (𝟙_ (ColoursQCoh hm (prod S (pointSlice Y y))))⟦m⟧ ⟶
        (pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj
          ((toColours hm _).obj E), f = 0)
    (α : R →ₐ[k] End ((StableHomotopy.map _ (isStableCategory_qcoh (squareRootGerbe L).deRham)
      (halfTwisted L).ι).obj (e.obj (push.obj E))))
    (hα : ∀ r, α r = (StableHomotopy.map _ _ (halfTwisted L).ι).map
      (e.map (push.map (prodFunctions hm f.toAlgHom E r).asHom))) :
    letI := ModuleCat.actionModule (chartAction α t i)
    haveI := ModuleCat.isScalarTower_actionModule (chartAction α t i)
    haveI := ModuleCat.smulCommClass_actionModule (chartAction α t i)
    Module.Finite (R ⊗[k] differentialOperators k ((squareRootGerbe L).p.obj w))
      ((chartCohomology w i).obj ((StableHomotopy.map _ _ (halfTwisted L).ι).obj
        (e.obj (push.obj E)))) := by
  obtain ⟨n', y, hy, hg⟩ := hg
  obtain ⟨z, hz, -⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx hR
  have hρ : Function.Surjective (unitFunctions hm f.toAlgHom) :=
    (colourFunction hm S).surjective.comp f.surjective
  let P := (toColours hm (prod S Y)).inv ⋙ push ⋙ toColours hm Y
  let adjP : pullbackColourMap hm (prod.snd S Y) ⊣ P := colourAdjunction hm adj
  have : P.Additive := adjP.right_adjoint_additive
  have : P.Linear k := linear_directImages adjP
  have : (sheafCrystals hm e).Linear k := linear_sheafCrystals
  let J := StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (squareRootGerbe L).deRham) (halfTwisted L).ι
  let j : (sheafCrystals hm e).obj (P.obj ((toColours hm _).obj E)) ≅ J.obj (e.obj (push.obj E)) :=
    (e ⋙ J).mapIso ((coloursPushIso hm push).app E)
  refine finite_chartCohomology_sheafCrystals hG hw hz
    (fun n hn => subsingleton_unit_shift hx hR hn) hρ adjP hc a t i hY hYq hy hg
    (fun N hN => he _ hN) (fun i => hE _ (hy i)) (fun i => hE' _ (hy i)) α j fun r => ?_
  have h := congrArg (e ⋙ J).map
    ((coloursPushIso hm push).hom.naturality (prodFunctions hm f.toAlgHom E r).asHom)
  rw [← map_prodFunctions, hα]
  exact ((e ⋙ J).map_comp _ _).symm.trans (h.trans ((e ⋙ J).map_comp _ _))

end SatakeTheory.MainEquivalence

end
