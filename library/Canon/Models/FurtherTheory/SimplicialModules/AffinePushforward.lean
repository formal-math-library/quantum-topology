import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.StructureSheafScalars
import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.MemberLocalisation
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Models.FurtherTheory.QCAffine.Spectra
import Canon.Models.FurtherTheory.SimplicialModules.PointPerfect
import Canon.Models.FurtherTheory.SimplicialModules.Pushforward

/-!
# Pushforward from affine schemes

Let `R` be an algebra over `k` in which a nonzero scalar vanishes.  The scalar acts on the structure
sheaf of `Spec k`, and as zero after pullback to `Spec R`.  So pullback is not faithful, and
pushforward along `Spec R ⟶ Spec k`, which exists, is not an equivalence.

## Main results

* `FurtherTheory.QCAffine.not_faithful_qcPullback`
* `FurtherTheory.QCAffine.exists_isPushforward_spec`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple IntegralKernel
  DerivedGeometry.FurtherTheory FurtherTheory.SimplicialModules

noncomputable section

namespace FurtherTheory.QCAffine

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- If evaluation at a simplicial point is an equivalence on tuples of sheaves, then it is one on
sheaves. -/
theorem isEquivalence_evalFibre {x : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌}
    (h : IsEquivalence (qcEvaluation X x)) {B : SimplicialObject (CommAlgCat.{u} k)}
    (hB : (simplicialPointsOf.algebra X).app _ x = nerveEquiv.symm B) :
    IsEquivalence (evalFibre x hB) := by
  let q := simplicialModuleFamilyProj k
  have hv : (lift (SSet.const ((simplicialPointsOf.algebra X).app _ x)) (𝟙 NFin.{u + 1})).app
      (op ⦋0⦌) (NFin.pt.{u + 1} 1) = fibreVertex B := by
    rw [hB]
    exact Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  obtain ⟨φ, hφ, hφι⟩ := exists_fibre_iso_of_eq q hv
  let i := fibreIsoOfIsPullback (isPullback_familyFibre q ((simplicialPointsOf.algebra X).app _ x))
    (NFin.pt.{u + 1} 1)
  have e : evalFibre x hB = InfinityCat.underlyingMap (qcEvaluation X x)
      (isSymMonFunctor_qcEvaluation (isCoCartesianFamily_simplicialModuleFamilyProj k) _ _).1 ≫
        i.hom ≫ φ := by
    refine (cancel_mono (fibre q _).ι).1 ((Subcomplex.lift_ι _ _).trans ?_)
    rw [Category.assoc, Category.assoc, hφι, fibreIsoOfIsPullback_hom_ι]
    exact (fibreMap_qcEvaluation_ι X x).symm
  have := quasicategory_fibreVertex B
  obtain ⟨_, _, -⟩ := id (isEquivalence_underlyingMap_qcEvaluation h)
  exact e ▸ (isEquivalence_underlyingMap_qcEvaluation h).comp (isEquivalence_of_isIso _)

/-- **Pullback forgets scalars.**  If evaluation at a point of `X` over `R` is an equivalence, and a
scalar vanishes in `R` but not over some point of `Y`, then pullback from `Y` to `X` is not faithful
on homotopy categories. -/
theorem not_faithful_qcPullback (d : X ⟶ Y) {x : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌}
    (hx : IsEquivalence (qcEvaluation X x)) {R S : CommAlgCat.{u} k}
    (hR : (simplicialPointsOf.algebra X).app _ x = nerveEquiv.symm ((constAlgebras k).obj R))
    {y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌}
    (hS : (simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm ((constAlgebras k).obj S))
    {a : k} (ha : algebraMap k R a = 0) (ha' : algebraMap k S a ≠ 0) :
    ¬ (hoFunctor.map
      (InfinityCat.underlyingMap (qcPullback d) (qcPullback_proj d))).toFunctor.Faithful :=
  fun h => by
  have hd : (simplicialPointsOf.algebra Y).app _ ((simplicialPointsMap d).app _ x) =
      nerveEquiv.symm ((constAlgebras k).obj R) := by
    rw [← NatTrans.comp_app_apply, simplicialPointsMap_algebra, hR]
  have e : InfinityCat.underlyingMap (qcPullback d) (qcPullback_proj d) ≫ evalFibre x hR =
      evalFibre ((simplicialPointsMap d).app _ x) hd := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    rw [Category.assoc, evalFibre, evalFibre, Subcomplex.lift_ι, Subcomplex.lift_ι]
    exact (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (qcPullback_comp_eval d x)))
  have hE := (isEquivalence_hoFunctor_map (isEquivalence_evalFibre hx hR)).faithful
  have hF : (evalHo Y ((simplicialPointsMap d).app _ x) hd).Faithful := by
    have : evalHo Y ((simplicialPointsMap d).app _ x) hd = (hoFunctor.map (InfinityCat.underlyingMap
        (qcPullback d) (qcPullback_proj d))).toFunctor ⋙
          (hoFunctor.map (evalFibre x hR)).toFunctor :=
      (congrArg (fun f => (hoFunctor.map f).toFunctor) e.symm).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))
    rw [this]
    exact @Functor.Faithful.comp _ _ _ _ _ _ _ _ h hE
  refine ha' (algebraMap_eq_zero_of_scalarClass_eq Y (hF.map_injective ?_) y hS)
  rw [evalHo_map_scalarClass, evalHo_map_scalarClass]
  exact congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _)
    (fibreHoMap_fibreScalar_eq_of_homotopic PUnit.{u + 1} (0 : R) (by simp [ha]) (by simp))

/-- **Pushforward along `Spec R ⟶ Spec k`.**  It exists, and is no equivalence if some nonzero
scalar vanishes in `R`. -/
theorem exists_isPushforward_spec {R : CommAlgCat.{u} k}
    (hR : ¬ Function.Injective (algebraMap k R)) :
    ∃ G, IsPushforward (toPoint (specOf ((Functor.const _).obj R))) G ∧
      ¬ InfinityCat.IsEquivalence G := by
  let X := specOf ((Functor.const _).obj R)
  have hX := isEquivalence_qcEvaluation_spec ((Functor.const _).obj R)
  obtain ⟨y, -, hy⟩ := exists_isStronglyInitial_point k
  obtain ⟨a, ha, ha'⟩ : ∃ a, algebraMap k R a = 0 ∧ a ≠ 0 := by
    simpa [injective_iff_map_eq_zero] using hR
  obtain ⟨G, hG, -⟩ := SimplicialModules.exists_isPushforward (compactlyGenerated_qc hX)
    (compactlyGenerated_qc_point k) (toPoint X)
  refine ⟨G, hG, fun h => ?_⟩
  obtain ⟨h₁, h₂, ⟨adj⟩⟩ := hG
  have : (HoCat.functor (C := ⟨_, h₁⟩) (D := ⟨_, h₂⟩) (ObjectProperty.homMk G)).IsEquivalence :=
    isEquivalence_hoFunctor_map h
  have hP := adj.homotopyCategoryAdjunction.isEquivalence_left_of_isEquivalence_right
  have hc := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hP
    (isEquivalence_hoFunctor_map (isEquivalence_associativeUnderlying_qc X))
  have e : (hoFunctor.map (kernelPullback (toPoint X))).toFunctor ⋙
      (hoFunctor.map (associativeUnderlying (qcProj X))).toFunctor =
        (hoFunctor.map (associativeUnderlying (qcProj (point k)))).toFunctor ⋙ (hoFunctor.map
          (InfinityCat.underlyingMap (qcPullback (toPoint X)) (qcPullback_proj _))).toFunctor :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      ((congrArg (fun f => (hoFunctor.map f).toFunctor)
        (kernelPullback_associativeUnderlying (toPoint X))).trans
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  erw [e] at hc
  exact not_faithful_qcPullback (toPoint X) hX rfl hy ha ha'
    (@Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ _ (isEquivalence_hoFunctor_map
      (isEquivalence_associativeUnderlying_qc (point k))) hc).faithful

end FurtherTheory.QCAffine

end
