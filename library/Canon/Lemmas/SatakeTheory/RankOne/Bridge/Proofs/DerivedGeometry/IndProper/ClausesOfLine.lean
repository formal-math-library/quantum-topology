import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ClosedImmersionAdjointable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleGenerates
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.AffineSheaves.SpecPoints
import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.DerivedGeometry.IndProper.SchemeStackDeRham
import Canon.Lemmas.InfinityCat.CatTransfer.SectionsMap
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.Operators.LeftProjectionGenerator
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.Proofs.TensorColimitsOfCompatible
import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.Proofs.SurjectionConservative

/-!
# Pushforward along ind-proper maps and to the point, from the projective line

Over a field of characteristic zero universally left adjointable maps have left adjoints of
pullback that commute with every base change.  So once the projective line gives a universally
left adjointable map of de Rham prestacks, pushforward of D-modules along ind-proper maps exists
with base change and projection formula, and so does pushforward to the point of a prestack with
proper underlying scheme.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry
open _root_.DerivedGeometry.Prestack SymmetricMonoidalInfinityCategory

variable {k : Type u} [Field k] [CharZero k]
  (hP : IsUniversallyLeftAdjointable ((schemeDeRham k).map
    (Over.homMk (projectiveLine k).hom (Category.comp_id _) :
      Over.mk (projectiveLine k).hom ⟶
      Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))))

include hP

namespace Prestack

/-- The de Rham map to the point of a prestack with proper underlying scheme is universally left
adjointable. -/
theorem isUniversallyLeftAdjointable_deRhamMap_toPoint {Y : Prestack k}
    {Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}
    (he : IsUnderlyingScheme Y.obj Y₀ e) [IsProper Y₀.hom] :
    IsUniversallyLeftAdjointable (deRhamMap (toPoint Y)) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨φ, hφ⟩ := exists_isPointwiseEquivalence_deRham_functorDeRham he
  let q : Y₀ ⟶ Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) :=
    Over.homMk Y₀.hom (Category.comp_id _)
  have hproper : IsProper q.left := ‹IsProper Y₀.hom›
  have hq : IsUniversallyLeftAdjointable ((schemeDeRham k).map q) :=
    isUniversallyLeftAdjointable_of_isProper
      (fun φ hY' _ => ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion φ
        hY')
      (fun X _ => hP.schemeDeRham_productProjection X)
      (fun φ hφ g => hφ.isLeftAdjointableAt_field g)
      (fun {X} hX {ι} _ W g hg {V} m A t M hM => by
        have := hX.2.1
        exact isZero_of_pullback_mapLeft_schemeDeRham g hg m t (fun T => isStableCategory_qcoh T)
          (fun T => (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
            exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
            exists_adjunction_baseChange T).2.2) M hM) q
      ⟨inferInstanceAs (IsSeparated (𝟙 _)), inferInstanceAs (LocallyOfFiniteType (𝟙 _)),
        inferInstanceAs (QuasiCompact (𝟙 _))⟩
  have := isIso_proj_deRham_point k
  have := isIso_proj_schemeDeRham_final (k := k)
  let b : deRham (Prestack.point k) ⟶ (schemeDeRham k).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))) :=
    ObjectProperty.homMk (Over.homMk ((deRham (Prestack.point k)).proj ≫ inv ((schemeDeRham k).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))).proj)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
          (Category.comp_id _))))
  have hb : IsPointwiseEquivalence b :=
    isPointwiseEquivalence_of_rlp
      (have : IsIso (Hom.points b) := inferInstanceAs (IsIso (_ ≫ inv _))
      MorphismProperty.rlp_of_isIso _ _)
  refine hq.of_square hφ hb (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))
  exact (cancel_mono ((schemeDeRham k).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))).proj).1
    ((Hom.points_proj (φ ≫ (schemeDeRham k).map q)).trans
      (Hom.points_proj (deRhamMap (toPoint Y) ≫ b)).symm)

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

end
