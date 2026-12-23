import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptChains
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.FrameDetection
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EdgeSigns
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourSheaf

/-!
# The values of the sheaf of a colour

The chains over the identity of a colour beside a module are those of the local Hecke space of the
colour.  There the sheaf of the colour has the values of the given section.

## Main definitions and results

* `SatakeTheory.Tori.toColourSpace`: the points of the local space.
* `SatakeTheory.Tori.sectionMap_colourSheaf_eq`: the values.
* `SatakeTheory.Tori.point_eq_colourSpaceChain`: the chains.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (classicalPointAt)
open SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (s : ℕ)

/-- The points of the local spaces over the identity of a colour among those beside a module. -/
abbrev fromLocalOperation (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (s : ℕ) :
    operationPoints (Hecke.localOperations k H X)
        ((KeptOperation.toKept algebraEmbedding).obj (actingColour.{u} s)) ⟶
      operationPoints (globalOperations χ hχ) (actingColour.{u} s).whole :=
  keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
    (actingColour s)

instance : IsIso (fromLocalOperation χ hχ s) :=
  isIso_keptPointsAt_keptColourDgPoints χ hχ (actingColour s)

/-- The dg points over the identity of a colour as points of the local spaces over it. -/
def toLocalOperation : (Prestack.dgPoints (colourFibre hG s).deRham : SSet.{u + 1}) ⟶
    operationPoints (Hecke.localOperations k H X)
      ((KeptOperation.toKept algebraEmbedding).obj (actingColour.{u} s)) :=
  (colourSpaceIso hG s).hom ≫ inv (fromLocalOperation χ hχ s)

/-- The dg points over the identity of a colour as points of its local Hecke space. -/
def toColourSpace :
    (Prestack.dgPoints (colourFibre hG s).deRham : SSet.{u + 1}) ⟶ colourSpace k H X 0 :=
  toLocalOperation hG s ≫ pullback.lift (SSet.const (nerveEquiv.symm (colourPart.{u} 0)))
    (pullback.snd _ _) (((SSet.const_comp _ _).trans (congrArg SSet.const
      (ComposableArrows.ext₀ rfl))).trans ((SSet.comp_const _ _).symm.trans pullback.condition))

/-- The same points as points under the operations with a colour as output. -/
def toKeptLocal :
    (Prestack.dgPoints (colourFibre hG s).deRham : SSet.{u + 1}) ⟶ keptLocalPoints k H X :=
  toLocalOperation hG s ≫ toKeptPoints algebraEmbedding (actingColour.{u} s)

/-- Both have the same dg points. -/
theorem toKeptLocal_point :
    toKeptLocal hG s ≫ keptLocalPoints.point = toColourSpace hG s ≫ colourSpacePoints k H X 0 := by
  rw [toKeptLocal, toColourSpace, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)

/-- On the automorphic spaces they are the given points. -/
@[reassoc]
theorem toKeptLocal_keptColourDgPoints : toKeptLocal hG s ≫ keptColourDgPoints χ hχ =
    (colourSpaceIso hG s).hom ≫ dgPointUnder (actingColour.{u} s).whole := by
  have h : fromLocalOperation χ hχ s ≫ dgPointUnder (actingColour.{u} s).whole =
      toKeptPoints algebraEmbedding (actingColour.{u} s) ≫ keptColourDgPoints χ hχ :=
    pullback.lift_snd _ _ _
  rw [toKeptLocal, Category.assoc, ← h, toLocalOperation, Category.assoc, IsIso.inv_hom_id_assoc]

variable {s}

/-- Their chains are those of the given points. -/
theorem keptColourChains_toKeptLocal {d : SimplexCategoryᵒᵖ}
    (z : (Prestack.dgPoints (colourFibre hG s).deRham : SSet.{u + 1}).obj d) :
    ((keptColourChains k H X).app d (keptPointsOverColours.app d ((toKeptLocal hG s).app d z)) :
        ComposableArrows (RootedColourChain.{u, u + 1} k H X) _) ⋙ colourChainInclusion χ hχ =
      ((ClassicalPrestack.classicalPoints (colourFibre hG s)).app d z :
        ComposableArrows (colourFibre hG s).obj _) ⋙ Functor.Fiber.fiberInclusion := by
  refine (toChains_keptColourDgPoints χ hχ ((toKeptLocal hG s).app d z)).symm.trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((toKeptLocal_keptColourDgPoints_assoc hG s
      (pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ)).trans
        (fibreSpaceIso_hom_chains (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
          (leftFibrations_globalPoints hG) (actingColour.{u} s).whole)) d) z

/-- **The chain of a point of the local space** is that of the given point. -/
theorem point_eq_colourSpaceChain
    (z : (Prestack.dgPoints (colourFibre hG s).deRham : SSet.{u + 1}) _⦋0⦌)
    {B : RootedColourChain.{u, u + 1} k H X}
    (hB : (classicalPointAt z).1 = (colourChainInclusion χ hχ).obj B) :
    B.point = colourSpaceChain ((toColourSpace hG s).app _ z) := by
  have h := keptColourChains_toPoint ((toKeptLocal hG s).app _ z)
  have hc := congrArg (fun d : ComposableArrows (HeckeChain χ hχ) 0 => d.obj 0)
    (keptColourChains_toKeptLocal hG z)
  generalize (keptColourChains k H X).app (op ⦋0⦌) _ = c at h hc
  obtain rfl : (c : ComposableArrows (RootedColourChain.{u, u + 1} k H X) 0).obj 0 = B :=
    Sum.inl.inj (Collage.right.inj (hc.trans hB))
  refine (congrArg (fun d : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0 => d.obj 0)
    h).trans ?_
  exact congrArg (fun q : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌ =>
    (chainsOf q).obj 0) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (toKeptLocal_point hG s) (op ⦋0⦌)) z)

/-- They lie over the same dg algebras. -/
theorem toColourSpace_algebra : toColourSpace hG s ≫ colourSpacePoints k H X 0 ≫
    pullback.snd _ _ = Prestack.dgPoints.algebra (colourFibre hG s).deRham := by
  have h : keptColourDgPoints χ hχ ≫ pullback.snd _ _ =
    keptLocalPoints.point ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
  rw [← Category.assoc, ← toKeptLocal_point, Category.assoc, ← h,
    toKeptLocal_keptColourDgPoints_assoc]
  exact fibreSpaceIso_hom_base _ (existsUnique_factor_of_leftFibrations hG) _ _ _

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- **The values of the sheaf of a colour** are those of its section on the local space. -/
theorem sectionMap_colourSheaf_eq :
    Prestack.sectionMap _ (colourSheaf hG hv₀ s) = toColourSpace hG s ≫ v₀ :=
  (sectionMap_colourSheaf hG hv₀ s).trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

end SatakeTheory.Tori

end
