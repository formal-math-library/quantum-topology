import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Grassmannian
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.AffineComplement
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.BoundedValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.DoubleSlice
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.GrassmannianBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.SliceMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.SectionCovers
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SatakeColours

/-!
# Maps to the values of representations at a point

Every representation of the dual group acts at a point of the curve on half-twisted crystals on
bundles.  The maps from high suspensions of a compact half-twisted crystal to the values of these
actions at another one are zero, with one bound for all representations.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.RepresentationSheaf`: the sheaves of representations over the curve.
* `SatakeTheory.CoarseFunctor.hasBoundedMaps_actionAtPoint`: the bound.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori MonoidalCategory
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj)
open DerivedGeometry.Prestack (pullbackClass sheafClass underlyingPullback QCoh SheafClasses)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

section Kernel

variable {s : ℕ} {e : Fin 1 → Fin s}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- The sheaf of a colour on the Hecke stack at some points, over a bundle with a section on the
disc, is that of the affine Grassmannian. -/
theorem pullbackClass_chainSheaf_at :
    pullbackClass (deRhamMap (elementsProj (heckeAt L _ x) ((firstBundle L
        (mapOperation (colourAction.{u + 1} 0 e)) x).toFunctor ⋙ coyoneda.obj (op b))))
      (sheafClass ((underlyingPullback (deRhamMap (elementsProj _ _))).app _
        (chainSheaf hG hv₀ (e := e)))) =
    pullbackClass (deRhamMap (toGrassmannianFibre hG σ hH hL))
      (sheafClass (fibreRestriction ⟨_, v₀, hv₀⟩ rfl (x ⟨e 0⟩))) := by
  rw [pullbackClass_toGrassmannianFibre, ← Prestack.pullbackClass_sheafClass]
  exact (pullbackClass_deRhamMap_comp (elementsProj (heckeAt L _ x) _)
    (elementsProj (rootedCurveFibre L _) _) (sheafClass (chainSheaf hG hv₀))).symm

include hH in
/-- **Colours with one bound at a point** act on compact half-twisted crystals with uniformly
bounded maps. -/
theorem hasBoundedMaps_of_colours (hL : IsDetLine L)
    [IsAffine (graphsComplement fun i => x ⟨actionLabels.{u} e i⟩).left] {J : Type*}
    {v : J → (partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k)}
    (hv : ∀ j, IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} 0) (v j)) {a : ℤ}
    (hS : ∀ j, HasChartBound (grassmannianGerbeAt (x ⟨e 0⟩)) a
      (fibreRestriction ⟨_, v j, hv j⟩ rfl (x ⟨e 0⟩)))
    {Φ : J → ((halfTwisted L : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1}))}
    (hΦ : ∀ j, SSet.PreservesSmallColimits.{u} (Φ j))
    (hη : ∀ j (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌), ∃ P, ∃ η : hoObj P ⟶
        (Prestack.sheafPullback (deRhamMap (lastBundle L _ x))).obj (hoObj ((Φ j).app _ A).1),
      (Prestack.sheafPullback (deRhamMap (lastBundle L _ x))).IsUniversalArrowTo η ∧
        sheafClass P = pullbackClass (deRhamMap (elementsProj _ _))
            (sheafClass (chainSheaf hG (hv j) (e := e))) *
          pullbackClass (deRhamMap (firstBundle L _ x)) (sheafClass A.1))
    {A F : StableHomotopy (isStableCategory_halfTwisted L)} (hA : factorsFiniteSums.{u} _ A)
    (hF : factorsFiniteSums.{u} _ F) :
    HasBoundedMaps (fun j => StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) (Φ j)) A F := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact hasBoundedMaps_of_kernels hH (hasIsomorphismAlgebras_grassmannianFibre hH _)
    (fun s t hs ht => nonempty_affineStages_doubleSlice (isStep_colourAction e) x s t)
    (D := fun s => Nonempty (DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj s)))
    (fun m ⟨σ⟩ => ⟨σ.map ((squareRootGerbeProj L).map m)⟩)
    (DiscSection.exists_root_of_smooth (x ⟨e 0⟩) L)
    (K := fun j => (underlyingPullback (deRhamMap (elementsProj _ _))).app _
      (chainSheaf hG (hv j) (e := e))) hS
    (fun s ⟨σ⟩ => ⟨_, isPointEquivalence_slice hG σ hH (leftFibrations_chains hH).1,
      fun j => pullbackClass_chainSheaf_at hH σ _ (hv j)⟩) hL hΦ
    (fun j A => by
      obtain ⟨P, η, hη, hP⟩ := hη j A
      refine ⟨P, η, hη, hP.trans ?_⟩
      rw [← Prestack.pullbackClass_sheafClass]) hA hF

end Kernel

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}

variable (X η) in
/-- The sheaves of representations of the dual group over one point of the curve. -/
abbrev RepresentationSheaf :=
  {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌ //
    ∃ (V : FDComod.{u, u} k Hd) (c : SheafClasses BG), IsRepresentationClass η (degreeZero V) c ∧
      sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) c}

variable {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}

include hH in
/-- **The actions of all representations at a point** on a compact half-twisted crystal have no maps
from high suspensions of another one, with one bound for all of them. -/
theorem hasBoundedMaps_actionAtPoint (hL : IsDetLine L) (hb : IsColourValue hS.1 hG b)
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    {A F : StableHomotopy (isStableCategory_halfTwisted L)} (hA : factorsFiniteSums.{u} _ A)
    (hF : factorsFiniteSums.{u} _ F) :
    HasBoundedMaps (fun O : RepresentationSheaf X η => StableHomotopy.map
      (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint b x O.1)) A F := by
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  have hx (x : ULift.{u} (Fin pointOperation.{u}.tgt.size) → (testScheme (.of k k) ⟶ X)) :
      IsAffine (graphsComplement fun i => x ⟨actionLabels.{u} (id : Fin (0 + 1) → _) i⟩).left :=
    have : Unique (ULift.{u} (Fin (0 + 1))) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
    isAffine_graphsComplement _
  have := hx x
  choose v hv h₀ using fun O : RepresentationSheaf X η =>
    exists_colourSection ((fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O.1))
  refine hasBoundedMaps_of_colours hH (e := (id : Fin (0 + 1) → Fin (0 + 1))) (x := x) hL hv
    (a := 1) (fun O => ?_) (fun O => preservesSmallColimits_actionAtPoint x O.1 hH hb)
    (fun O A => exists_isUniversalArrowTo_actionAtPoint x O.1 hH hb (hv O) (h₀ O) A) hA hF
  obtain ⟨V, c, hc, hO⟩ := O.2
  have key : ∀ M : (localHeckeSheaves k H X) _⦋0⦌,
      (S ≫ (automorphicFamily k H X).ι).app _ ((fromSpreadSheaves X BG 0).app _ O.1).1 = M →
        ∀ hM, HasChartBound (grassmannianGerbeAt (x ⟨0⟩)) 1 (fibreRestriction M hM (x ⟨0⟩)) := by
    rintro _ rfl hM
    exact hasChartBound_of_isSatakeMap hS (isGivenByRepresentation_ofComodule hc hO) hM _
  exact key _ (h₀ O) rfl

end SatakeTheory.CoarseFunctor

end
