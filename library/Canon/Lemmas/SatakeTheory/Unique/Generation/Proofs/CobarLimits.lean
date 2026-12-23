import Canon.Lemmas.InfinityCat.PrLDuality.HomUniversal
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.BundleKernel
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.FibreGeneration
import Canon.Lemmas.SatakeTheory.Unique.Generation.Proofs.RepresentationKernel
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TrivialRestriction

/-!
# Maps out of the families of representations, from the trivial bundles

For a connected reductive group the morphisms of representations that vanish at the trivial bundles
are nilpotent.  So the representations induced from the trivial bundles generate all of them, and
the values of an exact map out of the families of representations are the limits of their cobar
diagrams.

See more: Mathew, *The Galois group of a stable homotopy theory*, Section 3.3.

## Main definitions and results

* `SatakeTheory.trivialBundles`: the trivial bundles over the tuples.
* `SatakeTheory.isNilpotentClass_restrictToTuples`: morphisms that vanish at the trivial bundles.
* `SatakeTheory.isCobarLimit_restrictToTuples`: limits of cobar diagrams.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  ClassicalLanglands InfinityCat.mappingFibration SSet.ArrowRetraction
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.LocalHecke (colourIdentity)
open Limits (pullback pullback.fst pullback.snd)

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack

/-- The trivial bundles over the tuples, as points of the spaces of representations. -/
def trivialBundles {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
    (π : point k ⟶ W) (f : spectralSpace X W ⟶ representationPoints X W) :
    Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W :=
  Over.homMk (spectralSpace.ofPoint X π) (spectralSpace.ofPoint_hom X π) ≫ f

/-- Maps of infinity-categories that preserve small colimits are right exact. -/
theorem isRightExact_of_preservesSmallColimits {C D : SSet.{u + 1}} (hC : Quasicategory C)
    (hD : Quasicategory D) {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{u} F) :
    SSet.IsRightExact F :=
  (isRightExact_iff_isColimitCocone _).2 fun K _ h x hh =>
    (preservesSmallColimits_iff _).1 hF K (fun _ => inferInstance) h x hh

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k} {η : classifyingPoints k H ⟶ W.obj}
  (hη : IsClassifyingStack k H η) {π : point k ⟶ W} (hπ : IsTrivialTorsorPoint k H η π)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {f : spectralSpace X W ⟶ representationPoints X W}
  (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
    (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
include hH hη hπ hf

/-- **The morphisms of representations that vanish at the trivial bundles are nilpotent**, over
every tuple of colours. -/
theorem isNilpotentClass_restrictToTuples
    [InnerFibration (representationFamily.proj X W)] [InnerFibration (tupleFamily.proj X)]
    (Y : FactorisationOperad.{u + 1}) :
    IsNilpotentClass (kernelClass (fibreFunctor
      (isStableCategory_fibreQCat _ _) (isStableCategory_fibreQCat _ _)
      (restrictToTuples_proj (trivialBundles π f)) Y)) := by
  refine isNilpotentClass_tuplePullbackHo (leftFibrations_representationPoints X W)
    (leftFibrations_lift_operationTuples X) _ _ fun i => ?_
  have h := isNilpotentClass_toRepresentations (X := X) (colourIdentity Y i) π
    (faithful_trivialBundle hH hη hπ) hη.2.1.2.1 hf
  have e := operationPrestackMap_comp (left_toOperation f) (left_toAlgebras f)
    (spectralSpace.ofPoint_toOperation (X := X) π) (spectralSpace.ofPoint_toAlgebras π)
    (leftFibrations_representationPoints X W) (leftFibrations_lift_spectralSpace X W)
    (leftFibrations_lift_operationTuples X) (colourIdentity Y i) (h := (trivialBundles π f).left)
    rfl ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (trivialBundles π f))))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (trivialBundles π f))))
  exact (congrArg (fun m => IsNilpotentClass (kernelClass (sheafHomotopyMap m))) e).mp h

/-- **The values of exact maps out of the families of representations** are the limits of their
cobar diagrams, from the trivial bundles. -/
theorem isCobarLimit_restrictToTuples
    (adj : FamilyAdjunction (representationPullback X W) (tupleSheaves X).ι
      (representationFamily.proj X W) (tupleFamily.proj X))
    (hadj : adj.left = restrictToTuples (trivialBundles π f))
    (hr : ∀ v, SSet.IsRightExact (fibreMap adj.right adj.right_comp v))
    (hfin : ∀ v (y : (fibre (tupleFamily.proj X) v : SSet.{u + 1}) _⦋0⦌),
      ∃ (x : (fibre (representationFamily.proj X W) v : SSet.{u + 1}) _⦋0⦌)
        (c : Edge ((fibreMap (restrictToTuples (trivialBundles π f)) (restrictToTuples_proj _)
          v).app _ x) y), IsHomUniversal (fibreMap (restrictToTuples _) (restrictToTuples_proj _)
            v) c)
    {A : SSet.{u + 1}} {q : A ⟶ nerve FactorisationOperad.{u + 1}}
    (hA : ∀ v, IsStableCategory (fibre q v : SSet.{u + 1})) {Φ : representationFamily X W ⟶ A}
    (hΦ : PreservesValuesAndColimits (representationFamily.proj X W) q Φ) :
    IsCobarLimit q adj.unit adj.ι₀_unit Φ := by
  have hR := isCoCartesianFibration_representationFamily X W
  have hT := isCoCartesianFibration_tupleFamily X
  have := hR.1
  have := hT.1
  obtain ⟨hΦ₁, -, hΦ₂⟩ := hΦ
  obtain ⟨hs₁, -, hs₂⟩ := preservesValuesAndColimits_restrictToTuples (trivialBundles π f)
  have hR' (v) : IsStableCategory (fibre (representationFamily.proj X W) v : SSet.{u + 1}) :=
    @isStableCategory_tupleFibre _ _ _ _ _ _ _ _ _ v hR.1
  have hT' (v) : IsStableCategory (fibre (tupleFamily.proj X) v : SSet.{u + 1}) :=
    @isStableCategory_tupleFibre _ _ _ _ _ _ _ _ _ v hT.1
  have key : ∀ {L : representationFamily X W ⟶ tupleFamily X} (hL : L ≫ _ = _),
      L = restrictToTuples (trivialBundles π f) → (∀ v, SSet.IsRightExact (fibreMap L hL v)) ∧
        (∀ v (y : StableHomotopy (hT' v)), ∃ (x : StableHomotopy (hR' v))
          (e : (StableHomotopy.map (hR' v) (hT' v) (fibreMap L hL v)).obj x ⟶ y),
            ∀ z, Function.Bijective fun f : z ⟶ x =>
              (StableHomotopy.map (hR' v) (hT' v) (fibreMap L hL v)).map f ≫ e) ∧
        ∀ v, IsNilpotentClass (kernelClass (StableHomotopy.map (hR' v) (hT' v)
          (fibreMap L hL v))) := by
    rintro _ hL rfl
    refine ⟨fun v => isRightExact_of_preservesSmallColimits (hR' v).quasicategory
      (hT' v).quasicategory (hs₂ v), fun v y => ?_, fun v => ?_⟩
    · obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective
        (V := (truncation 2).obj (fibre (tupleFamily.proj X) v : SSet.{u + 1})) y
      obtain ⟨x, c, hc⟩ := hfin v y
      refine ⟨HomotopyCategory.mk x, HomotopyCategory.homMk c.toTruncated, fun z => ?_⟩
      obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective
        (V := (truncation 2).obj (fibre (representationFamily.proj X W) v : SSet.{u + 1})) z
      exact hc z
    · obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective v
      exact isNilpotentClass_restrictToTuples hH hη hπ hf Y
  obtain ⟨hl, hfin', hnil⟩ := key adj.left_comp hadj
  have hΦr : ∀ v, SSet.IsRightExact (fibreMap Φ hΦ₁ v) := fun v =>
    isRightExact_of_preservesSmallColimits (hR' v).quasicategory (hA v).quasicategory (hΦ₂ v)
  refine adj.isCobarLimit_of_isSplitMono hR' hT' hA hl hr hΦ₁ hΦr hfin' fun v Q h₁ h₂ h z => ?_
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact (hR' v) (hT' v) (hl v)
  refine (hnil v).prop (fun A B => Functor.map_zero _ _ _) Q (fun A => ?_) z
  obtain ⟨x, η, hx, hη⟩ := h A
  exact ⟨x, η, hx, inferInstance⟩

end SatakeTheory

end
