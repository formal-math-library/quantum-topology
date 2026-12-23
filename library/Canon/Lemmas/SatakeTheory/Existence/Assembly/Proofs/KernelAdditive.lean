import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelFunctor
import Canon.Lemmas.SatakeTheory.Existence.DinaturalFamily
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionAdditive
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MapSums

/-!
# The kernel of two monoidal functors is additive

Pullback to the middle spaces keeps finite coproducts, so the kernel of two monoidal functors that
keep them is additive in both variables.

## Main results

* `SatakeTheory.preservesFiniteCoproducts_middleFunctor`
* `SatakeTheory.isBiadditive_kernelFunctor`, `SatakeTheory.isBiadditive_actionFunctor_kernelFunctor`
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- A functor of two variables that keeps finite coproducts in each is additive in each. -/
theorem isBiadditive_of_preservesFiniteCoproducts {C D : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [Category* D] [Preadditive D] {E : Cᵒᵖ × C ⥤ D}
    (h₁ : ∀ V, PreservesFiniteCoproducts (Prod.sectL Cᵒᵖ V ⋙ E))
    (h₂ : ∀ V, PreservesFiniteCoproducts (Prod.sectR V C ⋙ E)) : IsBiadditive E := by
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := Cᵒᵖ)
  refine ⟨fun {A B} U f g => ?_, fun {A B} U f g => ?_⟩
  · have := additive_of_preservesFiniteCoproducts _ (h₁ U)
    exact (Prod.sectL Cᵒᵖ U ⋙ E).map_add (f := f.op) (g := g.op)
  · have := additive_of_preservesFiniteCoproducts _ (h₂ U)
    exact (Prod.sectR U C ⋙ E).map_add (f := f) (g := g)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (S : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))))

/-- **Pullback to the middle spaces keeps finite coproducts.** -/
theorem preservesFiniteCoproducts_middleFunctor [PreservesFiniteCoproducts S.toFiber] :
    PreservesFiniteCoproducts (middleFunctor hH W S).toFiber := by
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := quasicategory_middleSheaves (X := X) hH W
  have hp : InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) := (isCoCartesianFibration_localHeckeSheaves hH).1
  have hm : InnerFibration (middleSheaves.proj k H (spectralSpace X W)) :=
    (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  let s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm (steps 1)
  refine preservesFiniteCoproducts_of_isFiberSum fun {Λ : Type u} _ {V a} i hi => ?_
  have hs := isFiberSum_of_preservesFiniteCoproducts (F := S.toFiber) i hi.some
  let G := fibreMap (middleSheaves.fromChains k H (spectralSpace X W))
    (middleSheaves.fromChains_proj k H (spectralSpace X W)) s
  have hG : SSet.PreservesSmallColimits.{u} G :=
    @preservesSmallColimits_fibreMap_pullback _ _ _ _ _ _ _ _ _ _ _ _ hp hm _ _
      (pullback.lift_snd _ _ _) s
  have : PreservesColimitsOfShape (Discrete Λ) (mapHomotopyCategory ((truncation 2).map G)) :=
    DiscreteDiagram.preservesCoproducts _ (isCocomplete_fibre_sheafFamily
      (leftFibrations_localPoints (leftFibrations_chains (X := X) hH).1) s)
      (fun J hJ D d hD => (preservesSmallColimits_iff.{u} _).1 hG _ (fun _ => hJ) D d hD) Λ
  exact isFiberSum_map_of_fibre (middleSheaves.fromChains_proj k H (spectralSpace X W)) (s := s)
    (G := G) (Subcomplex.lift_ι _ _) (S.toFiber.obj a).2 (fun l => S.isHomLift_map (i l)) hs

variable (τ : PointwiseTensor (moduleFamilyProj k)) [SymmetricCategory C] [RightRigidCategory C]
  (r : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W))))

/-- The kernel keeps finite coproducts in its second variable. -/
theorem preservesFiniteCoproducts_kernelFunctor_right [PreservesFiniteCoproducts S.toFiber]
    (V : Cᵒᵖ) : PreservesFiniteCoproducts (Prod.sectR V C ⋙ (kernelFunctor hH W S τ r).toFiber) :=
  preservesFiniteCoproducts_actionFunctor_right hH W τ _ _ (𝟭 C)
    (preservesFiniteCoproducts_middleFunctor hH W S) V

variable [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- The kernel keeps finite coproducts in its first variable. -/
theorem preservesFiniteCoproducts_kernelFunctor_left [PreservesFiniteCoproducts r.toFiber] (V : C) :
    PreservesFiniteCoproducts (Prod.sectL Cᵒᵖ V ⋙ (kernelFunctor hH W S τ r).toFiber) :=
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := Cᵒᵖ)
  preservesFiniteCoproducts_actionFunctor_left hH W τ _ _
    (inferInstanceAs (PreservesFiniteCoproducts (opRightDualFunctor C ⋙ r.toFiber))) V

variable [Preadditive ((indexFunctor (middleSheaves.proj k H (spectralSpace X W))).Fiber (steps 1))]
  [PreservesFiniteCoproducts S.toFiber] [PreservesFiniteCoproducts r.toFiber]

/-- **The kernel is additive in both variables.** -/
theorem isBiadditive_kernelFunctor : IsBiadditive (kernelFunctor hH W S τ r).toFiber :=
  isBiadditive_of_preservesFiniteCoproducts
    (preservesFiniteCoproducts_kernelFunctor_left hH W S τ r)
    (preservesFiniteCoproducts_kernelFunctor_right hH W S τ r)

/-- **Products with the kernel are additive** in both variables of the kernel. -/
theorem isBiadditive_actionFunctor_kernelFunctor (U : C) : IsBiadditive
    (Prod.sectR U (Cᵒᵖ × C) ⋙ (actionFunctor hH W τ r (kernelFunctor hH W S τ r)).toFiber) :=
  isBiadditive_of_preservesFiniteCoproducts
    (fun V => preservesFiniteCoproducts_actionFunctor_right hH W τ r _ (Prod.sectL Cᵒᵖ V)
      (preservesFiniteCoproducts_kernelFunctor_left hH W S τ r V) U)
    fun V => preservesFiniteCoproducts_actionFunctor_right hH W τ r _ (Prod.sectR V C)
      (preservesFiniteCoproducts_kernelFunctor_right hH W S τ r V) U

end SatakeTheory

end
