import Canon.Lemmas.SatakeTheory.Existence.Duals.DualFunctor
import Canon.Lemmas.SatakeTheory.Existence.Duals.Precomposition
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionFunctor

/-!
# The kernel of two monoidal functors

Let `r` be a monoidal functor to the sheaves over one label on the tuples with a bundle for each
class of labels, and `S` one to the crystals on the local Hecke spaces.  The products of `r U'`, for
the dual `U'` of `U`, with `S V` are the values of a monoidal functor of two variables `U` and `V`
to the sheaves on the middle spaces.  Its coend is the kernel of the functor that takes `r V` to
`S V`.

## Main definitions and results

* `SatakeTheory.middleFunctor`: pullback of a monoidal functor to the middle spaces.
* `SatakeTheory.kernelFunctor`: the functor of two variables.
* `SatakeTheory.isExchangedBy_kernelFunctor`: its convolutions in both orders.
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped CategoryTheory.Prod

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k)

section

variable (k H X) in
/-- Pullback of crystals to the middle spaces, on homotopy categories. -/
@[reducible] def fromChainsHo : ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory ⥤
    ((truncation 2).obj (middleSheaves k H (spectralSpace X W))).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map (middleSheaves.fromChains k H (spectralSpace X W)))

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom] in
theorem fromChainsHo_comp [IsProper X.hom] :
    mapHomotopyCategory ((truncation 2).map (middleSheaves.fromChains k H (spectralSpace X W))) ⋙
        indexFunctor (middleSheaves.proj k H (spectralSpace X W)) =
      indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) :=
  (mapHomotopyCategory_comp_indexFunctor _ _).trans
    (congrArg _ (middleSheaves.fromChains_proj k H (spectralSpace X W)))

include hH in
/-- Pullback of crystals to the middle spaces keeps universal arrows. -/
theorem keepsAt_fromChainsHo {R T : FactorisationOperad.{u + 1}} (f : R ⟶ T)
    (x : ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory) :
    KeepsAt (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (fromChainsHo k H X W) f x :=
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := quasicategory_middleSheaves (X := X) hH W
  KeepsTransports.keepsAt (isCoCartesianFibration_localHeckeSheaves hH)
    (middleSheaves.fromChains_proj k H (spectralSpace X W))
    (fun _ _ he => isCoCartesianEdge_fromChains_app hH W he) x

end

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (S : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))))

/-- **The pullback to the middle spaces** of a monoidal functor to the crystals over one label. -/
def middleFunctor : OneLabelFunctor C (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) :=
  S.map (fromChainsHo_comp W) (fun _ _ => keepsAt_fromChainsHo hH W)
    (hasTuples_localHeckeSheaves hH) (hasTuples_middleSheaves hH W)

variable (τ : PointwiseTensor (moduleFamilyProj k)) [SymmetricCategory C] [RightRigidCategory C]
  (r : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W))))

/-- **The kernel of two monoidal functors**, as a functor of two variables. -/
def kernelFunctor :
    OneLabelFunctor (Cᵒᵖ × C) (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) :=
  actionFunctor hH W τ (r.precomp (hasTuples_spectralSheaves X W) (opRightDualFunctor C))
    (middleFunctor hH W S)

variable {S r}

/-- **The kernel is commutative** when both functors are. -/
theorem isExchangedBy_kernelFunctor (hS : S.IsExchanged) (hr : r.IsExchanged) (U V : C) :
    (kernelFunctor hH W S τ r).IsExchangedBy (V := (op U, U)) (W := (op V, V))
      ((β_ U V).inv.op ×ₘ (β_ U V).hom) := by
  refine isExchangedBy_actionFunctor hH W τ ?_ ((hS.map _ _ _ _) U V)
  have h := (hr.precomp (hasTuples_spectralSheaves X W) (D := opRightDualFunctor C)) (op U) (op V)
  have e : (β_ (op U) (op V)).hom = (β_ U V).inv.op := by
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
    rfl
  rwa [e] at h

end SatakeTheory
