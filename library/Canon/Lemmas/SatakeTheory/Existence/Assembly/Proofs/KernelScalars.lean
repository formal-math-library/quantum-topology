import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelFunctor
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionScalars

/-!
# The kernel of two linear monoidal functors

When two monoidal functors take multiplication by a scalar to multiplication by this scalar, so
does their kernel in both variables.

## Main results

* `SatakeTheory.kernelFunctor_map_smul`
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
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) (τ : PointwiseTensor (moduleFamilyProj k))
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C] [RightRigidCategory C]
  {S : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}
  {r : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}

/-- **The kernel takes a scalar in both variables to the same map** when the functors are linear. -/
theorem kernelFunctor_map_smul
    (hS : ∀ (V : C) (c : k), S.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
    (hr : ∀ (V : C) (c : k), r.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c) (V : C) (c : k) :
    (kernelFunctor hH W S τ r).toFunctor.map ((c • 𝟙 V).op ×ₘ 𝟙 V) =
      (kernelFunctor hH W S τ r).toFunctor.map (𝟙 (op V) ×ₘ (c • 𝟙 V)) := by
  let r' := r.precomp (hasTuples_spectralSheaves X W) (opRightDualFunctor C)
  have hd (c : k) : (opRightDualFunctor C).map (c • 𝟙 V).op = c • 𝟙 _ :=
    (rightAdjointMate_smul k c (𝟙 V)).trans (congrArg (c • ·) rightAdjointMate_id)
  have hr' (c : k) : r'.toFunctor.map (c • 𝟙 V).op = scalarMap _ fun _ => c :=
    (congrArg r.toFunctor.map (hd c)).trans (hr _ c)
  have hS' (c : k) : (middleFunctor hH W S).toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c :=
    (congrArg (fromChainsHo k H X W).map (hS V c)).trans
      (mapHomotopyCategory_pullback_scalarMap (dgPointsOverMap _ _) _ (pullback.lift_snd _ _ _) _ _)
  have h₁ := actionFunctor_map_scalarMap hH W τ r' (middleFunctor hH W S)
    (f := (c • 𝟙 V).op ×ₘ 𝟙 V) (hr' c) ((congrArg _ (one_smul k (𝟙 V)).symm).trans (hS' 1))
  have h₂ := actionFunctor_map_scalarMap hH W τ r' (middleFunctor hH W S)
    (f := 𝟙 (op V) ×ₘ (c • 𝟙 V))
      ((congrArg (fun f : V ⟶ V => r'.toFunctor.map f.op) (one_smul k (𝟙 V)).symm).trans (hr' 1))
        (hS' c)
  rw [mul_one] at h₁
  rw [one_mul] at h₂
  exact h₁.trans h₂.symm

end SatakeTheory
