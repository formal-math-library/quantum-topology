import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Manifold.Surface
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The torus as a surface

The product of two circles is the closed surface of genus one: it is orientable, and its
fundamental group is the lattice of translations of its universal cover.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- The product of two circles, seen as the flat torus. -/
def circleProdHomeomorph : FlatTorus.Space 2 ≃ₜ Circle × Circle :=
  (Homeomorph.piFinTwo fun _ => UnitAddCircle).trans
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero))

/-- The first homology of a space homeomorphic to the flat torus is the lattice. -/
theorem nonempty_firstHomology_of_flatTorus_homeomorph {d : ℕ} {X : Type*} [TopologicalSpace X]
    (φ : FlatTorus.Space d ≃ₜ X) (x : X) : Nonempty (AbelianizedFundamentalGroup X x ≃+ (Fin d →
      ℤ)) := by
  have hp := (FiniteGauge.TorusCover.isQuotientCoveringMap_proj (d := d)).homeomorph_comp φ
  obtain ⟨e, he⟩ := hp.surjective x
  have : SimplyConnectedSpace (FiniteGauge.TorusCover.Total d) :=
    inferInstanceAs (SimplyConnectedSpace (Fin d → ℝ))
  have h : FundamentalGroup X x ≃* FiniteGauge.TorusCover.Lattice d :=
    (hp.fundamentalGroupEquiv ⟨e, he⟩).trans (MulEquiv.opOp _).symm
  exact ⟨((h.abelianizationCongr.trans Abelianization.equivOfComm.symm).toAdditive).trans
    (AddEquiv.additiveMultiplicative (Fin d → ℤ))⟩

theorem isOrientableManifold_flatTorus (d : ℕ) [NeZero d] :
    IsOrientableManifold d (FlatTorus.Space d) :=
  have : SecondCountableTopology (FlatTorus.Space d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → UnitAddCircle))
  isOrientableManifold_of_manifoldOrientation (FlatTorus.orientation d)

/-- The product of two circles is the closed surface of genus one. -/
theorem isSurfaceOfType_circle_prod : IsSurfaceOfType 1 0 (Circle × Circle) where
  orientable := (isOrientableManifold_flatTorus 2).of_homeomorph circleProdHomeomorph
  compactSpace := inferInstance
  connectedSpace := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    infer_instance
  boundaryComponents := by
    have hb : manifoldBoundary 2 (Circle × Circle) = ∅ := by
      rw [← image_manifoldBoundary circleProdHomeomorph,
        manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace, image_empty]
    have : IsEmpty (manifoldBoundary 2 (Circle × Circle)) := by
      rw [hb]
      infer_instance
    have : IsEmpty (ConnectedComponents (manifoldBoundary 2 (Circle × Circle))) :=
      ⟨fun c => by obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe c; exact isEmptyElim y⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩
  firstHomology := nonempty_firstHomology_of_flatTorus_homeomorph circleProdHomeomorph

end Canon

end
