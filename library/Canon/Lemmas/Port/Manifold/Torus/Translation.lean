import Canon.Lemmas.Port.Manifold.FlatTorus.Quot
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.Manifold.ProductOrientation
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.Algebra.Group.End

/-!
# The three-torus over translations of the two-torus

The map from the two-torus times the line to the three-torus that winds by a translation vector
is a local diffeomorphism with a constant shear as differential.
-/

noncomputable section

open Module Set Function
open scoped Manifold ContDiff

namespace Port.TorusTranslation

open FlatTorus

/-- The two-torus as a closed oriented surface. -/
abbrev surface : ClosedOrientedManifold 2 where
  carrier := Space 2
  orientation := FlatTorus.orientation 2

theorem isLocalDiffeomorph_quot {k : ℕ} :
    IsLocalDiffeomorph (𝓡 k) (𝓡 k) ∞ (quot (d := k)) := fun v ↦
  ⟨{ toPartialEquiv := (chart v).symm.toPartialEquiv
     open_source := (chart v).open_target
     open_target := (chart v).open_source
     contMDiffOn_toFun := contMDiff_quot.contMDiffOn
     contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas
       (IsManifold.subset_maximalAtlas (mem_range_self v)) },
    fun i ↦ by simp, fun _ _ ↦ rfl⟩

/-- The map adding the class of `a` on the two-torus. -/
def addClass (a : EuclideanSpace ℝ (Fin 2)) (x : surface.carrier) : surface.carrier :=
  fun i ↦ x i + (a i : UnitAddCircle)

end Port.TorusTranslation

end
