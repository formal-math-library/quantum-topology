/-
The once-punctured torus charted over the half-plane.
-/
import Canon.Surface.PuncturedTorus
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace

/-!
# The once-punctured torus over the half-plane

The surfaces which carry link diagrams in this library are charted over the half-plane.  The
once-punctured torus, an open subset of the product of two circles, is diffeomorphic to such a
surface: the corresponding open subset of the torus charted over the half-plane.

## Main results

* `Skein.Punctured.halfPlanePuncturedTorus`: the once-punctured torus as an open subset of the
  torus charted over the half-plane.
* `Skein.Punctured.rechart`: the diffeomorphism from the once-punctured torus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Manifold

/-- The once-punctured torus as an open subset of the torus charted over the half-plane: the
complement of the point corresponding to `(1, 1)`. -/
def halfPlanePuncturedTorus : TopologicalSpace.Opens TorusOverHalfSpace :=
  ⟨{x | x ≠ TorusOverHalfSpace.ofProd 1}, isOpen_ne⟩

/-- The diffeomorphism from the once-punctured torus onto its copy charted over the half-plane:
the restriction of the identification of the two tori. -/
def rechart : Surface.puncturedTorus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), 𝓡∂ 2⟯ halfPlanePuncturedTorus where
  toFun x := ⟨TorusOverHalfSpace.ofProd x, fun h => x.2 (TorusOverHalfSpace.ofProd.injective h)⟩
  invFun y := ⟨TorusOverHalfSpace.ofProd.symm y, fun h => y.2 (by
    rw [← h, Diffeomorph.apply_symm_apply])⟩
  left_inv x := Subtype.ext (TorusOverHalfSpace.ofProd.symm_apply_apply x)
  right_inv y := Subtype.ext (TorusOverHalfSpace.ofProd.apply_symm_apply y)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    (TorusOverHalfSpace.ofProd.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    (TorusOverHalfSpace.ofProd.symm.contMDiff.comp contMDiff_subtype_val)

end Skein.Punctured
