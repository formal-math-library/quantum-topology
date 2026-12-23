/-
The two stated skein algebras of an oriented surface.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Relators
import Canon.Lemmas.Links5.Proofs.StatedTangle.BonahonWong

/-!
# The two stated skein algebras of an oriented surface

The stated skein algebra of tangles of bands and the one of tangles of framed curves are isomorphic,
and so are the algebras in which only the Kauffman relations hold.

* `Links5.statedSkeinAlgEquiv o r`: the isomorphism of the stated skein algebras.
* `Links5.ofBWStatedSkein_eq`: the two maps that impose the boundary relations correspond.
-/

noncomputable section

open Set Skein
open Canon.Skein (BWStatedSkein)
open scoped Manifold ContDiff

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F) {R : Type*} [CommRing R]
  (r : Rˣ)

/-- **The two stated skein algebras are isomorphic.** -/
def statedSkeinAlgEquiv :
    Skein.StatedSkein o R r ≃ₐ[R] Canon.Skein.StatedSkeinAlgebra o.toOther r :=
  statedSkeinEquiv (hasSameRelations o r)

variable {o r}

/-- The isomorphism takes the class of a tangle of bands to that of the framed curves along it. -/
theorem statedSkeinAlgEquiv_mk {α : Canon.Skein.StatedTangle F}
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (hT : Thickens α T) :
    statedSkeinAlgEquiv o r (Skein.StatedSkein.mk o R r T) =
      Canon.Skein.StatedSkeinAlgebra.mk o.toOther r α :=
  statedSkeinEquiv_mk _ hT

/-- **The maps that impose the boundary relations correspond.** -/
theorem ofBWStatedSkein_eq (x : BWStatedSkein o.toOther (r ^ 2)) :
    Canon.Skein.StatedSkeinAlgebra.ofBWStatedSkein o.toOther r x =
      .op (statedSkeinAlgEquiv o r (StatedSkein.ofTangleSkein o R r
        (bwStatedSkeinEquiv o R (r ^ 2) x).unop)) := by
  obtain ⟨y, rfl⟩ := (bwStatedSkeinEquiv o R (r ^ 2)).symm.surjective x
  rw [AlgEquiv.apply_symm_apply]
  induction y using MulOpposite.rec' with | _ y =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  rfl

end Links5
