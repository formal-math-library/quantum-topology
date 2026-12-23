/-
Gluings of bordisms as gluings of polarised manifolds.
-/
import Canon.Bordism.Cylinder
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.StatementNotions.SeamAgreement.BordismPieces

/-!
# Gluings of bordisms as gluings of polarised manifolds

A gluing of two bordisms is a gluing of the polarised manifolds given by the bordisms.

## Main definitions

* `BVBFV.ofIsGluing h`: a gluing of bordisms as a gluing of polarised manifolds.

## Main results

* `BVBFV.exists_nonempty_seam`: in each dimension there are manifolds glued along a seam.
-/

open Set Function Topology Module
open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M N P : ClosedOrientedManifold n} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- **A gluing of bordisms as a gluing of polarised manifolds.** -/
def ofIsGluing [NeZero n] (h : W₁.IsGluing W₂ X j₁ j₂) :
    BoundaryGluing (ofBordism W₁) (ofBordism W₂) (ofBordism X) where
  S := N.carrier
  seamOrientation := N.orientation
  seam₁ := Sum.inr
  seam₁_spec := ⟨ContMDiff.inr, .inr, Manifold.Orientation.preserves_inr _ _, isClopen_range_inr,
    isCompl_range_inl_range_inr.compl_eq.ge⟩
  seam₂ := Sum.inl
  seam₂_spec := ⟨ContMDiff.inl, .inl, by
    show N.orientation.Preserves (-((-N.orientation).sum P.orientation)) Sum.inl
    rw [Manifold.Orientation.neg_sum, Manifold.Orientation.neg_neg]
    exact Manifold.Orientation.preserves_inl _ _, isClopen_range_inl, Subset.rfl⟩
  seam := j₁ ∘ W₁.outEnd
  fold := Sum.elim j₁ j₂
  isCutAlong := isCutAlong_of_isGluing h
  preserves_fold := (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨h.preserves_left, h.preserves_right⟩
  outer := freeEnds
  outer_spec := ⟨(ContMDiff.inl (M := M.carrier ⊕ N.carrier) (M' := N.carrier ⊕ P.carrier)
      |>.comp ContMDiff.inl).sumElim (ContMDiff.inr (M := M.carrier ⊕ N.carrier)
        (M' := N.carrier ⊕ P.carrier) |>.comp ContMDiff.inr),
    injective_freeEnds, range_freeEnds, fun z => by
      obtain ⟨ε, hε, hin⟩ := h.exists_inCollar
      obtain ⟨δ, hδ, hout⟩ := h.exists_outCollar
      rcases z with x | y
      · exact (hin (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε)).symm
      · exact (hout (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hδ)).symm,
    preimage_freeEnds.symm⟩

/-- **There are manifolds glued along a seam**: two cylinders over a sphere. -/
theorem exists_nonempty_seam (n : ℕ) [NeZero n] :
    ∃ (P₁ P₂ P : PolarisedManifold n) (G : BoundaryGluing P₁ P₂ P), Nonempty G.S := by
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing (BordismB.cylinder (.sphere n))
    (BordismB.cylinder (.sphere n))
  exact ⟨_, _, _, ofIsGluing h, ClosedOrientedManifold.nonempty_sphere_carrier n⟩

end BVBFV
