/-
The trace of the surgery along no sphere at all.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Manifold.SurgeryTrace.Link

/-!
# The trace of the surgery along no sphere

Without any handle the trace of a surgery is the cylinder.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold.FramedSphere

/-- The cylinder `[0, 1] × M` is the trace of the surgery along no sphere. -/
theorem exists_isLinkTraceWith_cylinder {n k m : ℕ} [NeZero n] (hkm : k + m = n)
    (M : BordismB.ClosedOrientedManifold n) (S : Fin 0 → Embedding M.orientation k m) :
    ∃ c, IsLinkTraceWith S M.orientation (BordismB.cylinder M).orientation
      (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd) c finZeroElim := by
  let c : (M.carrier × unitInterval) ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯
      (BordismB.cylinder M).carrier :=
    (Diffeomorph.prodComm (𝓡 n) (𝓡∂ 1) M.carrier unitInterval ∞).trans
      (BordismB.cylinderDiffeomorph M).symm
  refine ⟨c, c.toHomeomorph.isClosedEmbedding, finZeroElim, finZeroElim, finZeroElim,
    eq_univ_of_forall fun w => Or.inl ⟨c.symm w, c.apply_symm_apply w⟩, finZeroElim, finZeroElim,
    fun z _ => ⟨c.contMDiff z, (c.mfderivToContinuousLinearEquiv (by simp) z).injective⟩,
    finZeroElim, BordismB.inEnd_cylinder_apply M, (BordismB.cylinder M).contMDiff_sumElim_ends,
    (BordismB.cylinder M).isBoundary_sumElim_ends, by simpa using hkm, id, finZeroElim,
    finZeroElim, contMDiffOn_id, injOn_id _, fun y _ => M.orientation.preservesAt_id y, by simp,
    fun y _ _ => BordismB.outEnd_cylinder_apply M y, finZeroElim⟩

end Manifold.FramedSphere

end
