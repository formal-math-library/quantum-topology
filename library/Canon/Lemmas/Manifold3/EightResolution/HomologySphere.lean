/-
The spin filling of signature `±8` of the link.
-/
import Canon.Lemmas.Manifold3.EightResolution.LinkHomology
import Canon.Lemmas.Manifold3.EightResolution.Signature
import Canon.Lemmas.Manifold3.EightResolution.SpinBoundary

/-!
# The homology sphere bounded by the plumbing of `E₈`

At the last stage the link is an integral homology sphere and the sublevel `ρ ≤ 1` is a spin
4-manifold with this boundary and signature `8` or `-8`.

* `Manifold3.EightResolution.exists_resolution`
* `Manifold3.EightResolution.Resolution.exists_filling`
-/

open AlgebraicTopology Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- A last stage with a framing and with second homology of rank at most eight exists. -/
theorem exists_resolution :
    ∃ T : Resolution, T.stage.IsFramed ∧ T.stage.IsRankBounded := by
  obtain ⟨S, hm, hF, hR⟩ :=
    Stage.induction (P := fun S => S.IsFramed ∧ S.IsRankBounded)
      ⟨Stage.isFramed_baseStage, isRankBounded_baseStage⟩
      fun S i hi h => ⟨Stage.isFramed_step hi h.1, Stage.isRankBounded_step S hi h.2⟩
  exact ⟨⟨S, hm⟩, hF, hR⟩

namespace Resolution

variable (T : Resolution)

/-- **The filling.**  The link is the spin boundary of a compact connected 4-manifold of
signature `8` or `-8`. -/
theorem exists_filling (hF : T.stage.IsFramed) (hR : T.stage.IsRankBounded) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) T.boundaryLink)
      (_ : ConnectedSpace W.carrier) (p₀ : Manifold.OrientedFrameBundle T.linkOrientation)
      (σ : Manifold.SpinStructureB T.linkOrientation p₀)
      (F : C(Manifold.OrientedFrameBundle T.linkOrientation,
        Manifold.OrientedFrameBundle W.orientation))
      (τ : Manifold.SpinStructureB W.orientation (F p₀)) (k : ℤ),
      σ.IsBoundaryOf W.outEnd F τ ∧ (k = 1 ∨ k = -1) ∧
        Manifold.IsSignature 1 W.orientation (8 * k) := by
  obtain ⟨W, j, hconn, hj, hinj, hr, ho, hint⟩ := T.exists_bordism
  obtain ⟨p₀, σ, F, τ, hσ⟩ := T.exists_isBoundaryOf hF W j hj ho
  obtain ⟨k, hk, hs⟩ := T.exists_isSignature hR W j hj hinj hr ho hint fun c hc => by
    obtain ⟨d, hd⟩ := T.exists_boundary_eq_link hc
    exact ⟨1, d, one_ne_zero, by rw [hd, one_smul]⟩
  exact ⟨W, hconn, p₀, σ, F, τ, k, hσ, hk, hs⟩

end Resolution

end EightResolution

end Manifold3
