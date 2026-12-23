/-
Links over the box about the left hole pass through the shrinking for the curve `Φ₃`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.BoxSqueeze
import Canon.Lemmas.Skein.TwicePuncturedDisc.CollarStack
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiThreeShrink

/-!
# Links next to the left hole and the curve `Φ₃`

The pushed-in curve `Φ₃` runs over the ellipse with semi-axes `1 / 4` and `63 / 16` about the
origin, a thin upright loop between the two holes.  The shrinking that makes room for it moves
the points of the plane only inside the strip `|x| < 3 / 4`, so over the box
`[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]` about the left hole it changes nothing but the heights;
and the collar of that box stays to the left of the line `x = -5 / 8`, where the ellipse has no
point.  Hence a framed link `L₀` over the box that is stacked above a framed link `L` can be
raised out of the shrunk copy of the stack and set above everything without meeting the curve:
the union of the shrunk stack of `L₀` on `L` with the curve is isotopic to the stack of `L₀` on
the union of the shrunk copy of `L` with the curve.

## Main results

* `Skein.TwicePuncturedDisc.mk_stack_phiThree_eq`: the two framed links have the same class in
  the skein module.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **A link over the box about the left hole passes the curve `Φ₃`.**  Let `L₀` be a framed link
over the box `[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]`, let `K₁` be the union of the shrunk copy of
the stack of `L₀` on `L` with the pushed-in curve `Φ₃`, and let `K₂` be the union of the shrunk
copy of the stack of the empty link on `L` with the curve.  Then the stack of the empty link on
`K₁` and the stack of `L₀` on `K₂` have the same class. -/
theorem mk_stack_phiThree_eq
    {L₀ L K₁ K₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (-13 / 4 : ℝ) (-3 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4))
    (hK₁ : (K₁ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiThreeShrink '' (L₀.stack L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiThreeBand)
    (hK₂ : (K₂ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiThreeShrink '' ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack L :
            Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiThreeBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A
        ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack K₁) =
      SkeinModule.mk (thickenedOrientation orientation) R A (L₀.stack K₂) := by
  refine mk_stack_eq_of_collar R A contMDiff_boxCollar injective_boxCollar preserves_boxCollar
    (fun _ => rfl) phiThreeShrink_snd ?_ (fun q hq z => ?_) hK₁ hK₂
  · -- the collar lies to the left of `x = -5 / 8`, the ellipse to the right of `x = -1 / 4`
    rintro p _ ⟨-, t, s, -, rfl⟩
    intro h
    have h2 := boxProfile_lt (-13 / 4) (-3 / 4) ((p.1 : EuclideanSpace ℝ (Fin 2)) 0)
    rw [← boxSqueeze_apply_zero, ← coe_boxCollar_fst, h, coe_phiThreeBand_fst] at h2
    have e0 : (!₂[1 / 4 * cos (2 * π * t), 63 / 16 * sin (2 * π * t)] :
        EuclideanSpace ℝ (Fin 2)) 0 = 1 / 4 * cos (2 * π * t) := rfl
    rw [e0] at h2
    linarith [neg_one_le_cos (2 * π * t)]
  · -- over the box the shrinking keeps the point of the plane: it is outside the strip
    obtain ⟨h0, h1⟩ := hL₀ q hq
    refine ⟨boxCollar_of_mem h0 h1, Subtype.ext ?_⟩
    have hout : 3 / 4 ≤ |coordSwap (q.1 : EuclideanSpace ℝ (Fin 2)) 1| := by
      change 3 / 4 ≤ |(q.1 : EuclideanSpace ℝ (Fin 2)) 0|
      rw [abs_of_nonpos (by linarith [h0.2])]
      linarith [h0.2]
    rw [coe_phiThreeShrink_fst]
    change coordSwap (stripPush phiThreeProfile (1, coordSwap (q.1 : EuclideanSpace ℝ (Fin 2))))
      = (q.1 : EuclideanSpace ℝ (Fin 2))
    rw [stripPush_of_le_abs phiThreeProfile 1 hout, coordSwap_coordSwap]

end Skein.TwicePuncturedDisc
