import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SqueezedStep

/-!
# Bands sheared along their fibres

A band on a strip composed with a shift of the first variable depending on the height is a band on
the same strip. The twist along the squeezed band is such a shift by the squeezed step.

## Main results

* `Canon.IsBandOn.shear`
* `Canon.IsBandOn.twist_squeezeLine_apply`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {e : ℝ × ℝ → M} {w : ℝ}

/-- A band on a strip with the first variable shifted by a smooth function of the height is one. -/
theorem IsBandOn.shear (he : IsBandOn E e w) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsBandOn E (fun q : ℝ × ℝ => e (q.1 + f q.2, q.2)) w := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1 + f q.2, q.2) : ℝ × ℝ) :=
    (contDiff_fst.add (hf.comp contDiff_snd)).prodMk contDiff_snd
  refine ⟨he.pos, fun q hq => ?_, fun x s => ?_, fun p hp q hq h => ?_, fun q hq => ?_⟩
  · exact (he.contMDiffAt (q.1 + f q.2, q.2) hq).comp q hc.contMDiff.contMDiffAt
  · change e (x + 1 + f s, s) = e (x + f s, s)
    rw [add_right_comm, he.periodic]
  · obtain ⟨h₂, m, h₁⟩ := he.injective_mod (p.1 + f p.2, p.2) hp (q.1 + f q.2, q.2) hq h
    simp only at h₁ h₂
    rw [h₂] at h₁
    exact ⟨h₂, m, by linarith⟩
  · set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv f q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hd : HasFDerivAt (fun q : ℝ × ℝ => ((q.1 + f q.2, q.2) : ℝ × ℝ)) A q :=
      (hasFDerivAt_fst.add ((hf.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
        hasFDerivAt_snd)).prodMk hasFDerivAt_snd
    change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E)
      (e ∘ fun q : ℝ × ℝ => ((q.1 + f q.2, q.2) : ℝ × ℝ)) q)
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q
      ((he.contMDiffAt (q.1 + f q.2, q.2) hq).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    refine (he.bijective_mfderiv (q.1 + f q.2, q.2) hq).comp ?_
    change Bijective fun v : ℝ × ℝ => ((v.1 + deriv f q.2 * v.2, v.2) : ℝ × ℝ)
    refine ⟨fun a b hab => ?_, fun b => ⟨(b.1 - deriv f q.2 * b.2, b.2), by simp⟩⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
    rw [h₂] at h₁
    exact Prod.ext (by linarith) h₂

/-- The twist along a squeezed band shifts the first variable by the squeezed step. -/
theorem IsBandOn.twist_squeezeLine_apply (he : IsBandOn E e w) {r : ℝ} (hr : 0 < r) (hrw : r ≤ w)
    (n : ℤ) {x s : ℝ} (hs : |s| < w) :
    Band.twist (fun q : ℝ × ℝ => e (q.1, squeezeLine r q.2)) n (e (x, s)) =
      e (x + n * squeezedStep r s, s) := by
  obtain ⟨hband, hrange⟩ := (he.mono hr hrw).isBand_squeezeLine
  rcases lt_or_ge |s| r with hin | hout
  · obtain ⟨z, rfl⟩ : ∃ z, squeezeLine r z = s := ⟨_, squeezeLine_tan hr hin⟩
    rw [squeezedStep_squeezeLine hr]
    exact Band.twist_apply hband n (x, z)
  · rw [Band.twist_of_notMem]
    · rcases le_abs.1 hout with h | h
      · rw [squeezedStep_of_ge hr h, mul_one, he.apply_add_int]
      · rw [squeezedStep_of_le hr (by linarith), mul_zero, add_zero]
    · rw [hrange]
      rintro ⟨q, hq, hqe⟩
      have hq' : |q.2| < r := hq
      obtain ⟨h₂, -⟩ := he.injective_mod q (show |q.2| < w by linarith) (x, s) hs hqe
      rw [h₂] at hq'
      exact absurd hq' (not_lt.2 hout)

end Canon
