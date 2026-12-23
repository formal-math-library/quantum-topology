import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood

/-!
# A framing and its negative are homotopic

Half a turn about the velocity takes a framing to its negative.

## Main results

* `Canon.IsFraming.homotopic_neg`
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon

/-- A framing of a regular closed curve is homotopic to its negative. -/
theorem IsFraming.homotopic_neg {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hp : Function.Periodic γ 1) (hd : ∀ t, deriv γ t ≠ 0) (hv : IsFraming γ v) :
    AreFramingsHomotopic γ v fun t => -v t := by
  set n := fun t => normalVector (deriv γ t) (v t)
  have hn : ContDiff ℝ ∞ n := contDiff_normalVector hγ hv.smooth
  have hdp : ∀ t, deriv γ (t + 1) = deriv γ t := fun t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext hp)
  refine ⟨fun u t => cos (π * smoothTransition u) • v t + sin (π * smoothTransition u) • n t,
    ?_, fun u => ⟨?_, fun t => ?_, fun t c h => ?_⟩, ?_, ?_⟩
  · have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => π * smoothTransition p.1 :=
      contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)
    exact (hw.cos.smul (hv.smooth.comp contDiff_snd)).add (hw.sin.smul (hn.comp contDiff_snd))
  · exact (hv.smooth.const_smul _).add (hn.const_smul _)
  · show cos _ • v (t + 1) + sin _ • normalVector (deriv γ (t + 1)) (v (t + 1)) = _
    rw [hdp t, hv.periodic t]
  · obtain ⟨-, hc, hs⟩ := frame_independent (hd t) (hv.ne_smul_deriv t)
      (a := -c) (b := cos (π * smoothTransition u)) (c := sin (π * smoothTransition u)) (by
        rw [add_assoc, show cos (π * smoothTransition u) • v t +
          sin (π * smoothTransition u) • normalVector (deriv γ t) (v t) = c • deriv γ t from h,
          neg_smul, neg_add_cancel])
    simpa [hc, hs] using sin_sq_add_cos_sq (π * smoothTransition u)
  · funext t; simp
  · funext t; simp

end Canon

end
