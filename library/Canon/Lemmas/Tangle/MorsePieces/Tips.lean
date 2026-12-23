/-
The critical points of a Morse tangle in Morse coordinates.
-/
import Canon.Lemmas.Tangle.MorsePieces.Levels

/-!
# Tips of a Morse tangle

* `TangleB.deriv_planar_ne_zero_of_deriv_arcHeight_eq_zero`: at a critical point of the height
  the arc moves horizontally with nonzero velocity.
* `TangleB.IsMorse.exists_tip`: the Morse chart at a critical point of the height on an arc: an
  increasing diffeomorphism `φ` of the line with `φ 0` the critical parameter, in which the height
  is the critical level plus or minus `u ^ 2`, and the smooth curve `f` of the positions, with
  nonzero velocity at `0`.  The points of the arc at the distance `u ^ 2` from the critical level
  are at `f (-u)` and `f u`.
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

open Kontsevich

variable {m : ℕ}

/-- At a critical point of the height on an arc of a tangle, the complex coordinate of the arc has
nonzero derivative. -/
theorem deriv_planar_ne_zero_of_deriv_arcHeight_eq_zero (T : TangleB m 0) (i : Fin m) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hc : deriv (T.arcHeight i) s = 0) :
    deriv (stringLinkIntegral.planar T i) s ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (T.arc i) s := (T.arc_contDiff i).differentiable (by simp) s
  have hx : HasDerivAt (fun s => (T.arc i s).1) (deriv (fun s => (T.arc i s).1) s) s :=
    hd.fst.hasDerivAt
  have hy : HasDerivAt (fun s => (T.arc i s).2.1) (deriv (fun s => (T.arc i s).2.1) s) s :=
    hd.snd.fst.hasDerivAt
  have hz : HasDerivAt (fun s => (T.arc i s).2.2) 0 s := by
    have : HasDerivAt (T.arcHeight i) (deriv (T.arcHeight i) s) s := hd.snd.snd.hasDerivAt
    rwa [hc] at this
  have hp : HasDerivAt (stringLinkIntegral.planar T i)
      (Complex.equivRealProdCLM.symm
        (deriv (fun s => (T.arc i s).1) s, deriv (fun s => (T.arc i s).2.1) s)) s :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s (hx.prodMk hy)
  have h1 : (deriv (fun s => (T.arc i s).1) s, deriv (fun s => (T.arc i s).2.1) s) = 0 := by
    have := hp.deriv.symm.trans h0
    exact (ContinuousLinearEquiv.map_eq_zero_iff _).1 this
  have harc : HasDerivAt (T.arc i)
      (deriv (fun s => (T.arc i s).1) s, deriv (fun s => (T.arc i s).2.1) s, (0 : ℝ)) s :=
    hx.prodMk (hy.prodMk hz)
  refine T.arc_deriv_ne_zero i s hs ?_
  rw [harc.deriv, (Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
  rfl

/-- **The tip of a Morse tangle at a critical point.**  Let `s₀` in `[0, 1]` be a critical point
of the height on the `i`-th arc of a Morse tangle.  Then there are an increasing diffeomorphism
`φ` of the line with `φ 0 = s₀`, the smooth curve `f u` of the positions of the points of
parameter `φ u`, with nonzero derivative at `0`, and a `δ > 0` such that for `|u| ≤ δ` the point
of parameter `φ u` stays within `r` of `s₀` and its height is the critical level plus or minus
`u ^ 2`, the sign being that of the second derivative of the height at `s₀`.  So the points of
the arc near `s₀` at the distance `u ^ 2` from the critical level are at the positions `f (-u)`
and `f u`; at an end of the arc only the one with `φ u` in `[0, 1]` is a point of the tangle. -/
theorem IsMorse.exists_tip {T : TangleB m 0} (hT : T.IsMorse) (i : Fin m) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hc : deriv (T.arcHeight i) s₀ = 0) {r : ℝ} (hr : 0 < r) :
    ∃ (φ : ℝ → ℝ) (f : ℝ → ℂ) (δ : ℝ), IsIncrDiffeo φ ∧ φ 0 = s₀ ∧ ContDiff ℝ ∞ f ∧
      (∀ u, f u = stringLinkIntegral.planar T i (φ u)) ∧ deriv f 0 ≠ 0 ∧ 0 < δ ∧
      ∀ u ∈ Icc (-δ) δ, |φ u - s₀| < r ∧
        T.arcHeight i (φ u) = T.arcHeight i s₀ +
          SignType.sign (deriv (deriv (T.arcHeight i)) s₀) * u ^ 2 := by
  obtain ⟨p, q, δ, hp, hps, hsq, hq, hδ, -, h2⟩ :=
    MorsePieces.exists_window (contDiff_arcHeight T i) (fun h => hT.1 i s₀ hs₀ h) hr
  obtain ⟨φ, η, hφ, hη, -, hφ0, hφp, hφq, hφsq⟩ := h2 hc
  have hf : HasDerivAt (fun u => stringLinkIntegral.planar T i (φ u))
      (deriv φ 0 • deriv (stringLinkIntegral.planar T i) (φ 0)) 0 :=
    ((contDiff_planar T i).differentiable (by simp) (φ 0)).hasDerivAt.scomp 0 (hφ.hasDerivAt 0)
  refine ⟨φ, fun u => stringLinkIntegral.planar T i (φ u), η, hφ, hφ0,
    (contDiff_planar T i).comp hφ.contDiff, fun u => rfl, ?_, hη, fun u hu => ⟨?_, hφsq u hu⟩⟩
  · rw [hf.deriv, hφ0]
    exact smul_ne_zero (hφ.deriv_pos 0).ne'
      (T.deriv_planar_ne_zero_of_deriv_arcHeight_eq_zero i hs₀ hc)
  · have h3 : p ≤ φ u := hφp ▸ hφ.strictMono.monotone hu.1
    have h4 : φ u ≤ q := hφq ▸ hφ.strictMono.monotone hu.2
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩

end TangleB
