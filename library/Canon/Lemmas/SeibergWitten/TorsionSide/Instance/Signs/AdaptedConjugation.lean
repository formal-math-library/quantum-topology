/-
Conjugations between monopoles which are adapted to the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ConjugationTransport
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.EndBounds

/-!
# Conjugations between adapted monopoles

Two conjugate monopoles whose fields have the direction of the end field far out and which tend
to the reference along the ends are conjugate by a map which tends to one there, has bounded
derivatives and whose one-form tends to zero.  Far out both directions are that of the end
field, whose derivative is bounded, and with half the one-form they bound the derivative of the
map.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_adapted_conjugation`: the map.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten

namespace TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- **Adapted monopoles are conjugate by adapted maps**: tending to one along the ends, with
bounded derivatives and one-form tending to zero. -/
theorem exists_adapted_conjugation {u v : P.Field} {f f' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField d.isFrame d.endField u) {T : ℝ}
    (hdu : ∀ x, T < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hdv : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hf' : Tendsto (fun x => f' x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (h : IsConjugate d.isFrame (u, f) (v, f')) :
    ∃ g : P.carrier → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
      (∀ x, imQ (direction d.isFrame v x) = star (g x) * imQ (direction d.isFrame u x) * g x) ∧
      (∀ x, f' x = ((f x).1 * g x, (f x).2 + conjugationForm d.isFrame u g x)) ∧
      (∃ B : ℝ, ∀ j x, ‖frameDeriv d.frame j g x‖ ≤ B) ∧
      Tendsto g (comap d.exhaustion atTop) (𝓝 1) ∧
      Tendsto (conjugationForm d.isFrame u g) (comap d.exhaustion atTop) (𝓝 0) := by
  obtain ⟨g, hg, hg1, hgc, hgf⟩ := h
  dsimp only at hgc hgf
  set w : ℍ[ℝ] := ((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]) with hw
  have hev : ∀ᶠ x in comap d.exhaustion atTop, d.reference x = (w, 0) :=
    ((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono fun x hx => d.reference_eq hx
  have hlim : ∀ {F : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)},
      Tendsto (fun x => F x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) →
        Tendsto F (comap d.exhaustion atTop) (𝓝 (w, 0)) := fun hF =>
    tendsto_sub_nhds_zero_iff.1 (hF.congr' (hev.mono fun x hx => by rw [hx]))
  have h1 := hlim hf
  have h2 := hlim hf'
  have hθ : Tendsto (conjugationForm d.isFrame u g) (comap d.exhaustion atTop) (𝓝 0) := by
    have h3 := h2.snd_nhds.sub h1.snd_nhds
    rw [sub_zero] at h3
    refine h3.congr fun x => ?_
    rw [hgf x, add_sub_cancel_left]
  have hgt : Tendsto g (comap d.exhaustion atTop) (𝓝 1) := by
    have hw0 : w ≠ 0 := by
      rw [hw]
      exact fun h0 => mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 d.strength_pos)
        (by simpa using congrArg QuaternionAlgebra.re h0)
    have h3 : Tendsto (fun x => (f x).1⁻¹ * (f' x).1) (comap d.exhaustion atTop) (𝓝 (w⁻¹ * w)) :=
      (h1.fst_nhds.inv₀ hw0).mul h2.fst_nhds
    rw [inv_mul_cancel₀ hw0] at h3
    refine h3.congr' ?_
    filter_upwards [h1.fst_nhds.eventually_ne hw0] with x hx
    rw [hgf x, inv_mul_cancel_left₀ hx]
  refine ⟨g, hg, hg1, hgc, hgf, ?_, hgt, hθ⟩
  obtain ⟨B₀, hB₀⟩ := d.exists_bound_direction_frameDeriv
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (eventually_comap.1 (hθ.norm.eventually (gt_mem_nhds (show ‖(0 : Fin 3 → ℝ)‖ < 1 by simp))))
  set L := max (max R T + 1) 1
  have hc : Continuous fun x => fun j : Fin 3 => frameDeriv d.frame j g x :=
    continuous_pi fun j =>
      continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame j).continuous hg
        (by simp)
  obtain ⟨B₁, hB₁⟩ := (d.isCompact_le L).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B₁ (1 + ‖imQCLM‖ * B₀), fun j x => ?_⟩
  rcases le_or_gt (d.exhaustion x) L with hx | hx
  · exact ((norm_le_pi_norm _ j).trans (hB₁ x hx)).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have hRx : max R T < d.exhaustion x := by
    linarith [(le_max_left (max R T + 1) 1).trans_lt hx]
  have hTx : T < d.exhaustion x := (le_max_right _ _).trans_lt hRx
  have hD : ∀ w : P.Field,
      (∀ y, T < d.exhaustion y →
        direction d.isFrame w y = direction d.isFrame d.endField y) →
      ‖imQ (frameDeriv d.frame j (direction d.isFrame w) x)‖ ≤ ‖imQCLM‖ * B₀ := fun w hdw => by
    rw [show frameDeriv d.frame j (direction d.isFrame w) x =
        frameDeriv d.frame j (direction d.isFrame d.endField) x by
      unfold frameDeriv
      rw [Filter.EventuallyEq.mfderiv_eq (eventually_of_mem
        ((isOpen_lt continuous_const d.contMDiff_exhaustion.continuous).mem_nhds hTx) hdw)]
      rfl]
    exact (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB₀ x j) (norm_nonneg _))
  have h5 := (norm_le_pi_norm (conjugationForm d.isFrame u g x) j).trans_lt
    (hR _ ((le_max_left _ _).trans hRx.le) x rfl)
  rw [Real.norm_eq_abs] at h5
  linarith [norm_frameDeriv_le_of_conjugating
    (contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero) hg hg1 hgc
    (dotProduct_direction_self d.isFrame u (hu.ne_zero x)) j, hD u hdu, hD v hdv,
    abs_nonneg (conjugationForm d.isFrame u g x j)]

end TorsionSide.TorusManifold.PreData

end SeibergWitten

end
