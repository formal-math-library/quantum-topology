/-
The two-forms of the zeros of a path where its field does not move.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence

/-!
# The two-form of the zeros for a field that does not move

The zeros of a solution for a moving field are described by a closed two-form, and so are those of a
solution for a unit field that does not move. Where the first field is a multiple of the second one
these forms agree.

## Main result

* `SeibergWitten.LargeField.IsSameOn.eq_of_isZeroForm`
-/

open EmbeddedContact Filter Manifold Set
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {v v' : Y → Fin 3 → ℝ} {U : Set Y} {r : ℝ}
  {z : ℝ → MonopoleFloer.Field Y}

/-- **The two-forms of the zeros agree** where the field is a unit field and does not move. -/
theorem IsSameOn.eq_of_isZeroForm [T2Space Y] [CompactSpace Y] (h : IsSameOn he he' u u' v v' U)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y ∈ U, v y ⬝ᵥ v y = 1)
    {w : ℝ → Y → Fin 3 → ℝ} (hw : ∀ t, ∀ y ∈ U, w t y = v y) (hr : 0 < r)
    {τ τ' : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : IsZeroForm he u (fun t => r • w t) z τ)
    (hτ' : IsWindingForm he' u' v' (MovingPath.scaledPath r z) τ') {p : ℝ × Y} (hp : p.2 ∈ U) :
    τ p = τ' p := by
  obtain ⟨Φ, W, hW, hΦ, x, hx, rfl, hs⟩ := exists_surjective_boxDeriv p
  obtain ⟨W', q, hW', hx', hWW, hq, hq1⟩ := exists_line_section_of_forall (he := he) (u := u)
    hdir hn hv ((contMDiff_snd.comp_contMDiffOn hΦ).continuousOn.isOpen_inter_preimage hW h.isOpen)
    (hΦ.mono inter_subset_left) (fun x hx => hv1 _ hx.2) ⟨hx, hp⟩
  have hΦ' := hΦ.mono (hWW.trans inter_subset_left)
  have hU (x : ℂ × ℂ) (hx : x ∈ W') : (Φ x).2 ∈ U := (hWW hx).2
  have h1 := hτ.scaledPath hr Φ q W' hW' hΦ' hq (fun x hx => by
    have h2 := hv1 _ (hU x hx)
    rw [hw _ _ (hU x hx), h2, Real.sqrt_one, one_smul]
    exact ⟨fun h3 => by simp [h3] at h2, hq1 x hx⟩) x hx'
  have h2 := hτ' Φ q W' hW' hΦ' hq (fun x hx => by
    rw [← h.field_eq _ (hU x hx), ← h.direction_eq _ (hU x hx)]
    exact hq1 x hx) x hx'
  have h3 : boxForm Φ τ x = boxForm Φ τ' x := by
    rw [h1, h2]
    refine windingForm_congr ?_ ?_ <;> filter_upwards [hW'.mem_nhds hx'] with x hx
    · have h4 := hU x hx
      rw [fieldCoordinate, hw _ _ h4, hv1 _ h4, Real.sqrt_one, Real.sqrt_one, Complex.ofReal_one,
        div_one, lineCoordinate, ← h.direction_eq _ h4, ← h.alphaPath_eq h4, alphaPath,
        MovingPath.spinorInner_alphaPart (hv1 _ h4) (hn _) (hq1 x hx).2]
    · exact h.lineConnection_eq _ q (hU x hx)
  refine ContinuousAlternatingMap.ext fun m => ?_
  choose m' hm' using fun i => hs (m i)
  rw [← funext hm']
  exact congrArg (fun T => T m') h3

end SeibergWitten.LargeField
