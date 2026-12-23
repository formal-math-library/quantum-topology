/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.NeedleBox

/-!
# A band pushed by a needle crosses the wall vertically

The needle of size `μ` at the point `(xa, y₀, h y₀)` of a wall chart pushes a finger of the plane
`x = xa` through the wall along the curve `z = h y`.  A thin band which runs in this plane along
the curve, as a vertical ribbon, is pushed to a band which crosses the wall at the two points
where the hill of the needle has the value `1 / 2`, and the hill has a nonzero slope there.

## Main results

* `Skein.KRel.IsWallChart.isVerticalCrossing_needle`: a band which crosses the wall vertically
  and transversally, and is a vertical ribbon along the curve of the needle where it comes near
  the box of the needle, is pushed by the needle to a band which crosses the wall vertically and
  transversally.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- Along a curve `s ↦ Ys (s + z)` with nonzero velocity, over a function `h` with nonzero
derivative, the first coordinate `(1 - 2 hill (2 (h y - zc) / μ)) xa` of the finger of the needle
has a nonzero derivative where it vanishes. -/
private theorem exists_hasDerivAt_finger {xa : ℝ} (hxa : xa ≠ 0) {h Ys : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hh' : ∀ y, deriv h y ≠ 0) (hYs : ContDiff ℝ ∞ Ys) {zc μ : ℝ}
    (hμ : 0 < μ) {s₀ z : ℝ} (hz : deriv Ys (s₀ + z) ≠ 0)
    (h0 : (1 - 2 * hill (2 * (h (Ys (s₀ + z)) - zc) / μ)) * xa = 0) :
    ∃ d : ℝ, d ≠ 0 ∧
      HasDerivAt (fun s => (1 - 2 * hill (2 * (h (Ys (s + z)) - zc) / μ)) * xa) d s₀ := by
  set κ : ℝ := 2 * (h (Ys (s₀ + z)) - zc) / μ with hκ
  have hhalf : hill κ = 1 / 2 := by
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact absurd h1 hxa
  have hsq : κ * κ = 1 / 2 := hill_eq_half_iff.1 hhalf
  have hκ0 : κ ≠ 0 := by
    rintro h1
    rw [h1] at hsq
    norm_num at hsq
  have hYd : HasDerivAt (fun s => Ys (s + z)) (deriv Ys (s₀ + z)) s₀ :=
    ((hYs.differentiable (by simp)).differentiableAt.hasDerivAt).comp_add_const s₀ z
  have hhd : HasDerivAt h (deriv h (Ys (s₀ + z))) (Ys (s₀ + z)) :=
    (hh.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s => h (Ys (s + z)))
      (deriv h (Ys (s₀ + z)) * deriv Ys (s₀ + z)) s₀ := hhd.comp s₀ hYd
  have h2 : HasDerivAt (fun s => 2 * (h (Ys (s + z)) - zc) / μ)
      (2 * (deriv h (Ys (s₀ + z)) * deriv Ys (s₀ + z)) / μ) s₀ :=
    ((h1.sub_const zc).const_mul 2).div_const μ
  have h3 : HasDerivAt (fun s => hill (2 * (h (Ys (s + z)) - zc) / μ))
      (-4 * κ * (2 * (deriv h (Ys (s₀ + z)) * deriv Ys (s₀ + z)) / μ)) s₀ :=
    HasDerivAt.comp (h₂ := hill) s₀ (hasDerivAt_hill_of_sq_eq_half hsq) h2
  refine ⟨-(2 * (-4 * κ * (2 * (deriv h (Ys (s₀ + z)) * deriv Ys (s₀ + z)) / μ))) * xa, ?_,
    ((h3.const_mul 2).const_sub 1).mul_const xa⟩
  have hd : deriv h (Ys (s₀ + z)) * deriv Ys (s₀ + z) ≠ 0 := mul_ne_zero (hh' _) hz
  have hμ0 : μ ≠ 0 := hμ.ne'
  refine mul_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) hκ0) (div_ne_zero (mul_ne_zero two_ne_zero hd) hμ0)))) hxa

/-- **A band pushed by a needle crosses the wall vertically.**  Let `Ξ` be the needle of
size `μ` at the point `(xa, y₀, h y₀)` of a wall chart, `N` a closed set containing the image of
the box of the needle, and `b` a band such that: where `b` meets the wall it crosses it
vertically and transversally; and if the transversal of `b` at the parameter of `p` meets `N`,
then near this parameter `b` is the vertical ribbon of half-width `w ≤ μ / 4` along the curve
`s ↦ (xa, Ys (s + z), h (Ys (s + z)))`, with `Ys' ≠ 0` there.  Then the band `Ξ ∘ b` crosses the
wall vertically and transversally at `p` if its point at `p` lies over the wall. -/
theorem IsWallChart.isVerticalCrossing_needle (hψ : IsWallChart o W e ψ) {xa : ℝ} (hxa : xa ≠ 0)
    {h χ Ys : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hh' : ∀ y, deriv h y ≠ 0) (hYs : ContDiff ℝ ∞ Ys)
    {y₀ μ w : ℝ} (hμ : 0 < μ) (hw : 0 < w) (hwμ : w ≤ μ / 4)
    (hχ1 : ∀ y, |h y - h y₀| < μ / 2 → χ y = 1) {Ξ : S × ℝ → S × ℝ}
    (hΞ : ∀ q, Ξ (ψ q) = ψ (xShear (needleProfile xa (fun y => 2 * (h y - h y₀) / μ) χ
      fun z => heightCut ((z - h y₀) / μ)) q))
    (hΞ' : ∀ x, x ∉ range ψ → Ξ x = x) {N : Set (S × ℝ)} (hN : IsClosed N)
    (hBox : ψ '' needleBox xa h (h y₀) μ ⊆ N) {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-1 : ℝ) 1) (hb : ContinuousAt (fun s => b (s, p.2)) p.1)
    (hvert : (b p).1 ∈ W → IsVerticalCrossing I W b p)
    (hflat : (∃ t ∈ Icc (-1 : ℝ) 1, b (p.1, t) ∈ N) → ∃ z : ℝ, deriv Ys (p.1 + z) ≠ 0 ∧
      ∀ᶠ s in 𝓝 p.1, ∀ t ∈ Icc (-1 : ℝ) 1,
        b (s, t) = ψ !₂[xa, Ys (s + z), h (Ys (s + z)) + w * t])
    (hΞW : (Ξ (b p)).1 ∈ W) : IsVerticalCrossing I W (fun q => Ξ (b q)) p := by
  by_cases hN' : ∃ t ∈ Icc (-1 : ℝ) 1, b (p.1, t) ∈ N
  · -- the band is a ribbon along the curve of the needle: the pushed band is a ribbon
    obtain ⟨z, hz, hev⟩ := hflat hN'
    have hrib : ∀ᶠ s in 𝓝 p.1, ∀ t ∈ Icc (-1 : ℝ) 1, Ξ (b (s, t)) =
        ψ !₂[(1 - 2 * hill (2 * (h (Ys (s + z)) - h y₀) / μ)) * xa, Ys (s + z),
          h (Ys (s + z)) + w * t] := by
      filter_upwards [hev] with s hs t ht
      rw [hs t ht]
      refine needle_ribbon hxa hμ hΞ (hχ1 _) ?_
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hw]
      have ht' : |t| ≤ 1 := abs_le.2 ht
      nlinarith
    have h0 : (1 - 2 * hill (2 * (h (Ys (p.1 + z)) - h y₀) / μ)) * xa = 0 := by
      have h1 := hrib.self_of_nhds p.2 hp
      rw [show ((p.1, p.2) : ℝ × ℝ) = p from rfl] at h1
      rw [h1, hψ.apply_eq] at hΞW
      simpa using (hψ.symm_mem_wall_iff _).1 hΞW
    obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_finger hxa hh hh' hYs hμ hz h0
    exact hψ.isVerticalCrossing_ribbon hp hw hrib hd hder
  · -- the needle fixes the transversal and the nearby points of the band
    have hfix : ∀ x, x ∉ N → Ξ x = x := fun x hx =>
      needle_of_notMem hxa hμ hΞ hΞ' fun hx' => hx (hBox hx')
    have hpN : b p ∉ N := fun hx => hN' ⟨p.2, hp, hx⟩
    have hbp : (b p).1 ∈ W := by
      rwa [hfix _ hpN] at hΞW
    refine (hvert hbp).congr hp (fun s hs => hfix _ fun hx => hN' ⟨s, hs, hx⟩) ?_
    have hopen : ∀ᶠ s in 𝓝 p.1, b (s, p.2) ∈ Nᶜ :=
      hb.eventually_mem (hN.isOpen_compl.mem_nhds hpN)
    filter_upwards [hopen] with s hs
    rw [hfix _ hs]

end Skein.KRel
