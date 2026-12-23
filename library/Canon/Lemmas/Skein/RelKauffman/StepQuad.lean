/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Cut
import Canon.Lemmas.Skein.Kauffman.StandardQuadruple
import Canon.Lemmas.Skein.Projections

/-!
# The Kauffman quadruple of the cuts of four gated families

Four gated families of bands which coincide outside the box of an oriented coordinate ball in
the arena, and are there the standard crossing, the crossing with the other strand on top and
the two smoothings, have cuts which form a Kauffman quadruple of relative framed links of the
cylinder.

## Main results

* `Skein.RelKauffmanCylinder.isRelKauffmanQuadruple_of_isGated`: the quadruple.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 crossBox)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- A band `τ` of a standard picture which is, through `φ`, a lengthwise piece of a band of the
family `Ψ`, and whose image under `φ` lies in the interior of the cylinder, is a lengthwise piece
of an annulus `b i'` or of a rectangle `a j`, as soon as every lengthwise piece of a band of `Ψ`
in the interior of the cylinder is a lengthwise piece of an annulus or of a rectangle. -/
theorem isCrossStrip_or_isArcCrossStrip_of_cover {k m' m : ℕ} {Ψ : Fin k → ℝ × ℝ → E3}
    {b : Fin m' → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (hcov : ∀ (i : Fin k) (α β : ℝ), α ≤ β →
      (∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, Ψ i (s, t) ∈ interior cyl) →
      (∃ i', b i' = Ψ i) ∨ ∃ (j : Fin m) (t₀ c : ℝ), 0 < c ∧ ∀ s ∈ Icc α β,
        0 ≤ t₀ + c * s ∧ t₀ + c * s ≤ 1 ∧ ∀ t, a j (t₀ + c * s, t) = Ψ i (s, t))
    {φ : E3 → E3} {τ : ℝ × ℝ → E3}
    (hτ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, φ (τ (t, s)) ∈ interior cyl)
    (h : IsCrossStrip Ψ φ τ) : IsCrossStrip b φ τ ∨ IsArcCrossStrip a φ τ := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := h
  have hee : e * e = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 he with rfl | rfl <;> norm_num
  have key : ∀ s ∈ Icc (t₀ - 3 * |c|) (t₀ + 3 * |c|), ∀ t ∈ Icc (-1 : ℝ) 1,
      Ψ i (s, t) ∈ interior cyl := by
    intro s hs t ht
    have h1 : (s - t₀) / c ∈ Icc (-3 : ℝ) 3 := by
      refine abs_le.1 ?_
      rw [abs_div, div_le_iff₀ (abs_pos.2 hc), abs_le]
      constructor <;> linarith [hs.1, hs.2]
    have h2 : e * t ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_mul, he, one_mul]
      exact abs_le.2 ht
    have h3 := h _ h1 _ h2
    rw [mul_div_cancel₀ _ hc, ← mul_assoc, hee, one_mul, add_sub_cancel] at h3
    rw [h3]
    exact hτ _ h1 _ h2
  rcases hcov i _ _ (by linarith [abs_nonneg c]) key with ⟨i', hi'⟩ | ⟨j, t₁, c₁, hc₁, hj⟩
  · left
    exact ⟨i', t₀, c, e, hc, he, fun t ht s hs => by rw [hi']; exact h t ht s hs⟩
  · right
    refine ⟨j, t₁ + c₁ * t₀, c₁ * c, e, mul_ne_zero hc₁.ne' hc, he, fun t ht s hs => ?_⟩
    have hmem : t₀ + c * t ∈ Icc (t₀ - 3 * |c|) (t₀ + 3 * |c|) := by
      have h4 : |c * t| ≤ 3 * |c| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ht) (abs_nonneg c)
      rw [abs_le] at h4
      constructor <;> linarith [h4.1, h4.2]
    obtain ⟨h0, h1, h2⟩ := hj _ hmem
    have e1 : t₁ + c₁ * t₀ + c₁ * c * t = t₁ + c₁ * (t₀ + c * t) := by ring
    rw [e1]
    exact ⟨h0, h1, by rw [h2]; exact h t ht s hs⟩

/-- **The quadruple of the cuts.**  Let `Ψp`, `Ψm`, `Ψ0`, `Ψi` be gated families of
bands and `φ` an oriented coordinate ball of `ℝ³` whose standard ball is carried into the arena.
Let `Ψp` be the standard crossing in the standard ball of `φ`, its two bands being lengthwise
pieces of bands of `Ψp`; let `Ψm` sweep out `Ψp` with the box refilled by the crossing with the
other strand on top, the two bands of that crossing being lengthwise pieces of bands of `Ψm`;
and let `Ψ0`, `Ψi` sweep out `Ψp` with the box refilled by the `0`-smoothing and by the
`∞`-smoothing.  Then the cuts of the four families form a Kauffman quadruple of relative framed
links of the cylinder.

Route: as `Skein.KauffmanSphere.isKauffmanQuadruple_of_isStandardCrossing`
(`refill_inter_image_standardBall`, `refill_diff_image_standardBall`), intersected with the
cylinder, which contains the image of the standard ball.  The parametrisations of the cuts of
`Ψp` and `Ψm` are those of `Skein.RelKauffmanCylinder.IsGated.exists_isRelLinkParam`, whose
last clause turns a lengthwise piece of a band of the family inside the cylinder (here the
window of a strip of the crossing, which lies in the image of the standard ball) into a
lengthwise piece of an annulus or of a rectangle of the cut. -/
theorem isRelKauffmanQuadruple_of_isGated (hσ : IsOuterStrips θ w σ)
    {k k0 ki : ℕ} {Ψp Ψm : Fin k → ℝ × ℝ → E3} {Ψ0 : Fin k0 → ℝ × ℝ → E3}
    {Ψi : Fin ki → ℝ × ℝ → E3} {iW iWm : Fin n → Fin k} {tW cW eW tWm cWm eWm : Fin n → ℝ}
    {iW0 : Fin n → Fin k0} {tW0 cW0 eW0 : Fin n → ℝ} {iWi : Fin n → Fin ki}
    {tWi cWi eWi : Fin n → ℝ} (hp : IsGated σ Ψp iW tW cW eW)
    (hm : IsGated σ Ψm iWm tWm cWm eWm) (h0 : IsGated σ Ψ0 iW0 tW0 cW0 eW0)
    (hi : IsGated σ Ψi iWi tWi cWi eWi) {φ : E3 → E3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hball : φ '' standardBall ⊆ arena)
    (hpo : IsCrossStrip Ψp φ overStrip) (hpu : IsCrossStrip Ψp φ underStrip)
    (hmo : IsCrossStrip Ψm φ oppositeOverStrip) (hmu : IsCrossStrip Ψm φ oppositeUnderStrip)
    (hP : bandSet Ψp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hM : bandSet Ψm = (bandSet Ψp \ φ '' crossBox) ∪ φ '' (oppositeCrossingTangle ∩ crossBox))
    (h0' : bandSet Ψ0 = (bandSet Ψp \ φ '' crossBox) ∪ φ '' (zeroSmoothing ∩ crossBox))
    (hi' : bandSet Ψi = (bandSet Ψp \ φ '' crossBox) ∪ φ '' (inftySmoothing ∩ crossBox)) :
    Directed.IsRelKauffmanQuadruple (Manifold.Orientation.euclidean 3) cyl (stdPts θ w)
      (bandSet Ψp ∩ cyl) (bandSet Ψm ∩ cyl) (bandSet Ψ0 ∩ cyl) (bandSet Ψi ∩ cyl) := by
  have hsub : φ '' standardBall ⊆ interior cyl := hball.trans arena_subset_interior_cyl
  have hsub' : φ '' standardBall ⊆ cyl := hsub.trans interior_subset
  have hcyl : ∀ S : Set E3, (S ∩ cyl) ∩ φ '' standardBall = S ∩ φ '' standardBall := fun S => by
    rw [inter_assoc, inter_eq_right.2 hsub']
  have hdiff : ∀ S T : Set E3, S \ φ '' standardBall = T \ φ '' standardBall →
      (S ∩ cyl) \ φ '' standardBall = (T ∩ cyl) \ φ '' standardBall := fun S T hST => by
    rw [inter_comm S, inter_comm T, inter_sdiff_assoc, inter_sdiff_assoc, hST]
  obtain ⟨mp, bp, ap, hparp, hLp, -, -, -, hcovp⟩ := hp.exists_isRelLinkParam hσ
  obtain ⟨mm, bm, am, hparm, hLm, -, -, -, hcovm⟩ := hm.exists_isRelLinkParam hσ
  refine ⟨h0.isRelLink hσ, hi.isRelLink hσ, φ, hφ, hsub,
    ⟨mp, n, bp, ap, hparp, hLp, ?_, ?_⟩, ⟨mm, n, bm, am, hparm, hLm, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCrossStrip_or_isArcCrossStrip_of_cover hcovp (fun t ht s hs =>
      hsub (mem_image_of_mem _ (overStrip_mem_standardBall ⟨ht, hs⟩))) hpo
  · exact isCrossStrip_or_isArcCrossStrip_of_cover hcovp (fun t ht s hs =>
      hsub (mem_image_of_mem _ (underStrip_mem_standardBall ⟨ht, hs⟩))) hpu
  · exact isCrossStrip_or_isArcCrossStrip_of_cover hcovm (fun t ht s hs =>
      hsub (mem_image_of_mem _ (oppositeOverStrip_mem_standardBall ht hs))) hmo
  · exact isCrossStrip_or_isArcCrossStrip_of_cover hcovm (fun t ht s hs =>
      hsub (mem_image_of_mem _ (oppositeUnderStrip_mem_standardBall ht hs))) hmu
  · rw [hcyl, hP]
  · rw [hcyl, hM]
    exact KauffmanSphere.refill_inter_image_standardBall hφ.2.2 hP
      fun _ => KauffmanSphere.mem_oppositeCrossingTangle_iff_of_notMem_crossBox
  · rw [hcyl, h0']
    exact KauffmanSphere.refill_inter_image_standardBall hφ.2.2 hP
      fun _ => KauffmanSphere.mem_zeroSmoothing_iff_of_notMem_crossBox
  · rw [hcyl, hi']
    exact KauffmanSphere.refill_inter_image_standardBall hφ.2.2 hP
      fun _ => KauffmanSphere.mem_inftySmoothing_iff_of_notMem_crossBox
  · exact hdiff _ _ (by rw [hM, KauffmanSphere.refill_diff_image_standardBall])
  · exact hdiff _ _ (by rw [h0', KauffmanSphere.refill_diff_image_standardBall])
  · exact hdiff _ _ (by rw [hi', KauffmanSphere.refill_diff_image_standardBall])

end RelKauffmanCylinder

end Skein
