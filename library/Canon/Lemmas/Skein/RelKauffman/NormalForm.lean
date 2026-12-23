/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Closing
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.NormalForm
import Canon.Lemmas.Skein.RelKauffman.Cut
import Canon.Lemmas.Skein.RelKauffman.MidShear
import Canon.Lemmas.Skein.PieceGluing
import Canon.Lemmas.Skein.Kauffman.Tilt
import Canon.Lemmas.Diagram.OfLink

/-!
# Every relative link of the cylinder is the cut of a gated family in regular position

A relative framed link of the cylinder with the standard framed points is isotopic to a link
whose rectangles are radial collars near the lateral surface; such a link is closed up by the
outer strips to a gated family of bands; and a small shear about the plane at mid-height makes
the vertical projection of the cores regular.

## Main results

* `Skein.RelKauffmanCylinder.exists_isGated_of_collared`: closing up a collared link.
* `Skein.RelKauffmanCylinder.exists_isGated_regular_of_closed`: the shear.
* `Skein.RelKauffmanCylinder.exists_isGated_regular`: every relative link is isotopic to the cut
  of a gated family whose cores project regularly.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- The rectangles `a` of a relative link are *collared*: the first quarter of every rectangle
is the radial collar of a framed point, from the radius `1` to the radius `1/2`, the last
quarter is the radial collar of a framed point, from the radius `1/2` to the radius `1`, and
the middle half lies over the disc of radius `1/2`, at heights between `1/4` and `3/4`; so do
the annuli `b`. -/
def IsCollared {m' : ℕ} (θ : Fin (2 * n) → ℝ) (w : ℝ) (b : Fin m' → ℝ × ℝ → E3)
    (a : Fin n → ℝ × ℝ → E3) : Prop :=
  (∀ j, ∃ i i', (∀ s t, 0 ≤ s → s ≤ 1 / 4 → |t| ≤ 1 →
      a j (s, t) = collar (θ i) w (1 - 2 * s) (-t)) ∧
    ∀ s t, 3 / 4 ≤ s → s ≤ 1 → |t| ≤ 1 → a j (s, t) = collar (θ i') w (2 * s - 1) t) ∧
  (∀ j s t, 1 / 4 ≤ s → s ≤ 3 / 4 → |t| ≤ 1 →
    a j (s, t) 0 ^ 2 + a j (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |a j (s, t) 2 - 1 / 2| ≤ 1 / 4) ∧
  ∀ i s t, |t| ≤ 1 →
    b i (s, t) 0 ^ 2 + b i (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |b i (s, t) 2 - 1 / 2| ≤ 1 / 4

/-- **A relative link with `2n` framed points has `n` rectangles.**

The two ends of the rectangles are sent injectively to the framed points (two ends at one
framed point would be the same point of two rectangles, or of one rectangle at `s = 0` and at
`s = 1`), and every framed point is an end; the centres of the framed points are pairwise
different because their angles are separated (`IsStdAngles`). -/
theorem card_arcs_of_isRelLinkParam (hθ : IsStdAngles θ w) {k m : ℕ} {b : Fin k → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a) : m = n := by
  obtain ⟨-, -, -, -, hinj, -, -, hends, hall⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨zero_le_one, le_rfl⟩, h0⟩
  -- the framed points at the two ends of each rectangle
  have hend : ∀ j, ∃ i i', a j (0, 0) = stdPts θ w i 0 ∧ a j (1, 0) = stdPts θ w i' 0 := by
    intro j
    obtain ⟨i, i', hi⟩ := hends j
    refine ⟨i, i', ?_, (hi 0 h0).2⟩
    have h1 := (hi 0 h0).1
    rwa [neg_zero] at h1
  choose g₀ g₁ hg using hend
  have hpt : ∀ {i i' : Fin (2 * n)}, i = i' → stdPts θ w i 0 = stdPts θ w i' 0 := by
    rintro i _ rfl
    rfl
  -- the ends are sent injectively to the framed points
  have hginj : Function.Injective (Sum.elim g₀ g₁) := by
    rintro (j | j) (j' | j') hxy
    · have h1 : a j (0, 0) = a j' (0, 0) := by
        rw [(hg j).1, (hg j').1]
        exact hpt hxy
      rw [(hinj j j' _ h00 _ h00 h1).1]
    · have h1 : a j (0, 0) = a j' (1, 0) := by
        rw [(hg j).1, (hg j').2]
        exact hpt hxy
      exact absurd (Prod.ext_iff.1 (hinj j j' _ h00 _ h10 h1).2).1 zero_ne_one
    · have h1 : a j (1, 0) = a j' (0, 0) := by
        rw [(hg j).2, (hg j').1]
        exact hpt hxy
      exact absurd (Prod.ext_iff.1 (hinj j j' _ h10 _ h00 h1).2).1 one_ne_zero
    · have h1 : a j (1, 0) = a j' (1, 0) := by
        rw [(hg j).2, (hg j').2]
        exact hpt hxy
      rw [(hinj j j' _ h10 _ h10 h1).1]
  -- every framed point is an end
  have hgsurj : Function.Surjective (Sum.elim g₀ g₁) := by
    intro i
    obtain ⟨j, hj | hj⟩ := hall i
    · exact ⟨Sum.inl j, (hθ.eq_of_vertProj_collar_eq one_pos one_pos
        (congrArg vertProj ((hg j).1.symm.trans hj))).1⟩
    · exact ⟨Sum.inr j, (hθ.eq_of_vertProj_collar_eq one_pos one_pos
        (congrArg vertProj ((hg j).2.symm.trans hj))).1⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective _ ⟨hginj, hgsurj⟩)
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- Every relative framed link of the cylinder with the standard framed points has the isotopy
class of a link with `n` collared rectangles. -/
theorem exists_isCollared (hθ : IsStdAngles θ w) (L : Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w)) :
    ∃ (L' : Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w)) (m' : ℕ) (b : Fin m' → ℝ × ℝ → E3)
      (a : Fin n → ℝ × ℝ → E3),
      (Quot.mk _ L : Directed.RelLinkClass 𝓘(ℝ, E3) cyl (stdPts θ w)) = Quot.mk _ L' ∧
      IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a ∧ L'.1 = bandSet b ∪ arcSet a ∧
      IsCollared θ w b a := by
  obtain ⟨k, m, b, a, L₁, hba, h1, h2, hc1, hc2, hc3⟩ := exists_normal_form hθ L
  obtain rfl : m = n := card_arcs_of_isRelLinkParam hθ hba
  have hL₁ : Directed.IsRelLink 𝓘(ℝ, E3) cyl (stdPts θ w) L₁ := by
    obtain ⟨n', m'', bb, aa, -, -, hu, he, -⟩ := h2
    exact ⟨n', m'', bb 0, aa 0, hu 0 ⟨le_rfl, zero_le_one⟩, he⟩
  refine ⟨⟨bandSet b ∪ arcSet a, k, m, b, a, hba, rfl⟩, k, b, a, ?_, hba, rfl, hc1, hc2, hc3⟩
  exact (Quot.sound (Relation.EqvGen.rel _ _ h1) :
    (Quot.mk _ L : Directed.RelLinkClass 𝓘(ℝ, E3) cyl (stdPts θ w)) =
      Quot.mk _ ⟨L₁, hL₁⟩).trans (Quot.sound (Relation.EqvGen.rel _ _ h2))

/-- **Closing up a collared link.**  A relative link with collared rectangles is the cut
of a gated family of bands, in which the strips continue as exact radial collars down to the
radius `1/2` and everything else lies over the disc of radius `1/2`, at heights between `1/4`
and `3/4`.

This is `Skein.RelKauffmanCylinder.exists_isGated_of_collars`: the annuli and the outer strips,
each strip continued at both ends by the halves of the two rectangles that end at its framed
points, are glued along the closed chains that they form; the sign `cW l * eW l > 0` is the fact
that a strip run through backwards has its width coordinate reversed too. -/
theorem exists_isGated_of_collared (hσ : IsOuterStrips θ w σ) {m' : ℕ}
    {b : Fin m' → ℝ × ℝ → E3} {a : Fin n → ℝ × ℝ → E3}
    (hba : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a) (hcol : IsCollared θ w b a) :
    ∃ (k : ℕ) (Ψ : Fin k → ℝ × ℝ → E3) (iW : Fin n → Fin k) (tW cW eW : Fin n → ℝ),
      IsGated σ Ψ iW tW cW eW ∧ bandSet Ψ ∩ cyl = bandSet b ∪ arcSet a ∧
      (∀ l x t, -(1 / 4) ≤ x → x ≤ 5 / 4 → |t| ≤ 1 →
        Ψ (iW l) (tW l + cW l * x, eW l * t) = σ l (x, t)) ∧
      ∀ i s t, |t| ≤ 1 → ¬ InWindow iW tW cW (-(1 / 4)) (5 / 4) i s →
        Ψ i (s, t) 0 ^ 2 + Ψ i (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |Ψ i (s, t) 2 - 1 / 2| ≤ 1 / 4 := by
  exact exists_isGated_of_collars hσ hba hcol.1 hcol.2.1 hcol.2.2

/-- **The shear.**  A gated family whose strips continue as exact collars down to the
radius `1/2`, with everything else over the disc of radius `1/2` at heights between `1/4` and
`3/4`, has the isotopy class of the cut of a gated family, with the same window data, whose
cores project regularly.

The shears `p ↦ p - u (p₂ - 1/2) v` (`Skein.RelKauffmanCylinder.midShear`), `v` horizontal and
short, fix the plane at mid-height and so the strips and the collars, and keep the rest over the
disc of radius `5/8` and in the arena, so they are gated for all `u` in `[0, 1]`
(`Skein.RelKauffmanCylinder.IsGated.midShear`) and the class of the cut does not change
(`Skein.RelKauffmanCylinder.cutClass_eq_of_isGated_family`); some short `v` makes the projection
of the sheared cores regular (`Skein.RelKauffmanCylinder.exists_midShear_regular`). -/
theorem exists_isGated_regular_of_closed (hσ : IsOuterStrips θ w σ)
    {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW)
    (hcol : ∀ l x t, -(1 / 4) ≤ x → x ≤ 5 / 4 → |t| ≤ 1 →
      Ψ (iW l) (tW l + cW l * x, eW l * t) = σ l (x, t))
    (hin : ∀ i s t, |t| ≤ 1 → ¬ InWindow iW tW cW (-(1 / 4)) (5 / 4) i s →
      Ψ i (s, t) 0 ^ 2 + Ψ i (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |Ψ i (s, t) 2 - 1 / 2| ≤ 1 / 4) :
    ∃ (Ψ' : Fin k → ℝ × ℝ → E3) (hg' : IsGated σ Ψ' iW tW cW eW) (D : PlaneDiagram k),
      D.IsProjectionOf (coreLink Ψ' hg'.band) ∧ hg.cutClass hσ = hg'.cutClass hσ := by
  obtain ⟨v, hv2, hv0, hv1, hreg⟩ := exists_midShear_regular hg.band (δ := 1 / 8) (by norm_num)
  have hgu : ∀ u ∈ Icc (0 : ℝ) 1, IsGated σ (fun i q => midShear v u (Ψ i q)) iW tW cW eW :=
    fun u hu => hg.midShear hσ.planar hcol hin hv2 hv0.le hv1.le
      (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)
  have hsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => midShear v q.1 (Ψ i q.2) := fun i =>
    (contDiff_midShear v).comp (contDiff_fst.prodMk ((hg.band.1 i).contDiff.comp contDiff_snd))
  have hcl := cutClass_eq_of_isGated_family hσ (Φ := fun u i q => midShear v u (Ψ i q)) hsm hgu
  obtain ⟨D, hD⟩ := hreg (hgu 1 ⟨zero_le_one, le_rfl⟩).band
  refine ⟨_, hgu 1 ⟨zero_le_one, le_rfl⟩, D, hD, ?_⟩
  rw [← hcl]
  exact hg.cutClass_congr hσ _ (by simp only [midShear_zero])

/-- **Every relative link of the cylinder with the standard framed points has the isotopy class
of the cut of a gated family whose cores project regularly.** -/
theorem exists_isGated_regular (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (L : Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w)) :
    ∃ (k : ℕ) (Ψ : Fin k → ℝ × ℝ → E3) (iW : Fin n → Fin k) (tW cW eW : Fin n → ℝ)
      (hg : IsGated σ Ψ iW tW cW eW) (D : PlaneDiagram k),
      D.IsProjectionOf (coreLink Ψ hg.band) ∧
      (Quot.mk _ L : Directed.RelLinkClass 𝓘(ℝ, E3) cyl (stdPts θ w)) = hg.cutClass hσ := by
  obtain ⟨L', m', b, a, hLL', hba, hL', hcol⟩ := exists_isCollared hθ L
  obtain ⟨k, Ψ, iW, tW, cW, eW, hg, hcut, hc, hin⟩ := exists_isGated_of_collared hσ hba hcol
  obtain ⟨Ψ', hg', D, hD, hcl⟩ := exists_isGated_regular_of_closed hσ hg hc hin
  refine ⟨k, Ψ', iW, tW, cW, eW, hg', D, hD, ?_⟩
  rw [hLL', ← hcl]
  unfold IsGated.cutClass
  congr 1
  exact Subtype.ext (hL'.trans hcut.symm)

end RelKauffmanCylinder

end Skein
