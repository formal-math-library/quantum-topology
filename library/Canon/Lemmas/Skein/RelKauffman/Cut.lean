/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.CutParam

/-!
# The cut of a gated family

The part of a gated family of bands inside the cylinder is a relative framed link: the bands
without window are its annuli, and the pieces of the other bands between two consecutive strips
are its rectangles.  A smooth family of gated families with the same window data gives an
isotopy of relative links.

## Main results

* `Skein.RelKauffmanCylinder.IsGated.exists_isRelLinkParam`: the cut, with its parametrisation.
* `Skein.RelKauffmanCylinder.IsGated.isRelLink`: the cut is a relative link.
* `Skein.RelKauffmanCylinder.relBandIsotopic_of_isGated_family`: families give isotopies.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- **The cut of a gated family is a relative link**, with its parametrisation: the
annuli are the bands of `Ψ` without window; the `j`-th rectangle is the lengthwise piece of the
band `iW j` from the parameter at which the band enters the cylinder through the strip `σ j`
(at the strip parameter `3/4` if the band runs along the strip, `1/4` if it runs against it) to
the next parameter at which it leaves the cylinder, with the width coordinate of `Ψ`.  Every
lengthwise piece of a band of `Ψ` which lies in the interior of the cylinder is a lengthwise
piece of an annulus or of a rectangle.

The parametrisation is `Skein.RelKauffmanCylinder.cutBands`, `Skein.RelKauffmanCylinder.cutArcs`.
By `sign`, `window` and the injectivity of the strips and of the bands, the middle parts of the
windows of one band occupy pairwise disjoint intervals of the parameter circle
(`Skein.RelKauffmanCylinder.IsGated.isGapFamily`); along the band the points where it enters
and leaves the cylinder alternate (`start`, `finish`, `outside` of the strips, `inner` of the
family), so the next exit after an entry exists (a minimum over the finitely many windows of
the band) and every exit follows an entry.  No flip of the width coordinate is needed: this is
what `cW l * eW l > 0` is for. -/
theorem IsGated.exists_isRelLinkParam (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) :
    ∃ (m' : ℕ) (b : Fin m' → ℝ × ℝ → E3) (a : Fin n → ℝ × ℝ → E3),
      IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a ∧ bandSet Ψ ∩ cyl = bandSet b ∪ arcSet a ∧
      (∀ i', ∃ i, (∀ l, iW l ≠ i) ∧ b i' = Ψ i) ∧
      (∀ i, (∀ l, iW l ≠ i) → ∃ i', b i' = Ψ i) ∧
      (∀ j, ∃ (c : ℝ) (j' : Fin n) (m : ℤ), 0 < c ∧ iW j' = iW j ∧
        tW j + cW j * (if 0 < cW j then 3 / 4 else 1 / 4) + c =
          tW j' + cW j' * (if 0 < cW j' then 1 / 4 else 3 / 4) + m ∧
        ∀ s t, a j (s, t) =
          Ψ (iW j) (tW j + cW j * (if 0 < cW j then 3 / 4 else 1 / 4) + c * s, t)) ∧
      ∀ (i : Fin k) (α β : ℝ), α ≤ β →
        (∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, Ψ i (s, t) ∈ interior cyl) →
        (∃ i', b i' = Ψ i) ∨ ∃ (j : Fin n) (t₀ c : ℝ), 0 < c ∧ ∀ s ∈ Icc α β,
          0 ≤ t₀ + c * s ∧ t₀ + c * s ≤ 1 ∧ ∀ t, a j (t₀ + c * s, t) = Ψ i (s, t) := by
  refine ⟨cutCard iW, cutBands iW Ψ, cutArcs iW tW cW Ψ, hg.isRelLinkParam_cut hσ,
    hg.inter_cyl_eq hσ, fun i' => ⟨cutIdx iW i', cutIdx_ne iW i', rfl⟩, fun i hi => ?_,
    fun j => ?_, fun i α β hαβ h => hg.exists_cutArcs_piece hσ i hαβ h⟩
  · obtain ⟨i', rfl⟩ := exists_cutIdx_eq hi
    exact ⟨i', rfl⟩
  · obtain ⟨j', m, hj', he⟩ := exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) j
    exact ⟨arcLen iW (entryAt tW cW) (exitAt tW cW) j, j', m,
      (hg.isGapFamily hσ).arcLen_pos j, hj', he, fun s t => rfl⟩

/-- The cut of a gated family is a relative link. -/
theorem IsGated.isRelLink (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) :
    Directed.IsRelLink 𝓘(ℝ, E3) cyl (stdPts θ w) (bandSet Ψ ∩ cyl) := by
  obtain ⟨m', b, a, h, he, -⟩ := hg.exists_isRelLinkParam hσ
  exact ⟨m', n, b, a, h, he⟩

/-- **A smooth family of gated families with the same window data gives an isotopy of
the cuts.**

The indices of the bands without window and the parameters at which the rectangles of the cut
begin and end depend on the window data only, so the same formulas parametrise the cut for
every `u`, smoothly in `u`. -/
theorem relBandIsotopic_of_isGated_family (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Φ : ℝ → Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2)
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, IsGated σ (Φ u) iW tW cW eW) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl (stdPts θ w) (bandSet (Φ 0) ∩ cyl)
      (bandSet (Φ 1) ∩ cyl) := by
  refine ⟨cutCard iW, n, fun u => cutBands iW (Φ u), fun u => cutArcs iW tW cW (Φ u),
    fun i => (hΦ (cutIdx iW i)).contMDiff, fun j => ?_,
    fun u hu => (hg u hu).isRelLinkParam_cut hσ,
    (hg 0 ⟨le_rfl, zero_le_one⟩).inter_cyl_eq hσ, (hg 1 ⟨zero_le_one, le_rfl⟩).inter_cyl_eq hσ⟩
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      (q.1, entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j * q.2.1, q.2.2) := by
    fun_prop
  exact ((hΦ (iW j)).comp hA).contMDiff.contMDiffOn

/-- The isotopy class of the cut of a gated family. -/
def IsGated.cutClass (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) : Directed.RelLinkClass 𝓘(ℝ, E3) cyl (stdPts θ w) :=
  Quot.mk _ ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩

/-- The cuts of the two ends of a smooth family of gated families with the same window data
have the same isotopy class. -/
theorem cutClass_eq_of_isGated_family (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Φ : ℝ → Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2)
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, IsGated σ (Φ u) iW tW cW eW) :
    (hg 0 ⟨le_rfl, zero_le_one⟩).cutClass hσ = (hg 1 ⟨zero_le_one, le_rfl⟩).cutClass hσ :=
  Quot.sound (Relation.EqvGen.rel _ _ (relBandIsotopic_of_isGated_family hσ hΦ hg))

/-- Two gated families which sweep out the same set have the same cut. -/
theorem IsGated.cutClass_congr (hσ : IsOuterStrips θ w σ) {k k' : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {Ψ' : Fin k' → ℝ × ℝ → E3} {iW' : Fin n → Fin k'}
    {tW' cW' eW' : Fin n → ℝ} (hg' : IsGated σ Ψ' iW' tW' cW' eW')
    (h : bandSet Ψ ∩ cyl = bandSet Ψ' ∩ cyl) : hg.cutClass hσ = hg'.cutClass hσ := by
  unfold IsGated.cutClass
  congr 1
  exact Subtype.ext h

end RelKauffmanCylinder

end Skein
