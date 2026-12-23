/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Wall.ThinIsotopy

/-!
# Thin bands of a family of germs of tangles form a wall isotopy

The thin bands `Skein.thinBand w` of a smooth family of germs of tangles with ends depend
smoothly on the time and on the point of the band together
(`Skein.KRel.contMDiff_thinBand_family`).  If at all times they are tangle params that cross the
wall over a curve `W` vertically and transversally, with distinct heights over each connected
component of `W`, the stated tangles of the two ends of the family are joined by an isotopy
through tangles transverse to the wall (`Skein.StatedTangle.IsWallIsotopic`).

## Main statements

* `Skein.KRel.isWallIsotopic_of_thinBand_family`: the general form, for a width depending on the
  time.
* `Skein.KRel.isWallIsotopic_thinBand`: a family of germs of tangles whose thin bands of one
  width are transverse to the wall is a wall isotopy of these bands.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n m : ℕ}

/-- A jointly smooth family of maps whose thin bands, of a width depending smoothly on the time,
are at all times of `[0, 1]` tangle params that cross the wall over `W` vertically and
transversally, with distinct heights over each connected component of `W`, is a wall isotopy
between the stated tangles swept out by the thin bands of its two ends, with the same states. -/
theorem isWallIsotopic_of_thinBand_family {W : Set S} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    {wd : ℝ → ℝ} (hwd : ContDiff ℝ ∞ wd)
    (hT : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleParam I (I.boundary S) (thinBand (wd u) (C u)) (thinBand (wd u) (A u)))
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand (wd u) (C u) i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand (wd u) (C u) i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand (wd u) (A u) j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand (wd u) (A u) j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand (wd u) (C u)) (thinBand (wd u) (A u)),
        ∀ q ∈ bandSystemSet (thinBand (wd u) (C u)) (thinBand (wd u) (A u)), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    (σ : Fin m → Bool → ℤˣ) {T T' : StatedSurfaceTangle I S}
    (h0 : T.1 = (bandSystemSet (thinBand (wd 0) (C 0)) (thinBand (wd 0) (A 0)),
      bandEnds (thinBand (wd 0) (A 0)) σ))
    (h1 : T'.1 = (bandSystemSet (thinBand (wd 1) (C 1)) (thinBand (wd 1) (A 1)),
      bandEnds (thinBand (wd 1) (A 1)) σ)) :
    StatedTangle.IsWallIsotopic W T T' :=
  ⟨n, m, fun u => thinBand (wd u) (C u), fun u => thinBand (wd u) (A u), σ,
    ⟨fun i => contMDiff_thinBand_family (hC i) hwd,
      fun j => contMDiffOn_thinBand_family (hA j) hwd⟩,
    fun u hu => ⟨hT u hu, hvert u hu⟩, h0, h1⟩

/-- **A family of germs of tangles transverse to the wall is a wall isotopy of its thin bands.**
If the thin bands of width `w` of a smooth family of germs of tangles are, at all times of
`[0, 1]`, tangle params that cross the wall over `W` vertically and transversally, with distinct
heights over each connected component of `W`, the stated tangles they sweep out at the times `0`
and `1`, with the same states, are joined by a wall isotopy. -/
theorem isWallIsotopic_thinBand {W : Set S} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hG : IsTangleGermFamily I (I.boundary S) C A) {w : ℝ}
    (hT : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleParam I (I.boundary S) (thinBand w (C u)) (thinBand w (A u)))
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w (C u) i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w (C u) i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand w (A u) j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w (A u) j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand w (C u)) (thinBand w (A u)),
        ∀ q ∈ bandSystemSet (thinBand w (C u)) (thinBand w (A u)), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    (σ : Fin m → Bool → ℤˣ) :
    StatedTangle.IsWallIsotopic W
      (StatedTangle.ofParam (hT 0 (left_mem_Icc.2 zero_le_one)) σ)
      (StatedTangle.ofParam (hT 1 (right_mem_Icc.2 zero_le_one)) σ) :=
  isWallIsotopic_of_thinBand_family (wd := fun _ => w) hG.contMDiff hG.contMDiffOn
    contDiff_const hT hvert σ rfl rfl

end Skein.KRel
