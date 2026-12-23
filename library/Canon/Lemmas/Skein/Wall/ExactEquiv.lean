/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExactIsotopy
import Canon.Lemmas.Skein.Wall.ThinWidth

/-!
# Families of germs exactly vertical at the wall: equivalence of the two ends

A family of germs of tangles whose cores are in good position with respect to the wall at all
times and which is exactly vertical at the wall, up to one width, at all times has thin bands
which, for every small width, are at all times tangles crossing the wall vertically and
transversally with distinct heights
(`Skein.KRel.IsTangleGermFamily.exists_pos_forall_isVerticalCrossing`).  So the thin bands of
its two ends are joined by a wall isotopy, and the two ends are related by
`Skein.KRel.ThinWallEquiv`.

## Main result

* `Skein.KRel.IsTangleGermFamily.thinWallEquiv`: the two ends of such a family have equivalent
  thin bands of all small widths.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **The two ends of a family exactly vertical at the wall.**  Let `C u`, `A u` be a family of
germs of tangles whose cores are in good position with respect to the wall at all times of
`[0, 1]`, and which is exactly vertical at the wall up to one width `τ` at all these times.
Then the thin bands of its two ends, of every small width and with the same states at the ends,
are equivalent under the moves of the wall presentation: they are joined by a wall isotopy. -/
theorem IsTangleGermFamily.thinWallEquiv [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u))
    {τ : ℝ} (hτ : 0 < τ) (hex : ∀ u ∈ Icc (0 : ℝ) 1, IsExactAtWall W (C u) (A u) τ) :
    ThinWallEquiv o W (C 0) (C 1) (A 0) (A 1) := by
  obtain ⟨w₀, hw₀, h⟩ := hG.exists_pos_forall_isVerticalCrossing hE o hW hgood hτ hex
  refine ⟨w₀, hw₀, fun w hw hww σ T T' hT hT' => ?_⟩
  exact wallEquiv_of_isWallIsotopic o (isWallIsotopic_of_thinBand_family (wd := fun _ => w)
    hG.contMDiff hG.contMDiffOn contDiff_const (fun u hu => (h w hw hww u hu).1)
    (fun u hu => (h w hw hww u hu).2) σ hT hT')

end Skein.KRel
