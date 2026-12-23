/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Realisation

/-!
# The two ends of a family in good position at all times

Let `(C, A)` be a family of germs of tangles whose cores are in good position with respect to a
wall curve `W` at all times: no event of the wall chain theorem happens.  If the bands are
vertical at the wall, to first order, at all times, the family can be made exactly vertical at
the wall and its thin bands are a wall isotopy between vertical realisations of its two ends.
In general the family is cut into pieces each of which can be straightened at the wall; the
realisations of the ends of consecutive pieces are compared by the uniqueness of vertical
realisations up to the moves of the wall presentation.

## Main results

* `Skein.KRel.IsTangleGermFamily.exists_isWallIsotopic`: the two ends of a family in good
  position and vertical at the wall at all times have vertical realisations joined by a wall
  isotopy.
* `Skein.KRel.IsTangleGermFamily.exists_wallEquiv_of_forall_isCoreGood_of`: the two ends of a
  family in good position at all times have vertical realisations which are equivalent under
  the moves of the wall presentation, given that two vertical realisations of one germ are.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- **A family in good position which is vertical at the wall is a wall isotopy.**  The two
ends of a family of germs of tangles whose cores are in good position with respect to a wall
curve at all times, and whose bands are vertical at the wall, to first order, at all times, have
vertical realisations, with any given states, which are joined by a wall isotopy. -/
theorem IsTangleGermFamily.exists_isWallIsotopic [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u))
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) (σ : Fin m → Bool → ℤˣ) :
    ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
      IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ StatedTangle.IsWallIsotopic W T T' :=
  IsTangleGermFamily.exists_isWallIsotopic_of o
    (fun hG _ hF hgood hvert => exists_thinBand_isVerticalCrossing hE o hW hG hF hgood hvert)
    hG hgood hv σ

/-- **The two ends of a family in good position at all times.**  The two ends of a family of
germs of tangles whose cores are in good position with respect to a wall curve at all times
have vertical realisations, with given states, which are equivalent under the moves of the wall
presentation.

The hypothesis `huniq` is the fact which the proof uses at the junctions of the pieces into
which the family is cut: two vertical realisations of one germ, with these states, are
equivalent under the moves of the wall presentation. -/
theorem IsTangleGermFamily.exists_wallEquiv_of_forall_isCoreGood_of [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W) {σ : Fin m → Bool → ℤˣ}
    (huniq : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
      {T T' : StatedSurfaceTangle I S}, IsVerticalRealisation I W c a σ T →
      IsVerticalRealisation I W c a σ T' → WallEquiv o W T T')
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u)) :
    ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
      IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ WallEquiv o W T T' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the two ends have vertical realisations
  obtain ⟨T, hT⟩ := exists_isVerticalRealisation hE o hW (hG.isTangleGerm h0) (hgood 0 h0) σ
  obtain ⟨T', hT'⟩ := exists_isVerticalRealisation hE o hW (hG.isTangleGerm h1) (hgood 1 h1) σ
  -- the family is the chain of its pieces, which can be straightened at the wall
  have hstep : IsWallStep o W (I.boundary S) C A := isWallStep_of_forall_isCoreGood hG hgood
  have hchain := hstep.isChain_piece_isVerticalAtWall_of_near fun _ hu₀ =>
    exists_isVerticalAtWall_near o hW.isClosed hG hu₀ (hstep.finite_wallParams hE o hW hu₀)
      (hstep.exists_isWallChart_deriv_ne_zero hE o hW hu₀)
  refine ⟨T, T', hT, hT', hchain.rel_of_realisations
    (V := fun c a T => IsVerticalRealisation I W c a σ T) (r := WallEquiv o W)
    (fun _ _ _ => WallEquiv.trans) (fun _ _ _ _ h h' => huniq h h') (fun K L h => ?_) hT hT'⟩
  obtain ⟨⟨a, b, ha, hab, hb, rfl, rfl⟩, -, K', L', hstep', hsame, hv, -, hF0, hF1⟩ := h
  -- the straightening of a piece is in good position at all times: a wall isotopy
  have hgood' : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K' u) (L' u) := fun u hu =>
    have hmem := Icc_subset_Icc ha hb (add_mul_sub_mem_Icc hab hu)
    (hgood _ hmem).of_sameCores_on (hG.isTangleGerm hmem) (hsame u hu)
  obtain ⟨T₁, T₂, hT₁, hT₂, hiso⟩ := hstep'.1.exists_isWallIsotopic hE o hW hgood' hv σ
  exact ⟨T₁, T₂, hT₁.of_framingHomotopic hF0, hT₂.of_framingHomotopic hF1,
    wallEquiv_of_isWallIsotopic o hiso⟩

end Skein.KRel
