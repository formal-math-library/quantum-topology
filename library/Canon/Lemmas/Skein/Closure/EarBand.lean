/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.StatedStack
import Canon.Lemmas.Skein.Closure.Chord
import Canon.Lemmas.Skein.TangleEnds

/-!
# The bands of a triangle of a fan

A triangle of a fan with `N` strands carries the strands `N - 1, N - 2, …, j`, the lowest one
first.  Every strand enters the triangle at a point of the side `2` and runs on a straight chord:
the strand `j` leaves the fan in this triangle, through the middle of the side `1`, and rises
from its height to a common top height; the other strands run on at their constant heights to
the middle of the side `0`.  The chords may cross and the entry points may coincide, but the
heights keep the vertical bands over the chords in disjoint slabs, so the bands form a boundary
tangle of the thickened model triangle, and its class in the stated skein algebra is the word
of the corner generators of the strands.

## Main definitions

* `Skein.sideMid₀`, `Skein.sideMid₁`: the middle points of the sides `0` and `1` of the triangle
  of barycentric coordinates.
* `Skein.earArc Bp j k`: the chord of the strand `N - 1 - k` in the triangle `j` of a fan.
* `Skein.earHeight g H j k`: the height of this strand.

## Main statements

* `Skein.isTangleParam_earBand`: the bands of a triangle of a fan form a boundary tangle.
* `Skein.verticalBand_earArc_false`, `Skein.verticalBand_earArc_true_of_eq`,
  `Skein.verticalBand_earArc_true_of_ne`: the middle points of the ends of the bands.
* `Skein.mk_ofParam_earBand`: the class of the bands is the word of the corner generators.
* `Skein.earArc_zero_mem_edgeSet`, `Skein.earArc_one_mem_edgeSet`: the sides of the triangle
  which carry the ends of the bands.
-/

open scoped Manifold ContDiff
open Set Surface

universe u

noncomputable section

namespace Skein

/-- The middle point of the side `0` of the triangle of barycentric coordinates. -/
def sideMid₀ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- The middle point of the side `1` of the triangle of barycentric coordinates. -/
def sideMid₁ : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]

/-- The middle of the side `0` is a point of the ideal triangle. -/
theorem sideMid₀_mem : sideMid₀ ∈ idealTriangle := by
  refine mem_idealTriangle_iff.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp [sideMid₀]
  · simp [sideMid₀]
    norm_num
  · fin_cases i <;> simp [sideMid₀]

/-- The middle of the side `1` is a point of the ideal triangle. -/
theorem sideMid₁_mem : sideMid₁ ∈ idealTriangle := by
  refine mem_idealTriangle_iff.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp [sideMid₁]
  · simp [sideMid₁]
    norm_num
  · fin_cases i <;> simp [sideMid₁]

variable {N : ℕ}

/-- The arc of the strand `N - 1 - k` in the triangle `j` of a fan with `N` strands: the chord
from the base point `Bp` of the strand on the side `2` to the middle of the side `1`, if the
strand is the strand `j`, which leaves the fan in this triangle, and to the middle of the side
`0` otherwise. -/
def earArc (Bp : Fin N → Fin 3 → ℝ) (j : ℕ) (k : Fin (N - j)) : ℝ → ModelTriangle.{u} :=
  ModelTriangle.chordArc (Bp ⟨N - 1 - k, by omega⟩)
    (if N - 1 - (k : ℕ) = j then sideMid₁ else sideMid₀)

/-- The height of the strand `N - 1 - k` in the triangle `j` of a fan: the constant height `g`
of the strand, except for the strand `j`, which rises from its height to the height `H`. -/
def earHeight (g : Fin N → ℝ) (H : ℝ) (j : ℕ) (k : Fin (N - j)) (τ : ℝ) : ℝ :=
  if N - 1 - (k : ℕ) = j then (1 - τ) * g ⟨N - 1 - k, by omega⟩ + τ * H
  else g ⟨N - 1 - k, by omega⟩

variable {Bp : Fin N → Fin 3 → ℝ} {g : Fin N → ℝ} {H r : ℝ}

/-- The side of the triangle on which the strand `N - 1 - k` leaves the triangle `j` of a fan:
the side `1` for the strand `j` and the side `0` for the others. -/
theorem earArc_eq (Bp : Fin N → Fin 3 → ℝ) (j : ℕ) (k : Fin (N - j)) :
    ∃ (b : Fin 3) (B : Fin 3 → ℝ), (2 : Fin 3) ≠ b ∧ B ∈ idealTriangle ∧ B (b + 2) = 0 ∧
      b = (if N - 1 - (k : ℕ) = j then 1 else 0) ∧
      earArc.{u} Bp j k = ModelTriangle.chordArc (Bp ⟨N - 1 - k, by omega⟩) B := by
  by_cases hk : N - 1 - (k : ℕ) = j
  · exact ⟨1, sideMid₁, by decide, sideMid₁_mem, by simp [sideMid₁], by rw [if_pos hk],
      by rw [earArc, if_pos hk]⟩
  · exact ⟨0, sideMid₀, by decide, sideMid₀_mem, by simp [sideMid₀], by rw [if_neg hk],
      by rw [earArc, if_neg hk]⟩

/-- The height of a strand of a triangle of a fan is a smooth function. -/
theorem contDiff_earHeight (g : Fin N → ℝ) (H : ℝ) (j : ℕ) (k : Fin (N - j)) :
    ContDiff ℝ ∞ (earHeight g H j k) := by
  unfold earHeight
  split_ifs
  · fun_prop
  · exact contDiff_const

/-- The strands of a triangle of a fan lie in disjoint slabs: a strand listed earlier is lower,
by more than the width of the bands, than a strand listed later. -/
theorem earHeight_add_lt (hg : ∀ i i' : Fin N, i < i' → g i' + 2 * r < g i) (hH : ∀ i, g i ≤ H)
    (j : ℕ) {k k' : Fin (N - j)} (hkk' : k < k') {τ τ' : ℝ} (hτ' : τ' ∈ Icc (0 : ℝ) 1) :
    earHeight g H j k τ + r < earHeight g H j k' τ' - r := by
  have hlt : (k : ℕ) < k' := hkk'
  have hk' := k'.2
  have hne : N - 1 - (k : ℕ) ≠ j := by omega
  have h1 := hg ⟨N - 1 - k', by omega⟩ ⟨N - 1 - k, by omega⟩ (Fin.mk_lt_mk.2 (by omega))
  have h2 : g ⟨N - 1 - k', by omega⟩ ≤ earHeight g H j k' τ' := by
    unfold earHeight
    split_ifs
    · nlinarith [hH ⟨N - 1 - k', by omega⟩, hτ'.1, hτ'.2]
    · exact le_rfl
  rw [earHeight, if_neg hne]
  linarith

/-- **The bands of a triangle of a fan form a boundary tangle.** -/
theorem isTangleParam_earBand (hBp : ∀ i, Bp i ∈ idealTriangle) (hBp0 : ∀ i, Bp i 1 = 0)
    (hr : 0 < r) (hg : ∀ i i' : Fin N, i < i' → g i' + 2 * r < g i) (hH : ∀ i, g i ≤ H)
    (j : ℕ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u}) (fun i : Fin 0 => i.elim0)
      fun k : Fin (N - j) => verticalBand (earArc.{u} Bp j k) (earHeight g H j k) r := by
  have := ModelTriangle.triangulation.{u}.t2Space
  have hs : Function.Injective (ModelTriangle.triangulation.{u}.side ()) :=
    IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u}
  refine isTangleParam_verticalBand_of_slab hr (fun k => ?_) (fun k t ht => ?_)
    (fun k => (contDiff_earHeight g H j k).contDiffOn) (fun k => ?_) (fun k t ht => ?_)
    (fun k => ?_) fun k k' hkk' τ _ τ' hτ' => earHeight_add_lt hg hH j hkk' hτ'
  · obtain ⟨b, B, hb, hB, hB0, -, e⟩ := earArc_eq.{u} Bp j k
    rw [e]
    exact ModelTriangle.contMDiffOn_chordArc hb (hBp _) hB (hBp0 _) hB0
  · obtain ⟨b, B, hb, hB, hB0, -, e⟩ := earArc_eq.{u} Bp j k
    rw [e]
    exact ModelTriangle.mfderivWithin_chordArc_ne_zero hb (hBp _) hB (hBp0 _) hB0 ht
  · obtain ⟨b, B, hb, hB, hB0, -, e⟩ := earArc_eq.{u} Bp j k
    rw [e]
    exact ModelTriangle.injOn_chordArc hb (hBp _) hB (hBp0 _) hB0
  · obtain ⟨b, B, hb, hB, hB0, -, e⟩ := earArc_eq.{u} Bp j k
    rw [e]
    exact ModelTriangle.chordArc_mem_boundary_iff hb (hBp _) hB (hBp0 _) hB0 ht
  · obtain ⟨b, B, hb, hB, hB0, -, e⟩ := earArc_eq.{u} Bp j k
    rw [e]
    exact IdealTriangulation.connectedComponentIn_boundary_ne ModelTriangle.triangulation.{u} ()
      hs hb (ModelTriangle.chordArc_zero_mem_edgeSet (hBp _) (hBp0 _))
      (ModelTriangle.chordArc_one_mem_edgeSet hB hB0)

/-- The middle point of the first end of a band of a triangle of a fan: the base point of the
strand, at the height of the strand. -/
theorem verticalBand_earArc_false (hBp : ∀ i, Bp i ∈ idealTriangle) (j : ℕ) (k : Fin (N - j)) :
    verticalBand (earArc.{u} Bp j k) (earHeight g H j k) r (endParam false, 0) =
      (IdealRealization.mk modelTriangleSide PUnit.unit
        ⟨Bp ⟨N - 1 - k, by omega⟩, hBp _⟩, g ⟨N - 1 - k, by omega⟩) := by
  have h0 : endParam false = 0 := rfl
  rw [verticalBand_apply, h0]
  refine Prod.ext ?_ ?_
  · exact ModelTriangle.chordArc_zero (hBp _)
  · change earHeight g H j k 0 + r * 0 = g ⟨N - 1 - k, by omega⟩
    unfold earHeight
    split_ifs <;> ring

/-- The middle point of the second end of the band of the strand which leaves the fan: the
middle of the side `1`, at the height `H`. -/
theorem verticalBand_earArc_true_of_eq (j : ℕ) (k : Fin (N - j)) (hk : N - 1 - (k : ℕ) = j) :
    verticalBand (earArc.{u} Bp j k) (earHeight g H j k) r (endParam true, 0) =
      (IdealRealization.mk modelTriangleSide PUnit.unit ⟨sideMid₁, sideMid₁_mem⟩, H) := by
  have h1 : endParam true = 1 := rfl
  rw [verticalBand_apply, h1]
  refine Prod.ext ?_ ?_
  · change earArc.{u} Bp j k 1 = _
    rw [earArc, if_pos hk]
    exact ModelTriangle.chordArc_one sideMid₁_mem
  · change earHeight g H j k 1 + r * 0 = H
    rw [earHeight, if_pos hk]
    ring

/-- The middle point of the second end of the band of a strand which runs on: the middle of the
side `0`, at the height of the strand. -/
theorem verticalBand_earArc_true_of_ne (j : ℕ) (k : Fin (N - j)) (hk : N - 1 - (k : ℕ) ≠ j) :
    verticalBand (earArc.{u} Bp j k) (earHeight g H j k) r (endParam true, 0) =
      (IdealRealization.mk modelTriangleSide PUnit.unit ⟨sideMid₀, sideMid₀_mem⟩,
        g ⟨N - 1 - k, by omega⟩) := by
  have h1 : endParam true = 1 := rfl
  rw [verticalBand_apply, h1]
  refine Prod.ext ?_ ?_
  · change earArc.{u} Bp j k 1 = _
    rw [earArc, if_neg hk]
    exact ModelTriangle.chordArc_one sideMid₀_mem
  · change earHeight g H j k 1 + r * 0 = g ⟨N - 1 - k, by omega⟩
    rw [earHeight, if_neg hk]
    ring

/-- The band of a strand starts on the side `2` of the triangle. -/
theorem earArc_zero_mem_edgeSet (hBp : ∀ i, Bp i ∈ idealTriangle) (hBp0 : ∀ i, Bp i 1 = 0)
    (j : ℕ) (k : Fin (N - j)) :
    earArc.{u} Bp j k 0 ∈ ModelTriangle.triangulation.{u}.edgeSet 2 :=
  ModelTriangle.chordArc_zero_mem_edgeSet (a := 2) (hBp _) (hBp0 _)

/-- The band of a strand ends on the side `1` of the triangle if the strand leaves the fan, and
on the side `0` otherwise. -/
theorem earArc_one_mem_edgeSet (j : ℕ) (k : Fin (N - j)) :
    earArc.{u} Bp j k 1 ∈
      ModelTriangle.triangulation.{u}.edgeSet (if N - 1 - (k : ℕ) = j then 1 else 0) := by
  obtain ⟨b, B, -, hB, hB0, hb, e⟩ := earArc_eq.{u} Bp j k
  rw [e, ← hb]
  exact ModelTriangle.chordArc_one_mem_edgeSet hB hB0

/-- **The class of the bands of a triangle of a fan**, with any states, is the word of the
corner generators of its strands, the top one first. -/
theorem mk_ofParam_earBand {R : Type*} [CommRing R] (r₀ : Rˣ)
    {ψ : TriangleAlgebra R r₀ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R r₀}
    (hψ : IsCornerArcPresentation r₀ ψ) (hBp : ∀ i, Bp i ∈ idealTriangle)
    (hBp0 : ∀ i, Bp i 1 = 0) (hr : 0 < r) (hg : ∀ i i' : Fin N, i < i' → g i' + 2 * r < g i)
    (hH : ∀ i, g i ≤ H) (j : ℕ)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u}) (fun i : Fin 0 => i.elim0)
      fun k : Fin (N - j) => verticalBand (earArc.{u} Bp j k) (earHeight g H j k) r)
    (σ : Fin (N - j) → Bool → ℤˣ) :
    StatedSkein.mk ModelTriangle.orientation.{u} R r₀ (StatedTangle.ofParam h σ) =
      ψ (TriangleAlgebra.wordProd R r₀ (List.ofFn fun k : Fin (N - j) =>
        arcGen 2 (if N - 1 - (k : ℕ) = j then 1 else 0) (σ k false) (σ k true)).reverse) := by
  refine mk_ofParam_verticalBand_eq_wordProd_of_slab r₀ hψ hr (fun k => ?_) (fun k t ht => ?_)
    (fun k => (contDiff_earHeight g H j k).contDiffOn) (fun k => ?_) h σ
    (a := fun _ => 2) (b := fun k => if N - 1 - (k : ℕ) = j then 1 else 0) (fun k => ?_)
    (fun k => earArc_zero_mem_edgeSet hBp hBp0 j k) (fun k => earArc_one_mem_edgeSet j k)
    fun k k' hkk' τ _ τ' hτ' => earHeight_add_lt hg hH j hkk' hτ'
  · obtain ⟨b, B, hb, hB, hB0, -, e⟩ := earArc_eq.{u} Bp j k
    rw [e]
    exact ModelTriangle.contMDiffOn_chordArc hb (hBp _) hB (hBp0 _) hB0
  · obtain ⟨b, B, hb, hB, hB0, -, e⟩ := earArc_eq.{u} Bp j k
    rw [e]
    exact ModelTriangle.mfderivWithin_chordArc_ne_zero hb (hBp _) hB (hBp0 _) hB0 ht
  · obtain ⟨b, B, hb, hB, hB0, -, e⟩ := earArc_eq.{u} Bp j k
    rw [e]
    exact ModelTriangle.injOn_chordArc hb (hBp _) hB (hBp0 _) hB0
  · split_ifs <;> decide

end Skein
