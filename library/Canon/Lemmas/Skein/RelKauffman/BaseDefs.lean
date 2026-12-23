/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Cut

/-!
# Layerings and the standard bands

The base of the induction on the crossings of a gated family uses a *layering* of its window
data: heights on the parameters of the bands which put the arcs between the windows into
pairwise disjoint slabs, each arc strictly monotone in its slab.  A gated family whose crossings
agree with a layering can be moved, through gated families, onto the *standard band* of each of
its arcs, which depends on the two framed points of the arc only, up to full twists.

## Main definitions

* `Skein.RelKauffmanCylinder.canonBand`: the standard band from a framed point to a larger one.
* `Skein.RelKauffmanCylinder.IsArc`: the arc of the cut after one window ends at another one.
* `Skein.RelKauffmanCylinder.IsLayering`: layerings of window data.
* `Skein.RelKauffmanCylinder.IsCanonCore`, `Skein.RelKauffmanCylinder.IsCanonForm`: gated
  families whose arcs have the standard cores, and the standard bands.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

/-! ### The standard band of an arc -/

/-- The thickness of the slabs of the layerings of `n` arcs. -/
def slabStep (n : ℕ) : ℝ := 1 / (32 * ((n : ℝ) + 1))

/-- The bottom of the slab of the arc whose smaller framed point is the `g`-th one. -/
def slabLevel (n g : ℕ) : ℝ := 1 / 2 + (3 * (g : ℝ) + 1) * slabStep n

/-- The height of the standard band at the coordinate `τ` along the arc, from `τ = -3/8` at the
smaller framed point to `τ = 11/8` at the larger one: the height `1/2` up to the radius `11/16`
at both ends, and the affine function `slabLevel n g + slabStep n * τ` for `τ` in
`[-1/32, 33/32]`. -/
def canonHeight (n g : ℕ) (τ : ℝ) : ℝ :=
  1 / 2 + (slabLevel n g - 1 / 2 + slabStep n * τ) *
    (Real.smoothTransition (32 * τ + 2) * Real.smoothTransition (32 * (1 - τ) + 2))

/-- The radius of the core of the standard band near its smaller framed point: `5/8 - τ` for
`τ ≤ 1/4`, and `0` for `τ ≥ 3/8`. -/
def radLow (τ : ℝ) : ℝ := (5 / 8 - τ) * (1 - Real.smoothTransition (8 * τ - 2))

/-- The cross-sections of the standard band are arcs of circles about the axis for `τ ≤ 1/16`
and `τ ≥ 15/16` (value `0`), and straight segments for `τ` in `[1/8, 7/8]` (value `1`). -/
def straighten (τ : ℝ) : ℝ :=
  Real.smoothTransition (16 * τ - 1) * Real.smoothTransition (16 * (1 - τ) - 1)

/-- **The standard band** from the framed point at the angle `θa` to the framed point at the
angle `θb`, of angular half-width `w` at its ends, in the slab of the `g`-th framed point of
`n` arcs, with the twist angle `γ`.  The first parameter `τ` runs along the band from `-3/8` to
`11/8`, the second one across it.

* For `τ ≤ 1/16` the band is the radial collar of the first framed point, at the radius
  `5/8 - τ`, lifted to the height `canonHeight n g τ`; for `τ ≥ 15/16` it is the radial collar
  of the second framed point, at the radius `τ - 3/8`.
* For `τ` in `[1/8, 7/8]` the cross-section is a horizontal straight segment of half-length
  `1/32`; its centre runs along the ray of the first framed point to the axis of the cylinder
  (`τ ≤ 3/8`), stays on the axis (`3/8 ≤ τ ≤ 5/8`), and runs along the ray of the second framed
  point (`τ ≥ 5/8`); its direction is the direction `-i e^{iθa}` turned by the angle `γ τ`.
* In between the arcs of circles are blended into the segments.

The height is strictly increasing for `τ` in `[-1/32, 33/32]`, so the cross-sections of that
part are pairwise disjoint whatever the twist angle is. -/
def canonBand (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) (p : ℝ × ℝ) : E3 :=
  !₂[radLow p.1 * ((1 - straighten p.1) * Real.cos (θa - w * p.2) +
        straighten p.1 * Real.cos θa) +
      radLow (1 - p.1) * ((1 - straighten p.1) * Real.cos (θb + w * p.2) +
        straighten p.1 * Real.cos θb) +
      p.2 * (1 / 32) * straighten p.1 * Real.sin (θa + γ p.1),
    radLow p.1 * ((1 - straighten p.1) * Real.sin (θa - w * p.2) +
        straighten p.1 * Real.sin θa) +
      radLow (1 - p.1) * ((1 - straighten p.1) * Real.sin (θb + w * p.2) +
        straighten p.1 * Real.sin θb) -
      p.2 * (1 / 32) * straighten p.1 * Real.cos (θa + γ p.1),
    canonHeight n g p.1]

/-- The standard twist angle with `k` full twists: `0` for `τ ≤ 3/8` and `θb - θa + π + 2πk`
for `τ ≥ 5/8`, so that the band arrives at the second framed point along its direction. -/
def canonTwist (θa θb : ℝ) (k : ℤ) (τ : ℝ) : ℝ :=
  (θb - θa + Real.pi + 2 * Real.pi * k) * Real.smoothTransition (4 * τ - 3 / 2)

/-- The function `γ` is a twist angle of the standard band from `θa` to `θb`: smooth, `0` for
`τ ≤ 3/8`, and for `τ ≥ 5/8` a constant that makes the band arrive at the second framed point
along its direction. -/
def IsTwistAngle (θa θb : ℝ) (γ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∀ τ, τ ≤ 3 / 8 → γ τ = 0) ∧
    ∃ k : ℤ, ∀ τ, 5 / 8 ≤ τ → γ τ = θb - θa + Real.pi + 2 * Real.pi * k

/-- The coordinate along the standard band at the distance `d` from the lateral surface, near
the smaller framed point (`lo`) or near the larger one. -/
def endCoord (lo : Prop) [Decidable lo] (d : ℝ) : ℝ := if lo then d - 3 / 8 else 11 / 8 - d

/-! ### The arcs of window data -/

variable {n k : ℕ}

/-- The arc of the cut which begins at the window `j` (where the band enters the cylinder) ends
at the window `j'`, up to the integer `m` of periods. -/
def IsArc (iW : Fin n → Fin k) (tW cW : Fin n → ℝ) (j j' : Fin n) (m : ℤ) : Prop :=
  iW j' = iW j ∧
    entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j = exitAt tW cW j' + m

/-- The parameter at which the arc after the window `j` leaves the extended window of `j`: the
core is then at the radius `5/8`. -/
def innerStart (tW cW : Fin n → ℝ) (j : Fin n) : ℝ := entryAt tW cW j + 3 / 8 * |cW j|

/-- The parameter at which the arc after the window `j`, which ends at the window `j'`, enters
the extended window of `j'`. -/
def innerEnd (iW : Fin n → Fin k) (tW cW : Fin n → ℝ) (j j' : Fin n) : ℝ :=
  entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - 3 / 8 * |cW j'|

/-- The smaller of the two framed points of the arc from the window `j` to the window `j'`. -/
def arcLo (cW : Fin n → ℝ) (j j' : Fin n) : Fin (2 * n) := min (entryGate cW j) (exitGate cW j')

/-- The larger of the two framed points of the arc from the window `j` to the window `j'`. -/
def arcHi (cW : Fin n → ℝ) (j j' : Fin n) : Fin (2 * n) := max (entryGate cW j) (exitGate cW j')

/-- The side of the standard band which the arc from the window `j` to the window `j'` runs
along: `1` if the arc begins at its smaller framed point, `-1` otherwise. -/
def arcSign (cW : Fin n → ℝ) (j j' : Fin n) : ℝ :=
  if entryGate cW j < exitGate cW j' then 1 else -1

/-! ### Layerings -/

/-- A *layering* of window data: a height function `H i s` on the parameters of the bands,
smooth and of period `1`, such that

* on the windows and the collar pieces the height is `1/2`;
* the bands without window lie between the heights `1/8` and `3/8`;
* along the arc from the window `j` to the window `j'`, with the smaller framed point `g`,
  the height is the height `canonHeight n g` of the standard band as long as the core runs over
  the radii from `1` to `5/8` at the two ends of the arc (at the distance `d` from the lateral
  surface the parameter is `entryAt tW cW j + |cW j| * d`, respectively the end of the arc minus
  `|cW j'| * d`), and in between the height is strictly monotone, with nonzero derivative:
  increasing if the arc begins at its smaller framed point, decreasing otherwise.

So the heights of the inner part of an arc fill the slab from `slabLevel n g` to
`slabLevel n g + slabStep n`, the slabs of different arcs are disjoint, and they lie above the
bands without window. -/
def IsLayering {n k : ℕ} (iW : Fin n → Fin k) (tW cW : Fin n → ℝ) (H : Fin k → ℝ → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (H i)) ∧ (∀ i s, H i (s + 1) = H i s) ∧
  (∀ l x, -(1 / 16) ≤ x → x ≤ 17 / 16 → H (iW l) (tW l + cW l * x) = 1 / 2) ∧
  (∀ i, (∀ l, iW l ≠ i) → ∀ s, 1 / 8 < H i s ∧ H i s < 3 / 8) ∧
  ∀ (j j' : Fin n) (m : ℤ), IsArc iW tW cW j j' m →
    (∀ d ∈ Icc (0 : ℝ) (3 / 8), H (iW j) (entryAt tW cW j + |cW j| * d) =
      canonHeight n (arcLo cW j j') (endCoord (entryGate cW j < exitGate cW j') d)) ∧
    (∀ d ∈ Icc (0 : ℝ) (3 / 8),
      H (iW j) (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) =
        canonHeight n (arcLo cW j j') (endCoord (exitGate cW j' < entryGate cW j) d)) ∧
    ∀ s ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'),
      0 < arcSign cW j j' * deriv (H (iW j)) s

/-! ### The forms of a gated family on the way to the standard bands -/

/-- The bands without window lie in the box between the heights `1/16` and `7/16`. -/
def IsBoxed (iW : Fin n → Fin k) (Ψ : Fin k → ℝ × ℝ → E3) : Prop :=
  ∀ i, (∀ l, iW l ≠ i) → ∀ s t, |t| ≤ 1 → 1 / 16 < Ψ i (s, t) 2 ∧ Ψ i (s, t) 2 < 7 / 16

/-- The cores of the arcs of the family `Ψ`, between their extended windows, are the cores of
the standard bands at the heights `H`. -/
def IsCanonCore (θ : Fin (2 * n) → ℝ) (w : ℝ) (iW : Fin n → Fin k) (tW cW : Fin n → ℝ)
    (H : Fin k → ℝ → ℝ) (Ψ : Fin k → ℝ × ℝ → E3) : Prop :=
  ∀ (j j' : Fin n) (m : ℤ), IsArc iW tW cW j j' m →
    ∀ s ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'),
      Ψ (iW j) (s, 0) = canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
        (fun _ => 0) ((H (iW j) s - slabLevel n (arcLo cW j j')) / slabStep n, 0)

/-- The arcs of the family `Ψ` are lengthwise pieces, of smaller width, of standard bands with
full twists: at the two ends of the arc with the coordinate of the standard band given by the
distance from the lateral surface, in between by the height `H`. -/
def IsCanonForm (θ : Fin (2 * n) → ℝ) (w : ℝ) (iW : Fin n → Fin k) (tW cW : Fin n → ℝ)
    (H : Fin k → ℝ → ℝ) (Ψ : Fin k → ℝ × ℝ → E3) : Prop :=
  ∃ (K : Fin n → ℤ) (lam : Fin n → ℝ → ℝ), (∀ j, ContDiff ℝ ∞ (lam j)) ∧
    (∀ j s, 0 < lam j s ∧ lam j s ≤ 1) ∧
    ∀ (j j' : Fin n) (m : ℤ), IsArc iW tW cW j j' m →
      (∀ d ∈ Icc (0 : ℝ) (3 / 8), ∀ t, |t| ≤ 1 →
        Ψ (iW j) (entryAt tW cW j + |cW j| * d, t) =
          canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
            (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) (K j))
            (endCoord (entryGate cW j < exitGate cW j') d,
              arcSign cW j j' * lam j (entryAt tW cW j + |cW j| * d) * t)) ∧
      (∀ d ∈ Icc (0 : ℝ) (3 / 8), ∀ t, |t| ≤ 1 →
        Ψ (iW j) (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d,
            t) =
          canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
            (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) (K j))
            (endCoord (exitGate cW j' < entryGate cW j) d,
              arcSign cW j j' * lam j (entryAt tW cW j +
                arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) * t)) ∧
      ∀ s ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'), ∀ t, |t| ≤ 1 →
        Ψ (iW j) (s, t) =
          canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
            (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) (K j))
            ((H (iW j) s - slabLevel n (arcLo cW j j')) / slabStep n,
              arcSign cW j j' * lam j s * t)

/-! ### The standard rectangles of a matching -/

/-- The pairs of a matching of `2n` points can be numbered by their smaller points. -/
theorem exists_pairs (m : Matching n) :
    ∃ e : Fin n → Fin (2 * n), Function.Injective e ∧ (∀ j, e j < m.1 (e j)) ∧
      ∀ g, g < m.1 g → ∃ j, e j = g := by
  classical
  set S : Finset (Fin (2 * n)) := Finset.univ.filter fun g => g < m.1 g with hS
  have hinv : ∀ g, m.1 (m.1 g) = g := fun g => by
    have := congrArg (fun p : Equiv.Perm (Fin (2 * n)) => p g) m.2.1
    simpa using this
  have hcompl : Sᶜ = S.image m.1 := by
    ext g
    simp only [hS, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, not_lt]
    constructor
    · intro h
      refine ⟨m.1 g, ?_, hinv g⟩
      rw [hinv]
      exact lt_of_le_of_ne h (m.2.2 g)
    · rintro ⟨a, ha, rfl⟩
      rw [hinv]
      exact ha.le
  have hcard : S.card = n := by
    have h1 : Sᶜ.card = S.card := by
      rw [hcompl, Finset.card_image_of_injective _ m.1.injective]
    have h2 := Finset.card_add_card_compl S
    rw [h1, Fintype.card_fin] at h2
    omega
  refine ⟨fun j => S.orderEmbOfFin hcard j, (S.orderEmbOfFin hcard).injective, fun j => ?_,
    fun g hg => ?_⟩
  · exact (Finset.mem_filter.mp (S.orderEmbOfFin_mem hcard j)).2
  · have hg' : g ∈ Set.range (S.orderEmbOfFin hcard) := by
      rw [S.range_orderEmbOfFin hcard]
      simp [hS, hg]
    exact hg'

/-- The smaller point of the `j`-th pair of a matching. -/
def pairLo (m : Matching n) : Fin n → Fin (2 * n) := Classical.choose (exists_pairs m)

/-- **The standard rectangles** of a matching, with the twist angles `γ`: the `j`-th one is the
standard band from the smaller to the larger point of the `j`-th pair. -/
def modelArcs (θ : Fin (2 * n) → ℝ) (w : ℝ) (m : Matching n) (γ : Fin (2 * n) → ℝ → ℝ)
    (j : Fin n) (p : ℝ × ℝ) : E3 :=
  canonBand (θ (pairLo m j)) (θ (m.1 (pairLo m j))) w n (pairLo m j) (γ (pairLo m j))
    (-(3 / 8) + 7 / 4 * p.1, p.2)

/-- The standard twist angles are twist angles. -/
theorem isTwistAngle_canonTwist (θa θb : ℝ) (k : ℤ) :
    IsTwistAngle θa θb (canonTwist θa θb k) := by
  refine ⟨?_, fun τ hτ => ?_, k, fun τ hτ => ?_⟩
  · unfold canonTwist
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  · rw [canonTwist, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · rw [canonTwist, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- A family of rectangles without annuli which is a relative link parametrisation sweeps out a
relative link. -/
theorem isRelLink_arcSet {k m : ℕ} {ξ : Fin k → ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (fun i : Fin 0 => i.elim0) a) :
    Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (arcSet a) := by
  refine ⟨0, m, fun i => i.elim0, a, h, ?_⟩
  ext p
  simp only [bandSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro hp
    exact Or.inr hp
  · rintro (⟨i, -⟩ | hp)
    · exact i.elim0
    · exact hp

end RelKauffmanCylinder

end Skein
