/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.CanonBandField
import Canon.Lemmas.Skein.RelKauffman.BaseArcs
import Canon.Lemmas.Skein.RelKauffman.GatedGerm
import Canon.Lemmas.Skein.RelKauffman.PlateauGerm
import Canon.Lemmas.Knot.FramedTwist

/-!
# The standard band along one arc of a gated family

Along an arc of a gated family with standard cores, in a coordinate `τ` of the standard band,
the standard band has the core of the family, agrees with the family near the two ends of the
arc, and its field is the field of the standard band without full twists turned about the
velocity of the core.

## Main definitions

* `Skein.RelKauffmanCylinder.IsArcCoord`: coordinates of the standard band along an arc.
* `Skein.RelKauffmanCylinder.arcBand`: the standard band of an arc in such a coordinate.
* `Skein.RelKauffmanCylinder.arcField`: the field of the standard band without full twists.
* `Skein.RelKauffmanCylinder.arcAngle`: the angle of the field of the standard band with full
  twists from `arcField`.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3} {k : ℕ}
  {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ} {H : Fin k → ℝ → ℝ}
  {j j' : Fin n} {m : ℤ} {τ : ℝ → ℝ}

/-! ### Definitions -/

/-- The function `τ` is a coordinate of the standard band along the arc from the window `j` to
the window `j'`: smooth, given by the distance from the lateral surface at the two ends of the
arc and by the height in between. -/
def IsArcCoord (iW : Fin n → Fin k) (tW cW : Fin n → ℝ) (H : Fin k → ℝ → ℝ) (j j' : Fin n)
    (τ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧
    (∀ d ∈ Icc (0 : ℝ) (3 / 8), τ (entryAt tW cW j + |cW j| * d) =
      endCoord (entryGate cW j < exitGate cW j') d) ∧
    (∀ d ∈ Icc (0 : ℝ) (3 / 8),
      τ (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) =
        endCoord (exitGate cW j' < entryGate cW j) d) ∧
    ∀ s ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'),
      τ s = (H (iW j) s - slabLevel n (arcLo cW j j')) / slabStep n

/-- The standard band of the arc from the window `j` to the window `j'`, with `K` full twists,
in the coordinate `τ` along the arc and with the width factor `R`. -/
def arcBand (θ : Fin (2 * n) → ℝ) (w : ℝ) (cW : Fin n → ℝ) (j j' : Fin n) (K : ℤ)
    (τ R : ℝ → ℝ) (p : ℝ × ℝ) : E3 :=
  canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
    (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) K)
    (τ p.1, arcSign cW j j' * R p.1 * p.2)

/-- The field, along the arc from the window `j` to the window `j'`, of the standard band
without full twists run through in the direction of the arc. -/
def arcField (θ : Fin (2 * n) → ℝ) (w : ℝ) (cW : Fin n → ℝ) (j j' : Fin n) (τ : ℝ → ℝ)
    (s : ℝ) : E3 :=
  (arcSign cW j j' * canonSpeed w (τ s)) •
    canonDir (θ (arcLo cW j j') + canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) 0 (τ s))

/-- The angle by which the field of the standard band with `K` full twists is turned from the
field without full twists, about the velocity of the core: `0` at the entry of the arc and
`2πK` at its exit. -/
def arcAngle (cW : Fin n → ℝ) (j j' : Fin n) (K : ℤ) (τ : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * Real.pi * K *
    (if entryGate cW j < exitGate cW j' then Real.smoothTransition (4 * τ s - 3 / 2)
      else 1 - Real.smoothTransition (4 * τ s - 3 / 2))

/-! ### Smoothness and the angle at the two ends -/

/-- The field of the standard band along an arc is smooth. -/
theorem contDiff_arcField (θ : Fin (2 * n) → ℝ) (w : ℝ) (cW : Fin n → ℝ) (j j' : Fin n)
    (hτ : ContDiff ℝ ∞ τ) : ContDiff ℝ ∞ (arcField θ w cW j j' τ) := by
  unfold arcField
  exact (contDiff_const.mul ((contDiff_canonSpeed w).comp hτ)).smul
    (contDiff_canonDir.comp (contDiff_const.add ((contDiff_canonTwist _ _ 0).comp hτ)))

/-- The field of the standard band along an arc does not vanish. -/
theorem arcField_ne_zero (θ : Fin (2 * n) → ℝ) (hw : 0 < w) (cW : Fin n → ℝ) (j j' : Fin n)
    (τ : ℝ → ℝ) (s : ℝ) : arcField θ w cW j j' τ s ≠ 0 := by
  have hsg : arcSign cW j j' ≠ 0 := by
    unfold arcSign
    split_ifs <;> norm_num
  refine smul_ne_zero (mul_ne_zero hsg (canonSpeed_pos hw _).ne') fun h => ?_
  have hn := norm_canonDir
    (θ (arcLo cW j j') + canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) 0 (τ s))
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- The angle of the standard band with full twists is smooth. -/
theorem contDiff_arcAngle (cW : Fin n → ℝ) (j j' : Fin n) (K : ℤ) (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (arcAngle cW j j' K τ) := by
  have hS : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (4 * τ s - 3 / 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hτ).sub contDiff_const)
  unfold arcAngle
  split_ifs
  · exact contDiff_const.mul hS
  · exact contDiff_const.mul (contDiff_const.sub hS)

/-- The angle vanishes up to the distance `3/8` from the lateral surface at the entry. -/
theorem arcAngle_entry (hτ : IsArcCoord iW tW cW H j j' τ) (K : ℤ) {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) (3 / 8)) :
    arcAngle cW j j' K τ (entryAt tW cW j + |cW j| * d) = 0 := by
  have h := hτ.2.1 d hd
  unfold arcAngle
  rw [h]
  split_ifs with hlt
  · rw [endCoord_of_pos hlt, Real.smoothTransition.zero_of_nonpos (by linarith [hd.2]),
      mul_zero]
  · rw [endCoord_of_neg hlt, Real.smoothTransition.one_of_one_le (by linarith [hd.2]),
      sub_self, mul_zero]

/-- The angle is `2πK` up to the distance `3/8` from the lateral surface at the exit. -/
theorem arcAngle_exit (hτ : IsArcCoord iW tW cW H j j' τ) (K : ℤ) {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) (3 / 8)) :
    arcAngle cW j j' K τ
      (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) =
        2 * Real.pi * K := by
  have h := hτ.2.2.1 d hd
  unfold arcAngle
  rw [h]
  rcases arc_cases cW j j' with ⟨hlt, -⟩ | ⟨hlt, -⟩
  · rw [if_pos hlt, endCoord_of_neg (not_lt.2 hlt.le),
      Real.smoothTransition.one_of_one_le (by linarith [hd.2]), mul_one]
  · rw [if_neg (not_lt.2 hlt.le), endCoord_of_pos hlt,
      Real.smoothTransition.zero_of_nonpos (by linarith [hd.2]), sub_zero, mul_one]

/-! ### The core -/

/-- (CANON 2) **The core.**  Along the arc the standard band has the core of the family. -/
theorem arcBand_core (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW)
    (hH : IsLayering iW tW cW H) (hz : ∀ i s, Ψ i (s, 0) 2 = H i s)
    (hcore : IsCanonCore θ w iW tW cW H Ψ) (harc : IsArc iW tW cW j j' m)
    (hτ : IsArcCoord iW tW cW H j j' τ) (K : ℤ) (R : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Icc (entryAt tW cW j)
      (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j)) :
    arcBand θ w cW j j' K τ R (s, 0) = Ψ (iW j) (s, 0) := by
  have hc1 : 0 < |cW j| := abs_pos.2 (hg.cW_ne_zero j)
  have hc2 : 0 < |cW j'| := abs_pos.2 (hg.cW_ne_zero j')
  have hA : arcBand θ w cW j j' K τ R (s, 0) =
      canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j') (fun _ => 0)
        (τ s, 0) := by
    simp only [arcBand, mul_zero]
    exact canonBand_core_congr _ _ _ _ _ _ _ _
  rw [hA]
  by_cases h1 : s < innerStart tW cW j
  · -- the entry of the arc
    rw [innerStart] at h1
    have hd0 : 0 ≤ (s - entryAt tW cW j) / |cW j| := div_nonneg (by linarith [hs.1]) hc1.le
    have hd1 : (s - entryAt tW cW j) / |cW j| ≤ 3 / 8 := by
      rw [div_le_iff₀ hc1]
      linarith
    have hsd : entryAt tW cW j + |cW j| * ((s - entryAt tW cW j) / |cW j|) = s := by
      rw [mul_div_cancel₀ _ hc1.ne', add_sub_cancel]
    have hτs := hτ.2.1 _ ⟨hd0, hd1⟩
    have hv := hg.vertProj_core_entry hσ j hd0 hd1
    have hh := (hH.2.2.2.2 j j' m harc).1 _ ⟨hd0, hd1⟩
    rw [hsd] at hτs hv hh
    refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
    · rw [hv, hτs]
      rcases arc_cases cW j j' with ⟨hlt, hlo, -, -⟩ | ⟨hlt, -, hhi, -⟩
      · rw [endCoord_of_pos hlt, hlo]
        exact vertProj_canonBand_entry (by linarith)
      · rw [endCoord_of_neg (not_lt.2 hlt.le), hhi]
        exact vertProj_canonBand_exit (by linarith)
    · rw [canonBand_apply_two, hz, hh, hτs]
  · by_cases h2 : innerEnd iW tW cW j j' < s
    · -- the exit of the arc
      rw [innerEnd] at h2
      have hd0 : 0 ≤ (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - s) /
          |cW j'| := div_nonneg (by linarith [hs.2]) hc2.le
      have hd1 : (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - s) /
          |cW j'| ≤ 3 / 8 := by
        rw [div_le_iff₀ hc2]
        linarith
      have hsd : entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| *
          ((entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - s) / |cW j'|) =
          s := by
        rw [mul_div_cancel₀ _ hc2.ne', sub_sub_cancel]
      have hτs := hτ.2.2.1 _ ⟨hd0, hd1⟩
      have hv := hg.vertProj_core_exit hσ j' m hd0 hd1
      have hh := (hH.2.2.2.2 j j' m harc).2.1 _ ⟨hd0, hd1⟩
      have hsd' : exitAt tW cW j' - |cW j'| *
          ((entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - s) / |cW j'|) +
          m = s := by
        linarith [harc.2, hsd]
      rw [hsd', harc.1] at hv
      rw [hsd] at hτs hh
      refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
      · rw [hv, hτs]
        rcases arc_cases cW j j' with ⟨hlt, -, hhi, -⟩ | ⟨hlt, hlo, -, -⟩
        · rw [endCoord_of_neg (not_lt.2 hlt.le), hhi]
          exact vertProj_canonBand_exit (by linarith)
        · rw [endCoord_of_pos hlt, hlo]
          exact vertProj_canonBand_entry (by linarith)
      · rw [canonBand_apply_two, hz, hh, hτs]
    · -- the inner part of the arc
      have hsI : s ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j') :=
        ⟨not_lt.1 h1, not_lt.1 h2⟩
      rw [hcore j j' m harc s hsI, hτ.2.2.2 s hsI]

/-! ### The frame -/

/-- (CANON 4) **The frame.**  Along the arc the field of the standard band is normal to the
velocity of the core. -/
theorem inner_arcField_coreVel (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW)
    (hH : IsLayering iW tW cW H) (hz : ∀ i s, Ψ i (s, 0) 2 = H i s)
    (hcore : IsCanonCore θ w iW tW cW H Ψ) (harc : IsArc iW tW cW j j' m)
    (hτ : IsArcCoord iW tW cW H j j' τ) {s : ℝ}
    (hs : s ∈ Icc (entryAt tW cW j)
      (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j)) :
    inner ℝ (arcField θ w cW j j' τ s) (coreVel (Ψ (iW j)) s) = 0 := by
  have hl := (hg.isGapFamily hσ).arcLen_pos j
  have hΨ : Differentiable ℝ (Ψ (iW j)) :=
    (contMDiff_iff_contDiff.1 (hg.band.1 (iW j))).differentiable (by simp)
  have hc : ∀ x ∈ Icc (entryAt tW cW j)
      (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j),
      Ψ (iW j) (x, 0) = canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
        (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) 0) (τ x, 0) := by
    intro x hx
    rw [← arcBand_core hσ hg hH hz hcore harc hτ 0 (fun _ => 0) hx]
    simp [arcBand]
  exact inner_canonDir_fderiv_one_zero_of_core_eq (by linarith) hΨ
    (hτ.1.differentiable (by simp)) (isTwistAngle_canonTwist _ _ 0) hc hs _

/-! ### The two ends of the arc -/

/-- After an entry, up to the distance `5/16` from the lateral surface, the band is the radial
collar of the framed point of the entry, run through against its direction: of full width
inside the window, of full or smaller width beyond it. -/
theorem IsGated.exists_apply_entry (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (j : Fin n) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 5 / 16) :
    ∃ π₀ : ℝ, 0 < π₀ ∧ π₀ ≤ 1 ∧ (d ≤ 1 / 4 → π₀ = 1) ∧ ∀ t, |t| ≤ 1 →
      Ψ (iW j) (entryAt tW cW j + |cW j| * d, t) =
        RelKauffmanCylinder.collar (θ (entryGate cW j)) w (1 - d) (-(π₀ * t)) := by
  rcases le_or_gt d (1 / 4) with hd | hd
  · refine ⟨1, one_pos, le_rfl, fun _ => rfl, fun t ht => ?_⟩
    rw [one_mul]
    exact hg.apply_entry hσ j h0 hd ht
  · rw [hg.entryAt_add_abs_mul j d]
    rcases hg.sign_cases j with ⟨h, he⟩ | ⟨h, he⟩
    · obtain ⟨π₀, hπ0, hπ1, hπ⟩ := hg.collar j (1 / 2 + 1 * (1 / 4 + d))
        (Or.inr ⟨by linarith, by linarith⟩)
      refine ⟨π₀, hπ0, hπ1, fun h' => absurd h' (not_le.2 hd), fun t ht => ?_⟩
      have e := hπ t ht
      rw [he, one_mul t, hσ.finish j _ _ (by linarith)] at e
      rw [he, e, entryGate, if_pos h]
      congr 1
      ring
    · obtain ⟨π₀, hπ0, hπ1, hπ⟩ := hg.collar j (1 / 2 + -1 * (1 / 4 + d))
        (Or.inl ⟨by linarith, by linarith⟩)
      refine ⟨π₀, hπ0, hπ1, fun h' => absurd h' (not_le.2 hd), fun t ht => ?_⟩
      have e := hπ (-t) (by rwa [abs_neg])
      rw [he, neg_one_mul (-t), neg_neg, hσ.start j _ _ (by linarith)] at e
      rw [he, e, entryGate, if_neg h.not_gt]
      congr 1 <;> ring

/-- Before an exit, up to the distance `5/16` from the lateral surface, the band is the radial
collar of the framed point of the exit, run through along its direction: of full width inside
the window, of full or smaller width beyond it. -/
theorem IsGated.exists_apply_exit (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (j : Fin n) (m : ℤ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 5 / 16) :
    ∃ π₀ : ℝ, 0 < π₀ ∧ π₀ ≤ 1 ∧ (d ≤ 1 / 4 → π₀ = 1) ∧ ∀ t, |t| ≤ 1 →
      Ψ (iW j) (exitAt tW cW j - |cW j| * d + m, t) =
        RelKauffmanCylinder.collar (θ (exitGate cW j)) w (1 - d) (π₀ * t) := by
  rcases le_or_gt d (1 / 4) with hd | hd
  · refine ⟨1, one_pos, le_rfl, fun _ => rfl, fun t ht => ?_⟩
    rw [one_mul]
    exact hg.apply_exit hσ j m h0 hd ht
  · rw [hg.exitAt_sub_abs_mul j d]
    rcases hg.sign_cases j with ⟨h, he⟩ | ⟨h, he⟩
    · obtain ⟨π₀, hπ0, hπ1, hπ⟩ := hg.collar j (1 / 2 - 1 * (1 / 4 + d))
        (Or.inl ⟨by linarith, by linarith⟩)
      refine ⟨π₀, hπ0, hπ1, fun h' => absurd h' (not_le.2 hd), fun t ht => ?_⟩
      have e := hπ t ht
      rw [he, one_mul t, hσ.start j _ _ (by linarith)] at e
      rw [hg.band.apply_add_int, he, e, exitGate, if_pos h]
      congr 1
      ring
    · obtain ⟨π₀, hπ0, hπ1, hπ⟩ := hg.collar j (1 / 2 - -1 * (1 / 4 + d))
        (Or.inr ⟨by linarith, by linarith⟩)
      refine ⟨π₀, hπ0, hπ1, fun h' => absurd h' (not_le.2 hd), fun t ht => ?_⟩
      have e := hπ (-t) (by rwa [abs_neg])
      rw [he, neg_one_mul (-t), neg_neg, hσ.finish j _ _ (by linarith)] at e
      rw [hg.band.apply_add_int, he, e, exitGate, if_neg h.not_gt]
      congr 1 <;> ring

/-- Up to the distance `5/16` from the lateral surface at the entry of an arc the standard band
of the arc is the radial collar of the framed point of the entry, run through against its
direction, of the width given by the width factor. -/
theorem arcBand_entry (θ : Fin (2 * n) → ℝ) (w : ℝ) (hτ : IsArcCoord iW tW cW H j j' τ) (K : ℤ)
    (R : ℝ → ℝ) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) (5 / 16)) (t : ℝ) :
    arcBand θ w cW j j' K τ R (entryAt tW cW j + |cW j| * d, t) =
      collar (θ (entryGate cW j)) w (1 - d) (-(R (entryAt tW cW j + |cW j| * d) * t)) := by
  have hτd := hτ.2.1 d ⟨hd.1, hd.2.trans (by norm_num)⟩
  rcases arc_cases cW j j' with ⟨h, hlo, hhi, hsg⟩ | ⟨h, hlo, hhi, hsg⟩
  · rw [arcBand, hτd, endCoord_of_pos h, canonBand_entry_eq_collar hd.2, hlo, hsg, one_mul]
  · rw [arcBand, hτd, endCoord_of_neg (not_lt.2 h.le), canonBand_exit_eq_collar hd.2, hhi, hsg]
    congr 1
    ring

/-- Up to the distance `5/16` from the lateral surface at the exit of an arc the standard band
of the arc is the radial collar of the framed point of the exit, run through along its
direction, of the width given by the width factor. -/
theorem arcBand_exit (θ : Fin (2 * n) → ℝ) (w : ℝ) (hτ : IsArcCoord iW tW cW H j j' τ) (K : ℤ)
    (R : ℝ → ℝ) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) (5 / 16)) (t : ℝ) :
    arcBand θ w cW j j' K τ R
        (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d, t) =
      collar (θ (exitGate cW j')) w (1 - d)
        (R (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) * t) := by
  have hτd := hτ.2.2.1 d ⟨hd.1, hd.2.trans (by norm_num)⟩
  rcases arc_cases cW j j' with ⟨h, hlo, hhi, hsg⟩ | ⟨h, hlo, hhi, hsg⟩
  · rw [arcBand, hτd, endCoord_of_neg (not_lt.2 h.le), canonBand_exit_eq_collar hd.2, hhi, hsg,
      one_mul]
  · rw [arcBand, hτd, endCoord_of_pos h, canonBand_entry_eq_collar hd.2, hlo, hsg]
    congr 1
    ring

/-- The field of the standard band of an arc with a constant width factor. -/
theorem hasDerivAt_arcBand_const (θ : Fin (2 * n) → ℝ) (w : ℝ) (cW : Fin n → ℝ) (j j' : Fin n)
    (τ : ℝ → ℝ) (c s : ℝ) :
    HasDerivAt (fun t => arcBand θ w cW j j' 0 τ (fun _ => c) (s, t))
      (c • arcField θ w cW j j' τ s) 0 := by
  have h := hasDerivAt_canonBand_snd_mul (w := w) (n := n) (g := arcLo cW j j')
    (isTwistAngle_canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) 0) (τ s)
    (arcSign cW j j' * c)
  have e : (arcSign cW j j' * c * canonSpeed w (τ s)) •
      canonDir (θ (arcLo cW j j') + canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) 0 (τ s)) =
      c • arcField θ w cW j j' τ s := by
    rw [arcField, smul_smul]
    congr 1
    ring
  rw [e] at h
  exact h

/-- A band which is a standard band of an arc with a constant width factor along a line across
the core has there the field of the standard band, times the factor. -/
theorem coreField_eq_smul_arcField (hg : IsGated σ Ψ iW tW cW eW) (i : Fin k) {c s : ℝ}
    (h : ∀ t, |t| ≤ 1 → arcBand θ w cW j j' 0 τ (fun _ => c) (s, t) = Ψ i (s, t)) :
    coreField (Ψ i) s = c • arcField θ w cW j j' τ s := by
  have hΨd : Differentiable ℝ (Ψ i) :=
    (contMDiff_iff_contDiff.1 (hg.band.1 i)).differentiable (by simp)
  have h1 := hasDerivAt_coreField hΨd s
  have h2 := hasDerivAt_arcBand_const θ w cW j j' τ c s
  have hev : (fun t => Ψ i (s, t)) =ᶠ[nhds 0]
      fun t => arcBand θ w cW j j' 0 τ (fun _ => c) (s, t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact (h t ht.le).symm
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- (CANON 5, entry) **The entry of the arc.**  Up to the distance `5/16` from the lateral
surface at the entry of the arc the band is the standard band narrowed by a factor `π₀` in
`(0, 1]`, which is `1` up to the distance `1/4`, and its field is `π₀` times the field of the
standard band. -/
theorem exists_arcBand_entry (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW)
    (_harc : IsArc iW tW cW j j' m) (hτ : IsArcCoord iW tW cW H j j' τ) {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) (5 / 16)) :
    ∃ π₀ : ℝ, 0 < π₀ ∧ π₀ ≤ 1 ∧ (d ≤ 1 / 4 → π₀ = 1) ∧
      (∀ (K : ℤ) (R : ℝ → ℝ), R (entryAt tW cW j + |cW j| * d) = π₀ → ∀ t, |t| ≤ 1 →
        arcBand θ w cW j j' K τ R (entryAt tW cW j + |cW j| * d, t) =
          Ψ (iW j) (entryAt tW cW j + |cW j| * d, t)) ∧
      coreField (Ψ (iW j)) (entryAt tW cW j + |cW j| * d) =
        π₀ • arcField θ w cW j j' τ (entryAt tW cW j + |cW j| * d) := by
  obtain ⟨π₀, hπ0, hπ1, hπd, hπ⟩ := hg.exists_apply_entry hσ j hd.1 hd.2
  have key : ∀ (K : ℤ) (R : ℝ → ℝ), R (entryAt tW cW j + |cW j| * d) = π₀ → ∀ t, |t| ≤ 1 →
      arcBand θ w cW j j' K τ R (entryAt tW cW j + |cW j| * d, t) =
        Ψ (iW j) (entryAt tW cW j + |cW j| * d, t) := by
    intro K R hR t ht
    rw [arcBand_entry θ w hτ K R hd t, hR, hπ t ht]
  exact ⟨π₀, hπ0, hπ1, hπd, key, coreField_eq_smul_arcField hg (iW j) (key 0 _ rfl)⟩

/-- (CANON 5, exit) **The exit of the arc.**  Up to the distance `5/16` from the lateral surface
at the exit of the arc the band is the standard band narrowed by a factor `π₀` in `(0, 1]`,
which is `1` up to the distance `1/4`, and its field is `π₀` times the field of the standard
band. -/
theorem exists_arcBand_exit (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW)
    (harc : IsArc iW tW cW j j' m) (hτ : IsArcCoord iW tW cW H j j' τ) {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) (5 / 16)) :
    ∃ π₀ : ℝ, 0 < π₀ ∧ π₀ ≤ 1 ∧ (d ≤ 1 / 4 → π₀ = 1) ∧
      (∀ (K : ℤ) (R : ℝ → ℝ),
        R (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) = π₀ →
        ∀ t, |t| ≤ 1 → arcBand θ w cW j j' K τ R
            (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d, t) =
          Ψ (iW j)
            (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d, t)) ∧
      coreField (Ψ (iW j))
          (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) =
        π₀ • arcField θ w cW j j' τ
          (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) := by
  obtain ⟨π₀, hπ0, hπ1, hπd, hπ⟩ := hg.exists_apply_exit hσ j' m hd.1 hd.2
  have hs : entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d =
      exitAt tW cW j' - |cW j'| * d + m := by
    rw [harc.2]
    ring
  have key : ∀ (K : ℤ) (R : ℝ → ℝ),
      R (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) = π₀ →
      ∀ t, |t| ≤ 1 → arcBand θ w cW j j' K τ R
          (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d, t) =
        Ψ (iW j)
          (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d, t) := by
    intro K R hR t ht
    rw [arcBand_exit θ w hτ K R hd t, hR, hs, ← harc.1, hπ t ht]
  exact ⟨π₀, hπ0, hπ1, hπd, key, coreField_eq_smul_arcField hg (iW j) (key 0 _ rfl)⟩

/-! ### The field of the standard band with full twists -/

/-- (CANON 7) **The field of the standard band.**  Along the arc the field of the standard band
with `K` full twists and the width factor `R` is `R` times the field of the standard band
without full twists, turned about the velocity of the core by the angle `arcAngle`. -/
theorem hasDerivAt_arcBand (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW)
    (hH : IsLayering iW tW cW H) (hz : ∀ i s, Ψ i (s, 0) 2 = H i s)
    (hcore : IsCanonCore θ w iW tW cW H Ψ) (harc : IsArc iW tW cW j j' m)
    (hτ : IsArcCoord iW tW cW H j j' τ) (K : ℤ) (R : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Icc (entryAt tW cW j)
      (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j)) :
    HasDerivAt (fun t => arcBand θ w cW j j' K τ R (s, t))
      (R s • Knot.normalRot (coreVel (Ψ (iW j)) s) (arcField θ w cW j j' τ s)
        (arcAngle cW j j' K τ s)) 0 := by
  have hd := hasDerivAt_canonBand_snd_mul (w := w) (n := n) (g := arcLo cW j j')
    (isTwistAngle_canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) K) (τ s)
    (arcSign cW j j' * R s)
  have key : Knot.normalRot (coreVel (Ψ (iW j)) s) (arcField θ w cW j j' τ s)
      (arcAngle cW j j' K τ s) =
      (arcSign cW j j' * canonSpeed w (τ s)) • canonDir (θ (arcLo cW j j') +
        canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) K (τ s)) := by
    by_cases hmid : 3 / 8 < τ s ∧ τ s < 5 / 8
    · -- the core runs along the axis: its velocity is vertical
      have hl := (hg.isGapFamily hσ).arcLen_pos j
      have hc1 : 0 < |cW j| := abs_pos.2 (hg.cW_ne_zero j)
      have hc2 : 0 < |cW j'| := abs_pos.2 (hg.cW_ne_zero j')
      have hΨ : Differentiable ℝ (Ψ (iW j)) :=
        (contMDiff_iff_contDiff.1 (hg.band.1 (iW j))).differentiable (by simp)
      have hc : ∀ x ∈ Icc (entryAt tW cW j)
          (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j),
          Ψ (iW j) (x, 0) = canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n
            (arcLo cW j j') (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) 0)
            (τ x, 0) := by
        intro x hx
        rw [← arcBand_core hσ hg hH hz hcore harc hτ 0 (fun _ => 0) hx]
        simp [arcBand]
      have hT : coreVel (Ψ (iW j)) s = !₂[0, 0, deriv τ s * slabStep n] :=
        fderiv_one_zero_eq_vertical_of_core_eq (by linarith) hΨ
          (hτ.1.differentiable (by simp)) hc hs hmid.1 hmid.2
      have hsin : s ∈ Ioo (innerStart tW cW j) (innerEnd iW tW cW j j') := by
        unfold innerStart innerEnd
        constructor
        · by_contra hcon
          rw [not_lt] at hcon
          have hd0 : 0 ≤ (s - entryAt tW cW j) / |cW j| := div_nonneg (by linarith [hs.1]) hc1.le
          have hd1 : (s - entryAt tW cW j) / |cW j| ≤ 3 / 8 := by
            rw [div_le_iff₀ hc1]
            linarith
          have h := hτ.2.1 _ ⟨hd0, hd1⟩
          rw [mul_div_cancel₀ _ hc1.ne', add_sub_cancel] at h
          rw [h] at hmid
          unfold endCoord at hmid
          split_ifs at hmid <;> linarith [hmid.1, hmid.2]
        · by_contra hcon
          rw [not_lt] at hcon
          have hd0 : 0 ≤ (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - s) /
              |cW j'| := div_nonneg (by linarith [hs.2]) hc2.le
          have hd1 : (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - s) /
              |cW j'| ≤ 3 / 8 := by
            rw [div_le_iff₀ hc2]
            linarith
          have h := hτ.2.2.1 _ ⟨hd0, hd1⟩
          rw [mul_div_cancel₀ _ hc2.ne', sub_sub_cancel] at h
          rw [h] at hmid
          unfold endCoord at hmid
          split_ifs at hmid <;> linarith [hmid.1, hmid.2]
      have hder : deriv τ s = deriv (H (iW j)) s / slabStep n := by
        have hev : τ =ᶠ[nhds s] fun x =>
            (H (iW j) x - slabLevel n (arcLo cW j j')) / slabStep n := by
          filter_upwards [isOpen_Ioo.mem_nhds hsin] with x hx
          exact hτ.2.2.2 x ⟨hx.1.le, hx.2.le⟩
        have hHd : HasDerivAt (H (iW j)) (deriv (H (iW j)) s) s :=
          ((hH.1 (iW j)).differentiable (by simp) s).hasDerivAt
        rw [hev.deriv_eq]
        exact ((hHd.sub_const _).div_const _).deriv
      have hsign := (hH.2.2.2.2 j j' m harc).2.2 s ⟨hsin.1.le, hsin.2.le⟩
      have hcpos : 0 < arcSign cW j j' * (deriv τ s * slabStep n) := by
        rw [hder, div_mul_cancel₀ _ (slabStep_pos n).ne']
        exact hsign
      rw [hT]
      unfold arcField arcAngle
      rcases arc_cases cW j j' with ⟨hlt, -, -, hsg⟩ | ⟨hlt, -, -, hsg⟩
      · rw [if_pos hlt]
        rw [hsg, one_mul] at hcpos
        exact normalRot_canonDir_canonTwist_of_pos hcpos _ _ K _ (τ s)
      · rw [if_neg (not_lt.2 hlt.le)]
        rw [hsg] at hcpos
        exact normalRot_canonDir_canonTwist_of_neg (by linarith) _ _ K _ (τ s)
    · -- elsewhere the angle is a multiple of a full turn
      have h' : τ s ≤ 3 / 8 ∨ 5 / 8 ≤ τ s := by
        by_contra hcon
        rw [not_or, not_le, not_le] at hcon
        exact hmid hcon
      obtain ⟨e1, e2⟩ := normalRot_canonDir_canonTwist_of_not_mem (coreVel (Ψ (iW j)) s)
        (θ (arcLo cW j j')) (θ (arcHi cW j j')) K (arcSign cW j j' * canonSpeed w (τ s)) h'
      unfold arcField arcAngle
      split_ifs
      · exact e1
      · exact e2
  rw [key, smul_smul]
  have e : R s * (arcSign cW j j' * canonSpeed w (τ s)) =
      arcSign cW j j' * R s * canonSpeed w (τ s) := by ring
  rw [e]
  exact hd

end RelKauffmanCylinder

end Skein

