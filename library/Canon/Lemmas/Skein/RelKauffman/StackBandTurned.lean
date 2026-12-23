/-
The band between two framed points of the cylinder run through the other way.
-/
import Canon.Lemmas.Skein.RelKauffman.StackBand

/-!
# The band between two framed points run through the other way

The two framed points `Skein.StackBand.points c w` and the band `Skein.StackBand.band c w e`
between them make sense for every real `w`.  For `w < 0` the framed points are the two intervals
of half-length `|w|` about the height `c`, the upper one run through downwards and the lower one
upwards: the framed points `Skein.StackBand.points c |w|` with both directions turned.  The band
sweeps out the same set as for `|w|`, and it is a relative framed link of the cylinder with the
turned framed points as well.

The lower of the two framed points is the upper one, moved down by `2` and run through backwards.
A relative framed link stays one when framed points are added whose centres are centres of its
framed points, and when a framed point is replaced by a map that agrees with it on `[-1, 1]`.

## Main results

* `Skein.IsRelLinkParam.of_forall_exists`: a parametrisation of a relative framed link for the
  framed points `ξ` is one for every family `ξ'` that has the framed points of `ξ` among its
  members and whose members all have the centre of a framed point of `ξ`.
* `Skein.StackBand.exists_points_eq_of_lower`, `Skein.StackBand.exists_points_eq_of_upper`: the
  lower framed point is the upper one moved down by `2` and run through backwards, and conversely.
* `Skein.StackBand.points_neg`: the framed points for `-w` are those for `w` run through
  backwards.
* `Skein.StackBand.isRelLinkParam_band_of_ne`: the band is a relative framed link of the
  cylinder for every `w ≠ 0`.
* `Skein.StackBand.arcSet_band_of_ne`: the set swept out by the band, for every `w ≠ 0`.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

/-- A parametrisation of a relative framed link with the framed points `ξ` is one with the
framed points `ξ'`, when every framed point of `ξ` agrees on `[-1, 1]` with one of `ξ'` and every
framed point of `ξ'` has the centre of one of `ξ`: the conditions on the bands mention the framed
points only through the ends of the rectangles and through their centres. -/
theorem IsRelLinkParam.of_forall_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N : Set W} {k k' : ℕ}
    {ξ : Fin k → ℝ → W} {ξ' : Fin k' → ℝ → W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    (h₁ : ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i' t = ξ i t)
    (h₂ : ∀ i', ∃ i, ξ' i' 0 = ξ i 0) : IsRelLinkParam I N ξ' b a := by
  obtain ⟨hb, hbN, hs, hd, hinj, hba, hN, hend, hall⟩ := h
  refine ⟨hb, hbN, hs, hd, hinj, hba, hN, fun j => ?_, fun i' => ?_⟩
  · obtain ⟨i, i₁, hi⟩ := hend j
    obtain ⟨l, hl⟩ := h₁ i
    obtain ⟨l₁, hl₁⟩ := h₁ i₁
    refine ⟨l, l₁, fun t ht => ⟨?_, ?_⟩⟩
    · rw [hl (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      exact (hi t ht).1
    · rw [hl₁ t ht]
      exact (hi t ht).2
  · obtain ⟨i, hi⟩ := h₂ i'
    obtain ⟨j, hj⟩ := hall i
    exact ⟨j, by rwa [hi]⟩

namespace StackBand

/-- The lower framed point is the upper one, moved down by `2` and run through backwards: a
framed point on the line `y = -1` is the second of the two, and the first is its image on the
line `y = 1` with the direction reversed. -/
theorem exists_points_eq_of_lower (c w : ℝ) (i : Fin 2)
    (hi : ∀ t ∈ Icc (-1 : ℝ) 1, points c w i t 1 = -1) :
    ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, points c w j t = !₂[0, 1, points c w i (-t) 2] := by
  have h0 := hi 0 ⟨by norm_num, by norm_num⟩
  rw [points_apply_one] at h0
  have hi1 : i = 1 := by
    by_contra hne
    have : i = 0 := by omega
    rw [if_pos this] at h0
    norm_num at h0
  subst hi1
  refine ⟨0, fun t _ => ?_⟩
  rw [points_zero, points_one]
  congr 1
  ext l
  fin_cases l <;> simp

/-- The upper framed point is the lower one, moved up by `2` and run through backwards: a framed
point on the line `y = 1` is the first of the two, and the second is its image on the line
`y = -1` with the direction reversed. -/
theorem exists_points_eq_of_upper (c w : ℝ) (j : Fin 2)
    (hj : ∀ t ∈ Icc (-1 : ℝ) 1, points c w j t 1 = 1) :
    ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, points c w i t = !₂[0, -1, points c w j (-t) 2] := by
  have h0 := hj 0 ⟨by norm_num, by norm_num⟩
  rw [points_apply_one] at h0
  have hj0 : j = 0 := by
    by_contra hne
    rw [if_neg hne] at h0
    norm_num at h0
  subst hj0
  refine ⟨1, fun t _ => ?_⟩
  rw [points_zero, points_one]
  congr 1
  ext l
  fin_cases l <;> simp
  ring

/-- The framed points for `-w` are the framed points for `w`, run through backwards. -/
theorem points_neg (c w : ℝ) (i : Fin 2) (t : ℝ) : points c (-w) i t = points c w i (-t) := by
  fin_cases i
  · show points c (-w) 0 t = points c w 0 (-t)
    rw [points_zero, points_zero]
    congr 1
    ext l
    fin_cases l <;> simp
  · show points c (-w) 1 t = points c w 1 (-t)
    rw [points_one, points_one]
    congr 1
    ext l
    fin_cases l <;> simp

/-- The band lies strictly between the two lids of the cylinder, whatever the sign of `w`. -/
theorem band_apply_two_mem_of_abs {c w e : ℝ} (h0 : |w| + |e| < c) (h1 : c + |w| + |e| < 1)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    0 < band c w e p 2 ∧ band c w e p 2 < 1 := by
  have hy := abs_le.1 (abs_profile_le hp.1)
  have hy2 : profile p.1 ^ 2 ≤ 1 := by nlinarith
  have hwt : |w * p.2| ≤ |w| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg w) (abs_le.2 hp.2)
  have he : |e * (1 - profile p.1 ^ 2)| ≤ |e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg e)
      (abs_le.2 ⟨by nlinarith [sq_nonneg (profile p.1)], by nlinarith [sq_nonneg (profile p.1)]⟩)
  have a := abs_le.1 hwt
  have b := abs_le.1 he
  rw [band_apply_two]
  constructor <;> linarith

/-- **The band is a relative framed link of the cylinder** with the two framed points, for every
`w ≠ 0`, when it fits strictly between the two lids.  For `w < 0` the framed points are run
through the other way and the band is swept out with the variable across it reversed. -/
theorem isRelLinkParam_band_of_ne {c w e : ℝ} (hw : w ≠ 0) (h0 : |w| + |e| < c)
    (h1 : c + |w| + |e| < 1) :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} (points c w)
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => band c w e) := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun i => i.elim0, fun _ => (contDiff_band c w e).contMDiff.contMDiffOn,
    fun _ p hp => injective_mfderivWithin_band c e hw hp,
    fun j j' p _ p' _ h => ⟨Subsingleton.elim j j', band_injective c e hw h⟩,
    fun i => i.elim0, fun _ p hp => ?_, fun _ => ⟨0, 1, fun t _ => ⟨?_, ?_⟩⟩, fun i => ⟨0, ?_⟩⟩
  · -- in the cylinder, on its boundary exactly at the two ends
    obtain ⟨hz0, hz1⟩ := band_apply_two_mem_of_abs h0 h1 hp
    have hy := abs_le.1 (abs_profile_le hp.1)
    have hy2 : profile p.1 ^ 2 ≤ 1 := by nlinarith
    have hmem : band c w e p ∈ {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
      refine ⟨?_, hz0.le, hz1.le⟩
      rw [band_apply_zero, band_apply_one]
      linarith
    refine ⟨hmem, ?_⟩
    rw [mem_regionBoundary_cyl_iff, ← profile_sq_eq_one_iff hp.1]
    constructor
    · rintro ⟨-, h | h | h⟩
      · rw [band_apply_zero, band_apply_one] at h
        linarith
      · linarith
      · linarith
    · intro h
      refine ⟨hmem, Or.inl ?_⟩
      rw [band_apply_zero, band_apply_one, h]
      norm_num
  · -- the first end is the first framed point, run through backwards
    show band c w e (0, t) = points c w 0 (-t)
    rw [band_of_le c w e (by norm_num), points_zero]
    congr 1
    ext l
    fin_cases l <;> simp
    ring
  · -- the second end is the second framed point
    show band c w e (1, t) = points c w 1 t
    rw [band_of_ge c w e (by norm_num), points_one]
    congr 1
    ext l
    fin_cases l <;> simp
  · -- every framed point is an end
    by_cases hi : i = 0
    · left
      show band c w e (0, 0) = points c w i 0
      rw [hi, band_of_le c w e (by norm_num), points_zero]
      congr 1
      ext l
      fin_cases l <;> simp
    · right
      have hi' : i = 1 := by omega
      show band c w e (1, 0) = points c w i 0
      rw [hi', band_of_ge c w e (by norm_num), points_one]
      congr 1
      ext l
      fin_cases l <;> simp

/-- **The set swept out by the band**, for every `w ≠ 0`: the points of the plane `x = 0` at the
levels between `-1` and `1` whose height differs by at most `|w|` from the height
`c + e (1 - y²)` of the centre line. -/
theorem arcSet_band_of_ne (c e : ℝ) {w : ℝ} (hw : w ≠ 0) :
    arcSet (fun _ : Fin 1 => band c w e) =
      {p : EuclideanSpace ℝ (Fin 3) |
        p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - e * (1 - p 1 ^ 2)| ≤ |w|} := by
  have hw' : 0 < |w| := abs_pos.2 hw
  ext p
  constructor
  · rintro ⟨-, s, t, hs0, hs1, ht, rfl⟩
    refine ⟨band_apply_zero c w e _, ?_, ?_⟩
    · rw [band_apply_one]
      exact abs_profile_le ⟨hs0, hs1⟩
    · rw [band_apply_one, band_apply_two]
      have : c - w * t + e * (1 - profile s ^ 2) - c - e * (1 - profile s ^ 2) = -(w * t) := by
        ring
      rw [this, abs_neg, abs_mul]
      exact mul_le_of_le_one_right hw'.le ht
  · rintro ⟨hp0, hp1, hp2⟩
    obtain ⟨s, hs, hsy⟩ := exists_profile_eq hp1
    refine ⟨0, s, -(p 2 - c - e * (1 - p 1 ^ 2)) / w, hs.1, hs.2, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_le_one hw']
      exact hp2
    · ext l
      fin_cases l
      · simp [hp0]
      · simp [hsy]
      · simp only [band, hsy]
        simp
        field_simp
        ring

end StackBand

end Skein
