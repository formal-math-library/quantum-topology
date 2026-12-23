/-
The wall move of the strip which brings the left ends of a tangle to the standard levels and
leaves its right ends over their points.
-/
import Canon.Lemmas.Skein.BigonTriangleWallMove

/-!
# The wall move with free levels on the right boundary line

A stated tangle of the strip `[0, 1] × ℝ` which is straight near the two boundary lines is
brought to the collar normal form of the bigon by a wall move which carries the ends on each
boundary line to the points of second coordinate `0, 1, …` (`Skein.Bigon.exists_isCollaredParam`).
When some points of the right boundary line are removed from the strip, the ends must not cross
them.  This file has a wall move which does not move the ends on the right boundary line along
that line at all: it only brings their heights to the levels `0, 1, …`, in the order of the
heights.  Near the right boundary line the tangle then consists of the flat bands at the heights
`k` over the points of second coordinate `y k`, where `y k` is the second coordinate of the end
of level `k`.

The end locus `X` of the tangle is any subset of the boundary of the strip which contains the
left boundary line; the move is an isotopy of stated tangles with this end locus.

## Main results

* `Skein.Bigon.exists_contDiff_plateau`: a smooth function with given values near the integers
  `k < N`.
* `Skein.Bigon.exists_end_of_vertical`: a vertical segment across a band over a collar lies over
  one end.
* `Skein.Bigon.IsStraightParam.exists_wallMove_levels`: from straight to collared, with the right
  ends over their points.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

namespace Bigon

/-- A smooth function on the line with prescribed constant values near finitely many integers:
the value `v k` at the points within `1 / 4` of `k`, for `k < N`. -/
theorem exists_contDiff_plateau (N : ℕ) (v : ℕ → ℝ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ∀ k < N, ∀ z : ℝ, |z - k| ≤ 1 / 4 → ρ z = v k := by
  let bump : ℝ → ℝ := fun t =>
    Real.smoothTransition (4 * (t + 1 / 2)) * Real.smoothTransition (4 * (1 / 2 - t))
  have hbump : ContDiff ℝ ∞ bump :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hone : ∀ t : ℝ, |t| ≤ 1 / 4 → bump t = 1 := by
    intro t ht
    have h := abs_le.1 ht
    show Real.smoothTransition _ * Real.smoothTransition _ = 1
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hzero : ∀ t : ℝ, 1 / 2 ≤ |t| → bump t = 0 := by
    intro t ht
    show Real.smoothTransition _ * Real.smoothTransition _ = 0
    rcases le_abs'.1 ht with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := 4 * (1 / 2 - t)) (by linarith), mul_zero]
  refine ⟨fun z => ∑ k ∈ Finset.range N, v k * bump (z - k), ?_, fun k hk z hz => ?_⟩
  · exact ContDiff.sum fun k _ => contDiff_const.mul (hbump.comp (contDiff_id.sub contDiff_const))
  · show ∑ l ∈ Finset.range N, v l * bump (z - l) = v k
    rw [Finset.sum_eq_single k]
    · rw [hone _ hz, mul_one]
    · intro l _ hl
      have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
        rcases lt_or_gt_of_ne hl with h | h
        · have h2 : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have h2 : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
          rw [abs_of_nonpos (by linarith)]
          linarith
      have h2 : |(k : ℝ) - l| ≤ |z - l| + |z - k| := by
        have h3 : (k : ℝ) - l = (z - l) - (z - k) := by ring
        rw [h3]
        exact abs_sub _ _
      rw [hzero _ (by linarith), mul_zero]
    · intro hk'
      exact absurd (Finset.mem_range.2 hk) hk'

section Wall

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {w : Icc (0 : ℝ) 1} {D : Set ℝ}

/-- **A vertical segment across a band over a collar lies over one end.**  For a boundary tangle
of the strip which is straight over the collar `D` of the boundary line `x = w`, the heights
along a vertical segment across a band over a point of the collar are heights of one and the
same end on the boundary line. -/
theorem exists_end_of_vertical
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hw : (w : ℝ) = 0 ∨ (w : ℝ) = 1)
    (hstr : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ∈ D →
      (p ∈ bandSystemSet c a ↔ ((w, p.1.2), p.2) ∈ bandSystemSet c a))
    {j : Fin m} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z₀ : Icc (0 : ℝ) 1 × ℝ}
    (hz₀ : (z₀.1 : ℝ) ∈ D) (hv : ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 = z₀) :
    ∃ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w ∧
      ∀ s ∈ Icc (-1 : ℝ) 1,
        (((w, z₀.2), (a j (t, s)).2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ endSegment a e := by
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hmem : ∀ r ∈ Icc (-1 : ℝ) 1, a j (t, r) ∈ bandSystemSet c a := fun r hr =>
    Or.inr (mem_iUnion.2 ⟨j, (t, r), ⟨ht, hr⟩, rfl⟩)
  have hcont : ContinuousOn (fun r : ℝ => (((w, z₀.2), (a j (t, r)).2) :
      (Icc (0 : ℝ) 1 × ℝ) × ℝ)) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.prodMk (continuous_snd.comp_continuousOn
      ((h.1.2.1 j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun r hr => ⟨ht, hr⟩))
  have hV := isPreconnected_Icc.image _ hcont
  have hsub : (fun r : ℝ => (((w, z₀.2), (a j (t, r)).2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ)) ''
      Icc (-1 : ℝ) 1 ⊆ bandSystemSet c a ∩
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨?_, (mem_boundary_thickStrip_iff _).2 hw⟩
    have h1 := (hstr (a j (t, r)) (by rw [hv r hr]; exact hz₀)).1 (hmem r hr)
    rwa [hv r hr] at h1
  obtain ⟨e, he, hpe⟩ := IsTangleParam.exists_end_of_mem_wall h hw
    (hsub ⟨-1, hm1, rfl⟩).1 rfl
  have hVe := h.subset_endSegment_of_isPreconnected hV hsub ⟨-1, hm1, rfl⟩ hpe
  exact ⟨e, he, fun s hs => hVe ⟨s, hs, rfl⟩⟩

end Wall

section Levels

variable {δ : ℝ} {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **From straight to collared, with the right ends over their points.**  Let a stated tangle
of the strip be straight near the boundary lines, with an end locus `X` which contains the left
boundary line.  A wall move, which is an isotopy of stated tangles with the end locus `X`,
brings the ends on the left boundary line to the levels `0, 1, …` over the points of second
coordinate `0, 1, …`, and the heights of the ends on the right boundary line to the levels
`0, 1, …` without moving these ends along the line: over the right collar the tangle becomes
the flat bands at the levels `k < nR` over the points of second coordinate `y k`, and `y k` is
the second coordinate of an end of the given tangle on the right boundary line. -/
theorem IsStraightParam.exists_wallMove_levels {X : Set (Icc (0 : ℝ) 1 × ℝ)}
    (hXb : X ⊆ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hXl : ∀ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) = 0 → z ∈ X)
    (hs : IsStraightParam δ c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hX : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) X c a) (σ : Fin m → Bool → ℤˣ) :
    ∃ (nL nR : ℕ) (y : ℕ → ℝ) (F : (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (_ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (fun i => F ∘ c i) (fun j => F ∘ a j))
      (hX' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) X (fun i => F ∘ c i) (fun j => F ∘ a j)),
      (StatedTangle.ofParam hX σ).IsotopicB (StatedTangle.ofParam hX' σ) ∧
        (∀ k < nR, ∃ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 ∧
          y k = (a e.1 (endParam e.2, 0)).1.2) ∧
        (∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ≤ δ →
          (p ∈ bandSystemSet (fun i => F ∘ c i) (fun j => F ∘ a j) ↔
            ∃ k : ℕ, k < nL ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4)) ∧
        (∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) →
          (p ∈ bandSystemSet (fun i => F ∘ c i) (fun j => F ∘ a j) ↔
            ∃ k : ℕ, k < nR ∧ p.1.2 = y k ∧ |p.2 - k| ≤ 1 / 4)) ∧
        ∀ j, ∀ p ∈ bandRect,
          (0 < ((F (a j p)).1.1 : ℝ) ∧ ((F (a j p)).1.1 : ℝ) ≤ δ) ∨
              (1 - δ ≤ ((F (a j p)).1.1 : ℝ) ∧ ((F (a j p)).1.1 : ℝ) < 1) →
            (∀ s ∈ Icc (-1 : ℝ) 1, (F (a j (p.1, s))).1 = (F (a j p)).1) ∧
              StrictMonoOn (fun s => (F (a j (p.1, s))).2) (Icc (-1) 1) ∧
              ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => ((F (a j (t, p.2))).1.1 : ℝ)) d p.1 := by
  classical
  obtain ⟨NL, gL, τL, κL, hgL, hgLd, hτL, hL1, hL2⟩ := exists_wallLevels h 0
  obtain ⟨NR, gR, τR, κR, hgR, hgRd, hτR, hR1, hR2⟩ := exists_wallLevels h 1
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hgRmono : StrictMono gR := strictMono_of_deriv_pos hgRd
  -- the second coordinate of the end of level `k` on the right boundary line
  let y : ℕ → ℝ := fun k =>
    if hk : ∃ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 ∧ κR e = k then
      (a hk.choose.1 (endParam hk.choose.2, 0)).1.2
    else 0
  have hy : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 →
      y (κR e) = (a e.1 (endParam e.2, 0)).1.2 := by
    intro e he
    have hk : ∃ e' : Fin m × Bool, ((a e'.1 (endParam e'.2, 0)).1.1 : ℝ) = 1 ∧ κR e' = κR e :=
      ⟨e, he, rfl⟩
    have hee : hk.choose = e :=
      eq_of_wallLevel_eq h hgRmono hgR.continuous hR1 hR2 hk.choose_spec.1 he hk.choose_spec.2
    show (if hk : ∃ e' : Fin m × Bool, ((a e'.1 (endParam e'.2, 0)).1.1 : ℝ) = 1 ∧
        κR e' = κR e then (a hk.choose.1 (endParam hk.choose.2, 0)).1.2 else 0) = _
    rw [dif_pos hk, hee]
  have hyex : ∀ k < NR, ∃ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 ∧
      y k = (a e.1 (endParam e.2, 0)).1.2 := by
    intro k hk
    obtain ⟨e, he, hκ, -⟩ := hR2 k hk k (by simp)
    exact ⟨e, he, hκ ▸ hy e he⟩
  -- the correction of the shift on the right boundary line
  obtain ⟨ρ, hρ, hρk⟩ := exists_contDiff_plateau NR fun k => y k - k
  -- on an end on the right boundary line the corrected shift vanishes
  have hshift : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 →
      ∀ p ∈ endSegment a e, τR p.2 + ρ (gR p.2) = 0 := by
    intro e he p hp
    obtain ⟨hk, hlev⟩ := hR1 e he
    obtain ⟨h1, h2⟩ := hlev p hp
    have hpy : p.1.2 = (a e.1 (endParam e.2, 0)).1.2 := by
      obtain ⟨s, hs', rfl⟩ := hp
      rw [(h.2.1 e.1 _ (endParam_mem e.2) s hs').2]
    rw [hρk _ hk _ h2, hy e he, ← hpy]
    linarith
  -- the wall move
  let B : ℝ → ℝ → ℝ := fun x z => cutLeft x * τL z + cutRight x * (τR z + ρ (gR z))
  let Z : ℝ → ℝ → ℝ := fun x z => cutLeft x * (gL z - z) + cutRight x * (gR z - z)
  have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2 :=
    ((contDiff_cutLeft.comp contDiff_fst).mul (hτL.comp contDiff_snd)).add
      ((contDiff_cutRight.comp contDiff_fst).mul
        ((hτR.comp contDiff_snd).add (hρ.comp (hgR.comp contDiff_snd))))
  have hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2 :=
    ((contDiff_cutLeft.comp contDiff_fst).mul
      ((hgL.comp contDiff_snd).sub contDiff_snd)).add
      ((contDiff_cutRight.comp contDiff_fst).mul
        ((hgR.comp contDiff_snd).sub contDiff_snd))
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x z, 0 < deriv (fun z' => z' + u * Z x z') z :=
    fun u hu x z => deriv_wallHeight_pos hgL hgR hgLd hgRd hu x z
  have hmonoZ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, StrictMono fun z => z + u * Z x z :=
    fun u hu x => strictMono_of_deriv_pos (hpos u hu x)
  -- over the collars the wall move is a shift and the change of heights by `g`
  have hFL : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ≤ 1 / 4 →
      wallMove B Z 1 p = ((p.1.1, p.1.2 + τL p.2), gL p.2) := by
    intro p hp
    have e1 : B p.1.1 p.2 = τL p.2 := by
      show cutLeft p.1.1 * τL p.2 + cutRight p.1.1 * (τR p.2 + ρ (gR p.2)) = _
      rw [cutLeft_of_le hp, cutRight_of_le (by linarith), one_mul, zero_mul, add_zero]
    have e2 : Z p.1.1 p.2 = gL p.2 - p.2 := by
      show cutLeft p.1.1 * (gL p.2 - p.2) + cutRight p.1.1 * (gR p.2 - p.2) = _
      rw [cutLeft_of_le hp, cutRight_of_le (by linarith), one_mul, zero_mul, add_zero]
    show ((p.1.1, p.1.2 + 1 * B p.1.1 p.2), p.2 + 1 * Z p.1.1 p.2) = _
    rw [e1, e2, one_mul, one_mul, add_sub_cancel]
  have hFR : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 3 / 4 ≤ (p.1.1 : ℝ) →
      wallMove B Z 1 p = ((p.1.1, p.1.2 + (τR p.2 + ρ (gR p.2))), gR p.2) := by
    intro p hp
    have e1 : B p.1.1 p.2 = τR p.2 + ρ (gR p.2) := by
      show cutLeft p.1.1 * τL p.2 + cutRight p.1.1 * (τR p.2 + ρ (gR p.2)) = _
      rw [cutLeft_of_ge (by linarith), cutRight_of_ge hp, one_mul, zero_mul, zero_add]
    have e2 : Z p.1.1 p.2 = gR p.2 - p.2 := by
      show cutLeft p.1.1 * (gL p.2 - p.2) + cutRight p.1.1 * (gR p.2 - p.2) = _
      rw [cutLeft_of_ge (by linarith), cutRight_of_ge hp, one_mul, zero_mul, zero_add]
    show ((p.1.1, p.1.2 + 1 * B p.1.1 p.2), p.2 + 1 * Z p.1.1 p.2) = _
    rw [e1, e2, one_mul, one_mul, add_sub_cancel]
  -- the shift along the ends: constant on the left line, zero on the right line
  have hBR : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 1 →
      ∀ s ∈ Icc (-1 : ℝ) 1,
        B (a e.1 (endParam e.2, s)).1.1 (a e.1 (endParam e.2, s)).2 = 0 := by
    intro e he s hs'
    have hx : ((a e.1 (endParam e.2, s)).1.1 : ℝ) = 1 := by
      rw [(h.2.1 e.1 _ (endParam_mem e.2) s hs').2, he]
    show cutLeft _ * τL _ + cutRight _ * (τR _ + ρ (gR _)) = 0
    rw [hx, cutLeft_of_ge (by norm_num), cutRight_of_ge (by norm_num), zero_mul, zero_add,
      one_mul]
    exact hshift e he _ ⟨s, hs', rfl⟩
  have hendB : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      B (a e.1 (endParam e.2, s)).1.1 (a e.1 (endParam e.2, s)).2 =
        B (a e.1 (endParam e.2, 0)).1.1 (a e.1 (endParam e.2, 0)).2 := by
    intro e s hs'
    have h1 := h.2.1 e.1 _ (endParam_mem e.2) s hs'
    have hx : ((a e.1 (endParam e.2, s)).1.1 : ℝ) = (a e.1 (endParam e.2, 0)).1.1 := by
      rw [h1.2]
    have hy' : (a e.1 (endParam e.2, s)).1.2 = (a e.1 (endParam e.2, 0)).1.2 := by rw [h1.2]
    have hps : a e.1 (endParam e.2, s) ∈ endSegment a e := ⟨s, hs', rfl⟩
    have hp0 : a e.1 (endParam e.2, 0) ∈ endSegment a e := ⟨0, h0, rfl⟩
    rcases (mem_boundary_strip_iff _).1 (h.2.1 e.1 _ (endParam_mem e.2) 0 h0).1 with hw | hw
    · have e1 := ((hL1 e hw).2 _ hps).1
      have e2 := ((hL1 e hw).2 _ hp0).1
      show cutLeft _ * τL _ + cutRight _ * (τR _ + ρ (gR _)) =
        cutLeft _ * τL _ + cutRight _ * (τR _ + ρ (gR _))
      rw [hx, hw, cutRight_of_le (by norm_num), zero_mul, zero_mul, add_zero, add_zero]
      congr 1
      linarith
    · rw [hBR e hw s hs', hBR e hw 0 h0]
  -- the wall move carries the tangle to tangles of the strip at all times
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i => wallMove B Z u ∘ c i) (fun j => wallMove B Z u ∘ a j) :=
    fun u hu => IsTangleParam.comp_wallMove h hB hZ (hpos u hu) hendB
  -- the ends stay in the end locus
  have hTX : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) X
      (fun i => wallMove B Z u ∘ c i) (fun j => wallMove B Z u ∘ a j) := by
    intro u hu
    refine (hT u hu).mono hXb fun j t ht => ?_
    obtain ⟨b, rfl⟩ : ∃ b, t = endParam b := by
      rcases ht with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    rcases (mem_boundary_strip_iff _).1 (h.2.1 j _ (endParam_mem b) 0 h0).1 with hw | hw
    · exact hXl _ hw
    · have e1 : (wallMove B Z u (a j (endParam b, 0))).1 = (a j (endParam b, 0)).1 := by
        show ((a j (endParam b, 0)).1.1, (a j (endParam b, 0)).1.2 +
          u * B (a j (endParam b, 0)).1.1 (a j (endParam b, 0)).2) = _
        rw [hBR (j, b) hw 0 h0, mul_zero, add_zero]
      show (wallMove B Z u (a j (endParam b, 0))).1 ∈ X
      rw [e1]
      exact (hX.2.1 j _ (endParam_mem b) 0 h0).1
  refine ⟨NL, NR, y, wallMove B Z 1, hT 1 h11, hTX 1 h11,
    hX.isotopicB_comp (contMDiff_wallMove hB hZ) (wallMove_zero B Z) hTX σ, hyex,
    fun q hq => ?_, fun q hq => ?_, fun j p hp hcase => ?_⟩
  · rw [TangleStack.bandSystemSet_comp]
    exact mem_image_iff_of_wallLevels (w := ⟨0, left_mem_Icc.2 zero_le_one⟩) (D := Iic δ)
      (F := wallMove B Z 1) h (Or.inl rfl) hL1 hL2 hs.left (fun _ => rfl)
      (fun p hp => hFL p (le_trans hp hs.le)) hq
  · -- the wall move followed by the inverse of the correction
    rw [TangleStack.bandSystemSet_comp]
    let T : (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ := fun p =>
      ((p.1.1, p.1.2 - ρ p.2), p.2)
    have hTinj : Injective T := by
      rintro ⟨⟨x, y₁⟩, z⟩ ⟨⟨x', y₂⟩, z'⟩ hpq
      simp only [T, Prod.mk.injEq] at hpq
      obtain ⟨⟨rfl, hy₁⟩, rfl⟩ := hpq
      have : y₁ = y₂ := by linarith
      rw [this]
    have hTF : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ∈ Ici (1 - δ) →
        (T ∘ wallMove B Z 1) p = ((p.1.1, p.1.2 + τR p.2), gR p.2) := by
      intro p hp
      have hp' : 3 / 4 ≤ (p.1.1 : ℝ) := by
        have := hs.le
        have : 1 - δ ≤ (p.1.1 : ℝ) := hp
        linarith
      show T (wallMove B Z 1 p) = _
      rw [hFR p hp']
      refine Prod.ext (Prod.ext rfl ?_) rfl
      show p.1.2 + (τR p.2 + ρ (gR p.2)) - ρ (gR p.2) = p.1.2 + τR p.2
      ring
    have key := mem_image_iff_of_wallLevels (w := ⟨1, right_mem_Icc.2 zero_le_one⟩)
      (D := Ici (1 - δ)) (F := T ∘ wallMove B Z 1) h (Or.inr rfl) hR1 hR2 hs.right
      (fun _ => rfl) hTF (q := T q) hq
    rw [image_comp, hTinj.mem_set_image] at key
    rw [key]
    refine exists_congr fun k => and_congr_right fun hk => and_congr_left fun hz => ?_
    have hz' : |q.2 - k| ≤ 1 / 4 := hz
    show q.1.2 - ρ q.2 = k ↔ q.1.2 = y k
    rw [hρk k hk _ hz']
    constructor <;> intro hh <;> linarith
  · have hF1 : ∀ q : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (wallMove B Z 1 q).1.1 = q.1.1 := fun _ => rfl
    have hcase' : (0 < ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) ≤ δ) ∨
        (1 - δ ≤ ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) < 1) := hcase
    obtain ⟨hv1, hv2, hv3⟩ := hs.vertical j p hp hcase'
    have hxs : ∀ s ∈ Icc (-1 : ℝ) 1, ((a j (p.1, s)).1.1 : ℝ) = (a j p).1.1 := fun s hs' => by
      rw [hv1 s hs']
    refine ⟨fun s hs' => ?_, fun s hs' s' hs'' hlt => ?_, hv3⟩
    · have hτ : B (a j (p.1, s)).1.1 (a j (p.1, s)).2 = B (a j p).1.1 (a j p).2 := by
        show cutLeft _ * τL _ + cutRight _ * (τR _ + ρ (gR _)) =
          cutLeft _ * τL _ + cutRight _ * (τR _ + ρ (gR _))
        rw [hxs s hs']
        rcases hcase' with ⟨-, hle⟩ | ⟨hge, -⟩
        · have e1 := shift_eq_of_wallLevels (w := ⟨0, left_mem_Icc.2 zero_le_one⟩)
            (D := Iic δ) h (Or.inl rfl) hL1 hs.left hp.1 (z₀ := (a j p).1) hle hv1 hs' hp.2
          rw [cutRight_of_le (by have := hs.le; linarith), zero_mul, zero_mul, add_zero,
            add_zero, e1]
        · obtain ⟨e, he, hseg⟩ := exists_end_of_vertical
            (w := ⟨1, right_mem_Icc.2 zero_le_one⟩) (D := Ici (1 - δ)) h (Or.inr rfl) hs.right
            hp.1 (z₀ := (a j p).1) hge hv1
          have e1 := hshift e he _ (hseg s hs')
          have e2 := hshift e he _ (hseg p.2 hp.2)
          simp only at e1 e2
          rw [cutLeft_of_ge (by have := hs.le; linarith), zero_mul, zero_mul, zero_add,
            zero_add, e1, e2]
      show ((a j (p.1, s)).1.1, (a j (p.1, s)).1.2 +
          1 * B (a j (p.1, s)).1.1 (a j (p.1, s)).2) =
        ((a j p).1.1, (a j p).1.2 + 1 * B (a j p).1.1 (a j p).2)
      rw [hτ, hv1 s hs']
    · have hh := hv2 hs' hs'' hlt
      show (a j (p.1, s)).2 + 1 * Z (a j (p.1, s)).1.1 _ <
        (a j (p.1, s')).2 + 1 * Z (a j (p.1, s')).1.1 _
      rw [hxs s hs', hxs s' hs'']
      exact hmonoZ 1 h11 _ hh

end Levels

end Bigon

end Skein
