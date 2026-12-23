/-
The strands of the cables of coloured banded points.
-/
import Canon.WRT.BandedPoints

/-!
# The strands of the cables of banded points

The strands of a cable are affine copies of its interval, disjoint from each other.  So the strands
of the cables of all the banded points of a surface are disjoint embedded smooth intervals.

## Main results

* `WRT.BandedPoints.cable_eq_cable`, `WRT.BandedPoints.contMDiffOn_cable`,
  `WRT.BandedPoints.mfderivWithin_cable_ne_zero`: the cables are embedded disjoint intervals.
-/

open scoped Manifold ContDiff
open BordismB Set Manifold

noncomputable section

namespace Skein

/-- The strands of a cable lie in the interval of the cable. -/
theorem cableStrand_mem_Icc {n : ℕ} (k : Fin n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    cableStrand n k t ∈ Icc (-1 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt k.2
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he : cableStrand n k t = -1 + (2 * (k : ℝ) + 1 + t / 2) / n := by
    unfold cableStrand cableCentre
    field_simp
    ring
  rw [he]
  constructor
  · have : (0 : ℝ) ≤ (2 * (k : ℝ) + 1 + t / 2) / n := div_nonneg (by linarith [ht.1]) hn.le
    linarith
  · have : (2 * (k : ℝ) + 1 + t / 2) / n ≤ 2 := by
      rw [div_le_iff₀ hn]
      linarith [ht.2]
    linarith

/-- The map of the strand number `k` of a cable is affine with slope `1 / (2 n)`. -/
theorem hasDerivAt_cableStrand {n : ℕ} (k : Fin n) (t : ℝ) :
    HasDerivAt (cableStrand n k) (1 / (2 * n)) t :=
  ((hasDerivAt_id t).div_const (2 * (n : ℝ))).const_add (cableCentre n k)

/-- The strands of a cable are disjoint. -/
theorem cableStrand_eq_cableStrand {n : ℕ} {k k' : Fin n} {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1) (h : cableStrand n k t = cableStrand n k' t') :
    k = k' ∧ t = t' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt k.2
  have e : 2 * (k : ℝ) + t / 2 = 2 * (k' : ℝ) + t' / 2 := by
    unfold cableStrand cableCentre at h
    field_simp at h
    linarith
  have hk : k = k' := by
    refine Fin.ext ?_
    rcases lt_trichotomy (k : ℕ) k' with hlt | heq | hlt
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
      linarith [ht.2, ht'.1]
    · exact heq
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      linarith [ht'.2, ht.1]
  subst hk
  exact ⟨rfl, by linarith⟩

end Skein

namespace WRT.BandedPoints

variable {S : ExtendedSurface} {P : BandedPoints S}

variable (P) in
/-- The strands of the cables are smooth. -/
theorem contMDiffOn_cable (j : Fin P.strandCount) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (P.cable j) (Icc (-1) 1) :=
  (P.contMDiffOn_interval _).comp
    (contDiff_const.add (contDiff_id.div_const _)).contMDiff.contMDiffOn
    fun _ ht => Skein.cableStrand_mem_Icc _ ht

variable (P) in
/-- The velocity of a strand of a cable vanishes nowhere. -/
theorem mfderivWithin_cable_ne_zero (j : Fin P.strandCount) :
    ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (P.cable j) (Icc (-1) 1) t ≠ 0 := by
  intro t ht hz
  obtain ⟨x, hx⟩ : ∃ x, x = finSigmaFinEquiv.symm j := ⟨_, rfl⟩
  have hc : P.cable j = P.interval x.1 ∘ Skein.cableStrand _ x.2 := by subst hx; rfl
  have hmem := Skein.cableStrand_mem_Icc x.2 ht
  have hs : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Skein.cableStrand _ x.2) (Icc (-1 : ℝ) 1) t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / (2 * (P.colour x.1 : ℝ)))) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      (Skein.hasDerivAt_cableStrand x.2 t).hasFDerivAt.hasFDerivWithinAt
  have hd := (((P.contMDiffOn_interval x.1 _ hmem).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp t hs
    fun _ hu => Skein.cableStrand_mem_Icc x.2 hu).mfderivWithin
    ((uniqueDiffOn_Icc (by norm_num)).uniqueMDiffOn t ht)
  rw [hc] at hz
  obtain ⟨A, hA⟩ : ∃ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), A = mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2)
      (P.interval x.1) (Icc (-1) 1) (Skein.cableStrand _ x.2 t) := ⟨_, rfl⟩
  have h1 : A ((1 : ℝ) • (1 / (2 * (P.colour x.1 : ℝ)))) = 0 := by
    subst hA
    exact congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => B 1) (hd.symm.trans hz)
  rw [one_smul, ← mul_one (1 / (2 * (P.colour x.1 : ℝ))), ← smul_eq_mul, map_smul,
    smul_eq_zero] at h1
  have h2 : A = 0 := ContinuousLinearMap.ext_ring (h1.resolve_left
    (one_div_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 x.2.pos.ne'))))
  exact P.mfderivWithin_interval_ne_zero x.1 _ hmem (hA.symm.trans h2)

/-- The strands of the cables are disjoint embedded intervals. -/
theorem cable_eq_cable {j j' : Fin P.strandCount} {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1) (h : P.cable j t = P.cable j' t') : j = j' ∧ t = t' := by
  have key : ∀ x x' : Σ i, Fin (P.colour i),
      P.interval x.1 (Skein.cableStrand _ x.2 t) = P.interval x'.1 (Skein.cableStrand _ x'.2 t') →
        x = x' ∧ t = t' := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ he
    obtain ⟨rfl, hst⟩ := P.interval_injective i i' _ (Skein.cableStrand_mem_Icc k ht) _
      (Skein.cableStrand_mem_Icc k' ht') he
    obtain ⟨rfl, rfl⟩ := Skein.cableStrand_eq_cableStrand ht ht' hst
    exact ⟨rfl, rfl⟩
  obtain ⟨hx, htt⟩ := key _ _ h
  exact ⟨finSigmaFinEquiv.symm.injective hx, htt⟩

end WRT.BandedPoints
