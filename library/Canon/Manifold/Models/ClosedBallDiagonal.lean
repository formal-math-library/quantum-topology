/-
Arcs of the closed unit disc joining `west` to `east`: the diameter bent onto a half of the
boundary circle.
-/
import Canon.Manifold.Models.ClosedBallBoundaryArc

/-!
# Bending the diameter of the closed unit disc onto a half circle

A family of arcs of the closed unit disc, one for each parameter `s` in `[0, 1]`, read from a
smooth map of the plane `(s, t) ↦ Γ s t` with values in the disc, is a smooth map of the square
`[0, 1] × [0, 1]`.

## Main definitions and results

* `Manifold.ClosedBall.contMDiff_arcFamily`: a smooth family of plane paths in the disc gives a
  smooth map of the square into the closed disc.
* `Manifold.ClosedBall.south`: the point `(0, -1)` of the boundary circle.
* `Manifold.ClosedBall.bendPath`, `Manifold.ClosedBall.bendArc`: for a sign `ε`, the family of
  arcs from `west` to `east` which starts at the diameter and ends at the half of the boundary
  circle on the side of `(0, ε)`. Every arc of the family is smooth with injective differential,
  and injective, and it stays on the side of `(0, ε)` of the horizontal axis.
* `Manifold.ClosedBall.exists_eq_north_or_eq_south`: a path in the boundary circle from `west`
  to `east` passes through `north` or through `south`.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold.ClosedBall

/-- A family of arcs of the closed unit disc along plane paths `Γ s`, `s ∈ [0, 1]`, which depend
smoothly on the pair of the two parameters, is a smooth map of the square `[0, 1] × [0, 1]` into
the disc. -/
theorem contMDiff_arcFamily {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΓ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Γ s t‖ ≤ 1)
    (hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 q.2) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞
      fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => arc (Γ p.1) (hΓ p.1 p.1.2) p.2 := by
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
    contMDiff_subtypeVal_Icc.prodMap contMDiff_subtypeVal_Icc
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun q : ℝ × ℝ => Γ q.1 q.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hsm.contMDiff
  exact contMDiff_mk (m := ⊤) (h2.comp h1) fun p => hΓ p.1 p.1.2 p.2 p.2.2

/-- The point `(0, -1)` of the boundary circle. -/
noncomputable def south : ClosedBall 2 :=
  mk (-EuclideanSpace.single 1 1) (by simp)

/-- The point `south` is on the boundary circle. -/
theorem norm_val_south : ‖south.val‖ = 1 := by simp [south]

/-- The half circle path `t ↦ (-cos (π t), ε sin (π t))` from `(-1, 0)` to `(1, 0)`, through
`(0, ε)`. -/
noncomputable def sidePath (ε t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-Real.cos (π * t)) • EuclideanSpace.single 0 1 +
    (ε * Real.sin (π * t)) • EuclideanSpace.single 1 1

/-- The first coordinate of the half circle path. -/
theorem sidePath_apply_zero (ε t : ℝ) : sidePath ε t 0 = -Real.cos (π * t) := by
  simp [sidePath]

/-- The second coordinate of the half circle path. -/
theorem sidePath_apply_one (ε t : ℝ) : sidePath ε t 1 = ε * Real.sin (π * t) := by
  simp [sidePath]

/-- For a sign `ε` the half circle path stays on the unit circle. -/
theorem norm_sidePath {ε : ℝ} (hε : ε ^ 2 = 1) (t : ℝ) : ‖sidePath ε t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, sidePath_apply_zero, sidePath_apply_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq, mul_pow, hε, one_mul,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The half circle path is smooth. -/
theorem contDiff_sidePath (ε : ℝ) : ContDiff ℝ ∞ (sidePath ε) :=
  ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg.smul contDiff_const).add
    ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).smul
      contDiff_const)

/-- The velocity of the half circle path. -/
theorem hasDerivAt_sidePath (ε t : ℝ) :
    HasDerivAt (sidePath ε)
      ((Real.sin (π * t) * π) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (ε * (Real.cos (π * t) * π)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => π * s) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have h2 : HasDerivAt (fun s : ℝ => -Real.cos (π * s)) (Real.sin (π * t) * π) t := by
    have h4 : HasDerivAt (fun s : ℝ => -Real.cos (π * s)) (-(-Real.sin (π * t) * π)) t :=
      ((Real.hasDerivAt_cos _).comp t h1).neg
    rwa [neg_mul, neg_neg] at h4
  have h3 : HasDerivAt (fun s : ℝ => ε * Real.sin (π * s)) (ε * (Real.cos (π * t) * π)) t :=
    ((Real.hasDerivAt_sin _).comp t h1).const_mul ε
  exact (h2.smul_const _).add (h3.smul_const _)

/-- The plane path number `s` of the family bending the diameter onto a half circle: the point
`(1 - s) (2 t - 1, 0) + s (-cos (π t), ε sin (π t))`. -/
noncomputable def bendPath (ε s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - s) • diameterPath t + s • sidePath ε t

/-- The first coordinate of the bent path. -/
theorem bendPath_apply_zero (ε s t : ℝ) :
    bendPath ε s t 0 = (1 - s) * (2 * t - 1) + s * -Real.cos (π * t) := by
  simp [bendPath, diameterPath, sidePath_apply_zero]

/-- The second coordinate of the bent path. -/
theorem bendPath_apply_one (ε s t : ℝ) : bendPath ε s t 1 = s * (ε * Real.sin (π * t)) := by
  simp [bendPath, diameterPath, sidePath_apply_one]

/-- For a sign `ε` and parameters between `0` and `1` the bent paths stay in the closed unit
disc. -/
theorem norm_bendPath_le {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖bendPath ε s t‖ ≤ 1 := fun s hs t ht => by
  have h1 : ‖(1 - s) • diameterPath t‖ ≤ 1 - s := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
    exact mul_le_of_le_one_right (sub_nonneg.2 hs.2) (norm_diameterPath_le t ht)
  have h2 : ‖s • sidePath ε t‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs.1, norm_sidePath hε, mul_one]
  calc ‖bendPath ε s t‖ ≤ ‖(1 - s) • diameterPath t‖ + ‖s • sidePath ε t‖ := norm_add_le _ _
    _ ≤ (1 - s) + s := by rw [h2]; linarith
    _ = 1 := by ring

/-- The bent paths depend smoothly on the pair of the two parameters. -/
theorem contDiff_bendPath (ε : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => bendPath ε q.1 q.2 :=
  ((contDiff_const.sub contDiff_fst).smul (contDiff_diameterPath.comp contDiff_snd)).add
    (contDiff_fst.smul ((contDiff_sidePath ε).comp contDiff_snd))

/-- Every bent path is smooth. -/
theorem contDiff_bendPath_right (ε s : ℝ) : ContDiff ℝ ∞ (bendPath ε s) :=
  (contDiff_diameterPath.const_smul (1 - s)).add ((contDiff_sidePath ε).const_smul s)

/-- The velocity of a bent path. -/
theorem hasDerivAt_bendPath (ε s t : ℝ) :
    HasDerivAt (bendPath ε s)
      ((1 - s) • ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        s • ((Real.sin (π * t) * π) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (ε * (Real.cos (π * t) * π)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) t :=
  ((hasDerivAt_diameterPath t).const_smul (1 - s)).add ((hasDerivAt_sidePath ε t).const_smul s)

/-- For a sign `ε` and parameters between `0` and `1` the velocity of a bent path is never
zero. -/
theorem deriv_bendPath_ne_zero {ε : ℝ} (hε : ε ^ 2 = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : deriv (bendPath ε s) t ≠ 0 := fun h => by
  rw [(hasDerivAt_bendPath ε s t).deriv] at h
  have h0 : (1 - s) * 2 + s * (Real.sin (π * t) * π) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : s * (ε * (Real.cos (π * t) * π)) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have hpi := Real.pi_pos
  have hsin : 0 ≤ Real.sin (π * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le ht.1) (by nlinarith [ht.2])
  have h3 : 0 ≤ s * (Real.sin (π * t) * π) := mul_nonneg hs.1 (mul_nonneg hsin hpi.le)
  have hs1 : s = 1 := by nlinarith [hs.2]
  subst hs1
  have h4 : Real.sin (π * t) = 0 := by
    rcases mul_eq_zero.1 (by linarith : Real.sin (π * t) * π = 0) with h5 | h5
    · exact h5
    · exact absurd h5 hpi.ne'
  have hε0 : ε ≠ 0 := fun h5 => by rw [h5] at hε; norm_num at hε
  have h5 : Real.cos (π * t) = 0 := by
    rw [one_mul] at h1
    rcases mul_eq_zero.1 h1 with h6 | h6
    · exact absurd h6 hε0
    · rcases mul_eq_zero.1 h6 with h7 | h7
      · exact h7
      · exact absurd h7 hpi.ne'
  have h6 := Real.cos_sq_add_sin_sq (π * t)
  rw [h4, h5] at h6
  norm_num at h6

/-- For a parameter `s` between `0` and `1`, the first coordinate of the bent path number `s`
increases strictly on `[0, 1]`. -/
theorem strictMonoOn_bendPath_apply_zero (ε : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => bendPath ε s t 0) (Icc (0 : ℝ) 1) := fun t ht t' ht' htt' => by
  change bendPath ε s t 0 < bendPath ε s t' 0
  rw [bendPath_apply_zero, bendPath_apply_zero]
  have hpi := Real.pi_pos
  have hcos : Real.cos (π * t') < Real.cos (π * t) :=
    Real.strictAntiOn_cos ⟨mul_nonneg hpi.le ht.1, by nlinarith [ht.2]⟩
      ⟨mul_nonneg hpi.le ht'.1, by nlinarith [ht'.2]⟩ (mul_lt_mul_of_pos_left htt' hpi)
  rcases hs.2.eq_or_lt with rfl | hs1
  · linarith
  · nlinarith [hs.1]

/-- Every bent path starts at the point `(-1, 0)`. -/
theorem bendPath_zero_right (ε s : ℝ) : bendPath ε s 0 = -EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i
  · simp [bendPath_apply_zero]
    ring
  · simp [bendPath_apply_one]

/-- Every bent path ends at the point `(1, 0)`. -/
theorem bendPath_one_right (ε s : ℝ) : bendPath ε s 1 = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i
  · simp [bendPath_apply_zero]
    ring
  · simp [bendPath_apply_one]

/-- The arc number `s` of the family bending the diameter onto the half of the boundary circle
on the side of `(0, ε)`. -/
noncomputable def bendArc {ε : ℝ} (hε : ε ^ 2 = 1) (s : Icc (0 : ℝ) 1) :
    Icc (0 : ℝ) 1 → ClosedBall 2 :=
  arc (bendPath ε s) (norm_bendPath_le hε s s.2)

/-- The family of bent arcs is a smooth map of the square into the disc. -/
theorem contMDiff_bendArc {ε : ℝ} (hε : ε ^ 2 = 1) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞
      fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => bendArc hε p.1 p.2 :=
  contMDiff_arcFamily (norm_bendPath_le hε) (contDiff_bendPath ε)

/-- Every bent arc is a smooth map of the interval into the disc. -/
theorem contMDiff_bendArc_right {ε : ℝ} (hε : ε ^ 2 = 1) (s : Icc (0 : ℝ) 1) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (bendArc hε s) :=
  contMDiff_arc _ (contDiff_bendPath_right ε s)

/-- The differential of every bent arc is injective at every point, end points included. -/
theorem injective_mfderiv_bendArc {ε : ℝ} (hε : ε ^ 2 = 1) (s t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (bendArc hε s) t) :=
  injective_mfderiv_arc _ (contDiff_bendPath_right ε s) t (deriv_bendPath_ne_zero hε s.2 t.2)

/-- Every bent arc is injective. -/
theorem injective_bendArc {ε : ℝ} (hε : ε ^ 2 = 1) (s : Icc (0 : ℝ) 1) :
    Function.Injective (bendArc hε s) := by
  intro t t' htt'
  have h : bendPath ε s t 0 = bendPath ε s t' 0 :=
    congrArg (fun p : ClosedBall 2 => p.val 0) htt'
  exact Subtype.ext ((strictMonoOn_bendPath_apply_zero ε s.2).injOn t.2 t'.2 h)

/-- The first bent arc is the diameter. -/
theorem bendArc_zero {ε : ℝ} (hε : ε ^ 2 = 1) (t : Icc (0 : ℝ) 1) :
    bendArc hε 0 t = diameter t := by
  refine ext ?_
  change bendPath ε 0 t = diameterPath t
  simp [bendPath]

/-- The last bent arc lies on the boundary circle. -/
theorem norm_val_bendArc_one {ε : ℝ} (hε : ε ^ 2 = 1) (t : Icc (0 : ℝ) 1) :
    ‖(bendArc hε 1 t).val‖ = 1 := by
  change ‖bendPath ε 1 t‖ = 1
  rw [bendPath, sub_self, zero_smul, zero_add, one_smul, norm_sidePath hε]

/-- Every bent arc starts at `west`. -/
theorem bendArc_bot {ε : ℝ} (hε : ε ^ 2 = 1) (s : Icc (0 : ℝ) 1) : bendArc hε s 0 = west :=
  ext (bendPath_zero_right ε s)

/-- Every bent arc ends at `east`. -/
theorem bendArc_top {ε : ℝ} (hε : ε ^ 2 = 1) (s : Icc (0 : ℝ) 1) : bendArc hε s 1 = east :=
  ext (bendPath_one_right ε s)

/-- The bent arcs stay on the side of `(0, ε)` of the horizontal axis: they do not pass through
a point whose second coordinate has the sign opposite to `ε`. -/
theorem bendArc_ne_of_mul_neg {ε : ℝ} (hε : ε ^ 2 = 1) (s t : Icc (0 : ℝ) 1) {p : ClosedBall 2}
    (hp : ε * p.val 1 < 0) : bendArc hε s t ≠ p := fun h => by
  have h1 : bendPath ε s t 1 = p.val 1 := congrArg (fun q : ClosedBall 2 => q.val 1) h
  rw [bendPath_apply_one] at h1
  have hpi := Real.pi_pos
  have hsin : 0 ≤ Real.sin (π * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le t.2.1) (by nlinarith [t.2.2])
  have h2 : ε * p.val 1 = (s : ℝ) * Real.sin (π * t) := by
    rw [← h1]
    linear_combination ((s : ℝ) * Real.sin (π * t)) * hε
  have h3 : 0 ≤ (s : ℝ) * Real.sin (π * t) := mul_nonneg s.2.1 hsin
  linarith

/-- The points of a bent arc other than its two ends are neither `west` nor `east`. -/
theorem bendArc_notMem_pair {ε : ℝ} (hε : ε ^ 2 = 1) (s t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t)
    (h1 : (t : ℝ) < 1) : bendArc hε s t ∉ ({west, east} : Set (ClosedBall 2)) := by
  rintro (h | h)
  · rw [← bendArc_bot hε s] at h
    exact h0.ne' (congrArg Subtype.val (injective_bendArc hε s h))
  · rw [mem_singleton_iff, ← bendArc_top hε s] at h
    exact h1.ne (congrArg Subtype.val (injective_bendArc hε s h))

/-- **A path in the boundary circle from `west` to `east` passes through `north` or through
`south`**, at a parameter strictly between `0` and `1`. -/
theorem exists_eq_north_or_eq_south {β : Icc (0 : ℝ) 1 → ClosedBall 2} (hβ : Continuous β)
    (hb : ∀ t, ‖(β t).val‖ = 1) (h0 : β 0 = west) (h1 : β 1 = east) :
    ∃ t : Icc (0 : ℝ) 1, (0 : ℝ) < t ∧ (t : ℝ) < 1 ∧ (β t = north ∨ β t = south) := by
  have hf : Continuous fun t : Icc (0 : ℝ) 1 => (β t).val 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_val.comp hβ)
  have hf0 : (β 0).val 0 = -1 := by rw [h0]; simp [west]
  have hf1 : (β 1).val 0 = 1 := by rw [h1]; simp [east]
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range fun t : Icc (0 : ℝ) 1 => (β t).val 0 :=
    intermediate_value_univ 0 1 hf
      ⟨by change (β 0).val 0 ≤ 0; rw [hf0]; norm_num,
        by change 0 ≤ (β 1).val 0; rw [hf1]; norm_num⟩
  have ht' : (β t).val 0 = 0 := ht
  have ht0 : (0 : ℝ) < t := by
    refine lt_of_le_of_ne t.2.1 fun h2 => ?_
    rw [show t = 0 from Subtype.ext h2.symm, hf0] at ht'
    norm_num at ht'
  have ht1 : (t : ℝ) < 1 := by
    refine lt_of_le_of_ne t.2.2 fun h2 => ?_
    rw [show t = 1 from Subtype.ext h2, hf1] at ht'
    norm_num at ht'
  have hn := hb t
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, ht', Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, Real.sqrt_eq_one] at hn
  have hy : (β t).val 1 = 1 ∨ (β t).val 1 = -1 := by
    have h2 : ((β t).val 1 - 1) * ((β t).val 1 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ⟨t, ht0, ht1, hy.imp (fun h2 => ext ?_) fun h2 => ext ?_⟩
  · ext i
    fin_cases i
    · simpa [north] using ht'
    · simpa [north] using h2
  · ext i
    fin_cases i
    · simpa [south] using ht'
    · simpa [south] using h2

end Manifold.ClosedBall
