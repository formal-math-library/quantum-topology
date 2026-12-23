import Canon.Lemmas.FurtherTheory.HandleCycles.Existence
import Canon.Lemmas.FurtherTheory.HandleCycles.Pattern
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.SmoothLoopTwist
import Canon.Lemmas.Surface.TypeNonseparatingCurve

/-!
# Twists about the cycles of the handles

The cycles of the handles of the standard surface are smooth loops, so there are right-handed twists
about them.

## Main results

* `StatementNotions.exists_isHandleCycles_standard`
-/

open Set Function Surface Surface.StandardModel Surface.StandardCut FurtherTheory.HandleCycles
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

/-- **A smooth closed curve over a segment** of the holed disc, along which the profile is
`1 - u ^ 2` times a positive factor. -/
theorem isSmoothLoop_segment {g : ℕ} {x₀ x₁ y₀ y₁ : ℝ} (hne : x₁ ≠ 0 ∨ y₁ ≠ 0) {R : ℝ → ℝ}
    (hR : ContDiff ℝ ∞ R)
    (hprof : ∀ u, profile g (x₀ + x₁ * u) (y₀ + y₁ * u) = (1 - u ^ 2) * R u)
    (hpos : ∀ u ∈ Icc (-1 : ℝ) 1, 0 < R u) :
    IsSmoothLoop (𝓡 2) {q : standard g | ∃ u ∈ Icc (-1 : ℝ) 1,
      (q : EuclideanSpace ℝ (Fin 3)) 0 = x₀ + x₁ * u ∧
        (q : EuclideanSpace ℝ (Fin 3)) 1 = y₀ + y₁ * u} := by
  have hR' : ∀ t, 0 < R (Real.cos t) := fun t => hpos _ (Real.cos_mem_Icc t)
  let z : ℝ → ℝ := fun t => Real.sin t * √(R (Real.cos t))
  let F : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    !₂[x₀ + x₁ * Real.cos t, y₀ + y₁ * Real.cos t, z t]
  have hmem : ∀ t, F t ∈ standard g := fun t => by
    change z t ^ 2 = profile g (x₀ + x₁ * Real.cos t) (y₀ + y₁ * Real.cos t)
    rw [hprof, mul_pow, Real.sq_sqrt (hR' t).le, Real.sin_sq]
  let γ : ℝ → standard g := fun t => ⟨F t, hmem t⟩
  have hsq : ContDiff ℝ ∞ fun t => √(R (Real.cos t)) :=
    (hR.comp Real.contDiff_cos).sqrt fun t => (hR' t).ne'
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
    · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
    · exact Real.contDiff_sin.mul hsq
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := contMDiff_standard_of_comp_val g hF.contMDiff
  have hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0 := by
    intro t h0
    have hF0 : fderiv ℝ F t = 0 := by
      have hc := mfderiv_comp t ((contMDiff_standard_val g).mdifferentiableAt (x := γ t) (by simp))
        (hsm.mdifferentiableAt (x := t) (by simp))
      rw [h0, ContinuousLinearMap.comp_zero] at hc
      rw [← mfderiv_eq_fderiv]
      exact hc
    have hdF := (hF.differentiable (by simp) t).hasFDerivAt
    rw [hF0] at hdF
    have hk : ∀ k : Fin 3, HasDerivAt (fun t => F t k) 0 t := fun k => by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp t hdF).hasDerivAt
      simp only [ContinuousLinearMap.comp_zero, zero_apply] at h
      exact h
    have hcos := Real.hasDerivAt_cos t
    have hsin : Real.sin t = 0 := by
      rcases hne with h | h
      · simpa [h] using (hk 0).unique ((hcos.const_mul x₁).const_add x₀)
      · simpa [h] using (hk 1).unique ((hcos.const_mul y₁).const_add y₀)
    have h2 := (hk 2).unique
      ((Real.hasDerivAt_sin t).mul (hsq.differentiable (by simp) t).hasDerivAt)
    rw [hsin, zero_mul, add_zero, eq_comm, mul_eq_zero] at h2
    rcases h2 with h | h
    · simpa [h, hsin] using Real.sin_sq_add_cos_sq t
    · exact (Real.sqrt_pos.2 (hR' t)).ne' h
  have hcoord : ∀ s t, γ s = γ t → ∀ k, F s k = F t k := fun s t h k =>
    congrArg (fun q : standard g => (q : EuclideanSpace ℝ (Fin 3)) k) h
  convert isSmoothLoop_range_of_periodic hsm (fun t => Subtype.ext (by simp [γ, F, z])) hd
    (fun s t h => ?_) using 1
  · ext q
    constructor
    · rintro ⟨u, hu, h0, h1⟩
      have hz : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = z (Real.arccos u) ^ 2 := by
        have hq : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = profile g _ _ := q.2
        rw [hq, h0, h1, hprof, mul_pow, Real.cos_arccos hu.1 hu.2, Real.sq_sqrt (hpos u hu).le,
          Real.sin_sq, Real.cos_arccos hu.1 hu.2]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with h2 | h2
      · refine ⟨Real.arccos u, Subtype.ext (PiLp.ext fun k => ?_)⟩
        fin_cases k
        · simp [γ, F, h0, Real.cos_arccos hu.1 hu.2]
        · simp [γ, F, h1, Real.cos_arccos hu.1 hu.2]
        · exact h2.symm
      · refine ⟨-Real.arccos u, Subtype.ext (PiLp.ext fun k => ?_)⟩
        fin_cases k
        · simp [γ, F, h0, Real.cos_arccos hu.1 hu.2]
        · simp [γ, F, h1, Real.cos_arccos hu.1 hu.2]
        · refine Eq.trans ?_ h2.symm
          simp [γ, F, z]
    · rintro ⟨t, rfl⟩
      exact ⟨Real.cos t, Real.cos_mem_Icc t, rfl, rfl⟩
  · have hcos : Real.cos s = Real.cos t := by
      rcases hne with h' | h'
      · exact mul_left_cancel₀ h' (add_left_cancel (hcoord s t h 0))
      · exact mul_left_cancel₀ h' (add_left_cancel (hcoord s t h 1))
    have hsin : Real.sin s = Real.sin t := by
      have h2 : Real.sin s * √(R (Real.cos s)) = Real.sin t * √(R (Real.cos t)) := hcoord s t h 2
      rw [hcos] at h2
      exact mul_right_cancel₀ (Real.sqrt_pos.2 (hR' t)).ne' h2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
    exact ⟨k, by rw [hk]; ring⟩

/-- The curve across a hole on one side is a smooth loop. -/
theorem isSmoothLoop_across {g : ℕ} (k : Fin g) {s : ℝ} (hs : s ^ 2 = 1) :
    IsSmoothLoop (𝓡 2) (across g k s) := by
  have hr := holeRadius_pos k
  have hlt := holeRadius_lt_ovalTop k
  have hT : ovalTop k ^ 2 = 1 - holeCentre g k ^ 2 :=
    Real.sq_sqrt (by linarith [holeCentre_sq_lt_one k])
  have hc : ∀ i ≠ k, 0 < (holeCentre g k - holeCentre g i) ^ 2 := fun i hi =>
    sq_pos_iff.2 (abs_pos.1 ((mul_pos three_pos hr).trans
      (three_radius_lt_abs_centre_sub hi.symm)))
  set c := holeCentre g k
  set r := holeRadius g
  set T := ovalTop k
  have hsq : ∀ a : ℝ, (s * a) ^ 2 = a ^ 2 := fun a => by rw [mul_pow, hs, one_mul]
  let w : ℝ → ℝ := fun u => (r + T) / 2 + (T - r) / 2 * u
  have hy : ∀ u, s * ((r + T) / 2) + s * ((T - r) / 2) * u = s * w u := fun u => by
    simp only [w]; ring
  convert isSmoothLoop_segment (g := g) (x₀ := c) (x₁ := 0) (y₀ := s * ((r + T) / 2))
    (y₁ := s * ((T - r) / 2)) (.inr (mul_ne_zero (fun h => by norm_num [h] at hs) (by linarith)))
    (R := fun u => ((T - r) / 2) ^ 2 * ((w u + r) * (T + w u)) *
      ∏ i ∈ Finset.univ.erase k, hole g i c (s * w u)) ?_ (fun u => ?_) (fun u hu => ?_) using 1
  · ext q
    simp only [hy, zero_mul, add_zero, mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1⟩
      obtain ⟨hd, hh⟩ := coord_nonneg q
      have hk := hh k
      rw [hole_eq, h0, sub_self, ← hsq] at hk
      rw [h0, ← hsq ((q : EuclideanSpace ℝ (Fin 3)) 1)] at hd
      have h2 : 0 < T - r := by linarith
      refine ⟨(s * (q : EuclideanSpace ℝ (Fin 3)) 1 - (r + T) / 2) / ((T - r) / 2), ⟨?_, ?_⟩, h0,
        ?_⟩
      · rw [le_div_iff₀ (by linarith)]
        nlinarith
      · rw [div_le_one (by linarith)]
        nlinarith
      · simp only [w]
        rw [mul_div_cancel₀ _ (by linarith)]
        linear_combination (-(q : EuclideanSpace ℝ (Fin 3)) 1) * hs
    · rintro ⟨u, ⟨h1, h2⟩, h0, hq⟩
      refine ⟨h0, ?_⟩
      rw [hq, ← mul_assoc, ← sq, hs, one_mul]
      simp only [w]
      nlinarith
  · unfold hole
    fun_prop
  · rw [hy, zero_mul, add_zero, profile_eq_hole_mul_cofactor k, hole_eq, cofactor, hsq]
    have h1 : (c - c) ^ 2 + w u ^ 2 - r ^ 2 = (T - r) / 2 * (1 + u) * (w u + r) := by
      simp only [w]; ring
    have h2 : 1 - c ^ 2 - w u ^ 2 = (T - r) / 2 * (1 - u) * (T + w u) := by
      rw [← hT]; simp only [w]; ring
    change ((c - c) ^ 2 + w u ^ 2 - r ^ 2) * _ = _
    rw [h1, h2]
    ring
  · have h1 : r ≤ w u := by
      have := hu.1
      simp only [w]
      nlinarith
    refine mul_pos (mul_pos (pow_pos (by linarith) 2) (mul_pos (by linarith) (by linarith)))
      (Finset.prod_pos fun i hi => ?_)
    have := hc i (Finset.ne_of_mem_erase hi)
    rw [hole_eq, hsq]
    nlinarith

/-- The curve over the gap before a hole is a smooth loop. -/
theorem isSmoothLoop_gap {g : ℕ} {k : Fin g} (hk : (k : ℕ) ≠ 0) : IsSmoothLoop (𝓡 2) (gap g k) := by
  obtain ⟨l, hl⟩ : ∃ l : Fin g, (l : ℕ) + 1 = k := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
  have hr := holeRadius_pos k
  have h6 := two_div_eq k
  have hlk := holeCentre_pred hl
  have h3 := centre_add_two_radius_lt_one k
  have h4 := neg_one_lt_centre_sub_two_radius l
  have hik : ∀ i ≠ k, 3 * holeRadius g < |holeCentre g i - holeCentre g k| := fun i hi =>
    three_radius_lt_abs_centre_sub hi
  have hil : ∀ i ≠ l, 3 * holeRadius g < |holeCentre g i - holeCentre g l| := fun i hi =>
    three_radius_lt_abs_centre_sub hi
  rw [h6] at hlk
  have hle : ∀ i, i ≠ k → i ≠ l → holeCentre g i < holeCentre g l - 3 * holeRadius g ∨
      holeCentre g k + 3 * holeRadius g < holeCentre g i := fun i h1 h2 => by
    rcases lt_or_ge i k with h | h
    · have h5 := holeCentre_le_of_le (show i ≤ l from Fin.le_def.2 (by
        have := Fin.lt_def.1 h; omega))
      have := hil i h2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at this
      exact .inl (by linarith)
    · have h5 := holeCentre_le_of_le h
      have := hik i h1
      rw [abs_of_nonneg (by linarith)] at this
      exact .inr (by linarith)
  change holeCentre g k + 2 * holeRadius g < 1 at h3
  change -1 < holeCentre g l - 2 * holeRadius g at h4
  set c := holeCentre g k
  set r := holeRadius g
  let x : ℝ → ℝ := fun u => c - 3 * r + 2 * r * u
  have hkl : l ∈ Finset.univ.erase k :=
    Finset.mem_erase.2 ⟨fun h => by simp [h] at hl, Finset.mem_univ l⟩
  convert isSmoothLoop_segment (g := g) (x₀ := c - 3 * r) (x₁ := 2 * r) (y₀ := 0) (y₁ := 0)
    (.inl (by positivity))
    (R := fun u => (2 * r) ^ 2 * ((c + r - x u) * (x u - c + 7 * r)) * ((1 - x u ^ 2) *
      ∏ i ∈ (Finset.univ.erase k).erase l, hole g i (x u) 0)) ?_ (fun u => ?_) (fun u hu => ?_)
    using 1
  · ext q
    simp only [zero_mul, add_zero, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h5⟩
      obtain ⟨-, hh⟩ := coord_nonneg q
      have hk := hh k
      have hl := hh l
      rw [hole_eq, h1] at hk hl
      rw [hlk] at hl
      change 0 ≤ (_ - c) ^ 2 + 0 ^ 2 - r ^ 2 at hk
      change 0 ≤ (_ - (c - 6 * r)) ^ 2 + 0 ^ 2 - r ^ 2 at hl
      rw [h6] at h2
      change c - 6 * r < _ at h2
      change _ < c at h5
      refine ⟨((q : EuclideanSpace ℝ (Fin 3)) 0 - (c - 3 * r)) / (2 * r), ⟨?_, ?_⟩, ?_, h1⟩
      · rw [le_div_iff₀ (by linarith)]
        nlinarith
      · rw [div_le_one (by linarith)]
        nlinarith
      · rw [mul_div_cancel₀ _ (by linarith)]
        ring
    · rintro ⟨u, ⟨h1, h2⟩, h0, hq⟩
      refine ⟨hq, ?_, ?_⟩
      · rw [h0, h6]
        change c - 6 * r < _
        nlinarith
      · rw [h0]
        change _ < c
        nlinarith
  · unfold hole
    fun_prop
  · rw [zero_mul, add_zero, profile_eq,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← Finset.mul_prod_erase _ _ hkl, hole_eq,
      hole_eq, hlk]
    change (1 - x u ^ 2 - 0 ^ 2) * (((x u - c) ^ 2 + 0 ^ 2 - r ^ 2) *
      (((x u - (c - 6 * r)) ^ 2 + 0 ^ 2 - r ^ 2) * _)) = _
    have h1 : (x u - c) ^ 2 + 0 ^ 2 - r ^ 2 = 2 * r * (1 - u) * (c + r - x u) := by
      simp only [x]; ring
    have h2 : (x u - (c - 6 * r)) ^ 2 + 0 ^ 2 - r ^ 2 = 2 * r * (1 + u) * (x u - c + 7 * r) := by
      simp only [x]; ring
    rw [h1, h2]
    ring
  · have h1 : c - 5 * r ≤ x u := by
      have := hu.1
      simp only [x]
      nlinarith
    have h2 : x u ≤ c - r := by
      have := hu.2
      simp only [x]
      nlinarith
    refine mul_pos (mul_pos (pow_pos (by linarith) 2) (mul_pos (by linarith) (by linarith)))
      (mul_pos (by nlinarith) (Finset.prod_pos fun i hi => ?_))
    obtain ⟨hi1, hi2⟩ := Finset.mem_erase.1 hi
    rw [hole_eq]
    change 0 < (_ - _) ^ 2 + 0 ^ 2 - r ^ 2
    rcases hle i (Finset.ne_of_mem_erase hi2) hi1 with h | h
    · rw [hlk] at h
      nlinarith
    · nlinarith

/-- The rim of a hole is a smooth loop. -/
theorem isSmoothLoop_rim {g : ℕ} (k : Fin g) : IsSmoothLoop (𝓡 2) (rim g k) := by
  convert isSmoothLoop_range_holeLoop g k using 1
  rw [range_holeLoop]
  ext q
  refine ⟨fun h => sub_eq_zero.2 h.2, fun h => ⟨?_, sub_eq_zero.1 h⟩⟩
  have hq : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = profile g _ _ := q.2
  rw [profile_eq_zero_iff.2 (.inr ⟨k, h⟩)] at hq
  exact pow_eq_zero_iff two_ne_zero |>.1 hq

/-- **The standard surface has cycles of the handles with twists about them.** -/
theorem exists_isHandleCycles_standard (g : ℕ) :
    ∃ (U : Set (standard g)) (a b d e : Fin g → Set (standard g)),
      FurtherTheory.IsHandleCycles U a b d e ∧
        ∀ j, ∀ c ∈ ({a j, b j, d j, e j} : Set (Set (standard g))),
          ∃ s, IsDehnTwist (standardOrientation g) ∅ c s := by
  obtain ⟨U, a, b, d, e, h⟩ := FurtherTheory.exists_isHandleCycles
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g)))
  obtain ⟨F, -, hF⟩ := h.exists_homeomorph
  refine ⟨_, _, _, _, _, h.preimage F.symm, fun j => ?_⟩
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hp : ∀ c : Set (standard g), F.symm ⁻¹' (F ⁻¹' c) = c := fun c => by
    ext x
    simp
  obtain ⟨hb, hd, he, ha⟩ := hF j
  rintro c (rfl | rfl | rfl | rfl) <;> refine exists_isDehnTwist_of_isSmoothLoop hE _ ?_
  · rw [ha, hp]
    split_ifs with h0
    exacts [isSmoothLoop_across j (by norm_num), isSmoothLoop_gap h0]
  · rw [hb, hp]
    exact isSmoothLoop_rim j
  · rw [hd, hp]
    exact isSmoothLoop_across j (by norm_num)
  · rw [he, hp]
    exact isSmoothLoop_across j (by split_ifs <;> norm_num)

end StatementNotions

end
