/-
The centre lines of the turn-backs of the two-strand twist lemma, piece by piece.
-/
import Canon.Lemmas.Skein.TwoStrand.Cores
import Canon.Lemmas.Skein.TwoStrand.TurnBacks

/-!
# The centre lines of the turn-backs, piece by piece

The centre lines `Skein.TwoStrand.turnBackCores h μ δ` of the turn-backs of the two-strand twist
lemma lie in the turn-backs (`Skein.TwoStrand.turnBackCores_subset`), and they are made of the
same two pieces as the turn-backs: the centre lines `Skein.TwoStrand.capCores` of the caps of the
orbit picture, enlarged by the factor `8 μ`, and the centre lines `|p 1| = pinch h μ (p 0)` of
the legs outside the cube of half-side `24 μ` (`Skein.TwoStrand.turnBackCores_eq_union`).  The
latter are also the centre lines of the flat pinched pair outside that cube
(`Skein.TwoStrand.pairCores_pinch_diff`).  The centre lines are given by one equation, the
rounded absolute value of the distance from the axis being `Skein.TwoStrand.legCentre`
(`Skein.TwoStrand.mem_turnBackCores_iff`).
-/

open Set

noncomputable section

namespace Skein.TwoStrand

open StripTube

/-- The centre lines lie in the turn-backs. -/
theorem turnBackCores_subset {h w μ δ : ℝ} (hμ : 0 < μ) (hμw : μ ≤ 2 * w) :
    turnBackCores h μ δ ⊆ turnBacks h w μ δ := by
  rintro p ⟨h2, h8, h0, ⟨h24, h1⟩ | ⟨h24, h1⟩⟩
  · refine mem_turnBacks.2 ⟨h2, h8, h0, Or.inl ⟨h24, ?_⟩⟩
    rw [h1, sub_self, abs_zero]
    norm_num
  · refine mem_turnBacks.2 ⟨h2, h8, h0, Or.inr ⟨h24, ?_⟩⟩
    rw [h1, sub_self, abs_zero]
    exact (taper_pos hμ hμw (p 0)).le

/-- The centre lines of the caps of the orbit picture enlarged by the factor `8 μ`, in
coordinates. -/
theorem mem_smul_capCores_iff {μ : ℝ} (hμ : 0 < μ) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ ((8 * μ) • ·) '' capCores ↔ p 2 = 0 ∧ 8 * μ ≤ |p 0| ∧ |p 0| ≤ 24 * μ ∧
      profile (p 0 / (8 * μ)) = corner (1 / 8) (p 1 / (8 * μ)) := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  have hu : ∀ q : EuclideanSpace ℝ (Fin 3), |((8 * μ) • q) 0| = 8 * μ * |q 0| := fun q => by
    show |8 * μ * q 0| = _
    rw [abs_mul, abs_of_pos h8]
  have hd : ∀ (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), ((8 * μ) • q) i / (8 * μ) = q i :=
    fun q i => by
      show 8 * μ * q i / (8 * μ) = q i
      field_simp
  constructor
  · rintro ⟨q, ⟨h2, h1, h3, hq⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 8 * μ * q 2 = 0
      rw [h2, mul_zero]
    · rw [hu]
      nlinarith
    · rw [hu]
      nlinarith
    · rwa [hd, hd]
  · rintro ⟨h2, h1, h3, hq⟩
    refine ⟨(8 * μ)⁻¹ • p, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · show (8 * μ)⁻¹ * p 2 = 0
      rw [h2, mul_zero]
    · show 1 ≤ |(8 * μ)⁻¹ * p 0|
      rw [abs_mul, abs_of_pos (inv_pos.2 h8), inv_mul_eq_div, le_div_iff₀ h8]
      linarith
    · show |(8 * μ)⁻¹ * p 0| ≤ 3
      rw [abs_mul, abs_of_pos (inv_pos.2 h8), inv_mul_eq_div, div_le_iff₀ h8]
      linarith
    · show profile ((8 * μ)⁻¹ * p 0) = corner (1 / 8) ((8 * μ)⁻¹ * p 1)
      rwa [inv_mul_eq_div, inv_mul_eq_div]
    · show (8 * μ) • (8 * μ)⁻¹ • p = p
      rw [smul_inv_smul₀ h8.ne']

/-- On the faces `|p 0| = 24 μ` of the cube the centre lines of the legs are those of the caps
of the orbit picture, enlarged. -/
theorem profile_eq_corner_of_abs_eq {h μ : ℝ} (hμ : 0 < μ) {p : EuclideanSpace ℝ (Fin 3)}
    (h24 : |p 0| = 24 * μ) (h1 : |p 1| = pinch h μ (p 0)) :
    profile (p 0 / (8 * μ)) = corner (1 / 8) (p 1 / (8 * μ)) := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  rw [pinch_of_abs_le hμ (by linarith)] at h1
  have e1 : profile (p 0 / (8 * μ)) = 1 := by
    refine profile_of_le_abs ?_
    rw [abs_div_eight_mul hμ, h24, le_div_iff₀ h8]
    linarith
  have e2 : 8 * μ * corner (1 / 8) (p 1 / (8 * μ)) = 8 * μ * 1 := by
    rw [eight_mul_corner hμ, mul_smoothAbs_div hμ (by linarith), h1, mul_one]
  rw [e1, mul_left_cancel₀ h8.ne' e2]

/-- The centre lines of the turn-backs are those of the caps of the orbit picture, enlarged,
together with the centre lines of the legs outside the cube. -/
theorem turnBackCores_eq_union {h μ δ : ℝ} (hμ : 0 < μ) (hδ : 24 * μ ≤ δ) :
    turnBackCores h μ δ = ((8 * μ) • ·) '' capCores ∪
      {p | 24 * μ < |p 0| ∧ |p 0| ≤ δ ∧ p 2 = 0 ∧ |p 1| = pinch h μ (p 0)} := by
  ext p
  rw [mem_union, mem_smul_capCores_iff hμ]
  constructor
  · rintro ⟨h2, h8, h0, ⟨h24, h1⟩ | ⟨h24, h1⟩⟩
    · exact Or.inl ⟨h2, h8, h24, h1⟩
    · rcases h24.lt_or_eq with hlt | heq
      · exact Or.inr ⟨hlt, h0, h2, h1⟩
      · exact Or.inl ⟨h2, h8, heq.symm.le, profile_eq_corner_of_abs_eq hμ heq.symm h1⟩
  · rintro (⟨h2, h8, h24, h1⟩ | ⟨h24, h0, h2, h1⟩)
    · exact ⟨h2, h8, h24.trans hδ, Or.inl ⟨h24, h1⟩⟩
    · exact ⟨h2, by linarith, h0, Or.inr ⟨h24.le, h1⟩⟩

/-- The centre lines of a flat pair of strips which run at a positive distance from the axis,
in coordinates. -/
theorem mem_pairCores_zero_of {R : ℝ → ℝ} {δ : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : 0 ≤ R (p 0)) : p ∈ pairCores R 0 δ ↔ |p 0| ≤ δ ∧ p 2 = 0 ∧ |p 1| = R (p 0) := by
  have hcx : ∀ a : ℝ, cx p = (a : ℂ) ↔ p 1 = a ∧ p 2 = 0 := fun a => by
    rw [Complex.ext_iff]
    simp [cx]
  have hcx' : cx p = -(R (p 0) : ℂ) ↔ p 1 = -R (p 0) ∧ p 2 = 0 := by
    have := hcx (-R (p 0))
    rwa [Complex.ofReal_neg] at this
  simp only [pairCores, mem_ofPred_eq, mem_Icc, ← abs_le, Fin.exists_fin_two,
    pairCentre_zero_zero, pairCentre_zero_one, hcx, hcx']
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h2, by rw [h1, abs_of_nonneg h]⟩
    · exact ⟨h2, by rw [h1, abs_neg, abs_of_nonneg h]⟩
  · rintro ⟨h2, h1⟩
    rcases abs_cases (p 1) with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl ⟨by rw [← h1, e], h2⟩
    · exact Or.inr ⟨by rw [← h1, e, neg_neg], h2⟩

/-- The centre lines of the flat pinched pair outside the cube are the centre lines of the
legs. -/
theorem pairCores_pinch_diff {h μ δ : ℝ} (hμ : 0 < μ) (hμh : 8 * μ ≤ h) :
    pairCores (pinch h μ) 0 δ \ ((8 * μ) • ·) '' standardBall =
      {p | 24 * μ < |p 0| ∧ |p 0| ≤ δ ∧ p 2 = 0 ∧ |p 1| = pinch h μ (p 0)} := by
  have hR : ∀ y, 0 ≤ pinch h μ y := fun y => by linarith [le_pinch hμh y]
  ext p
  rw [mem_sdiff, mem_smul_standardBall_iff hμ, mem_pairCores_zero_of (hR _), mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h0, h2, h1⟩, hcube⟩
    refine ⟨?_, h0, h2, h1⟩
    by_contra hcon
    rw [not_lt] at hcon
    refine hcube fun k => ?_
    rw [pinch_of_abs_le hμ (by linarith)] at h1
    fin_cases k
    · exact hcon
    · show |p 1| ≤ 24 * μ
      linarith
    · show |p 2| ≤ 24 * μ
      rw [h2, abs_zero]
      positivity
  · rintro ⟨h24, h0, h2, h1⟩
    exact ⟨⟨h0, h2, h1⟩, fun hcube => absurd (hcube 0) (not_le.2 h24)⟩

/-- **The centre lines of the turn-backs by one equation**: a point of the plane `p 2 = 0` with
`8 μ ≤ |p 0| ≤ δ` lies on the centre lines exactly when the rounded absolute value of its
distance from the axis is the distance `legCentre h μ |p 0|` of the centre lines of the legs. -/
theorem mem_turnBackCores_iff {h μ δ : ℝ} (hμ : 0 < μ) (hμh : 8 * μ ≤ h)
    {p : EuclideanSpace ℝ (Fin 3)} : p ∈ turnBackCores h μ δ ↔ p 2 = 0 ∧ 8 * μ ≤ |p 0| ∧
      |p 0| ≤ δ ∧ legCentre h μ |p 0| = μ * smoothAbs (p 1 / μ) := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  rw [legCentre_abs]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hcap : |p 0| ≤ 24 * μ → (profile (p 0 / (8 * μ)) = corner (1 / 8) (p 1 / (8 * μ)) ↔
      legCentre h μ (p 0) = μ * smoothAbs (p 1 / μ)) := fun h24 => by
    rw [legCentre_of_abs_le hμ (by linarith), ← eight_mul_corner hμ]
    exact (mul_right_injective₀ h8.ne').eq_iff.symm
  have hleg : 24 * μ ≤ |p 0| → (|p 1| = pinch h μ (p 0) ↔
      legCentre h μ (p 0) = μ * smoothAbs (p 1 / μ)) := fun h24 => by
    have hp := le_pinch hμh (p 0)
    have key := abs_mul_smoothAbs_sub_le_iff (x := p 1) (c := pinch h μ (p 0)) (r := 0) hμ
      (by linarith)
    rw [abs_nonpos_iff, abs_nonpos_iff, sub_eq_zero, sub_eq_zero] at key
    rw [legCentre_of_le_abs hμ (by linarith)]
    exact ⟨fun h1 => (key.2 h1).symm, fun h1 => key.1 h1.symm⟩
  constructor
  · rintro (⟨h24, h1⟩ | ⟨h24, h1⟩)
    · exact (hcap h24).1 h1
    · exact (hleg h24).1 h1
  · intro h1
    rcases le_total |p 0| (24 * μ) with h24 | h24
    · exact Or.inl ⟨h24, (hcap h24).2 h1⟩
    · exact Or.inr ⟨h24, (hleg h24).2 h1⟩

/-- The centre lines of the turn-backs stay within the distance `h` of the plane `p 1 = 0`. -/
theorem abs_le_of_mem_turnBackCores {h μ δ : ℝ} (hμ : 0 < μ) (hμh : 8 * μ ≤ h)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ turnBackCores h μ δ) : |p 1| ≤ h := by
  have h1 := ((mem_turnBackCores_iff hμ hμh).1 hp).2.2.2
  have h2 := legCentre_le hμ hμh |p 0|
  have h3 := abs_le_smoothAbs (p 1 / μ)
  rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ] at h3
  linarith

end Skein.TwoStrand
