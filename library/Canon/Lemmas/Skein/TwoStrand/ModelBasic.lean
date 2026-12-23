/-
First properties of the model pictures of the two-strand twist lemma.
-/
import Canon.Lemmas.Skein.TwoStrand.Model
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The model pictures of the two-strand twist lemma: first properties

The straight pair is the union of the images of the two strips; the straight and the twisted
pair lie in the cylinder; the half-separation `pinch` and the half-width `taper` of the
turn-backs are smooth, bounded, and constant near the middle and far from it; the turn-backs
stay in `8 μ + μ / 2 ≤ |p 0|` and `|p 1| ≤ h + w`, hence in the cylinder.
-/

open Set

open scoped ContDiff

noncomputable section

namespace Skein.TwoStrand

/-! ### The cylinder -/

/-- A point lies in the cylinder when its first coordinate is at most `δ` in absolute value and its
distance from the first axis is at most `|ρ|`. -/
theorem mem_cylinder {δ ρ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ cylinder δ ρ ↔ |p 0| ≤ δ ∧ p 1 ^ 2 + p 2 ^ 2 ≤ ρ ^ 2 :=
  Iff.rfl

/-- The cylinder grows with its half-length and with its radius. -/
theorem cylinder_subset_cylinder {δ δ' ρ ρ' : ℝ} (hδ : δ ≤ δ') (hρ : |ρ| ≤ |ρ'|) :
    cylinder δ ρ ⊆ cylinder δ' ρ' := fun _ hp =>
  ⟨hp.1.trans hδ, hp.2.trans (sq_le_sq.2 hρ)⟩

/-- A point of the plane `p 2 = 0` with `|p 0| ≤ δ` and `|p 1| ≤ ρ` lies in the cylinder. -/
theorem mem_cylinder_of_abs_le {δ ρ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h0 : |p 0| ≤ δ)
    (h1 : |p 1| ≤ ρ) (h2 : p 2 = 0) : p ∈ cylinder δ ρ := by
  refine ⟨h0, ?_⟩
  rw [h2]
  have := abs_nonneg (p 1)
  nlinarith [sq_abs (p 1)]

/-! ### The strips and the straight pair -/

/-- The first coordinate of a point of the strip is its lengthwise parameter. -/
@[simp]
theorem strip_apply_zero (h w : ℝ) (q : ℝ × ℝ) : strip h w q 0 = q.1 :=
  rfl

/-- The second coordinate of a point of the strip: the centre line `h` plus `w` times the transverse
parameter. -/
@[simp]
theorem strip_apply_one (h w : ℝ) (q : ℝ × ℝ) : strip h w q 1 = h + w * q.2 :=
  rfl

/-- The strip lies in the plane `p 2 = 0`. -/
@[simp]
theorem strip_apply_two (h w : ℝ) (q : ℝ × ℝ) : strip h w q 2 = 0 :=
  rfl

/-- A point lies in the straight pair when `|p 0| ≤ δ`, `p 2 = 0` and `|p 1|` is within `w` of `h`.
-/
theorem mem_straightPair {h w δ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ straightPair h w δ ↔ |p 0| ≤ δ ∧ p 2 = 0 ∧ |(|p 1|) - h| ≤ w :=
  Iff.rfl

/-- The strip along `p 1 = h` lies in the straight pair. -/
theorem strip_mem_straightPair {h w δ : ℝ} (hw : 0 ≤ w) (hwh : w ≤ h) {t s : ℝ} (ht : |t| ≤ δ)
    (hs : |s| ≤ 1) : strip h w (t, s) ∈ straightPair h w δ := by
  have hs' := abs_le.1 hs
  refine ⟨ht, rfl, ?_⟩
  show |(|h + w * s|) - h| ≤ w
  rw [abs_of_nonneg (a := h + w * s) (by nlinarith), add_sub_cancel_left, abs_mul,
    abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw hs

/-- The strip along `p 1 = -h` lies in the straight pair. -/
theorem strip_neg_mem_straightPair {h w δ : ℝ} (hw : 0 ≤ w) (hwh : w ≤ h) {t s : ℝ}
    (ht : |t| ≤ δ) (hs : |s| ≤ 1) : strip (-h) w (t, s) ∈ straightPair h w δ := by
  have hs' := abs_le.1 hs
  refine ⟨ht, rfl, ?_⟩
  show |(|-h + w * s|) - h| ≤ w
  rw [abs_of_nonpos (a := -h + w * s) (by nlinarith),
    show -(-h + w * s) - h = -(w * s) by ring, abs_neg, abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw hs

/-- The straight pair is the union of the two strips over `[-δ, δ] × [-1, 1]`. -/
theorem straightPair_eq_union {h w δ : ℝ} (hw : 0 < w) (hwh : w ≤ h) :
    straightPair h w δ =
      strip h w '' Icc (-δ) δ ×ˢ Icc (-1 : ℝ) 1 ∪ strip (-h) w '' Icc (-δ) δ ×ˢ Icc (-1 : ℝ) 1 := by
  ext p
  constructor
  · rintro ⟨h0, h2, h1⟩
    rcases le_total 0 (p 1) with hp | hp
    · left
      rw [abs_of_nonneg hp] at h1
      refine ⟨(p 0, (p 1 - h) / w), ⟨abs_le.1 h0, ?_⟩, ?_⟩
      · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hw, div_le_one hw]
        exact h1
      · ext i
        fin_cases i
        · rfl
        · show h + w * ((p 1 - h) / w) = p 1
          field_simp
          ring
        · exact h2.symm
    · right
      rw [abs_of_nonpos hp] at h1
      refine ⟨(p 0, (p 1 + h) / w), ⟨abs_le.1 h0, ?_⟩, ?_⟩
      · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hw, div_le_one hw]
        rwa [show p 1 + h = -(-p 1 - h) by ring, abs_neg]
      · ext i
        fin_cases i
        · rfl
        · show -h + w * ((p 1 + h) / w) = p 1
          field_simp
          ring
        · exact h2.symm
  · rintro (⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ | ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩)
    · exact strip_mem_straightPair hw.le hwh (abs_le.2 ht) (abs_le.2 hs)
    · exact strip_neg_mem_straightPair hw.le hwh (abs_le.2 ht) (abs_le.2 hs)

/-- The straight pair lies in every cylinder of radius at least `h + w`. -/
theorem straightPair_subset_cylinder {h w δ ρ : ℝ} (hρ : h + w ≤ ρ) :
    straightPair h w δ ⊆ cylinder δ ρ := by
  rintro p ⟨h0, h2, h1⟩
  exact mem_cylinder_of_abs_le h0 (by linarith [(abs_le.1 h1).2]) h2

/-! ### The twisted pair -/

/-- The twist keeps the distance to the first axis. -/
theorem axisTwist_sq_add_sq (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Surface.axisTwist θ p 1 ^ 2 + Surface.axisTwist θ p 2 ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
  have h1 : Surface.axisTwist θ p 1 = Real.cos (θ (p 0)) * p 1 - Real.sin (θ (p 0)) * p 2 := rfl
  have h2 : Surface.axisTwist θ p 2 = Real.sin (θ (p 0)) * p 1 + Real.cos (θ (p 0)) * p 2 := rfl
  rw [h1, h2]
  linear_combination (p 1 ^ 2 + p 2 ^ 2) * Real.sin_sq_add_cos_sq (θ (p 0))

/-- The twists keep the cylinder. -/
theorem axisTwist_mem_cylinder_iff (θ : ℝ → ℝ) {δ ρ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    Surface.axisTwist θ p ∈ cylinder δ ρ ↔ p ∈ cylinder δ ρ := by
  rw [mem_cylinder, mem_cylinder, Surface.axisTwist_apply_zero, axisTwist_sq_add_sq]

/-- The twisted pair lies in every cylinder of radius at least `h + w`. -/
theorem twistedPair_subset_cylinder {h w δ ρ : ℝ} (a : ℝ) (hρ : h + w ≤ ρ) :
    twistedPair h w a δ ⊆ cylinder δ ρ := by
  rintro _ ⟨q, hq, rfl⟩
  exact (axisTwist_mem_cylinder_iff _).2 (straightPair_subset_cylinder hρ hq)

/-! ### The turn-backs -/

/-- Near the middle, for `|y| ≤ 32 μ`, the legs of the turn-backs run at the distance `8 μ` from the
axis. -/
theorem pinch_of_abs_le {h μ y : ℝ} (hμ : 0 < μ) (hy : |y| ≤ 32 * μ) : pinch h μ y = 8 * μ := by
  have h1 : y ^ 2 ≤ (32 * μ) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hy).1]) (abs_le.1 hy).2
  have h2 : y ^ 2 / μ ^ 2 ≤ 1024 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold pinch
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by norm_num))]
  ring

/-- Far from the middle, for `33 μ ≤ |y|`, the legs of the turn-backs run at the distance `h` from
the axis. -/
theorem pinch_of_le_abs {h μ y : ℝ} (hμ : 0 < μ) (hy : 33 * μ ≤ |y|) : pinch h μ y = h := by
  have h1 : (33 * μ) ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (by positivity) hy 2
  have h2 : 1089 ≤ y ^ 2 / μ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold pinch
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  ring

/-- The legs of the turn-backs stay at the distance at least `8 μ` from the axis. -/
theorem le_pinch {h μ : ℝ} (hμh : 8 * μ ≤ h) (y : ℝ) : 8 * μ ≤ pinch h μ y := by
  unfold pinch
  nlinarith [Real.smoothTransition.nonneg ((y ^ 2 / μ ^ 2 - 1024) / 65)]

/-- The legs of the turn-backs stay at the distance at most `h` from the axis. -/
theorem pinch_le {h μ : ℝ} (hμh : 8 * μ ≤ h) (y : ℝ) : pinch h μ y ≤ h := by
  unfold pinch
  nlinarith [Real.smoothTransition.le_one ((y ^ 2 / μ ^ 2 - 1024) / 65)]

/-- The distance of the legs from the axis is an even function of the height. -/
theorem pinch_neg (h μ y : ℝ) : pinch h μ (-y) = pinch h μ y := by
  unfold pinch
  rw [neg_sq]

/-- The distance of the legs from the axis is a smooth function of the height. -/
theorem contDiff_pinch (h μ : ℝ) : ContDiff ℝ ∞ (pinch h μ) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((((contDiff_id.pow 2).div_const _).sub contDiff_const).div_const _)))

/-- Near the middle, for `|y| ≤ 33 μ`, the legs of the turn-backs have the half-width `μ / 2`. -/
theorem taper_of_abs_le {w μ y : ℝ} (hμ : 0 < μ) (hy : |y| ≤ 33 * μ) : taper w μ y = μ / 2 := by
  have h1 : y ^ 2 ≤ (33 * μ) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hy).1]) (abs_le.1 hy).2
  have h2 : y ^ 2 / μ ^ 2 ≤ 1089 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold taper
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by norm_num))]
  ring

/-- Far from the middle, for `34 μ ≤ |y|`, the legs of the turn-backs have the half-width `w`. -/
theorem taper_of_le_abs {w μ y : ℝ} (hμ : 0 < μ) (hy : 34 * μ ≤ |y|) : taper w μ y = w := by
  have h1 : (34 * μ) ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (by positivity) hy 2
  have h2 : 1156 ≤ y ^ 2 / μ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold taper
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  ring

/-- The half-width of the legs of the turn-backs is at least `μ / 2`. -/
theorem le_taper {w μ : ℝ} (hμw : μ ≤ 2 * w) (y : ℝ) : μ / 2 ≤ taper w μ y := by
  unfold taper
  nlinarith [Real.smoothTransition.nonneg ((y ^ 2 / μ ^ 2 - 1089) / 67)]

/-- The half-width of the legs of the turn-backs is at most `w`. -/
theorem taper_le {w μ : ℝ} (hμw : μ ≤ 2 * w) (y : ℝ) : taper w μ y ≤ w := by
  unfold taper
  nlinarith [Real.smoothTransition.le_one ((y ^ 2 / μ ^ 2 - 1089) / 67)]

/-- The half-width of the legs of the turn-backs is a smooth function of the height. -/
theorem contDiff_taper (w μ : ℝ) : ContDiff ℝ ∞ (taper w μ) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((((contDiff_id.pow 2).div_const _).sub contDiff_const).div_const _)))

/-- Membership in the turn-backs, spelled out: the caps for `|p 0| ≤ 24 μ` and the legs for
`24 μ ≤ |p 0|`. -/
theorem mem_turnBacks {h w μ δ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ turnBacks h w μ δ ↔ p 2 = 0 ∧ 8 * μ ≤ |p 0| ∧ |p 0| ≤ δ ∧
      ((|p 0| ≤ 24 * μ ∧
          |profile (p 0 / (8 * μ)) - corner (1 / 8) (p 1 / (8 * μ))| ≤ 1 / 16) ∨
        (24 * μ ≤ |p 0| ∧ |(|p 1|) - pinch h μ (p 0)| ≤ taper w μ (p 0))) :=
  Iff.rfl

/-- The turn-backs stay away from the middle of the cylinder: their tips are at
`|p 0| = 8 μ + μ / 2`. -/
theorem add_half_le_abs_of_mem_turnBacks {h w μ δ : ℝ} (hμ : 0 < μ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ turnBacks h w μ δ) : 8 * μ + μ / 2 ≤ |p 0| := by
  obtain ⟨-, h8, -, ⟨h24, h1⟩ | ⟨h24, -⟩⟩ := hp
  · have hu : |p 0 / (8 * μ)| = |p 0| / (8 * μ) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * μ)]
    have hu1 : 1 ≤ |p 0 / (8 * μ)| := by
      rw [hu, le_div_iff₀ (by positivity)]
      linarith
    have hc : 1 / 8 ≤ corner (1 / 8) (p 1 / (8 * μ)) := by
      unfold corner
      nlinarith [one_le_smoothAbs (p 1 / (8 * μ) / (1 / 8))]
    have hpr : 1 / 16 ≤ profile (p 0 / (8 * μ)) := by linarith [(abs_le.1 h1).1]
    have hu2 : 17 / 16 ≤ |p 0 / (8 * μ)| := by
      rcases le_or_gt |p 0 / (8 * μ)| (29 / 16) with h29 | h29
      · rw [profile_eq_abs (by linarith) h29] at hpr
        linarith
      · linarith
    rw [hu, le_div_iff₀ (by positivity)] at hu2
    linarith
  · linarith

/-- On the turn-backs the second coordinate is at most `h + w` in absolute value: the legs are
thinner than the straight bands and stay between them. -/
theorem abs_le_of_mem_turnBacks {h w μ δ : ℝ} (hμ : 0 < μ) (hμw : μ ≤ 2 * w)
    (hμh : 9 * μ ≤ h) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ turnBacks h w μ δ) :
    |p 1| ≤ h + w := by
  obtain ⟨-, -, -, ⟨-, h1⟩ | ⟨-, h1⟩⟩ := hp
  · -- the tips and the thin legs
    have hc := abs_le_corner (l := 1 / 8) (by norm_num) (p 1 / (8 * μ))
    have hpr := (profile_mem (p 0 / (8 * μ))).2
    have hv : |p 1 / (8 * μ)| ≤ 17 / 16 := by linarith [(abs_le.1 h1).1]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * μ), div_le_iff₀ (by positivity)] at hv
    linarith
  · -- the legs
    linarith [(abs_le.1 h1).2, pinch_le (by linarith : 8 * μ ≤ h) (p 0), taper_le hμw (p 0)]

/-- The turn-backs lie in every cylinder of radius at least `h + w`. -/
theorem turnBacks_subset_cylinder {h w μ δ ρ : ℝ} (hμ : 0 < μ) (hμw : μ ≤ 2 * w)
    (hμh : 9 * μ ≤ h) (hρ : h + w ≤ ρ) : turnBacks h w μ δ ⊆ cylinder δ ρ := fun _ hp =>
  mem_cylinder_of_abs_le hp.2.2.1 ((abs_le_of_mem_turnBacks hμ hμw hμh hp).trans hρ) hp.1

/-- Where the turn-backs are: in the plane `p 2 = 0`, with `8 μ + μ / 2 ≤ |p 0| ≤ δ` and
`|p 1| ≤ h + w`. -/
theorem turnBacks_subset {h w μ δ : ℝ} (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 9 * μ ≤ h) :
    turnBacks h w μ δ ⊆
      {p | p 2 = 0 ∧ 8 * μ + μ / 2 ≤ |p 0| ∧ |p 0| ≤ δ ∧ |p 1| ≤ h + w} := fun _ hp =>
  ⟨hp.1, add_half_le_abs_of_mem_turnBacks hμ hp, hp.2.2.1,
    abs_le_of_mem_turnBacks hμ hμw hμh hp⟩

end Skein.TwoStrand
