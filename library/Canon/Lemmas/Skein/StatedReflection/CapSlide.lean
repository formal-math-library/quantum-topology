/-
A cap at the height one is isotopic to a cap at the height zero nearer to the boundary.
-/
import Canon.Lemmas.Skein.CapProfile
import Canon.Lemmas.Skein.Cut.CapPictures
import Canon.Lemmas.Skein.Wall.ChartStretch
import Canon.Lemmas.Skein.Wall.HalfBallImplant
import Canon.Lemmas.Skein.Wall.RibbonBox
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# Sliding a raised cap towards the boundary

In the half-ball of a chart at the boundary of a surface, the standard cap lifted to the height
`1` is isotopic, by a move of its ribbon, to the standard cap of the chart shrunk four times
along `x₀`, continued by two strands over the lines `x₁ = ± 1` which rise to the height `1`
where `x₀ ≥ 3/2`.  These are the two pictures into which the mirror image of an exchange of
states at the boundary is brought.

## Main definitions and results

* `Skein.quarterStretch`: the map `x₀ ↦ x₀ / 4`.
* `Skein.raisedCap`: the standard cap at the height `1`.
* `Skein.loweredCap`: the shrunk standard cap with its two rising strands.
* `Skein.StatedTangle.exists_isotopicB_loweredCap`: the isotopy.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

/-- The map `x ↦ x / 4`, which shrinks a chart at the boundary towards the boundary. -/
def quarterStretch (x : ℝ) : ℝ :=
  x / 4

/-- The standard cap raised to the height `1`. -/
def raisedCap : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 1 * p.1.1 1 + 2 * Real.smoothTransition (2 - p.1.1 0) = 1 ∧ |p.2 - 1| ≤ 1 / 4}

/-- The standard cap of the chart shrunk four times along `x₀`, where `x₀ ≤ 3/4`, continued by
two strands over the lines `x₁ = ± 1` whose middle lines rise from the height `0` to the height
`1`, which they reach at `x₀ = 3/2`. -/
def loweredCap : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 0 ≤ 3 / 4 ∧ p.1.1 1 * p.1.1 1 + 2 * Real.smoothTransition (2 - 4 * p.1.1 0) = 1 ∧
      |p.2| ≤ 1 / 4} ∪
    {p | 3 / 4 < p.1.1 0 ∧ (p.1.1 1 = 1 ∨ p.1.1 1 = -1) ∧
      |p.2 - Real.smoothTransition (2 * p.1.1 0 - 2)| ≤ 1 / 4}

/-! ### The profile of the slide -/

/-- The depth of the raised cap at the parameter `τ`. -/
def slideDepth (τ : ℝ) : ℝ :=
  3 / 2 + τ ^ 2

/-- The new depth of the point at the depth `y`: `y / 4` up to `y = 2`, and `y` from
`y = 11/4` on. -/
def slideTarget (y : ℝ) : ℝ :=
  y / 4 + 3 * y / 4 * Real.smoothTransition (4 / 3 * (y - 2))

/-- The depths at the time `u` of the slide. -/
def slideFst (u τ : ℝ) : ℝ :=
  (1 - u) * slideDepth τ + u * slideTarget (slideDepth τ)

/-- The curves of the slide. -/
def slideCurve (u τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[slideFst u τ, capCoord τ]

/-- The heights of the middle lines of the slide. -/
def slideHeight (u τ : ℝ) : ℝ :=
  (1 - u) + u * Real.smoothTransition (2 * slideTarget (slideDepth τ) - 2)

/-- The new depth is a quarter of the old one up to the depth `2`. -/
theorem slideTarget_of_le {y : ℝ} (hy : y ≤ 2) : slideTarget y = y / 4 := by
  rw [slideTarget, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The depths from `11/4` on do not change. -/
theorem slideTarget_of_ge {y : ℝ} (hy : 11 / 4 ≤ y) : slideTarget y = y := by
  rw [slideTarget, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The new depth is at least a quarter of the old one. -/
theorem div_four_le_slideTarget {y : ℝ} (hy : 0 ≤ y) : y / 4 ≤ slideTarget y :=
  le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

/-- The new depth is at most the old one. -/
theorem slideTarget_le {y : ℝ} (hy : 0 ≤ y) : slideTarget y ≤ y := by
  have h := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (4 / 3 * (y - 2)))
    (show 0 ≤ 3 * y / 4 by linarith)
  rw [slideTarget]
  linarith

/-- The new depth increases with the old one. -/
theorem slideTarget_lt {y y' : ℝ} (hy : 0 ≤ y) (h : y < y') : slideTarget y < slideTarget y' := by
  have h1 : Real.smoothTransition (4 / 3 * (y - 2)) ≤ Real.smoothTransition (4 / 3 * (y' - 2)) :=
    Real.smoothTransition.monotone (by linarith)
  have h2 := mul_le_mul (show 3 * y / 4 ≤ 3 * y' / 4 by linarith) h1
    (Real.smoothTransition.nonneg _) (show 0 ≤ 3 * y' / 4 by linarith)
  rw [slideTarget, slideTarget]
  linarith

/-- The new depth is a smooth function of the old one. -/
theorem contDiff_slideTarget : ContDiff ℝ ∞ slideTarget :=
  (contDiff_id.div_const 4).add (((contDiff_const.mul contDiff_id).div_const 4).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

/-- The derivative of the new depth is positive. -/
theorem deriv_slideTarget_pos {y : ℝ} (hy : 0 ≤ y) : 0 < deriv slideTarget y := by
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (4 / 3 * (y - 2))) (4 / 3 * (y - 2)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hi : HasDerivAt (fun t : ℝ => 4 / 3 * (t - 2)) (4 / 3 * 1) y :=
    ((hasDerivAt_id y).sub_const 2).const_mul _
  have h := ((hasDerivAt_id y).div_const 4).add
    ((((hasDerivAt_id y).const_mul 3).div_const 4).mul (hs.comp y hi))
  rw [show deriv slideTarget y = _ from h.deriv]
  have h0 : 0 ≤ deriv Real.smoothTransition (4 / 3 * (y - 2)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h1 := Real.smoothTransition.nonneg (4 / 3 * (y - 2))
  simp only [id, comp_apply]
  nlinarith [mul_nonneg hy h0]

/-- The depths of the raised cap are nonnegative. -/
theorem slideDepth_nonneg (τ : ℝ) : 0 ≤ slideDepth τ := by
  rw [slideDepth]
  positivity

/-- At every time the depth increases with the square of the parameter. -/
theorem slideFst_lt {u τ τ' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : τ ^ 2 < τ' ^ 2) :
    slideFst u τ < slideFst u τ' := by
  have hy : slideDepth τ < slideDepth τ' := by
    rw [slideDepth, slideDepth]
    linarith
  have ht := slideTarget_lt (slideDepth_nonneg τ) hy
  rw [slideFst, slideFst]
  rcases hu.2.eq_or_lt with rfl | hu1
  · simpa using ht
  · nlinarith [mul_lt_mul_of_pos_left hy (sub_pos.2 hu1), mul_le_mul_of_nonneg_left ht.le hu.1]

/-- Away from the turn the cap runs over the lines `x₁ = ± 1`. -/
theorem sq_eq_one_of_half_le {τ : ℝ} (h : 1 / 2 ≤ τ ^ 2) : capCoord τ = 1 ∨ capCoord τ = -1 := by
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · exact Or.inr (capCoord_eq_neg_one hτ h)
  · norm_num at h
  · exact Or.inl (capCoord_eq_one hτ h)

/-- Every point of the profile of the cap is the point of some parameter. -/
theorem exists_depth_coord {x₀ x₁ : ℝ}
    (h : x₁ * x₁ + 2 * Real.smoothTransition (2 - x₀) = 1) :
    ∃ τ : ℝ, slideDepth τ = x₀ ∧ capCoord τ = x₁ := by
  have hc : x₁ ^ 2 = capProfile (x₀ - 3 / 2) := by
    rw [capProfile, show (1 : ℝ) / 2 - (x₀ - 3 / 2) = 2 - x₀ by ring]
    linear_combination h
  have hδ : 0 ≤ x₀ - 3 / 2 := by
    by_contra hneg
    nlinarith [capProfile_neg (not_le.1 hneg), sq_nonneg x₁]
  have hsq : √(x₀ - 3 / 2) ^ 2 = x₀ - 3 / 2 := Real.sq_sqrt hδ
  have hcc : capCoord √(x₀ - 3 / 2) ^ 2 = x₁ ^ 2 := by rw [capCoord_sq, hsq, hc]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hcc with h1 | h1
  · exact ⟨√(x₀ - 3 / 2), by rw [slideDepth, hsq]; ring, h1⟩
  · exact ⟨-√(x₀ - 3 / 2), by rw [slideDepth, neg_sq, hsq]; ring,
      by rw [capCoord_neg, h1, neg_neg]⟩

/-- The parametrised cap lies on the profile of the cap. -/
theorem capCoord_mul_self_add (τ : ℝ) :
    capCoord τ * capCoord τ + 2 * Real.smoothTransition (2 - slideDepth τ) = 1 := by
  have h := capCoord_sq τ
  rw [capProfile, show (1 : ℝ) / 2 - τ ^ 2 = 2 - slideDepth τ by rw [slideDepth]; ring, sq] at h
  linarith

/-- Every depth in `[1/2, 3]` of the lines `x₁ = ± 1` is reached at the time `1`. -/
theorem exists_target_eq {x c : ℝ} (hx : 1 / 2 ≤ x) (hx3 : x ≤ 3) (hc : c = 1 ∨ c = -1) :
    ∃ τ, slideTarget (slideDepth τ) = x ∧ capCoord τ = c := by
  have h2 : slideTarget 2 ≤ x := by
    rw [slideTarget_of_le le_rfl]
    linarith
  have h4 : x ≤ slideTarget 4 := by
    rw [slideTarget_of_ge (by norm_num)]
    linarith
  obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc (show (2 : ℝ) ≤ 4 by norm_num)
    contDiff_slideTarget.continuous.continuousOn ⟨h2, h4⟩
  have hsq : √(y - 3 / 2) ^ 2 = y - 3 / 2 := Real.sq_sqrt (by linarith [hy.1])
  have hpos : 0 < √(y - 3 / 2) := Real.sqrt_pos.2 (by linarith [hy.1])
  rcases hc with rfl | rfl
  · exact ⟨√(y - 3 / 2), by rw [slideDepth, hsq, add_sub_cancel, hyx],
      capCoord_eq_one hpos (by rw [hsq]; linarith [hy.1])⟩
  · exact ⟨-√(y - 3 / 2), by rw [slideDepth, neg_sq, hsq, add_sub_cancel, hyx],
      capCoord_eq_neg_one (neg_lt_zero.2 hpos) (by rw [neg_sq, hsq]; linarith [hy.1])⟩

/-! ### The ribbons of the slide in the half-plane -/

/-- The point of the half-plane with the given coordinates. -/
def planePoint (z : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  halfPlanePt (z 0) (z 1)

/-- The first coordinate of the point of the half-plane. -/
theorem planePoint_val_zero {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    (planePoint z).1 0 = z 0 := by
  rw [planePoint, halfPlanePt_val_zero, max_eq_left hz]

/-- The second coordinate of the point of the half-plane. -/
theorem planePoint_val_one (z : EuclideanSpace ℝ (Fin 2)) : (planePoint z).1 1 = z 1 :=
  rfl

/-- The open region in which the cap slides. -/
def slideRegion : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {z | 0 < z.1 0 ∧ z.1 0 < 3 ∧ |z.1 1| < 3 ∧ |z.2| < 3}

/-- The slide stays off the boundary. -/
theorem slideFst_pos (u τ : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < slideFst u τ := by
  have hy : (3 : ℝ) / 2 ≤ slideDepth τ := le_add_of_nonneg_right (sq_nonneg τ)
  have := div_four_le_slideTarget (slideDepth_nonneg τ)
  rw [slideFst]
  rcases hu.1.eq_or_lt with rfl | h
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    linarith
  · nlinarith [mul_pos h (show 0 < slideTarget (slideDepth τ) by linarith),
      mul_nonneg (sub_nonneg.2 hu.2) (slideDepth_nonneg τ)]

/-- The curves of the slide are injective. -/
theorem injective_slideCurve {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Injective (slideCurve u) := by
  intro τ τ' h
  have h0 : slideFst u τ = slideFst u τ' := congrFun (congrArg (⇑) h) 0
  have h1 : capCoord τ = capCoord τ' := congrFun (congrArg (⇑) h) 1
  have hsq : τ ^ 2 = τ' ^ 2 := by
    rcases lt_trichotomy (τ ^ 2) (τ' ^ 2) with hl | hl | hl
    · exact absurd h0 (slideFst_lt hu hl).ne
    · exact hl
    · exact absurd h0 (slideFst_lt hu hl).ne'
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with rfl | rfl
  · rfl
  · rw [capCoord_neg] at h1
    have : capCoord τ' = 0 := by linarith
    rw [capCoord_eq_zero_iff.1 this, neg_zero]

/-- The depth of the raised cap is smooth. -/
theorem contDiff_slideDepth : ContDiff ℝ ∞ slideDepth :=
  contDiff_const.add (contDiff_id.pow 2)

/-- The depths of the slide depend smoothly on time and parameter. -/
theorem contDiff_slideFst : ContDiff ℝ ∞ fun p : ℝ × ℝ => slideFst p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul (contDiff_slideDepth.comp contDiff_snd)).add
    (contDiff_fst.mul ((contDiff_slideTarget.comp contDiff_slideDepth).comp contDiff_snd))

/-- The curves of the slide depend smoothly on time and parameter. -/
theorem contDiff_slideCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => slideCurve p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_slideFst
  · exact contDiff_capCoord.comp contDiff_snd

/-- The curves of the slide are immersed. -/
theorem deriv_slideCurve_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    deriv (slideCurve u) τ ≠ 0 := by
  intro h0
  have hγ : DifferentiableAt ℝ (slideCurve u) τ :=
    ((contDiff_slideCurve.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)) τ
  have hk : ∀ k, HasDerivAt (fun τ => slideCurve u τ k) 0 τ := fun k => by
    have h := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt τ hγ.hasDerivAt
    rw [h0, map_zero] at h
    exact h
  by_cases hτ : τ = 0
  · subst hτ
    have h := (hk 1).deriv
    rw [show (fun τ => slideCurve u τ 1) = capCoord from rfl, deriv_capCoord_zero] at h
    norm_num at h
  · have hd : HasDerivAt slideDepth (2 * τ) τ := by
      have h := (hasDerivAt_pow 2 τ).const_add (3 / 2 : ℝ)
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
      exact h
    have ht : HasDerivAt slideTarget (deriv slideTarget (slideDepth τ)) (slideDepth τ) :=
      (contDiff_slideTarget.differentiable (by simp) _).hasDerivAt
    have h := (hk 0).unique ((hd.const_mul (1 - u)).add ((ht.comp τ hd).const_mul u))
    have hpos : 0 < 1 - u + u * deriv slideTarget (slideDepth τ) := by
      have := deriv_slideTarget_pos (slideDepth_nonneg τ)
      rcases hu.2.eq_or_lt with rfl | h1
      · linarith
      · nlinarith [mul_nonneg hu.1 this.le]
    have : (1 - u + u * deriv slideTarget (slideDepth τ)) * (2 * τ) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hpos.ne' h1
    · exact hτ (by linarith)

/-- The heights of the slide depend smoothly on time and parameter. -/
theorem contDiff_slideHeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => slideHeight p.1 p.2 :=
  (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((contDiff_slideTarget.comp contDiff_slideDepth).comp contDiff_snd)).sub
      contDiff_const)))

/-- Outside `[-9/8, 9/8]` the slide does not move. -/
theorem slide_eq_zero (u : ℝ) {τ : ℝ} (hτ : τ ∉ Icc (-(9 / 8) : ℝ) (9 / 8)) :
    slideCurve u τ = slideCurve 0 τ ∧ slideHeight u τ = slideHeight 0 τ := by
  have hsq : (5 : ℝ) / 4 ≤ τ ^ 2 := by
    by_contra h
    exact hτ ⟨by nlinarith, by nlinarith⟩
  have ht : slideTarget (slideDepth τ) = slideDepth τ :=
    slideTarget_of_ge (by rw [slideDepth]; linarith)
  have hst : Real.smoothTransition (2 * slideDepth τ - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [slideDepth]; linarith)
  refine ⟨?_, ?_⟩
  · simp only [slideCurve, slideFst, ht]
    ring_nf
  · simp only [slideHeight, ht, hst]
    ring

/-- The cap stays between the lines `x₁ = ± 1`. -/
theorem abs_capCoord_le_one (τ : ℝ) : |capCoord τ| ≤ 1 := by
  have h := capCoord_sq τ
  have := capProfile_le_one (τ ^ 2)
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

/-- The heights of the slide lie between `0` and `1`. -/
theorem slideHeight_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    slideHeight u τ ∈ Icc (0 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg (2 * slideTarget (slideDepth τ) - 2)
  have h1 := Real.smoothTransition.le_one (2 * slideTarget (slideDepth τ) - 2)
  rw [slideHeight]
  exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩

/-- The slide of the raised cap is a ribbon move. -/
theorem isRibbonMove_slide :
    IsRibbonMove slideRegion slideCurve slideHeight (-(5 / 4)) (-(9 / 8)) (9 / 8) (5 / 4) where
  isOpen := by
    have h : ∀ i, Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ => z.1 i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp continuous_fst
    exact (isOpen_lt continuous_const (h 0)).inter ((isOpen_lt (h 0) continuous_const).inter
      ((isOpen_lt (h 1).abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)))
  contDiff_curve := contDiff_slideCurve
  contDiff_height := contDiff_slideHeight
  le := by norm_num
  eq_zero := fun u τ hτ => slide_eq_zero u hτ
  deriv_ne_zero := fun u hu τ _ => deriv_slideCurve_ne_zero hu τ
  injOn := fun u hu => (injective_slideCurve hu).injOn
  mem := by
    intro u hu τ hτ σ hσ
    have hy : slideDepth τ < 3 := by
      rw [slideDepth]
      nlinarith [hτ.1, hτ.2]
    have ht := slideTarget_le (slideDepth_nonneg τ)
    have hm := slideHeight_mem hu τ
    refine ⟨slideFst_pos u τ hu, ?_, (abs_capCoord_le_one τ).trans_lt (by norm_num), ?_⟩
    · show slideFst u τ < 3
      rw [slideFst]
      nlinarith [mul_le_mul_of_nonneg_left ht hu.1]
    · show |slideHeight u τ + σ / 4| < 3
      rw [abs_lt]
      constructor <;> linarith [hσ.1, hσ.2, hm.1, hm.2]
  param_mem := by
    rintro τ σ - ⟨-, h, -, -⟩
    have h' : slideFst 0 τ < 3 := h
    simp only [slideFst, slideDepth, sub_zero, one_mul, zero_mul, add_zero] at h'
    exact ⟨by nlinarith, by nlinarith⟩

/-- The raised cap is the ribbon of the slide at the time `0`. -/
theorem raisedCap_eq_image :
    raisedCap = Prod.map planePoint id '' ribbon (slideCurve 0) (slideHeight 0) := by
  have h0 : ∀ τ, slideFst 0 τ = slideDepth τ := fun τ => by simp [slideFst]
  have h1 : ∀ τ, slideHeight 0 τ = 1 := fun τ => by simp [slideHeight]
  ext p
  constructor
  · rintro ⟨hc, hh⟩
    obtain ⟨τ, e0, e1⟩ := exists_depth_coord hc
    refine ⟨(slideCurve 0 τ, p.2), ⟨τ, rfl, by rw [h1]; exact hh⟩, Prod.ext ?_ rfl⟩
    refine halfPlane_ext ?_ e1
    exact (planePoint_val_zero (slideFst_pos 0 τ ⟨le_rfl, zero_le_one⟩).le).trans
      ((h0 τ).trans e0)
  · rintro ⟨⟨_, t⟩, ⟨τ, rfl, ht⟩, rfl⟩
    have e : (planePoint (slideCurve 0 τ)).1 0 = slideDepth τ :=
      (planePoint_val_zero (slideFst_pos 0 τ ⟨le_rfl, zero_le_one⟩).le).trans (h0 τ)
    refine ⟨?_, by simpa [h1] using ht⟩
    change capCoord τ * capCoord τ +
      2 * Real.smoothTransition (2 - (planePoint (slideCurve 0 τ)).1 0) = 1
    rw [e]
    exact capCoord_mul_self_add τ

/-- The ribbons of the slide embed into the half-plane times the line. -/
theorem injOn_planePoint_ribbon {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (Prod.map planePoint (id : ℝ → ℝ)) (ribbon (slideCurve u) (slideHeight u)) := by
  rintro ⟨_, t⟩ ⟨τ, rfl, -⟩ ⟨_, t'⟩ ⟨τ', rfl, -⟩ h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h
  have e0 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) h1
  have e1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h1
  have hz : ∀ τ, 0 ≤ slideCurve u τ 0 := fun τ => (slideFst_pos u τ hu).le
  simp only [planePoint_val_zero (hz τ), planePoint_val_zero (hz τ'), planePoint_val_one] at e0 e1
  refine Prod.ext ?_ rfl
  ext k
  fin_cases k
  · exact e0
  · exact e1

/-- The moving part of the ribbon of the slide at the time `u`. -/
def slidePart (u : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  Prod.map planePoint id ''
    (ribbonMap (slideCurve u) (slideHeight u) '' (Icc (-(9 / 8) : ℝ) (9 / 8) ×ˢ Icc (-1 : ℝ) 1))

/-- The moving part of the slide lies in the half-ball. -/
theorem slidePart_subset {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : slidePart u ⊆ standardHalfBall := by
  rintro _ ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩
  obtain ⟨h0, h0', h1, h2⟩ := isRibbonMove_slide.mem u hu τ hτ σ hσ
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · change |(planePoint (slideCurve u τ)).1 0| ≤ 3
      rw [planePoint_val_zero (slideFst_pos u τ hu).le]
      exact abs_le.2 ⟨(by linarith [slideFst_pos u τ hu] : (-3 : ℝ) ≤ slideFst u τ), h0'.le⟩
    · exact h1.le
  · exact ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩

/-- Replacing the moving part of the raised cap by its position at the time `1` gives the ribbon
at the time `1`. -/
theorem raisedCap_diff_union :
    raisedCap \ slidePart 0 ∪ slidePart 1 =
      Prod.map planePoint id '' ribbon (slideCurve 1) (slideHeight 1) := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hfix : ∀ τ σ, τ ∉ Icc (-(9 / 8) : ℝ) (9 / 8) →
      ribbonMap (slideCurve 1) (slideHeight 1) (τ, σ) =
        ribbonMap (slideCurve 0) (slideHeight 0) (τ, σ) := fun τ σ hτ => by
    simp only [ribbonMap, (slide_eq_zero 1 hτ).1, (slide_eq_zero 1 hτ).2]
  rw [raisedCap_eq_image]
  ext p
  constructor
  · rintro (⟨⟨z, hz, rfl⟩, hnot⟩ | ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩)
    · obtain ⟨τ, σ, hσ, rfl⟩ := exists_eq_ribbonMap hz
      have hτ : τ ∉ Icc (-(9 / 8) : ℝ) (9 / 8) := fun h =>
        hnot ⟨_, ⟨(τ, σ), ⟨h, hσ⟩, rfl⟩, rfl⟩
      rw [← hfix τ σ hτ]
      exact ⟨_, ribbonMap_mem_ribbon _ _ τ hσ, rfl⟩
    · exact ⟨_, ribbonMap_mem_ribbon _ _ τ hσ, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨τ, σ, hσ, rfl⟩ := exists_eq_ribbonMap hz
    by_cases hτ : τ ∈ Icc (-(9 / 8) : ℝ) (9 / 8)
    · exact Or.inr ⟨_, ⟨(τ, σ), ⟨hτ, hσ⟩, rfl⟩, rfl⟩
    · rw [hfix τ σ hτ]
      refine Or.inl ⟨⟨_, ribbonMap_mem_ribbon _ _ τ hσ, rfl⟩, ?_⟩
      rintro ⟨_, ⟨⟨τ', σ'⟩, ⟨hτ', hσ'⟩, rfl⟩, he⟩
      have h1 := injOn_planePoint_ribbon h00 (ribbonMap_mem_ribbon _ _ τ' hσ')
        (ribbonMap_mem_ribbon _ _ τ hσ) he
      have e : τ' = τ := injective_slideCurve h00 (congrArg Prod.fst h1)
      exact hτ (e ▸ hτ')

/-- In the half-ball the ribbon of the slide at the time `1` is the lowered cap. -/
theorem image_ribbon_slide_one_inter :
    Prod.map planePoint id '' ribbon (slideCurve 1) (slideHeight 1) ∩ standardHalfBall =
      loweredCap ∩ standardHalfBall := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfst : ∀ τ, slideFst 1 τ = slideTarget (slideDepth τ) := fun τ => by simp [slideFst]
  have hht : ∀ τ, slideHeight 1 τ =
      Real.smoothTransition (2 * slideTarget (slideDepth τ) - 2) := fun τ => by simp [slideHeight]
  ext p
  constructor
  · rintro ⟨⟨⟨_, t⟩, ⟨τ, rfl, ht⟩, rfl⟩, hbox⟩
    refine ⟨?_, hbox⟩
    have e0 : (planePoint (slideCurve 1 τ)).1 0 = slideTarget (slideDepth τ) :=
      (planePoint_val_zero (slideFst_pos 1 τ h11).le).trans (hfst τ)
    rw [hht] at ht
    by_cases hlow : slideTarget (slideDepth τ) ≤ 3 / 4
    · refine Or.inl ⟨e0.le.trans hlow, ?_, ?_⟩
      · change capCoord τ * capCoord τ +
          2 * Real.smoothTransition (2 - 4 * (planePoint (slideCurve 1 τ)).1 0) = 1
        rw [e0]
        rcases le_or_gt (slideDepth τ) 2 with hy | hy
        · rw [slideTarget_of_le hy, show 4 * (slideDepth τ / 4) = slideDepth τ by ring]
          exact capCoord_mul_self_add τ
        · have hc : 1 / 2 ≤ τ ^ 2 := by
            rw [slideDepth] at hy
            linarith
          have hq := div_four_le_slideTarget (slideDepth_nonneg τ)
          rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
          rcases sq_eq_one_of_half_le hc with h | h <;> rw [h] <;> norm_num
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero] at ht
        exact ht
    · refine Or.inr ⟨e0.symm ▸ not_le.1 hlow, ?_, ?_⟩
      · refine sq_eq_one_of_half_le ?_
        by_contra hc
        rw [slideTarget_of_le (by rw [slideDepth]; linarith [not_le.1 hc]), slideDepth] at hlow
        linarith [not_le.1 hlow, not_le.1 hc]
      · change |t - Real.smoothTransition (2 * (planePoint (slideCurve 1 τ)).1 0 - 2)| ≤ 1 / 4
        rwa [e0]
  · rintro ⟨hp, hbox⟩
    refine ⟨?_, hbox⟩
    have hx3 : p.1.1 0 ≤ 3 := le_of_abs_le (hbox.1 0)
    suffices h : ∃ τ, slideTarget (slideDepth τ) = p.1.1 0 ∧ capCoord τ = p.1.1 1 ∧
        |p.2 - Real.smoothTransition (2 * p.1.1 0 - 2)| ≤ 1 / 4 by
      obtain ⟨τ, e0, e1, hh⟩ := h
      refine ⟨(slideCurve 1 τ, p.2), ⟨τ, rfl, by rw [hht, e0]; exact hh⟩, Prod.ext ?_ rfl⟩
      exact halfPlane_ext ((planePoint_val_zero (slideFst_pos 1 τ h11).le).trans
        ((hfst τ).trans e0)) e1
    rcases hp with ⟨h0, hc, hh⟩ | ⟨h0, hc, hh⟩
    · have hh' : |p.2 - Real.smoothTransition (2 * p.1.1 0 - 2)| ≤ 1 / 4 := by
        rwa [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
      rcases le_or_gt (4 * p.1.1 0) 2 with hx | hx
      · obtain ⟨τ, e0, e1⟩ := exists_depth_coord hc
        exact ⟨τ, by rw [e0, slideTarget_of_le hx]; ring, e1, hh'⟩
      · have hc' : p.1.1 1 = 1 ∨ p.1.1 1 = -1 := by
          rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero] at hc
          exact mul_self_eq_one_iff.1 hc
        obtain ⟨τ, e0, e1⟩ := exists_target_eq (by linarith) hx3 hc'
        exact ⟨τ, e0, e1, hh'⟩
    · obtain ⟨τ, e0, e1⟩ := exists_target_eq (by linarith) hx3 hc
      exact ⟨τ, e0, e1, hh⟩

/-! ### The slide in a chart at the boundary -/

/-- If the set `A` is the picture `P` in the image of the box `B` under `Q`, which is injective
on `B`, then replacing the image of `C ⊆ B` by that of `G ⊆ B` gives `A` outside and
`P \ C ∪ G` inside. -/
private theorem image_diff_union {M N : Type*} {Q : M → N} {B C G P : Set M} (hQ : InjOn Q B)
    (hC : C ⊆ B) (hG : G ⊆ B) {A : Set N} (hA : A ∩ Q '' B = Q '' (P ∩ B)) :
    A \ Q '' C ∪ Q '' G = A \ Q '' B ∪ Q '' ((P \ C ∪ G) ∩ B) := by
  have hP : (P \ C ∪ G) ∩ B = (P ∩ B) \ C ∪ G := by
    rw [union_inter_distrib_right, inter_eq_left.2 hG, inter_sdiff_right_comm]
  rw [hP, image_union, ← union_assoc]
  congr 1
  have h2 : Q '' ((P ∩ B) \ C) = (A ∩ Q '' B) \ Q '' C := by
    ext y
    constructor
    · rintro ⟨p, ⟨hp, hpC⟩, rfl⟩
      exact ⟨hA.symm ▸ mem_image_of_mem _ hp,
        fun ⟨c, hc, e⟩ => hpC (hQ (hC hc) hp.2 e ▸ hc)⟩
    · rintro ⟨hy, hyC⟩
      obtain ⟨p, hp, rfl⟩ := (hA ▸ hy : y ∈ Q '' (P ∩ B))
      exact ⟨p, ⟨hp, fun hpC => hyC (mem_image_of_mem _ hpC)⟩, rfl⟩
  rw [h2]
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h3 : y ∈ Q '' B
    · exact Or.inr ⟨⟨h1, h3⟩, h2⟩
    · exact Or.inl ⟨h1, h3⟩
  · rintro (⟨h1, h2⟩ | ⟨⟨h1, -⟩, h2⟩)
    · exact ⟨h1, fun h3 => h2 (image_mono hC h3)⟩
    · exact ⟨h1, h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {L : Type*}

/-- In a chart at the boundary, the map `(z, t) ↦ (ψ (planePoint z), f t)` is a local
diffeomorphism at the points with `0 < z₀`. -/
theorem IsOrientedHalfDisc.isLocalDiffeomorphAt_planePoint
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) {z : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hz : 0 < z.1 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map ψ f ∘ Prod.map planePoint id) z := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map (ψ ∘ (𝓡∂ 2).symm) f) (z.1, z.2) :=
    IsLocalDiffeomorphAt.prodMap (hψ.isLocalDiffeomorphAt_comp_symm hz)
      (Manifold.isLocalDiffeomorph_of_deriv_ne_zero hf.1 (fun t => (hf.2 t).ne') _)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < y.1 0} :=
    isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        continuous_fst)
  filter_upwards [hopen.mem_nhds hz] with y hy
  have hy' : (0 : ℝ) < y.1 0 := hy
  show (ψ ((𝓡∂ 2).symm y.1), f y.2) = (ψ (planePoint y.1), f y.2)
  have hval : ((𝓡∂ 2).symm y.1).val = y.1 :=
    (𝓡∂ 2).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact show 0 ≤ y.1 0 from hy'.le)
  have hpt : (𝓡∂ 2).symm y.1 = planePoint y.1 :=
    halfPlane_ext (by rw [planePoint_val_zero hy'.le, hval]) (by rw [planePoint_val_one, hval])
  rw [hpt]

/-- **Sliding a raised cap to the boundary.**  A stated tangle which is the raised cap in the
half-ball of a chart at the boundary is isotopic to the stated tangle with the same states which
is the lowered cap there and the same outside. -/
theorem StatedTangle.exists_isotopicB_loweredCap [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {C : StatedTangle I (I.boundary S) L}
    (hC : C.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (raisedCap ∩ standardHalfBall)) :
    ∃ C' : StatedTangle I (I.boundary S) L, C.IsotopicB C' ∧
      C'.1.1 = C.1.1 \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' (loweredCap ∩ standardHalfBall) ∧ C'.1.2 = C.1.2 := by
  set q : EuclideanSpace ℝ (Fin 2) × ℝ → S × ℝ := Prod.map ψ f ∘ Prod.map planePoint id with hq
  have hinj := KRel.injOn_prodMap hψ hf
  have hin : Prod.map planePoint id '' slideRegion ⊆ standardHalfBall := by
    rintro _ ⟨z, ⟨h0, h0', h1, h2⟩, rfl⟩
    refine ⟨fun k => ?_, ⟨by simpa using (abs_lt.1 h2).1.le, by simpa using (abs_lt.1 h2).2.le⟩⟩
    fin_cases k
    · change |(planePoint z.1).1 0| ≤ 3
      rw [planePoint_val_zero h0.le]
      exact abs_le.2 ⟨by linarith, h0'.le⟩
    · exact h1.le
  have hplane : InjOn (Prod.map planePoint (id : ℝ → ℝ))
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ z.1 0} := by
    intro z hz w hw h
    refine Prod.ext ?_ (congrArg Prod.snd h :)
    have e0 := congrArg (fun x : EuclideanHalfSpace 2 × ℝ => x.1.1 0) h
    have e1 := congrArg (fun x : EuclideanHalfSpace 2 × ℝ => x.1.1 1) h
    simp only [Prod.map_fst, planePoint_val_zero hz, planePoint_val_one] at e0 e1
    rw [planePoint_val_zero hw] at e0
    ext k
    fin_cases k
    · exact e0
    · exact e1
  have hsub : slideRegion ⊆ {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ z.1 0} := fun z hz => hz.1.le
  have hqinj : InjOn q slideRegion :=
    hinj.comp (hplane.mono hsub) fun z hz => hin (mem_image_of_mem _ hz)
  have hloc : ∀ z ∈ slideRegion, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ q z := fun z hz => hψ.isLocalDiffeomorphAt_planePoint hf hz.1
  have hribbon : ribbon (slideCurve 0) (slideHeight 0) ⊆
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ z.1 0} := by
    rintro z ⟨τ, hz, -⟩
    change 0 ≤ z.1 0
    rw [hz]
    exact (slideFst_pos 0 τ ⟨le_rfl, zero_le_one⟩).le
  have hpic : C.1.1 ∩ q '' slideRegion =
      q '' (ribbon (slideCurve 0) (slideHeight 0) ∩ slideRegion) := by
    have himg : ∀ X, q '' X = Prod.map ψ f '' (Prod.map planePoint id '' X) := fun X =>
      image_comp _ _ X
    rw [himg, himg, hplane.image_inter hribbon hsub, ← raisedCap_eq_image]
    calc C.1.1 ∩ Prod.map ψ f '' (Prod.map planePoint id '' slideRegion)
        = (C.1.1 ∩ Prod.map ψ f '' standardHalfBall) ∩
            Prod.map ψ f '' (Prod.map planePoint id '' slideRegion) := by
          rw [inter_assoc, inter_eq_right.2 (image_mono hin)]
      _ = Prod.map ψ f '' (raisedCap ∩ standardHalfBall ∩
            Prod.map planePoint id '' slideRegion) := by
          rw [hC, hinj.image_inter inter_subset_right hin]
      _ = _ := by rw [inter_assoc, inter_eq_right.2 hin]
  obtain ⟨C', hiso, hset, hends⟩ :=
    StatedTangle.exists_isotopicB_of_isRibbonMove hloc hqinj isRibbonMove_slide C hpic
  refine ⟨C', hiso, ?_, hends⟩
  have h01 : ∀ u : ℝ, q '' (ribbonMap (slideCurve u) (slideHeight u) ''
      (Icc (-(9 / 8) : ℝ) (9 / 8) ×ˢ Icc (-1 : ℝ) 1)) = Prod.map ψ f '' slidePart u := fun u =>
    image_comp _ _ _
  rw [hset, h01, h01, image_diff_union hinj (slidePart_subset ⟨le_rfl, zero_le_one⟩)
    (slidePart_subset ⟨zero_le_one, le_rfl⟩) hC, raisedCap_diff_union,
    image_ribbon_slide_one_inter]

end Skein
