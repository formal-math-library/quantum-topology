import Canon.Topology.Knot.Khovanov.ResolutionConfiguration.Surgery
import Canon.Models.LadybugEquator

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)

open StereographicNorth LadybugEquator

namespace LadybugSurgeries

/-- The real and imaginary parts of a point of the unit circle have squares summing to `1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  linear_combination -h

/-- A point of the unit circle with given real and imaginary parts.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem exists_circle (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ∃ z : Circle, (z : ℂ).re = a ∧ (z : ℂ).im = b := by
  have hw : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    have h' := Complex.sq_norm (⟨a, b⟩ : ℂ)
    rw [Complex.normSq_apply] at h'
    simp only at h'
    have hn := norm_nonneg (⟨a, b⟩ : ℂ)
    nlinarith
  exact ⟨⟨⟨a, b⟩, mem_sphere_zero_iff_norm.2 hw⟩, rfl, rfl⟩

/-- The fold `z ↦ (ρ Re z, ρ max (Im z) 0)` of the unit circle onto the boundary of the upper half
disk of radius `ρ`: the upper half circle is kept, the lower half is pressed onto the diameter.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def fold (ρ : ℝ) (z : Circle) : ℝ × ℝ :=
  (ρ * (z : ℂ).re, ρ * max (z : ℂ).im 0)

/-- The fold is continuous.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem continuous_fold (ρ : ℝ) : Continuous (fold ρ) :=
  (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)).prodMk
    (continuous_const.mul ((Complex.continuous_im.comp continuous_subtype_val).max
      continuous_const))

/-- The fold lands in the closed disk of radius `ρ`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem fold_sq_le (ρ : ℝ) (z : Circle) : (fold ρ z).1 ^ 2 + (fold ρ z).2 ^ 2 ≤ ρ ^ 2 := by
  have hz := re_sq_add_im_sq z
  have hm : max (z : ℂ).im 0 ^ 2 ≤ (z : ℂ).im ^ 2 := by
    rcases le_total 0 (z : ℂ).im with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (z : ℂ).im]
  simp only [fold]
  nlinarith [sq_nonneg ρ]

/-- For `ρ > 0` the fold is injective.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem fold_injective {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (fold ρ) := by
  intro z w h
  simp only [fold, Prod.mk.injEq] at h
  have hre : (z : ℂ).re = (w : ℂ).re := mul_left_cancel₀ hρ.ne' h.1
  have hm : max (z : ℂ).im 0 = max (w : ℂ).im 0 := mul_left_cancel₀ hρ.ne' h.2
  have hz := re_sq_add_im_sq z
  have hw := re_sq_add_im_sq w
  have hsq : (z : ℂ).im ^ 2 = (w : ℂ).im ^ 2 := by rw [hre] at hz; linarith
  have him : (z : ℂ).im = (w : ℂ).im := by
    rcases le_total 0 (z : ℂ).im with hz0 | hz0 <;>
      rcases le_total 0 (w : ℂ).im with hw0 | hw0
    · rwa [max_eq_left hz0, max_eq_left hw0] at hm
    · rw [max_eq_left hz0, max_eq_right hw0] at hm
      rw [hm] at hsq ⊢
      nlinarith
    · rw [max_eq_right hz0, max_eq_left hw0] at hm
      rw [← hm] at hsq ⊢
      nlinarith
    · nlinarith
  exact Subtype.ext (Complex.ext hre him)

/-- The image of the fold: the diameter `v = 0, u² ≤ ρ²` and the upper half circle
`u² + v² = ρ², v ≥ 0`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem mem_range_fold {ρ : ℝ} (hρ : 0 < ρ) (u v : ℝ) :
    (u, v) ∈ Set.range (fold ρ) ↔
      (v = 0 ∧ u ^ 2 ≤ ρ ^ 2) ∨ (u ^ 2 + v ^ 2 = ρ ^ 2 ∧ 0 ≤ v) := by
  constructor
  · rintro ⟨z, h⟩
    simp only [fold, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hz := re_sq_add_im_sq z
    rcases le_total 0 (z : ℂ).im with h | h
    · rw [max_eq_left h]
      refine Or.inr ⟨by linear_combination ρ ^ 2 * hz, by positivity⟩
    · rw [max_eq_right h]
      refine Or.inl ⟨by ring, ?_⟩
      nlinarith [sq_nonneg ((z : ℂ).im), sq_nonneg ρ]
  · rintro (⟨rfl, hu⟩ | ⟨huv, hv⟩)
    · have ha : (u / ρ) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]
        exact hu
      obtain ⟨z, hre, him⟩ := exists_circle (u / ρ) (-√(1 - (u / ρ) ^ 2)) (by
        rw [neg_sq, Real.sq_sqrt (by linarith)]
        ring)
      refine ⟨z, ?_⟩
      simp only [fold, hre, him]
      rw [max_eq_right (neg_nonpos.2 (Real.sqrt_nonneg _))]
      ext
      · field_simp
      · simp
    · obtain ⟨z, hre, him⟩ := exists_circle (u / ρ) (v / ρ) (by
        rw [div_pow, div_pow, ← add_div, huv, div_self (by positivity)])
      refine ⟨z, ?_⟩
      simp only [fold, hre, him]
      rw [max_eq_left (div_nonneg hv hρ.le)]
      ext
      · field_simp
      · field_simp

/-- The fold lifted to `S²` over the plane of `x₀`, `x₂`: the point `(u, σ √(1 - u² - v²), -v)` for
`(u, v)` the fold of `z`, with `σ = ±1` the side of the plane.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def liftY (σ ρ : ℝ) (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 ≤ 1) (z : Circle) : S2 :=
  mkPt (fold ρ z).1 (σ * √(1 - (fold ρ z).1 ^ 2 - (fold ρ z).2 ^ 2)) (-(fold ρ z).2) (by
    have h := fold_sq_le ρ z
    rw [mul_pow, hσ, Real.sq_sqrt (by linarith), neg_sq]
    ring)

/-- The fold lifted to `S²` over the plane of `x₁`, `x₂`: the point `(σ √(1 - u² - v²), u, v)` for
`(u, v)` the fold of `z`, with `σ = ±1` the side of the plane.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def liftX (σ ρ : ℝ) (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 ≤ 1) (z : Circle) : S2 :=
  mkPt (σ * √(1 - (fold ρ z).1 ^ 2 - (fold ρ z).2 ^ 2)) (fold ρ z).1 (fold ρ z).2 (by
    have h := fold_sq_le ρ z
    rw [mul_pow, hσ, Real.sq_sqrt (by linarith)]
    ring)

/-- The coordinates of `liftY σ ρ z`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem liftY_coords (σ ρ : ℝ) (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 ≤ 1) (z : Circle) :
    (liftY σ ρ hσ hρ z).1 0 = (fold ρ z).1 ∧
      (liftY σ ρ hσ hρ z).1 1 = σ * √(1 - (fold ρ z).1 ^ 2 - (fold ρ z).2 ^ 2) ∧
      (liftY σ ρ hσ hρ z).1 2 = -(fold ρ z).2 := by
  simp [liftY, mkPt]

/-- The coordinates of `liftX σ ρ z`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem liftX_coords (σ ρ : ℝ) (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 ≤ 1) (z : Circle) :
    (liftX σ ρ hσ hρ z).1 0 = σ * √(1 - (fold ρ z).1 ^ 2 - (fold ρ z).2 ^ 2) ∧
      (liftX σ ρ hσ hρ z).1 1 = (fold ρ z).1 ∧ (liftX σ ρ hσ hρ z).1 2 = (fold ρ z).2 := by
  simp [liftX, mkPt]

/-- For `ρ > 0`, `liftY σ ρ` is a topological embedding of the circle.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem liftY_isEmbedding (σ ρ : ℝ) (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 ≤ 1) (hρ0 : 0 < ρ) :
    Topology.IsEmbedding (liftY σ ρ hσ hρ) := by
  have hf := continuous_fold ρ
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · unfold liftY mkPt
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_fst.comp hf
    · exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub
        ((continuous_fst.comp hf).pow 2)).sub ((continuous_snd.comp hf).pow 2)))
    · exact (continuous_snd.comp hf).neg
  · intro z w h
    have h0 := congrArg (fun x : S2 => x.1 0) h
    have h2 := congrArg (fun x : S2 => x.1 2) h
    simp only [(liftY_coords σ ρ hσ hρ z).1, (liftY_coords σ ρ hσ hρ w).1,
      (liftY_coords σ ρ hσ hρ z).2.2, (liftY_coords σ ρ hσ hρ w).2.2] at h0 h2
    exact fold_injective hρ0 (Prod.ext h0 (neg_injective h2))

/-- For `ρ > 0`, `liftX σ ρ` is a topological embedding of the circle.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem liftX_isEmbedding (σ ρ : ℝ) (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 ≤ 1) (hρ0 : 0 < ρ) :
    Topology.IsEmbedding (liftX σ ρ hσ hρ) := by
  have hf := continuous_fold ρ
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · unfold liftX mkPt
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub
        ((continuous_fst.comp hf).pow 2)).sub ((continuous_snd.comp hf).pow 2)))
    · exact continuous_fst.comp hf
    · exact continuous_snd.comp hf
  · intro z w h
    have h1 := congrArg (fun x : S2 => x.1 1) h
    have h2 := congrArg (fun x : S2 => x.1 2) h
    simp only [(liftX_coords σ ρ hσ hρ z).2.1, (liftX_coords σ ρ hσ hρ w).2.1,
      (liftX_coords σ ρ hσ hρ z).2.2, (liftX_coords σ ρ hσ hρ w).2.2] at h1 h2
    exact fold_injective hρ0 (Prod.ext h1 h2)

/-- `σ √(x²) = x` when `σ = ±1` and `σ x ≥ 0`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem mul_sqrt_sq {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : 0 ≤ σ * x) : σ * √(x ^ 2) = x := by
  rw [Real.sqrt_sq_eq_abs]
  rcases hσ with rfl | rfl
  · rw [one_mul] at hx ⊢
    exact abs_of_nonneg hx
  · rw [abs_of_nonpos (by linarith)]
    ring

/-- The image of `liftY σ ρ`: the points on the side `σ x₁ ≥ 0` whose `(x₀, -x₂)` lies on the
boundary of the upper half disk of radius `ρ`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem mem_range_liftY (σ ρ : ℝ) (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 ≤ 1) (hρ0 : 0 < ρ)
    (hσ1 : σ = 1 ∨ σ = -1) (x : S2) :
    x ∈ Set.range (liftY σ ρ hσ hρ) ↔ 0 ≤ σ * x.1 1 ∧
      ((x.1 2 = 0 ∧ x.1 0 ^ 2 ≤ ρ ^ 2) ∨ (x.1 0 ^ 2 + x.1 2 ^ 2 = ρ ^ 2 ∧ x.1 2 ≤ 0)) := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c0, c1, c2⟩ := liftY_coords σ ρ hσ hρ z
    have hr := (mem_range_fold hρ0 (fold ρ z).1 (fold ρ z).2).1 ⟨z, rfl⟩
    rw [c0, c1, c2, ← mul_assoc, ← sq, hσ, one_mul]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rcases hr with ⟨hv, hu⟩ | ⟨huv, hv⟩
    · exact Or.inl ⟨by rw [hv, neg_zero], hu⟩
    · exact Or.inr ⟨by rw [neg_sq]; exact huv, by linarith⟩
  · rintro ⟨hx1, hx⟩
    have hs := sq_add_sq_add_sq x
    obtain ⟨z, hz⟩ := (mem_range_fold hρ0 (x.1 0) (-x.1 2)).2 (by
      rcases hx with ⟨h2, h0⟩ | ⟨h02, h2⟩
      · exact Or.inl ⟨by rw [h2, neg_zero], h0⟩
      · exact Or.inr ⟨by rw [neg_sq]; exact h02, by linarith⟩)
    refine ⟨z, ext_coords ?_ ?_ ?_⟩
    · rw [(liftY_coords σ ρ hσ hρ z).1, hz]
    · rw [(liftY_coords σ ρ hσ hρ z).2.1, hz,
        show 1 - x.1 0 ^ 2 - (-x.1 2) ^ 2 = x.1 1 ^ 2 by linarith [neg_sq (x.1 2)]]
      exact mul_sqrt_sq hσ1 hx1
    · rw [(liftY_coords σ ρ hσ hρ z).2.2, hz, neg_neg]

/-- The image of `liftX σ ρ`: the points on the side `σ x₀ ≥ 0` whose `(x₁, x₂)` lies on the
boundary of the upper half disk of radius `ρ`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem mem_range_liftX (σ ρ : ℝ) (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 ≤ 1) (hρ0 : 0 < ρ)
    (hσ1 : σ = 1 ∨ σ = -1) (x : S2) :
    x ∈ Set.range (liftX σ ρ hσ hρ) ↔ 0 ≤ σ * x.1 0 ∧
      ((x.1 2 = 0 ∧ x.1 1 ^ 2 ≤ ρ ^ 2) ∨ (x.1 1 ^ 2 + x.1 2 ^ 2 = ρ ^ 2 ∧ 0 ≤ x.1 2)) := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c0, c1, c2⟩ := liftX_coords σ ρ hσ hρ z
    have hr := (mem_range_fold hρ0 (fold ρ z).1 (fold ρ z).2).1 ⟨z, rfl⟩
    rw [c0, c1, c2, ← mul_assoc, ← sq, hσ, one_mul]
    exact ⟨Real.sqrt_nonneg _, hr⟩
  · rintro ⟨hx0, hx⟩
    have hs := sq_add_sq_add_sq x
    obtain ⟨z, hz⟩ := (mem_range_fold hρ0 (x.1 1) (x.1 2)).2 hx
    refine ⟨z, ext_coords ?_ ?_ ?_⟩
    · rw [(liftX_coords σ ρ hσ hρ z).1, hz,
        show 1 - x.1 1 ^ 2 - x.1 2 ^ 2 = x.1 0 ^ 2 by linarith]
      exact mul_sqrt_sq hσ1 hx0
    · rw [(liftX_coords σ ρ hσ hρ z).2.1, hz]
    · rw [(liftX_coords σ ρ hσ hρ z).2.2, hz]

/-- The circle `Z_{1,1}` of the surgery along `A1`: the arc `x₁ ≥ 3/5` of the equator and the
southern half of the small circle `x₁ = 3/5`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
def Z11 : Set S2 := {x | (x.1 2 = 0 ∧ 3 / 5 ≤ x.1 1) ∨ (x.1 1 = 3 / 5 ∧ x.1 2 ≤ 0)}

/-- The circle `Z_{1,2}` of the surgery along `A1`: the arc `x₁ ≤ -3/5` of the equator and the
southern half of the small circle `x₁ = -3/5`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
def Z12 : Set S2 := {x | (x.1 2 = 0 ∧ x.1 1 ≤ -3 / 5) ∨ (x.1 1 = -3 / 5 ∧ x.1 2 ≤ 0)}

/-- The circle `Z_{2,1}` of the surgery along `A2`: the arc `x₀ ≤ 0` of the equator and the
northern half of the great circle `x₀ = 0`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
def Z21 : Set S2 := {x | (x.1 2 = 0 ∧ x.1 0 ≤ 0) ∨ (x.1 0 = 0 ∧ 0 ≤ x.1 2)}

/-- The circle `Z_{2,2}` of the surgery along `A2`: the arc `x₀ ≥ 12/13` of the equator and the
northern half of the small circle `x₀ = 12/13`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
def Z22 : Set S2 := {x | (x.1 2 = 0 ∧ 12 / 13 ≤ x.1 0) ∨ (x.1 0 = 12 / 13 ∧ 0 ≤ x.1 2)}

/-- `Z11` is the image of an embedding of the circle.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
theorem isEmbedding_Z11 : ∃ f : Circle → S2, Topology.IsEmbedding f ∧ Set.range f = Z11 := by
  refine ⟨liftY 1 (4 / 5) (by norm_num) (by norm_num),
    liftY_isEmbedding _ _ _ _ (by norm_num), ?_⟩
  ext x
  rw [mem_range_liftY _ _ _ _ (by norm_num) (Or.inl rfl), one_mul]
  have hs := sq_add_sq_add_sq x
  constructor
  · rintro ⟨h1, ⟨h2, h0⟩ | ⟨h02, h2⟩⟩
    · rw [h2] at hs
      exact Or.inl ⟨h2, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, h2⟩
  · rintro (⟨h2, h1⟩ | ⟨h1, h2⟩)
    · rw [h2] at hs
      exact ⟨by linarith, Or.inl ⟨h2, by nlinarith⟩⟩
    · rw [h1] at hs
      exact ⟨by linarith, Or.inr ⟨by linarith, h2⟩⟩

/-- `Z12` is the image of an embedding of the circle.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
theorem isEmbedding_Z12 : ∃ f : Circle → S2, Topology.IsEmbedding f ∧ Set.range f = Z12 := by
  refine ⟨liftY (-1) (4 / 5) (by norm_num) (by norm_num),
    liftY_isEmbedding _ _ _ _ (by norm_num), ?_⟩
  ext x
  rw [mem_range_liftY _ _ _ _ (by norm_num) (Or.inr rfl), neg_one_mul]
  have hs := sq_add_sq_add_sq x
  constructor
  · rintro ⟨h1, ⟨h2, h0⟩ | ⟨h02, h2⟩⟩
    · rw [h2] at hs
      exact Or.inl ⟨h2, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, h2⟩
  · rintro (⟨h2, h1⟩ | ⟨h1, h2⟩)
    · rw [h2] at hs
      exact ⟨by linarith, Or.inl ⟨h2, by nlinarith⟩⟩
    · rw [h1] at hs
      exact ⟨by linarith, Or.inr ⟨by linarith, h2⟩⟩

/-- `Z21` is the image of an embedding of the circle.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
theorem isEmbedding_Z21 : ∃ f : Circle → S2, Topology.IsEmbedding f ∧ Set.range f = Z21 := by
  refine ⟨liftX (-1) 1 (by norm_num) (by norm_num),
    liftX_isEmbedding _ _ _ _ (by norm_num), ?_⟩
  ext x
  rw [mem_range_liftX _ _ _ _ (by norm_num) (Or.inr rfl), neg_one_mul]
  have hs := sq_add_sq_add_sq x
  constructor
  · rintro ⟨h0, ⟨h2, h1⟩ | ⟨h12, h2⟩⟩
    · exact Or.inl ⟨h2, by linarith⟩
    · exact Or.inr ⟨by nlinarith, h2⟩
  · rintro (⟨h2, h0⟩ | ⟨h0, h2⟩)
    · rw [h2] at hs
      exact ⟨by linarith, Or.inl ⟨h2, by nlinarith⟩⟩
    · rw [h0] at hs
      exact ⟨by linarith, Or.inr ⟨by linarith, h2⟩⟩

/-- `Z22` is the image of an embedding of the circle.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
theorem isEmbedding_Z22 : ∃ f : Circle → S2, Topology.IsEmbedding f ∧ Set.range f = Z22 := by
  refine ⟨liftX 1 (5 / 13) (by norm_num) (by norm_num),
    liftX_isEmbedding _ _ _ _ (by norm_num), ?_⟩
  ext x
  rw [mem_range_liftX _ _ _ _ (by norm_num) (Or.inl rfl), one_mul]
  have hs := sq_add_sq_add_sq x
  constructor
  · rintro ⟨h0, ⟨h2, h1⟩ | ⟨h12, h2⟩⟩
    · rw [h2] at hs
      exact Or.inl ⟨h2, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, h2⟩
  · rintro (⟨h2, h0⟩ | ⟨h0, h2⟩)
    · rw [h2] at hs
      exact ⟨by linarith, Or.inl ⟨h2, by nlinarith⟩⟩
    · rw [h0] at hs
      exact ⟨by linarith, Or.inr ⟨by linarith, h2⟩⟩

/-- For `t ∈ [0, 1]`, `sin (πt) = 0` exactly at the two ends.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem sin_pi_mul_eq_zero_iff (t : unitInterval) :
    Real.sin (Real.pi * t) = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun h' => hne.1 (Subtype.ext h'.symm))
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h' => hne.2 (Subtype.ext h'))
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
      (by nlinarith [Real.pi_pos])
    linarith
  · rintro (rfl | rfl)
    · simp
    · simp

/-- For `t ∈ [0, 1]`, `sin (πt) ≥ 0`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem sin_pi_mul_nonneg (t : unitInterval) : 0 ≤ Real.sin (Real.pi * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem t.2).1 (pi_mul_mem t.2).2

/-- A point `(a, b)` of the upper half of the unit circle is `(cos πt, sin πt)` for some
`t ∈ [0, 1]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem exists_angle (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (hb : 0 ≤ b) :
    ∃ t : unitInterval, Real.cos (Real.pi * t) = a ∧ Real.sin (Real.pi * t) = b := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 1), sq_nonneg (a - 1)]
  refine ⟨⟨Real.arccos a / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, ?_⟩
  have hpi : Real.pi * (Real.arccos a / Real.pi) = Real.arccos a := by field_simp
  simp only [hpi]
  refine ⟨Real.cos_arccos ha.1 ha.2, ?_⟩
  rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]

/-- The half-width `c(s) = √(1 - 9s²/25)` of the band along `A1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def c1 (s : ℝ) : ℝ := √(1 - 9 * s ^ 2 / 25)

/-- `c(s)² = 1 - 9s²/25` on `[-1, 1]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem c1_sq {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : c1 s ^ 2 = 1 - 9 * s ^ 2 / 25 :=
  Real.sq_sqrt (by nlinarith [hs.1, hs.2])

/-- `c(s) ≥ 4/5` on `[-1, 1]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem c1_ge {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : 4 / 5 ≤ c1 s := by
  rw [c1, show (4 / 5 : ℝ) = √((4 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2])

/-- The band along `A1`: `(t, s) ↦ (c(s) cos πt, 3s/5, -c(s) sin πt)`, its core `s = 0` the arc
`A1`, its short ends sub-arcs of the equator about `(±1, 0, 0)`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def band1 (p : unitInterval × Set.Icc (-1 : ℝ) 1) : S2 :=
  mkPt (c1 p.2 * Real.cos (Real.pi * p.1)) (3 / 5 * p.2) (-(c1 p.2 * Real.sin (Real.pi * p.1)))
    (by linear_combination c1_sq p.2.2 + c1 p.2 ^ 2 * Real.cos_sq_add_sin_sq (Real.pi * p.1))

/-- The coordinates of `band1 p`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem band1_coords (p : unitInterval × Set.Icc (-1 : ℝ) 1) :
    (band1 p).1 0 = c1 p.2 * Real.cos (Real.pi * p.1) ∧ (band1 p).1 1 = 3 / 5 * p.2 ∧
      (band1 p).1 2 = -(c1 p.2 * Real.sin (Real.pi * p.1)) := by
  simp [band1, mkPt]

/-- `band1` is a topological embedding.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem band1_isEmbedding : Topology.IsEmbedding band1 := by
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · unfold band1 mkPt
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have hs : Continuous fun p : unitInterval × Set.Icc (-1 : ℝ) 1 => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hc : Continuous fun p : unitInterval × Set.Icc (-1 : ℝ) 1 => c1 p.2 :=
      Real.continuous_sqrt.comp (by fun_prop)
    have ht : Continuous fun p : unitInterval × Set.Icc (-1 : ℝ) 1 => Real.pi * (p.1 : ℝ) :=
      continuous_const.mul (continuous_subtype_val.comp continuous_fst)
    fin_cases i
    · exact hc.mul (Real.continuous_cos.comp ht)
    · exact continuous_const.mul hs
    · exact (hc.mul (Real.continuous_sin.comp ht)).neg
  · rintro ⟨t, s⟩ ⟨t', s'⟩ h
    have h0 := congrArg (fun x : S2 => x.1 0) h
    have h1 := congrArg (fun x : S2 => x.1 1) h
    simp only [(band1_coords _).1, (band1_coords _).2.1] at h0 h1
    have hss : s = s' := Subtype.ext (by linarith)
    subst hss
    have hcos := mul_left_cancel₀ (lt_of_lt_of_le (by norm_num) (c1_ge s.2)).ne' h0
    have htt := mul_left_cancel₀ Real.pi_pos.ne'
      (Real.injOn_cos (pi_mul_mem t.2) (pi_mul_mem t'.2) hcos)
    rw [Subtype.ext htt]

/-- The core `s = 0` of `band1` is the arc `A1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem band1_core :
    Set.range (fun t => band1 (t, ⟨0, by norm_num, by norm_num⟩)) = A1 := by
  have hg : ∀ t : unitInterval, band1 (t, ⟨0, by norm_num, by norm_num⟩) = g1 t := by
    intro t
    obtain ⟨b0, b1, b2⟩ := band1_coords (t, ⟨0, by norm_num, by norm_num⟩)
    obtain ⟨g0, g1', g2⟩ := g1_coords t
    have hc : c1 0 = 1 := by simp [c1]
    refine ext_coords ?_ ?_ ?_
    · rw [b0, g0]; simp [hc]
    · rw [b1, g1']; simp
    · rw [b2, g2]; simp [hc]
  rw [← image_g1]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, (hg t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, hg ⟨t, ht⟩⟩

/-- `band1` meets the equator exactly at its short ends `t = 0` and `t = 1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem band1_mem_Z (p : unitInterval × Set.Icc (-1 : ℝ) 1) : band1 p ∈ Z ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [← sin_pi_mul_eq_zero_iff]
  have hc := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) (c1_ge p.2.2)
  show (band1 p).1 2 = 0 ↔ _
  rw [(band1_coords p).2.2, neg_eq_zero, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hc.ne', Or.inr⟩

/-- The open short ends of `band1` together are the sub-arc `|x₁| < 3/5` of the equator.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem mem_ends1 (x : S2) :
    x ∈ ⋃ i : Bool, band1 '' ({cond i 1 0} ×ˢ {s | s.1 ≠ -1 ∧ s.1 ≠ 1}) ↔
      x.1 2 = 0 ∧ -3 / 5 < x.1 1 ∧ x.1 1 < 3 / 5 := by
  constructor
  · rintro hx
    obtain ⟨i, ⟨t, s⟩, ⟨ht, hs1, hs2⟩, rfl⟩ := Set.mem_iUnion.1 hx
    have htZ : band1 (t, s) ∈ Z := (band1_mem_Z (t, s)).2 (by
      rw [Set.mem_singleton_iff.1 ht]
      cases i
      · exact Or.inl rfl
      · exact Or.inr rfl)
    have hs := s.2
    rw [(band1_coords _).2.1]
    refine ⟨htZ, ?_, ?_⟩
    · have : -1 < (s : ℝ) := lt_of_le_of_ne hs.1 (Ne.symm hs1)
      show -3 / 5 < 3 / 5 * (s : ℝ)
      linarith
    · have : (s : ℝ) < 1 := lt_of_le_of_ne hs.2 hs2
      show 3 / 5 * (s : ℝ) < 3 / 5
      linarith
  · rintro ⟨h2, hl, hr⟩
    have hsq := sq_add_sq_add_sq x
    rw [h2] at hsq
    set s : Set.Icc (-1 : ℝ) 1 := ⟨5 / 3 * x.1 1, by constructor <;> linarith⟩ with hs
    have hcs : c1 s = √(x.1 0 ^ 2) := by
      rw [c1]
      congr 1
      simp only [hs]
      linarith
    have hx1 : 3 / 5 * (s : ℝ) = x.1 1 := by simp only [hs]; ring
    rcases lt_or_gt_of_ne (show x.1 0 ≠ 0 by intro h; rw [h] at hsq; nlinarith) with h0 | h0
    · refine Set.mem_iUnion.2 ⟨true, ⟨1, s⟩, ⟨rfl, ?_, ?_⟩, ?_⟩
      · show 5 / 3 * x.1 1 ≠ -1
        intro h; linarith
      · show 5 / 3 * x.1 1 ≠ 1
        intro h; linarith
      · obtain ⟨b0, b1, b2⟩ := band1_coords (1, s)
        refine ext_coords ?_ ?_ ?_
        · rw [b0, hcs, Real.sqrt_sq_eq_abs, abs_of_neg h0]
          simp
        · rw [b1, hx1]
        · rw [b2, h2]
          simp
    · refine Set.mem_iUnion.2 ⟨false, ⟨0, s⟩, ⟨rfl, ?_, ?_⟩, ?_⟩
      · show 5 / 3 * x.1 1 ≠ -1
        intro h; linarith
      · show 5 / 3 * x.1 1 ≠ 1
        intro h; linarith
      · obtain ⟨b0, b1, b2⟩ := band1_coords (0, s)
        refine ext_coords ?_ ?_ ?_
        · rw [b0, hcs, Real.sqrt_sq_eq_abs, abs_of_pos h0]
          simp
        · rw [b1, hx1]
        · rw [b2, h2]
          simp

/-- The long edges of `band1` are the southern halves of the small circles `x₁ = ±3/5`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem mem_edges1 (x : S2) :
    x ∈ band1 '' (Set.univ ×ˢ {s | s.1 = -1 ∨ s.1 = 1}) ↔
      (x.1 1 = 3 / 5 ∨ x.1 1 = -3 / 5) ∧ x.1 2 ≤ 0 := by
  constructor
  · rintro ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    obtain ⟨-, b1, b2⟩ := band1_coords (t, s)
    rw [b1, b2]
    refine ⟨?_, ?_⟩
    · rcases hs with h | h
      · exact Or.inr (by rw [show (s : ℝ) = -1 from h]; norm_num)
      · exact Or.inl (by rw [show (s : ℝ) = 1 from h]; norm_num)
    · have := sin_pi_mul_nonneg t
      have hc := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) (c1_ge s.2)
      nlinarith
  · rintro ⟨h1, h2⟩
    have hsq := sq_add_sq_add_sq x
    have h02 : x.1 0 ^ 2 + x.1 2 ^ 2 = 16 / 25 := by
      rcases h1 with h | h <;> rw [h] at hsq <;> linarith
    obtain ⟨t, hct, hst⟩ := exists_angle (5 / 4 * x.1 0) (-(5 / 4 * x.1 2))
      (by nlinarith) (by linarith)
    set s : Set.Icc (-1 : ℝ) 1 := ⟨5 / 3 * x.1 1, by
      rcases h1 with h | h <;> rw [h] <;> norm_num⟩ with hs
    have hcs : c1 s = 4 / 5 := by
      rw [c1, show 1 - 9 * (s : ℝ) ^ 2 / 25 = (4 / 5) ^ 2 by
        simp only [hs]
        rcases h1 with h | h <;> rw [h] <;> norm_num]
      exact Real.sqrt_sq (by norm_num)
    refine ⟨(t, s), ⟨Set.mem_univ _, ?_⟩, ?_⟩
    · rcases h1 with h | h
      · exact Or.inr (show 5 / 3 * x.1 1 = 1 by rw [h]; norm_num)
      · exact Or.inl (show 5 / 3 * x.1 1 = -1 by rw [h]; norm_num)
    · obtain ⟨b0, b1, b2⟩ := band1_coords (t, s)
      refine ext_coords ?_ ?_ ?_
      · rw [b0, hcs, hct]; ring
      · rw [b1]; simp only [hs]; ring
      · rw [b2, hcs, hst]; ring

/-- `band1` misses the arc `A2`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem band1_disjoint_A2 : Disjoint (Set.range band1) A2 := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨h0, h2⟩
  obtain ⟨b0, -, b2⟩ := band1_coords p
  rw [b0] at h0
  rw [b2] at h2
  have hc := c1_ge p.2.2
  have hsin := sin_pi_mul_nonneg p.1
  have hcs := Real.cos_sq_add_sin_sq (Real.pi * p.1)
  have hs0 : Real.sin (Real.pi * p.1) = 0 := by nlinarith
  rw [hs0] at hcs
  have hcos2 : Real.cos (Real.pi * p.1) ^ 2 = 1 := by linarith
  have h35 : (3 / 5 : ℝ) ^ 2 = c1 p.2 ^ 2 * Real.cos (Real.pi * p.1) ^ 2 := by rw [← h0]; ring
  rw [hcos2] at h35
  nlinarith

/-- The first coordinate `a(s) = 3/5 + 6s/13 - 9s²/65` of the band along `A2`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def a2 (s : ℝ) : ℝ := 3 / 5 + 6 * s / 13 - 9 * s ^ 2 / 65

/-- The radius `r(s) = √(1 - a(s)²)` of the band along `A2`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def r2 (s : ℝ) : ℝ := √(1 - a2 s ^ 2)

/-- On `[-1, 1]`, `0 ≤ a(s) ≤ 12/13`, strictly inside `(-1, 1)`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem a2_bounds {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ a2 s ∧ a2 s ≤ 12 / 13 ∧ (-1 < s → 0 < a2 s) ∧ (s < 1 → a2 s < 12 / 13) := by
  have e1 : a2 s = 3 * (13 - 3 * s) * (s + 1) / 65 := by unfold a2; ring
  have e2 : 12 / 13 - a2 s = 3 * (7 - 3 * s) * (1 - s) / 65 := by unfold a2; ring
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [e1]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hs.2]))
      (by linarith [hs.1])) (by norm_num)
  · have := mul_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 7 - 3 * s)
      (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)
    nlinarith
  · rw [e1]
    exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith [hs.2])) (by linarith))
      (by norm_num)
  · have := mul_pos (by linarith [hs.2] : (0 : ℝ) < 7 - 3 * s) (by linarith : (0 : ℝ) < 1 - s)
    nlinarith

/-- `r(s)² = 1 - a(s)²` on `[-1, 1]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem r2_sq {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : r2 s ^ 2 = 1 - a2 s ^ 2 := by
  obtain ⟨h0, h1, -, -⟩ := a2_bounds hs
  exact Real.sq_sqrt (by nlinarith)

/-- `r(s) > 0` on `[-1, 1]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem r2_pos {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : 0 < r2 s := by
  obtain ⟨h0, h1, -, -⟩ := a2_bounds hs
  exact Real.sqrt_pos.2 (by nlinarith)

/-- `a` is injective on `[-1, 1]`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem a2_injOn : Set.InjOn a2 (Set.Icc (-1) 1) := by
  intro s hs s' hs' h
  have e : a2 s - a2 s' = (s - s') * (30 - 9 * (s + s')) / 65 := by unfold a2; ring
  rw [h, sub_self] at e
  have hpos : 0 < 30 - 9 * (s + s') := by linarith [hs.2, hs'.2]
  have : (s - s') * (30 - 9 * (s + s')) = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · linarith

/-- The band along `A2`: `(t, s) ↦ (a(s), r(s) cos πt, r(s) sin πt)`, its core `s = 0` the arc
`A2`, its short ends sub-arcs `0 ≤ x₀ ≤ 12/13` of the equator about `(3/5, ±4/5, 0)`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def band2 (p : unitInterval × Set.Icc (-1 : ℝ) 1) : S2 :=
  mkPt (a2 p.2) (r2 p.2 * Real.cos (Real.pi * p.1)) (r2 p.2 * Real.sin (Real.pi * p.1))
    (by linear_combination r2_sq p.2.2 + r2 p.2 ^ 2 * Real.cos_sq_add_sin_sq (Real.pi * p.1))

/-- The coordinates of `band2 p`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem band2_coords (p : unitInterval × Set.Icc (-1 : ℝ) 1) :
    (band2 p).1 0 = a2 p.2 ∧ (band2 p).1 1 = r2 p.2 * Real.cos (Real.pi * p.1) ∧
      (band2 p).1 2 = r2 p.2 * Real.sin (Real.pi * p.1) := by
  simp [band2, mkPt]

/-- `band2` is a topological embedding.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem band2_isEmbedding : Topology.IsEmbedding band2 := by
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · unfold band2 mkPt
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have hs : Continuous fun p : unitInterval × Set.Icc (-1 : ℝ) 1 => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have ha : Continuous fun p : unitInterval × Set.Icc (-1 : ℝ) 1 => a2 p.2 := by
      unfold a2
      fun_prop
    have hr : Continuous fun p : unitInterval × Set.Icc (-1 : ℝ) 1 => r2 p.2 :=
      Real.continuous_sqrt.comp (continuous_const.sub (ha.pow 2))
    have ht : Continuous fun p : unitInterval × Set.Icc (-1 : ℝ) 1 => Real.pi * (p.1 : ℝ) :=
      continuous_const.mul (continuous_subtype_val.comp continuous_fst)
    fin_cases i
    · exact ha
    · exact hr.mul (Real.continuous_cos.comp ht)
    · exact hr.mul (Real.continuous_sin.comp ht)
  · rintro ⟨t, s⟩ ⟨t', s'⟩ h
    have h0 := congrArg (fun x : S2 => x.1 0) h
    have h1 := congrArg (fun x : S2 => x.1 1) h
    simp only [(band2_coords _).1, (band2_coords _).2.1] at h0 h1
    have hss : s = s' := Subtype.ext (a2_injOn s.2 s'.2 h0)
    subst hss
    have hcos := mul_left_cancel₀ (r2_pos s.2).ne' h1
    have htt := mul_left_cancel₀ Real.pi_pos.ne'
      (Real.injOn_cos (pi_mul_mem t.2) (pi_mul_mem t'.2) hcos)
    rw [Subtype.ext htt]

/-- The core `s = 0` of `band2` is the arc `A2`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem band2_core :
    Set.range (fun t => band2 (t, ⟨0, by norm_num, by norm_num⟩)) = A2 := by
  have hr : r2 0 = 4 / 5 := by
    rw [r2, show 1 - a2 0 ^ 2 = (4 / 5) ^ 2 by unfold a2; norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hg : ∀ t : unitInterval, band2 (t, ⟨0, by norm_num, by norm_num⟩) = g2 t := by
    intro t
    obtain ⟨b0, b1, b2⟩ := band2_coords (t, ⟨0, by norm_num, by norm_num⟩)
    obtain ⟨g0, g1', g2'⟩ := g2_coords t
    refine ext_coords ?_ ?_ ?_
    · rw [b0, g0]; unfold a2; norm_num
    · rw [b1, g1']; simp [hr]
    · rw [b2, g2']; simp [hr]
  rw [← image_g2]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, (hg t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, hg ⟨t, ht⟩⟩

/-- `band2` meets the equator exactly at its short ends `t = 0` and `t = 1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem band2_mem_Z (p : unitInterval × Set.Icc (-1 : ℝ) 1) : band2 p ∈ Z ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [← sin_pi_mul_eq_zero_iff]
  show (band2 p).1 2 = 0 ↔ _
  rw [(band2_coords p).2.2, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (r2_pos p.2.2).ne', Or.inr⟩

/-- The open short ends of `band2` together are the sub-arc `0 < x₀ < 12/13` of the equator.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem mem_ends2 (x : S2) :
    x ∈ ⋃ i : Bool, band2 '' ({cond i 1 0} ×ˢ {s | s.1 ≠ -1 ∧ s.1 ≠ 1}) ↔
      x.1 2 = 0 ∧ 0 < x.1 0 ∧ x.1 0 < 12 / 13 := by
  constructor
  · rintro hx
    obtain ⟨i, ⟨t, s⟩, ⟨ht, hs1, hs2⟩, rfl⟩ := Set.mem_iUnion.1 hx
    have htZ : band2 (t, s) ∈ Z := (band2_mem_Z (t, s)).2 (by
      rw [Set.mem_singleton_iff.1 ht]
      cases i
      · exact Or.inl rfl
      · exact Or.inr rfl)
    have hs := s.2
    obtain ⟨-, -, hl, hr⟩ := a2_bounds hs
    rw [(band2_coords _).1]
    exact ⟨htZ, hl (lt_of_le_of_ne hs.1 (Ne.symm hs1)), hr (lt_of_le_of_ne hs.2 hs2)⟩
  · rintro ⟨h2, hl, hr⟩
    have hsq := sq_add_sq_add_sq x
    rw [h2] at hsq
    have hc : ContinuousOn a2 (Set.Icc (-1) 1) := by
      unfold a2
      fun_prop
    obtain ⟨s0, hs0, hs0a⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hc
      (show x.1 0 ∈ Set.Ioo (a2 (-1)) (a2 1) by unfold a2; constructor <;> norm_num <;> linarith)
    set s : Set.Icc (-1 : ℝ) 1 := ⟨s0, hs0.1.le, hs0.2.le⟩ with hs
    have hrs : r2 s = √(x.1 1 ^ 2) := by
      rw [r2]
      congr 1
      simp only [hs, hs0a]
      linarith
    have hne : s.1 ≠ -1 ∧ s.1 ≠ 1 := ⟨hs0.1.ne', hs0.2.ne⟩
    rcases lt_or_gt_of_ne (show x.1 1 ≠ 0 by intro h; rw [h] at hsq; nlinarith) with h1 | h1
    · refine Set.mem_iUnion.2 ⟨true, ⟨1, s⟩, ⟨rfl, hne⟩, ?_⟩
      obtain ⟨b0, b1, b2⟩ := band2_coords (1, s)
      refine ext_coords ?_ ?_ ?_
      · rw [b0]; exact hs0a
      · rw [b1, hrs, Real.sqrt_sq_eq_abs, abs_of_neg h1]
        simp
      · rw [b2, h2]
        simp
    · refine Set.mem_iUnion.2 ⟨false, ⟨0, s⟩, ⟨rfl, hne⟩, ?_⟩
      obtain ⟨b0, b1, b2⟩ := band2_coords (0, s)
      refine ext_coords ?_ ?_ ?_
      · rw [b0]; exact hs0a
      · rw [b1, hrs, Real.sqrt_sq_eq_abs, abs_of_pos h1]
        simp
      · rw [b2, h2]
        simp

/-- The long edges of `band2` are the northern halves of the circles `x₀ = 0` and `x₀ = 12/13`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem mem_edges2 (x : S2) :
    x ∈ band2 '' (Set.univ ×ˢ {s | s.1 = -1 ∨ s.1 = 1}) ↔
      (x.1 0 = 0 ∨ x.1 0 = 12 / 13) ∧ 0 ≤ x.1 2 := by
  constructor
  · rintro ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    obtain ⟨b0, -, b2⟩ := band2_coords (t, s)
    rw [b0, b2]
    refine ⟨?_, mul_nonneg (r2_pos s.2).le (sin_pi_mul_nonneg t)⟩
    rcases hs with h | h
    · exact Or.inl (by rw [show (s : ℝ) = -1 from h]; unfold a2; norm_num)
    · exact Or.inr (by rw [show (s : ℝ) = 1 from h]; unfold a2; norm_num)
  · rintro ⟨h0, h2⟩
    have hsq := sq_add_sq_add_sq x
    rcases h0 with h0 | h0
    · rw [h0] at hsq
      obtain ⟨t, hct, hst⟩ := exists_angle (x.1 1) (x.1 2) (by linarith) h2
      have hr : r2 (-1) = 1 := by
        rw [r2, show 1 - a2 (-1) ^ 2 = 1 by unfold a2; norm_num, Real.sqrt_one]
      refine ⟨(t, ⟨-1, by norm_num, by norm_num⟩), ⟨Set.mem_univ _, Or.inl rfl⟩, ?_⟩
      obtain ⟨b0, b1, b2⟩ := band2_coords (t, ⟨-1, by norm_num, by norm_num⟩)
      refine ext_coords ?_ ?_ ?_
      · rw [b0, h0]; unfold a2; norm_num
      · rw [b1]; simp only [hr, hct, one_mul]
      · rw [b2]; simp only [hr, hst, one_mul]
    · rw [h0] at hsq
      obtain ⟨t, hct, hst⟩ := exists_angle (13 / 5 * x.1 1) (13 / 5 * x.1 2) (by nlinarith)
        (by linarith)
      have hr : r2 1 = 5 / 13 := by
        rw [r2, show 1 - a2 1 ^ 2 = (5 / 13) ^ 2 by unfold a2; norm_num]
        exact Real.sqrt_sq (by norm_num)
      refine ⟨(t, ⟨1, by norm_num, by norm_num⟩), ⟨Set.mem_univ _, Or.inr rfl⟩, ?_⟩
      obtain ⟨b0, b1, b2⟩ := band2_coords (t, ⟨1, by norm_num, by norm_num⟩)
      refine ext_coords ?_ ?_ ?_
      · rw [b0, h0]; unfold a2; norm_num
      · rw [b1]; simp only [hr, hct]; ring
      · rw [b2]; simp only [hr, hst]; ring

/-- `band2` misses the arc `A1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem band2_disjoint_A1 : Disjoint (Set.range band2) A1 := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨h1, h2⟩
  obtain ⟨-, b1, b2⟩ := band2_coords p
  rw [b1] at h1
  rw [b2] at h2
  have hr := r2_pos p.2.2
  have hsin := sin_pi_mul_nonneg p.1
  have hcs := Real.cos_sq_add_sin_sq (Real.pi * p.1)
  have hc0 : Real.cos (Real.pi * p.1) = 0 := (mul_eq_zero.1 h1).resolve_left hr.ne'
  have hs0 : Real.sin (Real.pi * p.1) = 0 := by nlinarith
  rw [hc0, hs0] at hcs
  norm_num at hcs

/-- The two short ends of an injective band are disjoint.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem ends_disjoint {f : unitInterval × Set.Icc (-1 : ℝ) 1 → S2} (hf : Function.Injective f)
    {i j : Bool} (hij : i ≠ j) :
    Disjoint (f '' ({cond i 1 0} ×ˢ Set.univ)) (f '' ({cond j 1 0} ×ˢ Set.univ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, ⟨hp, -⟩, rfl⟩ ⟨q, ⟨hq, -⟩, hqp⟩
  have h1 : q.1 = p.1 := congrArg Prod.fst (hf hqp)
  rw [Set.mem_singleton_iff.1 hp, Set.mem_singleton_iff.1 hq] at h1
  cases i <;> cases j
  · exact absurd rfl hij
  · have h2 := congrArg Subtype.val h1
    simp at h2
  · have h2 := congrArg Subtype.val h1
    simp at h2
  · exact absurd rfl hij

/-- The circles of the result of the surgery along `A1`, as a union: the equator less the open
short ends of `band1`, with the long edges of `band1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem circles_eq1 : ⋃₀ ({Z11, Z12} : Set (Set S2)) =
    (⋃₀ ({Z} : Set (Set S2)) \ ⋃ (_ : ({⟨0, by norm_num⟩} : Set (Fin 2))), ⋃ i : Bool,
      band1 '' ({cond i 1 0} ×ˢ {s | s.1 ≠ -1 ∧ s.1 ≠ 1})) ∪
      ⋃ (_ : ({⟨0, by norm_num⟩} : Set (Fin 2))),
        band1 '' (Set.univ ×ˢ {s | s.1 = -1 ∨ s.1 = 1}) := by
  have : Nonempty ({⟨0, by norm_num⟩} : Set (Fin 2)) := ⟨⟨_, rfl⟩⟩
  rw [Set.iUnion_const, Set.iUnion_const, Set.sUnion_insert, Set.sUnion_singleton,
    Set.sUnion_singleton]
  ext x
  rw [Set.mem_union, Set.mem_union, Set.mem_sdiff, mem_ends1, mem_edges1]
  constructor
  · rintro ((⟨h2, h1⟩ | ⟨h1, h2⟩) | (⟨h2, h1⟩ | ⟨h1, h2⟩))
    · exact Or.inl ⟨h2, fun h => by linarith [h.2.2]⟩
    · exact Or.inr ⟨Or.inl h1, h2⟩
    · exact Or.inl ⟨h2, fun h => by linarith [h.2.1]⟩
    · exact Or.inr ⟨Or.inr h1, h2⟩
  · rintro (⟨h2, hn⟩ | ⟨h1 | h1, h2⟩)
    · by_cases hl : 3 / 5 ≤ x.1 1
      · exact Or.inl (Or.inl ⟨h2, hl⟩)
      · by_cases hr : x.1 1 ≤ -3 / 5
        · exact Or.inr (Or.inl ⟨h2, hr⟩)
        · exact absurd ⟨h2, by linarith, by linarith⟩ hn
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- The circles of the result of the surgery along `A2`, as a union: the equator less the open
short ends of `band2`, with the long edges of `band2`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem circles_eq2 : ⋃₀ ({Z21, Z22} : Set (Set S2)) =
    (⋃₀ ({Z} : Set (Set S2)) \ ⋃ (_ : ({⟨1, by norm_num⟩} : Set (Fin 2))), ⋃ i : Bool,
      band2 '' ({cond i 1 0} ×ˢ {s | s.1 ≠ -1 ∧ s.1 ≠ 1})) ∪
      ⋃ (_ : ({⟨1, by norm_num⟩} : Set (Fin 2))),
        band2 '' (Set.univ ×ˢ {s | s.1 = -1 ∨ s.1 = 1}) := by
  have : Nonempty ({⟨1, by norm_num⟩} : Set (Fin 2)) := ⟨⟨_, rfl⟩⟩
  rw [Set.iUnion_const, Set.iUnion_const, Set.sUnion_insert, Set.sUnion_singleton,
    Set.sUnion_singleton]
  ext x
  rw [Set.mem_union, Set.mem_union, Set.mem_sdiff, mem_ends2, mem_edges2]
  constructor
  · rintro ((⟨h2, h0⟩ | ⟨h0, h2⟩) | (⟨h2, h0⟩ | ⟨h0, h2⟩))
    · exact Or.inl ⟨h2, fun h => by linarith [h.2.1]⟩
    · exact Or.inr ⟨Or.inl h0, h2⟩
    · exact Or.inl ⟨h2, fun h => by linarith [h.2.2]⟩
    · exact Or.inr ⟨Or.inr h0, h2⟩
  · rintro (⟨h2, hn⟩ | ⟨h0 | h0, h2⟩)
    · by_cases hl : x.1 0 ≤ 0
      · exact Or.inl (Or.inl ⟨h2, hl⟩)
      · by_cases hr : 12 / 13 ≤ x.1 0
        · exact Or.inr (Or.inl ⟨h2, hr⟩)
        · exact absurd ⟨h2, by linarith, by linarith⟩ hn
    · exact Or.inl (Or.inr ⟨h0, h2⟩)
    · exact Or.inr (Or.inr ⟨h0, h2⟩)

/-- On `A2`, the points of `Z11 ∪ Z12` are the points on the equator.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.1 (pdf p. 5).
-/
theorem inter_A2 (x : S2) : (x ∈ A2 ∧ (x ∈ Z11 ∨ x ∈ Z12)) ↔ (x ∈ A2 ∧ x ∈ Z) := by
  have hs := sq_add_sq_add_sq x
  constructor
  · rintro ⟨hA, (⟨h2, -⟩ | ⟨-, h2⟩) | (⟨h2, -⟩ | ⟨-, h2⟩)⟩
    · exact ⟨hA, h2⟩
    · exact ⟨hA, le_antisymm h2 hA.2⟩
    · exact ⟨hA, h2⟩
    · exact ⟨hA, le_antisymm h2 hA.2⟩
  · rintro ⟨hA, h2⟩
    refine ⟨hA, ?_⟩
    have h2' : x.1 2 = 0 := h2
    rw [hA.1, h2'] at hs
    have : (x.1 1 - 4 / 5) * (x.1 1 + 4 / 5) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (Or.inl ⟨h2', by linarith⟩)
    · exact Or.inr (Or.inl ⟨h2', by linarith⟩)

/-- On `A1`, the points of `Z21 ∪ Z22` are the points on the equator.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.1 (pdf p. 5).
-/
theorem inter_A1 (x : S2) : (x ∈ A1 ∧ (x ∈ Z21 ∨ x ∈ Z22)) ↔ (x ∈ A1 ∧ x ∈ Z) := by
  have hs := sq_add_sq_add_sq x
  constructor
  · rintro ⟨hA, (⟨h2, -⟩ | ⟨h0, h2⟩) | (⟨h2, -⟩ | ⟨h0, h2⟩)⟩
    · exact ⟨hA, h2⟩
    · exact ⟨hA, le_antisymm hA.2 h2⟩
    · exact ⟨hA, h2⟩
    · exact ⟨hA, le_antisymm hA.2 h2⟩
  · rintro ⟨hA, h2⟩
    refine ⟨hA, ?_⟩
    have h2' : x.1 2 = 0 := h2
    rw [hA.1, h2'] at hs
    have : (x.1 0 - 1) * (x.1 0 + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inr (Or.inl ⟨h2', by linarith⟩)
    · exact Or.inl (Or.inl ⟨h2', by linarith⟩)

/-- The resolution configuration `s_{A1}(D)`: the two circles `Z11`, `Z12` and the arc `A2`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def R1 : Khovanov.ResolutionConfiguration where
  circles := {Z11, Z12}
  finite_circles := (Set.finite_singleton Z12).insert Z11
  isEmbedding_circles C hC := by
    rcases hC with rfl | hC
    · exact isEmbedding_Z11
    · rw [Set.mem_singleton_iff.1 hC]
      exact isEmbedding_Z12
  pairwiseDisjoint_circles := by
    have hd : Disjoint Z11 Z12 := by
      rw [Set.disjoint_left]
      rintro x (⟨-, h⟩ | ⟨h, -⟩) (⟨-, h'⟩ | ⟨h', -⟩) <;> linarith
    intro C hC C' hC' hne
    rcases hC with rfl | hC <;> rcases hC' with rfl | hC'
    · exact absurd rfl hne
    · rw [Set.mem_singleton_iff.1 hC']
      exact hd
    · rw [Set.mem_singleton_iff.1 hC]
      exact hd.symm
    · rw [Set.mem_singleton_iff.1 hC, Set.mem_singleton_iff.1 hC'] at hne
      exact absurd rfl hne
  index := 1
  arcs := ![A2]
  isEmbedding_arcs i := by
    fin_cases i
    exact D.isEmbedding_arcs ⟨1, show 1 < 2 by norm_num⟩
  pairwise_disjoint_arcs i j hij := absurd (Subsingleton.elim i j) hij
  inter_eq_endpoints := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Fin.exists_fin_one, Matrix.cons_val_fin_one,
      Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_sep_iff]
    rw [mem_endpoints_A2]
    exact inter_A2 x

/-- The resolution configuration `s_{A2}(D)`: the two circles `Z21`, `Z22` and the arc `A1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def R2 : Khovanov.ResolutionConfiguration where
  circles := {Z21, Z22}
  finite_circles := (Set.finite_singleton Z22).insert Z21
  isEmbedding_circles C hC := by
    rcases hC with rfl | hC
    · exact isEmbedding_Z21
    · rw [Set.mem_singleton_iff.1 hC]
      exact isEmbedding_Z22
  pairwiseDisjoint_circles := by
    have hd : Disjoint Z21 Z22 := by
      rw [Set.disjoint_left]
      rintro x (⟨-, h⟩ | ⟨h, -⟩) (⟨-, h'⟩ | ⟨h', -⟩) <;> linarith
    intro C hC C' hC' hne
    rcases hC with rfl | hC <;> rcases hC' with rfl | hC'
    · exact absurd rfl hne
    · rw [Set.mem_singleton_iff.1 hC']
      exact hd
    · rw [Set.mem_singleton_iff.1 hC]
      exact hd.symm
    · rw [Set.mem_singleton_iff.1 hC, Set.mem_singleton_iff.1 hC'] at hne
      exact absurd rfl hne
  index := 1
  arcs := ![A1]
  isEmbedding_arcs i := by
    fin_cases i
    exact D.isEmbedding_arcs ⟨0, show 0 < 2 by norm_num⟩
  pairwise_disjoint_arcs i j hij := absurd (Subsingleton.elim i j) hij
  inter_eq_endpoints := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Fin.exists_fin_one, Matrix.cons_val_fin_one,
      Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_sep_iff]
    rw [mem_endpoints_A1]
    exact inter_A1 x

/-- The one arc of `s_{A1}(D)` is the arc `1` of `D`, the one arc of `D` off the surgery.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
def arcsIso1 :
    Fin 1 ≃o {A : Fin 2 // A ∉ ({⟨0, by norm_num⟩} : Set (Fin 2))} where
  toFun _ := ⟨⟨1, by norm_num⟩, by simp⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv A := by
    obtain ⟨a, ha⟩ := A
    fin_cases a
    · exact absurd (Set.mem_singleton _) ha
    · rfl
  map_rel_iff' := fun {a b} => ⟨fun _ => le_of_eq (Subsingleton.elim a b), fun _ => le_rfl⟩

/-- The one arc of `s_{A2}(D)` is the arc `0` of `D`, the one arc of `D` off the surgery.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
def arcsIso2 :
    Fin 1 ≃o {A : Fin 2 // A ∉ ({⟨1, by norm_num⟩} : Set (Fin 2))} where
  toFun _ := ⟨⟨0, by norm_num⟩, by simp⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv A := by
    obtain ⟨a, ha⟩ := A
    fin_cases a
    · rfl
    · exact absurd (Set.mem_singleton _) ha
  map_rel_iff' := fun {a b} => ⟨fun _ => le_of_eq (Subsingleton.elim a b), fun _ => le_rfl⟩

/-- The surgery `s_{A1}(D)` of the ladybug configuration on the equator along its first arc
`A1`, with the band `band1`; its result `R1` has the two circles `Z11`, `Z12`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def s1 : D.Surgery {⟨0, show 0 < 2 by norm_num⟩} where
  result := R1
  nbhd _ i := band1 '' ({cond i 1 0} ×ˢ Set.univ)
  band _ := band1
  band_isEmbedding _ := band1_isEmbedding
  band_core A := by
    obtain ⟨a, ha⟩ := A
    obtain rfl := Set.mem_singleton_iff.1 ha
    exact band1_core
  nbhd_eq _ _ := rfl
  nbhd_sub _ i := ⟨Z, Set.mem_singleton Z, by
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    refine (band1_mem_Z p).2 ?_
    rw [Set.mem_singleton_iff.1 hp]
    cases i
    · exact Or.inl rfl
    · exact Or.inr rfl⟩
  nbhd_disjoint := by
    rintro ⟨A, i⟩ ⟨B, j⟩ hne
    have hij : i ≠ j := by
      rintro rfl
      apply hne
      rw [show A = B from Subtype.ext ((Set.mem_singleton_iff.1 A.2).trans
        (Set.mem_singleton_iff.1 B.2).symm)]
    exact ends_disjoint band1_isEmbedding.injective hij
  nbhd_ends A i B x hx hxn := by
    obtain ⟨⟨t, s⟩, ⟨ht, -⟩, rfl⟩ := hxn
    obtain rfl := Set.mem_singleton_iff.1 ht
    obtain ⟨a, ha⟩ := A
    obtain rfl := Set.mem_singleton_iff.1 ha
    fin_cases B
    · refine ⟨rfl, ?_⟩
      have h1 : (band1 (cond i 1 0, s)).1 1 = 0 := hx.1.1
      rw [(band1_coords _).2.1] at h1
      have hs : s = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext (by
        show (s : ℝ) = 0
        linarith)
      rw [hs]
    · exact absurd hx.1 (Set.disjoint_left.1 band1_disjoint_A2 ⟨_, rfl⟩)
  band_meet_circles _ := by
    ext p
    show band1 p ∈ ⋃₀ {Z} ↔ _
    rw [Set.sUnion_singleton]
    exact band1_mem_Z p
  band_disjoint A B h := absurd (Subtype.ext ((Set.mem_singleton_iff.1 A.2).trans
    (Set.mem_singleton_iff.1 B.2).symm)) h
  band_misses_arcs A B hB := by
    obtain ⟨a, ha⟩ := A
    obtain rfl := Set.mem_singleton_iff.1 ha
    fin_cases B
    · exact absurd rfl hB
    · exact band1_disjoint_A2
  circles_eq := circles_eq1
  arcs_eq := arcsIso1
  arc_eq a := by
    fin_cases a
    rfl

/-- The surgery `s_{A2}(D)` of the ladybug configuration on the equator along its second arc
`A2`, with the band `band2`; its result `R2` has the two circles `Z21`, `Z22`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
noncomputable def s2 : D.Surgery {⟨1, show 1 < 2 by norm_num⟩} where
  result := R2
  nbhd _ i := band2 '' ({cond i 1 0} ×ˢ Set.univ)
  band _ := band2
  band_isEmbedding _ := band2_isEmbedding
  band_core A := by
    obtain ⟨a, ha⟩ := A
    obtain rfl := Set.mem_singleton_iff.1 ha
    exact band2_core
  nbhd_eq _ _ := rfl
  nbhd_sub _ i := ⟨Z, Set.mem_singleton Z, by
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    refine (band2_mem_Z p).2 ?_
    rw [Set.mem_singleton_iff.1 hp]
    cases i
    · exact Or.inl rfl
    · exact Or.inr rfl⟩
  nbhd_disjoint := by
    rintro ⟨A, i⟩ ⟨B, j⟩ hne
    have hij : i ≠ j := by
      rintro rfl
      apply hne
      rw [show A = B from Subtype.ext ((Set.mem_singleton_iff.1 A.2).trans
        (Set.mem_singleton_iff.1 B.2).symm)]
    exact ends_disjoint band2_isEmbedding.injective hij
  nbhd_ends A i B x hx hxn := by
    obtain ⟨⟨t, s⟩, ⟨ht, -⟩, rfl⟩ := hxn
    obtain rfl := Set.mem_singleton_iff.1 ht
    obtain ⟨a, ha⟩ := A
    obtain rfl := Set.mem_singleton_iff.1 ha
    fin_cases B
    · exact absurd hx.1 (Set.disjoint_left.1 band2_disjoint_A1 ⟨_, rfl⟩)
    · refine ⟨rfl, ?_⟩
      have h0 : (band2 (cond i 1 0, s)).1 0 = 3 / 5 := hx.1.1
      rw [(band2_coords _).1] at h0
      have hs : s = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext
        (a2_injOn s.2 ⟨by norm_num, by norm_num⟩ (by rw [h0]; unfold a2; norm_num))
      rw [hs]
  band_meet_circles _ := by
    ext p
    show band2 p ∈ ⋃₀ {Z} ↔ _
    rw [Set.sUnion_singleton]
    exact band2_mem_Z p
  band_disjoint A B h := absurd (Subtype.ext ((Set.mem_singleton_iff.1 A.2).trans
    (Set.mem_singleton_iff.1 B.2).symm)) h
  band_misses_arcs A B hB := by
    obtain ⟨a, ha⟩ := A
    obtain rfl := Set.mem_singleton_iff.1 ha
    fin_cases B
    · exact band2_disjoint_A1
    · exact absurd rfl hB
  circles_eq := circles_eq2
  arcs_eq := arcsIso2
  arc_eq a := by
    fin_cases a
    rfl

/-- The circles of `s_{A1}(D)` are `Z11` and `Z12`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem circles_s1 : s1.result.circles = {Z11, Z12} := rfl

/-- The circles of `s_{A2}(D)` are `Z21` and `Z22`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
-/
theorem circles_s2 : s2.result.circles = {Z21, Z22} := rfl

end LadybugSurgeries
