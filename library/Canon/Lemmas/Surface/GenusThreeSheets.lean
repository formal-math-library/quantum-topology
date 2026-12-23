/-
The two sheets of the standard surface of genus three, with round circles and sections in them.
-/
import Canon.Lemmas.Surface.GenusTwoSheetCircles
import Canon.Lemmas.Surface.TorusType

/-!
# The sheets of the standard surface of genus three

`Surface.standard 3` is `z² = P (x, y)`, the double of the unit disc without three round holes of
radius `1/9` about `-2/3`, `0` and `2/3`.  A round circle in one of its sheets is a simple closed
curve, and so is the section `y = 0` over an interval between holes; they cross once when the
interval holds one point of the circle.

## Main definitions

* `Surface.GenusThree.prof`, `Surface.GenusThree.lift`, `Surface.GenusThree.circle`,
  `Surface.GenusThree.axisSection`.

## Main results

* `Surface.GenusThree.crossOnce_circle_axisSection`
-/

noncomputable section

open Topology Set

namespace Surface.GenusThree

/-- The profile of the surface. -/
def prof (w : ℂ) : ℝ :=
  (1 - w.re ^ 2 - w.im ^ 2) * (((w.re + 2 / 3) ^ 2 + w.im ^ 2 - 1 / 81) *
    ((w.re ^ 2 + w.im ^ 2 - 1 / 81) * ((w.re - 2 / 3) ^ 2 + w.im ^ 2 - 1 / 81)))

/-- The profile is continuous. -/
theorem continuous_prof : Continuous prof := by
  unfold prof
  fun_prop

/-- The projection to the plane. -/
def proj (q : standard 3) : ℂ :=
  ⟨(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1⟩

/-- The projection is continuous. -/
theorem continuous_proj : Continuous proj := by
  have h0 : Continuous fun q : standard 3 => (q : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
  have h1 : Continuous fun q : standard 3 => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  exact (Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)).congr fun q => rfl

/-- The height is continuous. -/
theorem continuous_height :
    Continuous fun q : standard 3 => (q : EuclideanSpace ℝ (Fin 3)) 2 := by
  fun_prop

/-- The equation of the surface. -/
theorem mem_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ standard 3 ↔ q 2 ^ 2 = prof ⟨q 0, q 1⟩ := by
  rw [mem_standard_iff, Fin.prod_univ_three]
  simp only [holeCentre, holeRadius, prof, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [mul_assoc]

/-- The square of the height is the profile. -/
theorem sq_height (q : standard 3) :
    (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = prof (proj q) :=
  (mem_iff _).1 q.2

/-- The profile is non-negative only in the closed disc off the open holes, and positive inside. -/
theorem prof_sign (w : ℂ) :
    (0 ≤ prof w ↔ w.re ^ 2 + w.im ^ 2 ≤ 1 ∧ 1 / 81 ≤ (w.re + 2 / 3) ^ 2 + w.im ^ 2 ∧
        1 / 81 ≤ w.re ^ 2 + w.im ^ 2 ∧ 1 / 81 ≤ (w.re - 2 / 3) ^ 2 + w.im ^ 2) ∧
      (w.re ^ 2 + w.im ^ 2 < 1 → 1 / 81 < (w.re + 2 / 3) ^ 2 + w.im ^ 2 →
        1 / 81 < w.re ^ 2 + w.im ^ 2 → 1 / 81 < (w.re - 2 / 3) ^ 2 + w.im ^ 2 → 0 < prof w) := by
  set A := 1 - w.re ^ 2 - w.im ^ 2 with hA
  set B := (w.re + 2 / 3) ^ 2 + w.im ^ 2 - 1 / 81 with hB
  set C := w.re ^ 2 + w.im ^ 2 - 1 / 81 with hC
  set D := (w.re - 2 / 3) ^ 2 + w.im ^ 2 - 1 / 81 with hD
  have hp : prof w = A * (B * (C * D)) := rfl
  have hb : B ≤ 0 → 0 < A ∧ 0 < C ∧ 0 < D := fun h =>
    ⟨by nlinarith [sq_nonneg (w.re + 1)], by nlinarith [sq_nonneg (w.re + 1 / 3)],
      by nlinarith [sq_nonneg (w.re + 1 / 3)]⟩
  have hc : C ≤ 0 → 0 < A ∧ 0 < B ∧ 0 < D := fun h =>
    ⟨by linarith, by nlinarith [sq_nonneg (w.re + 1 / 3)], by nlinarith [sq_nonneg (w.re - 1 / 3)]⟩
  have hd : D ≤ 0 → 0 < A ∧ 0 < B ∧ 0 < C := fun h =>
    ⟨by nlinarith [sq_nonneg (w.re - 1)], by nlinarith [sq_nonneg (w.re - 1 / 3)],
      by nlinarith [sq_nonneg (w.re - 1 / 3)]⟩
  refine ⟨⟨fun h => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩, fun h1 h2 h3 h4 => ?_⟩
  · rw [hp] at h
    by_cases hB0 : B < 0
    · obtain ⟨a, c, d⟩ := hb hB0.le
      exact absurd h (mul_neg_of_pos_of_neg a (mul_neg_of_neg_of_pos hB0 (mul_pos c d))).not_ge
    by_cases hC0 : C < 0
    · obtain ⟨a, b, d⟩ := hc hC0.le
      exact absurd h (mul_neg_of_pos_of_neg a
        (mul_neg_of_pos_of_neg b (mul_neg_of_neg_of_pos hC0 d))).not_ge
    by_cases hD0 : D < 0
    · obtain ⟨a, b, c⟩ := hd hD0.le
      exact absurd h (mul_neg_of_pos_of_neg a
        (mul_neg_of_pos_of_neg b (mul_neg_of_pos_of_neg c hD0))).not_ge
    refine ⟨?_, by linarith, by linarith, by linarith⟩
    by_contra hA0
    have hA0 : A < 0 := by linarith
    have b : 0 < B := not_le.1 fun h => (hb h).1.not_gt hA0
    have c : 0 < C := not_le.1 fun h => (hc h).1.not_gt hA0
    have d : 0 < D := not_le.1 fun h => (hd h).1.not_gt hA0
    exact absurd h (mul_neg_of_neg_of_pos hA0 (mul_pos b (mul_pos c d))).not_ge
  · rw [hp]
    exact mul_nonneg (by linarith)
        (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  · rw [hp]
    exact mul_pos (by linarith) (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))

/-- The point of the surface on a side over a point of the region. -/
def lift (s : Bool) (w : {w : ℂ | 0 ≤ prof w}) : standard 3 :=
  ⟨!₂[w.1.re, w.1.im, (if s then 1 else -1) * √(prof w.1)], (mem_iff _).2 (by
    show ((if s then 1 else -1) * √(prof w.1)) ^ 2 = prof w.1
    rw [mul_pow, Real.sq_sqrt w.2]
    cases s <;> simp)⟩

/-- Lifting is continuous. -/
theorem continuous_lift (s : Bool) : Continuous (lift s) := by
  have h1 : Continuous fun w : {w : ℂ | 0 ≤ prof w} => w.1.re :=
    Complex.continuous_re.comp continuous_subtype_val
  have h2 : Continuous fun w : {w : ℂ | 0 ≤ prof w} => w.1.im :=
    Complex.continuous_im.comp continuous_subtype_val
  exact (GenusTwo.continuous_vec3 h1 h2 (continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_prof.comp continuous_subtype_val)))).subtype_mk _

/-- A lift lies over its point. -/
@[simp] theorem proj_lift (s : Bool) (w : {w : ℂ | 0 ≤ prof w}) : proj (lift s w) = w.1 :=
  Complex.ext rfl rfl

/-- The height of a lift. -/
theorem height_lift (s : Bool) (w : {w : ℂ | 0 ≤ prof w}) :
    (lift s w : EuclideanSpace ℝ (Fin 3)) 2 = (if s then 1 else -1) * √(prof w.1) := rfl

/-- The projection of a point is in the region. -/
theorem prof_proj_nonneg (q : standard 3) : 0 ≤ prof (proj q) := sq_height q ▸ sq_nonneg _

/-- A point is the lift of its projection on its side. -/
theorem lift_proj {s : Bool} {q : standard 3}
    (h : 0 ≤ (if s then 1 else -1) * (q : EuclideanSpace ℝ (Fin 3)) 2) :
    lift s ⟨proj q, prof_proj_nonneg q⟩ = q := by
  refine Subtype.ext (GenusTwo.vec3_ext rfl rfl ?_)
  show (if s then 1 else -1) * √(prof (proj q)) = _
  rw [← sq_height, Real.sqrt_sq_eq_abs]
  cases s <;> simp at h ⊢
  · rw [abs_of_nonpos h, neg_neg]
  · exact h

/-- The open sheet on a side. -/
def sheet (s : Bool) : Set (standard 3) :=
  {q | 0 < (if s then 1 else -1) * (q : EuclideanSpace ℝ (Fin 3)) 2}

/-- The sheets are open. -/
theorem isOpen_sheet (s : Bool) : IsOpen (sheet s) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_height)

/-- A sheet projects homeomorphically onto the region under it. -/
def sheetProj (s : Bool) : sheet s ≃ₜ {w : ℂ | 0 < prof w} where
  toFun q := ⟨proj q.1, by
    show 0 < prof (proj q.1)
    have h : 0 < (if s then 1 else -1) * (q.1 : EuclideanSpace ℝ (Fin 3)) 2 := q.2
    rw [← sq_height]
    refine lt_of_le_of_ne (sq_nonneg _) fun e => ?_
    rw [pow_eq_zero_iff two_ne_zero |>.1 e.symm, mul_zero] at h
    exact h.false⟩
  invFun w := ⟨lift s ⟨w.1, (show 0 < prof w.1 from w.2).le⟩, by
    show 0 < (if s then 1 else -1) * ((if s then 1 else -1) * √(prof w.1))
    have := Real.sqrt_pos.2 w.2
    cases s <;> simpa using this⟩
  left_inv q := Subtype.ext (lift_proj (q.2.le))
  right_inv w := Subtype.ext (proj_lift s _)
  continuous_toFun := (continuous_proj.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_lift s).comp
    (continuous_subtype_val.subtype_mk fun w =>
      show 0 ≤ prof w.1 from (show 0 < prof w.1 from w.2).le)).subtype_mk _

/-- The points of a sheet over the circle of radius `r` about `c`. -/
def circle (s : Bool) (c : ℂ) (r : ℝ) : Set (standard 3) :=
  {q | q ∈ sheet s ∧ dist (proj q) c = r}

/-- A circle in a sheet is a simple closed curve. -/
theorem isSimpleClosedCurve_circle {s : Bool} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ w : ℂ, dist w c = r → 0 < prof w) : IsSimpleClosedCurve (circle s c r) := by
  have hd : ∀ z : Circle, dist (c + r * z) c = r := fun z => by
    simp [dist_eq_norm, abs_of_pos hr, Circle.norm_coe]
  let γ : Circle → standard 3 := fun z => ((sheetProj s).symm ⟨c + r * z, h _ (hd z)⟩).1
  have hproj : ∀ z, proj (γ z) = c + r * z := fun z =>
    congrArg Subtype.val ((sheetProj s).apply_symm_apply ⟨c + r * z, h _ (hd z)⟩)
  have hγ : Continuous γ :=
    continuous_subtype_val.comp ((sheetProj s).symm.continuous.comp (by fun_prop))
  refine ⟨γ, (hγ.isClosedEmbedding fun z w e => ?_).isEmbedding, Set.ext fun q => ⟨?_, ?_⟩⟩
  · have e' : (c + r * z : ℂ) = c + r * w := by rw [← hproj z, e, hproj w]
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel e'))
  · rintro ⟨z, rfl⟩
    exact ⟨((sheetProj s).symm ⟨c + r * z, h _ (hd z)⟩).2, by rw [hproj, hd]⟩
  · rintro ⟨hq, hq'⟩
    refine ⟨⟨(proj q - c) / r, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_div, ← dist_eq_norm, hq', Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_self hr.ne']
    · have e : (c + r * ((proj q - c) / r) : ℂ) = proj q := by
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]; ring
      show ((sheetProj s).symm ⟨_, _⟩).1 = q
      simp only [e]
      exact congrArg Subtype.val ((sheetProj s).symm_apply_apply ⟨q, hq⟩)

/-- The part of the section `y = 0` with `a ≤ x ≤ b`. -/
def axisSection (a b : ℝ) : Set (standard 3) :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ a ≤ (q : EuclideanSpace ℝ (Fin 3)) 0 ∧
    (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ b}

/-- A section between simple zeros of the profile is a simple closed curve. -/
theorem isSimpleClosedCurve_axisSection {a b m h : ℝ} (ha : a = m - h) (hb' : b = m + h)
    (hh : 0 < h) {R : ℝ → ℝ} (hR : Continuous R)
    (hpos : ∀ x, m - h ≤ x → x ≤ m + h → 0 < R x)
    (heq : ∀ x, prof ⟨x, 0⟩ = (h ^ 2 - (x - m) ^ 2) * R x) :
    IsSimpleClosedCurve (axisSection a b) := by
  subst ha hb'
  have hb : ∀ z : Circle, m - h ≤ m + h * (z : ℂ).re ∧ m + h * (z : ℂ).re ≤ m + h := fun z => by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le)
    constructor <;> nlinarith
  have hmem : ∀ z : Circle, (!₂[m + h * (z : ℂ).re, 0,
      h * (z : ℂ).im * √(R (m + h * (z : ℂ).re))] : EuclideanSpace ℝ (Fin 3)) ∈ standard 3 := by
    intro z
    rw [mem_iff]
    show (h * (z : ℂ).im * √(R (m + h * (z : ℂ).re))) ^ 2 = prof ⟨m + h * (z : ℂ).re, 0⟩
    rw [heq, mul_pow, Real.sq_sqrt (hpos _ (hb z).1 (hb z).2).le]
    have := GenusTwo.re_sq_add_im_sq z
    linear_combination h ^ 2 * R (m + h * (z : ℂ).re) * this
  let γ : Circle → standard 3 := fun z => ⟨_, hmem z⟩
  have hγ : Continuous γ :=
    (GenusTwo.continuous_vec3 (by fun_prop) continuous_const
      ((by fun_prop : Continuous fun z : Circle => h * (z : ℂ).im).mul
        (Real.continuous_sqrt.comp (hR.comp (by fun_prop))))).subtype_mk _
  have hinj : Function.Injective γ := by
    intro z w he
    have e0 : m + h * (z : ℂ).re = m + h * (w : ℂ).re :=
      congrArg (fun q : standard 3 => (q : EuclideanSpace ℝ (Fin 3)) 0) he
    have e2 : h * (z : ℂ).im * √(R (m + h * (z : ℂ).re)) =
        h * (w : ℂ).im * √(R (m + h * (w : ℂ).re)) :=
      congrArg (fun q : standard 3 => (q : EuclideanSpace ℝ (Fin 3)) 2) he
    rw [← e0] at e2
    have hs := (Real.sqrt_pos.2 (hpos _ (hb z).1 (hb z).2)).ne'
    exact Circle.ext (Complex.ext (mul_left_cancel₀ hh.ne' (add_left_cancel e0))
      (mul_left_cancel₀ hh.ne' (mul_right_cancel₀ hs e2)))
  refine ⟨γ, (hγ.isClosedEmbedding hinj).toIsEmbedding, ?_⟩
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨rfl, (hb z).1, (hb z).2⟩
  · rintro ⟨hy, ha, hb''⟩
    set x := (q : EuclideanSpace ℝ (Fin 3)) 0 with hx
    set z := (q : EuclideanSpace ℝ (Fin 3)) 2 with hz
    have hs := Real.sqrt_pos.2 (hpos x ha hb'')
    have hm : z ^ 2 = (h ^ 2 - (x - m) ^ 2) * R x := by
      rw [hz, sq_height, ← heq]
      congr 1
      exact Complex.ext rfl hy
    have hunit : ((x - m) / h) ^ 2 + (z / (h * √(R x))) ^ 2 = 1 := by
      rw [div_pow, div_pow, hm, mul_pow, Real.sq_sqrt (hpos x ha hb'').le]
      have := (hpos x ha hb'').ne'
      field_simp
      ring
    have e0 : m + h * ((x - m) / h) = x := by field_simp; ring
    refine ⟨GenusTwo.circleMk ((x - m) / h) (z / (h * √(R x))) hunit,
      Subtype.ext (GenusTwo.vec3_ext e0 hy.symm ?_)⟩
    show h * (z / (h * √(R x))) * √(R (m + h * ((x - m) / h))) = z
    rw [e0]
    field_simp

/-- A circle in a sheet crosses once a section through one of its two points on the axis. -/
theorem crossOnce_circle_axisSection {s : Bool} {c r σ a b : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (h : ∀ w : ℂ, dist w (c : ℂ) = r → 0 < prof w)
    (hin : a < c + σ * r ∧ c + σ * r < b) (hout : ¬ (a ≤ c - σ * r ∧ c - σ * r ≤ b)) :
    CrossOnce (circle s c r) (axisSection a b) := by
  have hD : IsOpen {w : ℂ | 0 < prof w} := isOpen_lt continuous_const continuous_prof
  have h0 := (crossOnce_preimage_iff hD.isOpenEmbedding_subtypeVal
    (fun w hw => ⟨⟨w, h w hw.1⟩, rfl⟩)).2 (GenusTwo.crossOnce_sphere_segment hr hσ hin hout)
  have h1 := (crossOnce_preimage_iff (sheetProj s).isOpenEmbedding
    (fun w _ => (sheetProj s).surjective w)).2 h0
  refine (crossOnce_preimage_iff (isOpen_sheet s).isOpenEmbedding_subtypeVal
    (fun q hq => ⟨⟨q, hq.1.1⟩, rfl⟩)).1 ?_
  convert h1 using 1
  · ext q
    exact ⟨And.right, fun h => ⟨q.2, h⟩⟩
  · ext q
    rfl

/-- A circle misses a section that holds neither of its two points on the axis. -/
theorem disjoint_circle_axisSection {s : Bool} {c r a b : ℝ} (h₁ : c + r < a ∨ b < c + r)
    (h₂ : c - r < a ∨ b < c - r) : Disjoint (circle s c r) (axisSection a b) :=
  disjoint_left.2 fun q hq ⟨hy, ha, hb⟩ => by
    have h : dist (proj q) (c : ℂ) ^ 2 = ((q : EuclideanSpace ℝ (Fin 3)) 0 - c) ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
      rw [dist_eq_norm, GenusTwo.norm_sub_ofReal_sq]; rfl
    rw [hq.2, hy] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (by ring) : r ^ 2 =
      ((q : EuclideanSpace ℝ (Fin 3)) 0 - c) ^ 2) with e | e
    · rcases h₁ with h' | h' <;> linarith
    · rcases h₂ with h' | h' <;> linarith

end Surface.GenusThree
