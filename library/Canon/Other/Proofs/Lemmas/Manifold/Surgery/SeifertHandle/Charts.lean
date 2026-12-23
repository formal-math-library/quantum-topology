import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The fundamental domain of the handle as a half-space

The quadrant times the unit interval is a half-space, and the square without a corner times the
interval is the quadrant times the interval. The three pairs of walls of these domains are read in
the half-space.

## Main definitions

* `Canon.SeifertHandle.boxHomeomorph`: the domain is a half-space;
* `Canon.SeifertHandle.squareHomeomorph`: the square domain is the quadrant domain.
-/

noncomputable section

open Set

namespace Canon.SeifertHandle

/-- The quadrant times the unit interval. -/
def box : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.2 ∈ Icc (0 : ℝ) 1}

/-- The upper half-space, by the last coordinate. -/
def halfSpace : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.2.2}

/-- The unit square without the origin, times the unit interval. -/
def squareBox : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.1 ∈ Icc (0 : ℝ) 1 ∧ 0 < max p.1 p.2.1 ∧ p.2.2 ∈ Icc (0 : ℝ) 1}

/-- The coordinates in the half-space: along the boundary, across the levels, and the depth. -/
def toHalfFun (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - p.2.1, 1 / 2 + (2 * p.2.2 - 1) * (1 / 2 + min p.1 p.2.1),
    (1 - |2 * p.2.2 - 1|) * min p.1 p.2.1)

/-- The weight that recovers the level from the coordinates of the half-space. -/
def levelWeight (q : ℝ × ℝ × ℝ) : ℝ :=
  -(|q.2.1 - 1 / 2| + q.2.2 - 1 / 2) +
    √((|q.2.1 - 1 / 2| + q.2.2 - 1 / 2) ^ 2 + 2 * q.2.2)

/-- The lesser quadrant coordinate in terms of the coordinates of the half-space. -/
def innerDepth (q : ℝ × ℝ × ℝ) : ℝ :=
  |q.2.1 - 1 / 2| + q.2.2 - 1 / 2 + levelWeight q / 2

/-- The inverse of `toHalfFun` on the half-space. -/
def fromHalfFun (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (innerDepth q + max q.1 0, innerDepth q + max (-q.1) 0,
    (1 + (q.2.1 - 1 / 2) / (1 / 2 + innerDepth q)) / 2)

theorem levelWeight_spec {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) :
    0 ≤ levelWeight q ∧ levelWeight q ≤ 1 ∧ 0 ≤ innerDepth q ∧
      |q.2.1 - 1 / 2| = (1 - levelWeight q) * (1 / 2 + innerDepth q) ∧
      levelWeight q * innerDepth q = q.2.2 := by
  have hτ : 0 ≤ q.2.2 := hq
  set τ := q.2.2
  set b := |q.2.1 - 1 / 2| + τ - 1 / 2 with hb
  have hbk : b + 1 / 2 - τ = |q.2.1 - 1 / 2| := by ring
  have he := abs_nonneg (q.2.1 - 1 / 2)
  have hs : √(b ^ 2 + 2 * τ) ^ 2 = b ^ 2 + 2 * τ := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (b ^ 2 + 2 * τ)
  have hsb : |b| ≤ √(b ^ 2 + 2 * τ) := Real.abs_le_sqrt (by linarith)
  have hk : levelWeight q = -b + √(b ^ 2 + 2 * τ) := rfl
  have hm : innerDepth q = b + levelWeight q / 2 := rfl
  rw [hm, hk]
  set r := √(b ^ 2 + 2 * τ)
  refine ⟨by linarith [le_abs_self b], ?_, by linarith [neg_abs_le b], ?_, ?_⟩
  · nlinarith [mul_nonneg hs0 hs0, le_abs_self b, neg_abs_le b]
  · rw [← hbk]; nlinarith
  · nlinarith

theorem toHalfFun_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : toHalfFun p ∈ halfSpace := by
  have h : |2 * p.2.2 - 1| ≤ 1 := abs_le.2 ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  exact mul_nonneg (by linarith) (le_min hp.1 hp.2.1)

theorem fromHalfFun_toHalfFun {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    fromHalfFun (toHalfFun p) = p := by
  obtain ⟨u, v, φ⟩ := p
  obtain ⟨hu, hv, hφ⟩ := hp
  simp only at hu hv hφ
  set m := min u v with hm
  have hm0 : 0 ≤ m := le_min hu hv
  have hj : |2 * φ - 1| ≤ 1 := abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  set k := 1 - |2 * φ - 1| with hk
  have hb : |1 / 2 + (2 * φ - 1) * (1 / 2 + m) - 1 / 2| + k * m - 1 / 2 = m - k / 2 := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (show 0 ≤ 1 / 2 + m by linarith), hk]
    ring
  have hw : levelWeight (toHalfFun (u, v, φ)) = k := by
    show -(|1 / 2 + (2 * φ - 1) * (1 / 2 + m) - 1 / 2| + k * m - 1 / 2) + √((|1 / 2 +
      (2 * φ - 1) * (1 / 2 + m) - 1 / 2| + k * m - 1 / 2) ^ 2 + 2 * (k * m)) = k
    rw [hb, show (m - k / 2) ^ 2 + 2 * (k * m) = (m + k / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    ring
  have hd : innerDepth (toHalfFun (u, v, φ)) = m := by
    rw [innerDepth, hw]
    show |1 / 2 + (2 * φ - 1) * (1 / 2 + m) - 1 / 2| + k * m - 1 / 2 + k / 2 = m
    rw [hb]; ring
  rw [fromHalfFun, hd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show m + max (u - v) 0 = u
    rw [hm]; rcases le_total u v with h | h <;> simp [h]
  · show m + max (-(u - v)) 0 = v
    rw [hm]; rcases le_total u v with h | h <;> simp [h]
  · show (1 + (1 / 2 + (2 * φ - 1) * (1 / 2 + m) - 1 / 2) / (1 / 2 + m)) / 2 = φ
    field_simp
    ring

theorem fromHalfFun_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) : fromHalfFun q ∈ box := by
  obtain ⟨hk, -, hm, he, -⟩ := levelWeight_spec hq
  have hd : 0 < 1 / 2 + innerDepth q := by linarith
  have hj : |(q.2.1 - 1 / 2) / (1 / 2 + innerDepth q)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd, he]
    nlinarith
  have hj' := abs_le.1 hj
  exact ⟨add_nonneg hm (le_max_right _ _), add_nonneg hm (le_max_right _ _),
    show 0 ≤ (1 + _) / 2 by linarith, show (1 + _) / 2 ≤ 1 by linarith⟩

theorem toHalfFun_fromHalfFun {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) :
    toHalfFun (fromHalfFun q) = q := by
  obtain ⟨-, -, hm, he, hτ⟩ := levelWeight_spec hq
  obtain ⟨w, s, τ⟩ := q
  set m := innerDepth (w, s, τ)
  set k := levelWeight (w, s, τ)
  have hd : 0 < 1 / 2 + m := by linarith
  have hmin : min (m + max w 0) (m + max (-w) 0) = m := by
    rcases le_total w 0 with h | h <;> simp [h]
  have hj : 2 * ((1 + (s - 1 / 2) / (1 / 2 + m)) / 2) - 1 = (s - 1 / 2) / (1 / 2 + m) := by ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show m + max w 0 - (m + max (-w) 0) = w
    rcases le_total w 0 with h | h <;> simp [h]
  · show 1 / 2 + (2 * ((1 + (s - 1 / 2) / (1 / 2 + m)) / 2) - 1) *
      (1 / 2 + min (m + max w 0) (m + max (-w) 0)) = s
    rw [hmin, hj, div_mul_cancel₀ _ hd.ne']; ring
  · show (1 - |2 * ((1 + (s - 1 / 2) / (1 / 2 + m)) / 2) - 1|) *
      min (m + max w 0) (m + max (-w) 0) = τ
    simp only at he hτ
    rw [hmin, hj, abs_div, abs_of_pos hd, he, mul_div_cancel_right₀ _ hd.ne', ← hτ]
    ring

theorem continuous_toHalfFun : Continuous toHalfFun := by unfold toHalfFun; fun_prop

theorem continuousOn_fromHalfFun : ContinuousOn fromHalfFun halfSpace := by
  have hw : Continuous levelWeight := by unfold levelWeight; fun_prop
  have hd : Continuous innerDepth := by unfold innerDepth; fun_prop
  have hne : ∀ q ∈ halfSpace, (1 / 2 : ℝ) + innerDepth q ≠ 0 := fun q hq => by
    linarith [(levelWeight_spec hq).2.2.1]
  unfold fromHalfFun
  fun_prop (disch := assumption)

/-- The quadrant times the interval is a half-space. -/
def boxHomeomorph : box ≃ₜ halfSpace where
  toFun p := ⟨toHalfFun p, toHalfFun_mem p.2⟩
  invFun q := ⟨fromHalfFun q, fromHalfFun_mem q.2⟩
  left_inv p := Subtype.ext (fromHalfFun_toHalfFun p.2)
  right_inv q := Subtype.ext (toHalfFun_fromHalfFun q.2)
  continuous_toFun := (continuous_toHalfFun.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuousOn_fromHalfFun.domRestrict).subtype_mk _

/-- The coordinates of the quadrant at a point of the square. -/
def toQuadrantFun (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * (1 - p.2.1) / max p.1 p.2.1 ^ 2, p.2.1 * (1 - p.1) / max p.1 p.2.1 ^ 2, p.2.2)

/-- The ratio of the lesser to the greater coordinate of the square. -/
def squareRatio (U V : ℝ) : ℝ :=
  (1 - max U V + √((max U V - 1) ^ 2 + 4 * min U V)) / 2

/-- The inverse of `toQuadrantFun` on the quadrant. -/
def toSquareFun (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let d := (max q.1 q.2.1 + squareRatio q.1 q.2.1)⁻¹
  (if q.2.1 ≤ q.1 then d else squareRatio q.1 q.2.1 * d,
    if q.2.1 ≤ q.1 then squareRatio q.1 q.2.1 * d else d, q.2.2)

theorem squareRatio_spec {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    0 ≤ squareRatio U V ∧ squareRatio U V ≤ 1 ∧ 1 ≤ max U V + squareRatio U V ∧
      squareRatio U V * (max U V + squareRatio U V - 1) = min U V := by
  set M := max U V with hM
  set μ := min U V with hμ
  have hμ0 : 0 ≤ μ := le_min hU hV
  have hμM : μ ≤ M := min_le_max
  set r := √((M - 1) ^ 2 + 4 * μ) with hr
  have hs : r ^ 2 = (M - 1) ^ 2 + 4 * μ := Real.sq_sqrt (by positivity)
  have h1 : |M - 1| ≤ r := Real.abs_le_sqrt (by linarith)
  have h2 : r ≤ M + 1 := by
    rw [hr, Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have h1' := abs_le.1 h1
  rw [show squareRatio U V = (1 - M + r) / 2 from rfl]
  refine ⟨by linarith, by linarith, ?_, by nlinarith⟩
  linarith

theorem toQuadrantFun_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ squareBox) : toQuadrantFun p ∈ box := by
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, -, hφ⟩ := hp
  exact ⟨div_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _),
    div_nonneg (mul_nonneg hb (by linarith)) (sq_nonneg _), hφ⟩

theorem toSquareFun_toQuadrantFun {p : ℝ × ℝ × ℝ} (hp : p ∈ squareBox) :
    toSquareFun (toQuadrantFun p) = p := by
  obtain ⟨a, b, φ⟩ := p
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hpos, -⟩ := hp
  simp only at ha ha' hb hb' hpos
  rcases le_total b a with h | h
  · rw [max_eq_left h] at hpos
    have hle : b * (1 - a) / a ^ 2 ≤ a * (1 - b) / a ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg a)
    have hr : squareRatio (a * (1 - b) / a ^ 2) (b * (1 - a) / a ^ 2) = b / a := by
      rw [squareRatio, max_eq_left hle, min_eq_right hle,
        show (a * (1 - b) / a ^ 2 - 1) ^ 2 + 4 * (b * (1 - a) / a ^ 2) =
          ((1 - a + b) / a) ^ 2 by field_simp; ring,
        Real.sqrt_sq (div_nonneg (by linarith) hpos.le)]
      field_simp
      ring
    simp only [toSquareFun, toQuadrantFun, max_eq_left h, max_eq_left hle, hr, if_pos hle]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> field_simp <;> ring
  · rw [max_eq_right h] at hpos
    have hle : a * (1 - b) / b ^ 2 ≤ b * (1 - a) / b ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg b)
    have hr : squareRatio (a * (1 - b) / b ^ 2) (b * (1 - a) / b ^ 2) = a / b := by
      rw [squareRatio, max_eq_right hle, min_eq_left hle,
        show (b * (1 - a) / b ^ 2 - 1) ^ 2 + 4 * (a * (1 - b) / b ^ 2) =
          ((1 - b + a) / b) ^ 2 by field_simp; ring,
        Real.sqrt_sq (div_nonneg (by linarith) hpos.le)]
      field_simp
      ring
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp only [toSquareFun, toQuadrantFun, max_self, hr, if_pos (le_refl (_ : ℝ))]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> field_simp <;> ring
    · have hlt' : a * (1 - b) / b ^ 2 < b * (1 - a) / b ^ 2 :=
        div_lt_div_of_pos_right (by nlinarith) (by positivity)
      simp only [toSquareFun, toQuadrantFun, max_eq_right h, max_eq_right hle, hr,
        if_neg hlt'.not_ge]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> field_simp <;> ring

theorem toSquareFun_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ box) : toSquareFun q ∈ squareBox := by
  obtain ⟨h0, h1, h2, -⟩ := squareRatio_spec hq.1 hq.2.1
  set d := (max q.1 q.2.1 + squareRatio q.1 q.2.1)⁻¹
  have hd : 0 < d := inv_pos.2 (by linarith)
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ h2
  have hβd : squareRatio q.1 q.2.1 * d ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg h0 hd.le, by nlinarith⟩
  by_cases h : q.2.1 ≤ q.1 <;>
    simp only [toSquareFun, h, if_true, if_false, squareBox, mem_ofPred_eq]
  · exact ⟨⟨hd.le, hd1⟩, hβd, lt_max_of_lt_left hd, hq.2.2⟩
  · exact ⟨hβd, ⟨hd.le, hd1⟩, lt_max_of_lt_right hd, hq.2.2⟩

theorem toQuadrantFun_toSquareFun {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    toQuadrantFun (toSquareFun q) = q := by
  obtain ⟨h0, h1, h2, h3⟩ := squareRatio_spec hq.1 hq.2.1
  obtain ⟨U, V, φ⟩ := q
  simp only at h0 h1 h2 h3
  set β := squareRatio U V with hβ
  rcases le_or_gt V U with h | h
  · rw [max_eq_left h] at h2 h3
    rw [min_eq_right h] at h3
    have hd : (0 : ℝ) < (U + β)⁻¹ := inv_pos.2 (by linarith)
    have hle : β * (U + β)⁻¹ ≤ (U + β)⁻¹ := mul_le_of_le_one_left hd.le h1
    simp only [toSquareFun, toQuadrantFun, if_pos h, max_eq_left h, ← hβ, max_eq_left hle]
    have hUβ : U + β ≠ 0 := by linarith
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> field_simp <;> nlinarith
  · rw [max_eq_right h.le] at h2 h3
    rw [min_eq_left h.le] at h3
    have hd : (0 : ℝ) < (V + β)⁻¹ := inv_pos.2 (by linarith)
    have hle : β * (V + β)⁻¹ ≤ (V + β)⁻¹ := mul_le_of_le_one_left hd.le h1
    simp only [toSquareFun, toQuadrantFun, if_neg h.not_ge, max_eq_right h.le, ← hβ,
      max_eq_right hle]
    have hVβ : V + β ≠ 0 := by linarith
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> field_simp <;> nlinarith

theorem continuousOn_toQuadrantFun : ContinuousOn toQuadrantFun squareBox := by
  have hne : ∀ p ∈ squareBox, max p.1 p.2.1 ^ 2 ≠ (0 : ℝ) :=
    fun p hp => (pow_pos hp.2.2.1 2).ne'
  unfold toQuadrantFun
  fun_prop (disch := assumption)

theorem continuousOn_toSquareFun : ContinuousOn toSquareFun box := by
  have hr : Continuous fun q : ℝ × ℝ × ℝ => squareRatio q.1 q.2.1 := by
    unfold squareRatio; fun_prop
  have hd : ContinuousOn (fun q : ℝ × ℝ × ℝ => (max q.1 q.2.1 + squareRatio q.1 q.2.1)⁻¹) box :=
    (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ =>
      max q.1 q.2.1 + squareRatio q.1 q.2.1).continuousOn.inv₀ fun q hq => by
      linarith [(squareRatio_spec hq.1 hq.2.1).2.2.1]
  have heq : ∀ q ∈ box ∩ frontier {q : ℝ × ℝ × ℝ | q.2.1 ≤ q.1}, squareRatio q.1 q.2.1 = 1 := by
    intro q hq
    have h : q.2.1 = q.1 := frontier_le_subset_eq (by fun_prop) (by fun_prop) hq.2
    have h0 : 0 ≤ q.1 := hq.1.1
    rw [squareRatio, h, max_self, min_self,
      show (q.1 - 1) ^ 2 + 4 * q.1 = (q.1 + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    ring
  refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ (by fun_prop))
  · exact ContinuousOn.if (fun q hq => by rw [heq q hq, one_mul]) (hd.mono inter_subset_left)
      ((hr.continuousOn.mul hd).mono inter_subset_left)
  · exact ContinuousOn.if (fun q hq => by rw [heq q hq, one_mul])
      ((hr.continuousOn.mul hd).mono inter_subset_left) (hd.mono inter_subset_left)

/-- The square domain is the quadrant domain. -/
def squareHomeomorph : squareBox ≃ₜ box where
  toFun p := ⟨toQuadrantFun p, toQuadrantFun_mem p.2⟩
  invFun q := ⟨toSquareFun q, toSquareFun_mem q.2⟩
  left_inv p := Subtype.ext (toSquareFun_toQuadrantFun p.2)
  right_inv q := Subtype.ext (toQuadrantFun_toSquareFun q.2)
  continuous_toFun := (continuousOn_toQuadrantFun.domRestrict).subtype_mk _
  continuous_invFun := (continuousOn_toSquareFun.domRestrict).subtype_mk _

/-- The walls of the quadrant domain: the two sides, and the two ends. -/
def boxWall : Fin 3 → Set (ℝ × ℝ × ℝ) :=
  ![{p | p.1 = 0}, {p | p.2.1 = 0}, {p | p.2.2 = 0 ∨ p.2.2 = 1}]

/-- The walls of the quadrant domain in the half-space. -/
def halfWall : Fin 3 → Set (ℝ × ℝ × ℝ) :=
  ![{q | q.2.2 = 0 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.1 ≤ 0},
    {q | q.2.2 = 0 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.1},
    {q | q.2.2 = 0 ∧ (q.2.1 ≤ 0 ∨ 1 ≤ q.2.1)}]

/-- The walls of the square domain: the two pairs of opposite sides, and the two ends. -/
def squareWall : Fin 3 → Set (ℝ × ℝ × ℝ) :=
  ![{p | p.1 = 0 ∨ p.1 = 1}, {p | p.2.1 = 0 ∨ p.2.1 = 1}, {p | p.2.2 = 0 ∨ p.2.2 = 1}]

/-- The walls of the square domain in the half-space. -/
def halfSquareWall : Fin 3 → Set (ℝ × ℝ × ℝ) :=
  ![{q | q.2.2 = 0 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ (q.1 ≤ -1 ∨ q.1 ∈ Icc (0 : ℝ) 1)},
    {q | q.2.2 = 0 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ (1 ≤ q.1 ∨ q.1 ∈ Icc (-1 : ℝ) 0)},
    {q | q.2.2 = 0 ∧ (q.2.1 ≤ 0 ∨ 1 ≤ q.2.1)}]

theorem toHalfFun_mem_halfWall_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (i : Fin 3) :
    toHalfFun p ∈ halfWall i ↔ p ∈ boxWall i := by
  obtain ⟨u, v, φ⟩ := p
  obtain ⟨hu, hv, hφ0, hφ1⟩ := hp
  simp only at hu hv hφ0 hφ1
  set m := min u v with hm
  have hm0 : 0 ≤ m := le_min hu hv
  have hj : |2 * φ - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hj' := abs_le.1 hj
  have hdepth : (1 - |2 * φ - 1|) * m = 0 ↔ (φ = 0 ∨ φ = 1) ∨ m = 0 := by
    rw [mul_eq_zero]
    refine or_congr_left ⟨fun h => ?_, fun h => ?_⟩
    · rcases abs_cases (2 * φ - 1) with ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rcases h with rfl | rfl <;> norm_num
  have hside : ∀ (_ : u = 0 ∨ v = 0), 1 / 2 + (2 * φ - 1) * (1 / 2 + m) = φ := fun h => by
    have : m = 0 := le_antisymm (by rcases h with h | h <;> simp [hm, h, hu, hv]) hm0
    rw [this]; ring
  have hlow : 1 / 2 + (2 * φ - 1) * (1 / 2 + m) ≤ 0 ↔ φ = 0 ∨
      (2 * φ - 1) * (1 / 2 + m) ≤ -(1 / 2) := by
    constructor
    · exact fun h => Or.inr (by linarith)
    · rintro (rfl | h) <;> nlinarith
  fin_cases i
  · show (1 - |2 * φ - 1|) * m = 0 ∧ 1 / 2 + (2 * φ - 1) * (1 / 2 + m) ∈ Icc (0 : ℝ) 1 ∧
      u - v ≤ 0 ↔ u = 0
    refine ⟨fun ⟨hd, ⟨h0, h1⟩, hw⟩ => ?_, fun h => ?_⟩
    · rcases hdepth.1 hd with (rfl | rfl) | h
      · have : m = 0 := by linarith
        rw [hm, min_eq_left (by linarith)] at this; exact this
      · have : m = 0 := by linarith
        rw [hm, min_eq_left (by linarith)] at this; exact this
      · rw [hm, min_eq_left (by linarith)] at h; exact h
    · rw [hside (Or.inl h)]
      exact ⟨hdepth.2 (Or.inr (by rw [hm, h, min_eq_left hv])), ⟨hφ0, hφ1⟩, by linarith⟩
  · show (1 - |2 * φ - 1|) * m = 0 ∧ 1 / 2 + (2 * φ - 1) * (1 / 2 + m) ∈ Icc (0 : ℝ) 1 ∧
      0 ≤ u - v ↔ v = 0
    refine ⟨fun ⟨hd, ⟨h0, h1⟩, hw⟩ => ?_, fun h => ?_⟩
    · rcases hdepth.1 hd with (rfl | rfl) | h
      · have : m = 0 := by linarith
        rw [hm, min_eq_right (by linarith)] at this; exact this
      · have : m = 0 := by linarith
        rw [hm, min_eq_right (by linarith)] at this; exact this
      · rw [hm, min_eq_right (by linarith)] at h; exact h
    · rw [hside (Or.inr h)]
      exact ⟨hdepth.2 (Or.inr (by rw [hm, h, min_eq_right hu])), ⟨hφ0, hφ1⟩, by linarith⟩
  · show (1 - |2 * φ - 1|) * m = 0 ∧ (1 / 2 + (2 * φ - 1) * (1 / 2 + m) ≤ 0 ∨
      1 ≤ 1 / 2 + (2 * φ - 1) * (1 / 2 + m)) ↔ φ = 0 ∨ φ = 1
    refine ⟨fun ⟨hd, hs⟩ => ?_, fun h => ⟨hdepth.2 (Or.inl h), ?_⟩⟩
    · rcases hdepth.1 hd with h | h
      · exact h
      · rw [h] at hs
        rcases hs with hs | hs
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    · rcases h with rfl | rfl
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

theorem toHalfFun_toQuadrantFun_mem_halfSquareWall_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ squareBox)
    (i : Fin 3) : toHalfFun (toQuadrantFun p) ∈ halfSquareWall i ↔ p ∈ squareWall i := by
  have hq := toQuadrantFun_mem hp
  have hside := toHalfFun_mem_halfWall_iff hq
  obtain ⟨a, b, φ⟩ := p
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hpos, -⟩ := hp
  simp only at ha ha' hb hb' hpos
  set U := a * (1 - b) / max a b ^ 2 with hU
  set V := b * (1 - a) / max a b ^ 2 with hV
  have hne : max a b ^ 2 ≠ 0 := (pow_pos hpos 2).ne'
  have hU0 : 0 ≤ U := div_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
  have hV0 : 0 ≤ V := div_nonneg (mul_nonneg hb (by linarith)) (sq_nonneg _)
  have eU : U = 0 ↔ a = 0 ∨ b = 1 := by
    rw [hU, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]; simp [hne, eq_comm]
  have eV : V = 0 ↔ b = 0 ∨ a = 1 := by
    rw [hV, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]; simp [hne, eq_comm]
  have hA : a = 0 → 1 ≤ V := fun h => by
    subst h
    rw [max_eq_right hb] at hpos hV
    rw [hV, sub_zero, mul_one, le_div_iff₀ (pow_pos hpos 2)]; nlinarith
  have hA1 : a = 1 → U ≤ 1 := fun h => by
    subst h
    rw [max_eq_left hb'] at hU
    rw [hU]; norm_num; linarith
  have hB : b = 0 → 1 ≤ U := fun h => by
    subst h
    rw [max_eq_left ha] at hpos hU
    rw [hU, sub_zero, mul_one, le_div_iff₀ (pow_pos hpos 2)]; nlinarith
  have hB1 : b = 1 → V ≤ 1 := fun h => by
    subst h
    rw [max_eq_right ha'] at hV
    rw [hV]; norm_num; linarith
  have hUB : U = 0 → V ≤ 1 → a = 0 → b = 1 := fun _ h h' => by
    subst h'
    rw [max_eq_right hb] at hpos hV
    rw [hV, sub_zero, mul_one, div_le_iff₀ (pow_pos hpos 2)] at h; nlinarith
  have hVB : V = 0 → U ≤ 1 → b = 0 → a = 1 := fun _ h h' => by
    subst h'
    rw [max_eq_left ha] at hpos hU
    rw [hU, sub_zero, mul_one, div_le_iff₀ (pow_pos hpos 2)] at h; nlinarith
  have hUA : U = 0 → 1 ≤ V → b = 1 → a = 0 := fun _ h h' => by
    subst h'
    rw [max_eq_right ha'] at hV
    rw [hV] at h; norm_num at h; linarith
  have hVA : V = 0 → 1 ≤ U → a = 1 → b = 0 := fun _ h h' => by
    subst h'
    rw [max_eq_left hb'] at hU
    rw [hU] at h; norm_num at h; linarith
  set q := toHalfFun (toQuadrantFun (a, b, φ)) with hqdef
  have hw : q.1 = U - V := rfl
  have side : q.2.2 = 0 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ↔ U = 0 ∨ V = 0 := by
    refine ⟨fun ⟨h, hs⟩ => ?_, fun h => ?_⟩
    · rcases le_total q.1 0 with hle | hle
      · exact Or.inl ((hside 0).1 ⟨h, hs, hle⟩)
      · exact Or.inr ((hside 1).1 ⟨h, hs, hle⟩)
    · rcases h with h | h
      · exact ⟨((hside 0).2 h).1, ((hside 0).2 h).2.1⟩
      · exact ⟨((hside 1).2 h).1, ((hside 1).2 h).2.1⟩
  fin_cases i
  · show q.2.2 = 0 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ (q.1 ≤ -1 ∨ q.1 ∈ Icc (0 : ℝ) 1) ↔ a = 0 ∨ a = 1
    rw [← and_assoc, side, hw, mem_Icc]
    refine ⟨fun ⟨h, hd⟩ => ?_, fun h => ⟨?_, ?_⟩⟩
    · rcases hd with hd | ⟨hd, hd'⟩
      · have hU' : U = 0 := h.resolve_right fun h => by linarith
        exact Or.inl ((eU.1 hU').elim id (hUA hU' (by linarith)))
      · have hV' : V = 0 := h.elim (fun h => by linarith) id
        exact Or.inr ((eV.1 hV').elim (hVB hV' (by linarith)) id)
    · exact h.imp (fun h => eU.2 (Or.inl h)) (fun h => eV.2 (Or.inr h))
    · rcases h with h | h
      · exact Or.inl (by linarith [hA h, eU.2 (Or.inl h)])
      · exact Or.inr ⟨by linarith [eV.2 (Or.inr h)], by linarith [hA1 h, eV.2 (Or.inr h)]⟩
  · show q.2.2 = 0 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ (1 ≤ q.1 ∨ q.1 ∈ Icc (-1 : ℝ) 0) ↔ b = 0 ∨ b = 1
    rw [← and_assoc, side, hw, mem_Icc]
    refine ⟨fun ⟨h, hd⟩ => ?_, fun h => ⟨?_, ?_⟩⟩
    · rcases hd with hd | ⟨hd, hd'⟩
      · have hV' : V = 0 := h.resolve_left fun h => by linarith
        exact Or.inl ((eV.1 hV').elim id (hVA hV' (by linarith)))
      · have hU' : U = 0 := h.elim id (fun h => by linarith)
        exact Or.inr ((eU.1 hU').elim (hUB hU' (by linarith)) id)
    · exact (h.imp (fun h => eV.2 (Or.inl h)) (fun h => eU.2 (Or.inr h))).symm
    · rcases h with h | h
      · exact Or.inl (by linarith [hB h, eV.2 (Or.inl h)])
      · exact Or.inr ⟨by linarith [hB1 h, eU.2 (Or.inr h)], by linarith [eU.2 (Or.inr h)]⟩
  · exact hside 2

end Canon.SeifertHandle

end
