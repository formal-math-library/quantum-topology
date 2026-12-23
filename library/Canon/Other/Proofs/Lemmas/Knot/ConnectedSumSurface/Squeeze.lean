import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Squeezing half of the complement of the standard tube

The part of the sphere where `x₀² + x₁² ≤ r²` is a disc times a circle. Moving the points of
`x₀ > -δ` towards `x₀ < 0` along chords of the disc, and rescaling the other two coordinates,
takes the exterior of a tube that is standard there onto its part in `x₀ ≤ 0`.

## Main results

* `Canon.CapSqueeze.continuousOn_squeeze`
* `Canon.CapSqueeze.injOn_squeeze`
* `Canon.CapSqueeze.exists_squeeze_eq`
-/

noncomputable section

open Set Filter Topology Real

namespace Canon.CapSqueeze

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Half the chord of the disc of radius `r` at height `b`. -/
def chordHalf (r b : ℝ) : ℝ := √(max (r ^ 2 - b ^ 2) 0)

/-- The new abscissa of a point of abscissa `a` at height `b`. -/
def squeezeAbscissa (δ r a b : ℝ) : ℝ := min a (δ / (1 + δ) * (a - chordHalf r b))

/-- The vector with new first two coordinates and the other two rescaled to unit length. -/
def rescaleVector (a b : ℝ) (x : E4) : E4 :=
  !₂[a, b, √((1 - (a ^ 2 + b ^ 2)) / (x 2 ^ 2 + x 3 ^ 2)) * x 2,
    √((1 - (a ^ 2 + b ^ 2)) / (x 2 ^ 2 + x 3 ^ 2)) * x 3]

open Classical in
/-- The squeeze: the identity on `x₀ ≤ -δ`, and the move along chords beyond. -/
def squeeze (δ r : ℝ) (q : SphereThree) : SphereThree :=
  if h : -δ < q.1 0 ∧ rescaleVector (squeezeAbscissa δ r (q.1 0) (q.1 1)) (q.1 1) q.1 ∈
      Metric.sphere (0 : E4) 1
  then ⟨_, h.2⟩ else q

variable {δ r : ℝ}

lemma chordHalf_nonneg (r b : ℝ) : 0 ≤ chordHalf r b := sqrt_nonneg _

lemma sq_chordHalf {b : ℝ} (h : b ^ 2 ≤ r ^ 2) : chordHalf r b ^ 2 = r ^ 2 - b ^ 2 := by
  rw [chordHalf, max_eq_left (by linarith), sq_sqrt (by linarith)]

lemma chordHalf_le (hr : 0 ≤ r) (b : ℝ) : chordHalf r b ≤ r := by
  rw [chordHalf]
  refine (sqrt_le_sqrt (max_le (a := r ^ 2 - b ^ 2) (c := r ^ 2) (by nlinarith)
    (sq_nonneg r))).trans ?_
  rw [sqrt_sq hr]

lemma abs_le_chordHalf {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ r ^ 2) : |a| ≤ chordHalf r b := by
  rw [← abs_of_nonneg (chordHalf_nonneg r b), ← sq_le_sq,
    sq_chordHalf (by nlinarith [sq_nonneg a])]
  linarith

lemma squeezeAbscissa_of_le (hδ : 0 < δ) {a b : ℝ} (h : a ≤ -δ * chordHalf r b) :
    squeezeAbscissa δ r a b = a := by
  refine min_eq_left ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

lemma squeezeAbscissa_nonpos (hδ : 0 < δ) {a b : ℝ} (h : a ≤ chordHalf r b) :
    squeezeAbscissa δ r a b ≤ 0 :=
  (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

lemma strictMono_squeezeAbscissa (hδ : 0 < δ) (b : ℝ) :
    StrictMono fun a => squeezeAbscissa δ r a b := fun x y h => by
  refine lt_min ((min_le_left _ _).trans_lt h) ((min_le_right _ _).trans_lt ?_)
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

lemma squeezeAbscissa_gt (hδ : 0 < δ) (hr : 0 ≤ r) (hr1 : r < 1) {a b : ℝ} (h : -δ < a) :
    -δ < squeezeAbscissa δ r a b := by
  refine lt_min h ?_
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
  nlinarith [chordHalf_le hr b]

lemma abs_squeezeAbscissa_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) {a b : ℝ} (h : |a| ≤ chordHalf r b) :
    |squeezeAbscissa δ r a b| ≤ chordHalf r b := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine abs_le.2 ⟨le_min h1 ?_, (min_le_left _ _).trans h2⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

lemma continuous_squeezeAbscissa (δ r : ℝ) :
    Continuous fun p : ℝ × ℝ => squeezeAbscissa δ r p.1 p.2 := by
  unfold squeezeAbscissa chordHalf
  fun_prop

/-- On a point inside the cylinder the rescaled vector has unit length. -/
lemma rescaleVector_mem (q : SphereThree) {a b : ℝ} (hr1 : r < 1) (hr : 0 ≤ r)
    (hq : q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    rescaleVector a b q.1 ∈ Metric.sphere (0 : E4) 1 := by
  have hs := SphereThree.sq_sum_eq_one q
  have hpos : 0 < q.1 2 ^ 2 + q.1 3 ^ 2 := by nlinarith
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_eq_one]
  simp only [rescaleVector, PiLp.toLp_apply, Matrix.cons_val, Real.norm_eq_abs, sq_abs, mul_pow,
    sq_sqrt (div_nonneg (by linarith : (0 : ℝ) ≤ 1 - (a ^ 2 + b ^ 2)) hpos.le)]
  field_simp
  ring

lemma squeeze_of_le {q : SphereThree} (h : q.1 0 ≤ -δ) : squeeze δ r q = q :=
  dif_neg fun h' => h'.1.not_ge h

lemma squeeze_val (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1) {q : SphereThree}
    (hq : q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2) (h : -δ ≤ q.1 0) :
    (squeeze δ r q).1 = rescaleVector (squeezeAbscissa δ r (q.1 0) (q.1 1)) (q.1 1) q.1 ∧
      squeezeAbscissa δ r (q.1 0) (q.1 1) ^ 2 + q.1 1 ^ 2 ≤ r ^ 2 := by
  have hb : q.1 1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (q.1 0)]
  have hA : squeezeAbscissa δ r (q.1 0) (q.1 1) ^ 2 + q.1 1 ^ 2 ≤ r ^ 2 := by
    have := sq_le_sq.2 ((abs_squeezeAbscissa_le hδ hδ1 (abs_le_chordHalf hq)).trans
      (le_abs_self _))
    rw [sq_chordHalf hb] at this
    linarith
  refine ⟨?_, hA⟩
  rcases h.eq_or_lt with h' | h'
  · have hpos : 0 < q.1 2 ^ 2 + q.1 3 ^ 2 := by
      nlinarith [SphereThree.sq_sum_eq_one q]
    have ha : squeezeAbscissa δ r (q.1 0) (q.1 1) = q.1 0 :=
      squeezeAbscissa_of_le hδ (by rw [← h']; nlinarith [chordHalf_le hr (q.1 1)])
    rw [squeeze_of_le h'.ge, ha, rescaleVector,
      show (1 - (q.1 0 ^ 2 + q.1 1 ^ 2)) = q.1 2 ^ 2 + q.1 3 ^ 2 by
        linarith [SphereThree.sq_sum_eq_one q], div_self hpos.ne', sqrt_one]
    ext i
    fin_cases i <;> simp
  · rw [squeeze, dif_pos ⟨h', rescaleVector_mem q hr1 hr hq (hA.trans (by nlinarith))⟩]

/-- The squeeze fixes the half of the standard torus in `x₀ ≤ 0`. -/
lemma squeeze_eq_self (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1) {q : SphereThree}
    (hq : q.1 0 ^ 2 + q.1 1 ^ 2 = r ^ 2) (h : q.1 0 ≤ 0) : squeeze δ r q = q := by
  rcases le_total (q.1 0) (-δ) with h' | h'
  · exact squeeze_of_le h'
  · refine Subtype.ext ?_
    have hb : q.1 1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (q.1 0)]
    have hs : chordHalf r (q.1 1) = -q.1 0 := by
      rw [chordHalf, max_eq_left (by linarith), show r ^ 2 - q.1 1 ^ 2 = (-q.1 0) ^ 2 by linarith,
        sqrt_sq (by linarith)]
    have hpos : 0 < q.1 2 ^ 2 + q.1 3 ^ 2 := by nlinarith [SphereThree.sq_sum_eq_one q]
    rw [(squeeze_val hδ hδ1 hr hr1 hq.le h').1, squeezeAbscissa_of_le hδ (by rw [hs]; nlinarith),
      rescaleVector, show (1 - (q.1 0 ^ 2 + q.1 1 ^ 2)) = q.1 2 ^ 2 + q.1 3 ^ 2 by
        linarith [SphereThree.sq_sum_eq_one q], div_self hpos.ne', sqrt_one]
    ext i
    fin_cases i <;> simp

/-- The squeeze sends the half of the standard torus in `x₀ ≥ 0` into `x₀ = 0`. -/
lemma squeeze_val_of_nonneg (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1)
    {q : SphereThree} (hq : q.1 0 ^ 2 + q.1 1 ^ 2 = r ^ 2) (h : 0 ≤ q.1 0) :
    (squeeze δ r q).1 = rescaleVector 0 (q.1 1) q.1 := by
  have hs : chordHalf r (q.1 1) = q.1 0 := by
    rw [chordHalf, max_eq_left (by nlinarith), show r ^ 2 - q.1 1 ^ 2 = (q.1 0) ^ 2 by linarith,
      sqrt_sq h]
  rw [(squeeze_val hδ hδ1 hr hr1 hq.le (by linarith)).1, squeezeAbscissa, hs, sub_self, mul_zero,
    min_eq_right h]

lemma squeeze_apply_zero_nonpos (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1)
    {q : SphereThree} (hq : q.1 0 < -δ ∨ q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2) :
    (squeeze δ r q).1 0 ≤ 0 := by
  rcases le_total (q.1 0) (-δ) with h | h
  · rw [squeeze_of_le h]; linarith
  · have hq' : q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2 := hq.resolve_left h.not_gt
    rw [(squeeze_val hδ hδ1 hr hr1 hq' h).1]
    exact squeezeAbscissa_nonpos hδ (le_trans (le_abs_self _) (abs_le_chordHalf hq'))

/-- The squeeze keeps the cylinder. -/
lemma squeeze_mem (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1) {q : SphereThree}
    (hq : q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2) (h : -δ ≤ q.1 0) :
    -δ ≤ (squeeze δ r q).1 0 ∧ (squeeze δ r q).1 0 ^ 2 + (squeeze δ r q).1 1 ^ 2 ≤ r ^ 2 := by
  obtain ⟨e, hA⟩ := squeeze_val hδ hδ1 hr hr1 hq h
  refine ⟨?_, by simpa [e, rescaleVector] using hA⟩
  rcases h.eq_or_lt with h' | h'
  · rw [squeeze_of_le h'.ge]; exact h
  · simpa [e, rescaleVector] using (squeezeAbscissa_gt hδ hr hr1 h').le

theorem continuousOn_squeeze (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (squeeze δ r) {q | q.1 0 < -δ ∨ q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2} := by
  set D : Set SphereThree := {q | q.1 0 < -δ ∨ q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2}
  have h0 : Continuous fun q : SphereThree => q.1 0 := by fun_prop
  let P : Set SphereThree := {q | q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2 ∧ -δ ≤ q.1 0}
  have hD : D ⊆ (D ∩ {q | q.1 0 ≤ -δ}) ∪ P := fun q hq => by
    by_cases h : q.1 0 ≤ -δ
    · exact .inl ⟨hq, h⟩
    · exact .inr ⟨hq.resolve_left fun h' => h h'.le, (not_le.1 h).le⟩
  have hP : ContinuousOn (squeeze δ r) P := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    have hc : ∀ i : Fin 4, Continuous fun q : SphereThree => q.1 i := fun i => by fun_prop
    have hA : Continuous fun q : SphereThree => squeezeAbscissa δ r (q.1 0) (q.1 1) :=
      (continuous_squeezeAbscissa δ r).comp ((hc 0).prodMk (hc 1))
    have hk : ContinuousOn (fun q : SphereThree =>
        √((1 - (squeezeAbscissa δ r (q.1 0) (q.1 1) ^ 2 + q.1 1 ^ 2)) /
          (q.1 2 ^ 2 + q.1 3 ^ 2))) P := by
      refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_).sqrt
      exact (by nlinarith [SphereThree.sq_sum_eq_one q, hq.1] : (0 : ℝ) < _).ne'
    refine ContinuousOn.congr ?_ fun q hq => (squeeze_val hδ hδ1 hr hr1 hq.1 hq.2).1
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact hA.continuousOn
    · exact (hc 1).continuousOn
    · exact hk.mul (hc 2).continuousOn
    · exact hk.mul (hc 3).continuousOn
  have hQ : ContinuousOn (squeeze δ r) (D ∩ {q | q.1 0 ≤ -δ}) :=
    continuousOn_id.congr fun q hq => squeeze_of_le hq.2
  refine fun q hq => (ContinuousWithinAt.union ?_ ?_).mono hD
  · by_cases h : q.1 0 ≤ -δ
    · exact hQ q ⟨hq, h⟩
    · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
      exact closure_minimal inter_subset_right (isClosed_le h0 continuous_const) hc
  · by_cases h : q ∈ P
    · exact hP q h
    · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
      have h01 : Continuous fun q : SphereThree => q.1 0 ^ 2 + q.1 1 ^ 2 := by fun_prop
      have hcl : IsClosed P :=
        (isClosed_le h01 continuous_const).inter (isClosed_le continuous_const h0)
      exact hcl.closure_subset hc

theorem injOn_squeeze (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1) :
    InjOn (squeeze δ r) {q | q.1 0 < -δ ∨ q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2} := by
  have key : ∀ q : SphereThree, (q.1 0 < -δ ∨ q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2) → -δ < q.1 0 →
      q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2 ∧ -δ < (squeeze δ r q).1 0 := fun q hq h => by
    have hq' := hq.resolve_left h.not_gt
    exact ⟨hq', by simpa [(squeeze_val hδ hδ1 hr hr1 hq' h.le).1, rescaleVector] using
      squeezeAbscissa_gt hδ hr hr1 h⟩
  intro q hq q' hq' e
  rcases le_or_gt (q.1 0) (-δ) with h | h <;> rcases le_or_gt (q'.1 0) (-δ) with h' | h'
  · rwa [squeeze_of_le h, squeeze_of_le h'] at e
  · rw [squeeze_of_le h] at e
    have := (key q' hq' h').2
    rw [← e] at this
    exact absurd this h.not_gt
  · rw [squeeze_of_le h'] at e
    have := (key q hq h).2
    rw [e] at this
    exact absurd this h'.not_gt
  · obtain ⟨hu, -⟩ := key q hq h
    obtain ⟨hu', -⟩ := key q' hq' h'
    obtain ⟨e₁, hA⟩ := squeeze_val hδ hδ1 hr hr1 hu h.le
    have e₂ := (squeeze_val hδ hδ1 hr hr1 hu' h'.le).1
    rw [← e, e₁] at e₂
    have c : ∀ i, _ := fun i => congrArg (fun x : E4 => x i) e₂
    have c1 : q.1 1 = q'.1 1 := by simpa [rescaleVector] using c 1
    have c0 : q.1 0 = q'.1 0 := (strictMono_squeezeAbscissa hδ (q.1 1)).injective (by
      simpa [rescaleVector, c1] using c 0)
    have hv : q.1 2 ^ 2 + q.1 3 ^ 2 = q'.1 2 ^ 2 + q'.1 3 ^ 2 := by
      have h1 := SphereThree.sq_sum_eq_one q
      have h2 := SphereThree.sq_sum_eq_one q'
      rw [c0, c1] at h1
      linarith
    have hk : 0 < √((1 - (squeezeAbscissa δ r (q.1 0) (q.1 1) ^ 2 + q.1 1 ^ 2)) /
        (q.1 2 ^ 2 + q.1 3 ^ 2)) :=
      sqrt_pos.2 (div_pos (by nlinarith) (by nlinarith [SphereThree.sq_sum_eq_one q]))
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have hc2 := c 2
    have hc3 := c 3
    simp only [rescaleVector, PiLp.toLp_apply, Matrix.cons_val, ← c0, ← c1, ← hv] at hc2 hc3
    fin_cases i
    exacts [c0, c1, mul_left_cancel₀ hk.ne' hc2, mul_left_cancel₀ hk.ne' hc3]

/-- Every point of `x₀ ≤ 0` in the squeezed region is the squeeze of a point of the region. -/
theorem exists_squeeze_eq (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1) {p : SphereThree}
    (h0 : p.1 0 ≤ 0) (h : -δ < p.1 0) (hp : p.1 0 ^ 2 + p.1 1 ^ 2 ≤ r ^ 2) :
    ∃ q : SphereThree, -δ < q.1 0 ∧ q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2 ∧ squeeze δ r q = p := by
  set b := p.1 1
  set s := chordHalf r b
  set a := max (p.1 0) ((1 + δ) / δ * p.1 0 + s)
  have hs := abs_le.1 (abs_le_chordHalf hp)
  have hb : b ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (p.1 0)]
  have ha : |a| ≤ s := by
    refine abs_le.2 ⟨hs.1.trans (le_max_left _ _), max_le (hs.2) ?_⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (1 + δ) / δ) h0]
  have hab : a ^ 2 + b ^ 2 ≤ r ^ 2 := by
    have := sq_le_sq.2 (ha.trans (le_abs_self s))
    rw [sq_chordHalf hb] at this
    linarith
  let q : SphereThree := ⟨rescaleVector a b p.1, rescaleVector_mem p hr1 hr hp (by nlinarith)⟩
  have hq0 : q.1 0 = a := by simp [q, rescaleVector]
  have hq1 : q.1 1 = b := by simp [q, rescaleVector]
  have hlt : -δ < q.1 0 := hq0 ▸ h.trans_le (le_max_left _ _)
  refine ⟨q, hlt, by rw [hq0, hq1]; exact hab, Subtype.ext ?_⟩
  rw [(squeeze_val hδ hδ1 hr hr1 (by rw [hq0, hq1]; exact hab) hlt.le).1, hq0, hq1]
  have hA : squeezeAbscissa δ r a b = p.1 0 := by
    have hmono : Monotone fun x => δ / (1 + δ) * (x - s) :=
      fun x y hxy => mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hinv : δ / (1 + δ) * ((1 + δ) / δ * p.1 0 + s - s) = p.1 0 := by field_simp; ring
    show min a (δ / (1 + δ) * (a - s)) = p.1 0
    rcases le_total ((1 + δ) / δ * p.1 0 + s) (p.1 0) with h' | h'
    · rw [show a = p.1 0 from max_eq_left h']
      exact min_eq_left (hinv.symm.trans_le (hmono h'))
    · rw [show a = (1 + δ) / δ * p.1 0 + s from max_eq_right h', hinv]
      exact min_eq_right h'
  have hp2 : 0 < p.1 2 ^ 2 + p.1 3 ^ 2 := by nlinarith [SphereThree.sq_sum_eq_one p]
  have hn : 0 < 1 - (a ^ 2 + b ^ 2) := by nlinarith
  have hq23 : q.1 2 ^ 2 + q.1 3 ^ 2 = 1 - (a ^ 2 + b ^ 2) := by
    have := SphereThree.sq_sum_eq_one q
    rw [hq0, hq1] at this
    linarith
  have hP : 1 - (p.1 0 ^ 2 + b ^ 2) = p.1 2 ^ 2 + p.1 3 ^ 2 := by
    linarith [SphereThree.sq_sum_eq_one p]
  have hkk : ∀ x : ℝ, √((p.1 2 ^ 2 + p.1 3 ^ 2) / (1 - (a ^ 2 + b ^ 2))) *
      (√((1 - (a ^ 2 + b ^ 2)) / (p.1 2 ^ 2 + p.1 3 ^ 2)) * x) = x := fun x => by
    rw [← mul_assoc, ← sqrt_mul (div_nonneg hp2.le hn.le), div_mul_div_cancel₀ hn.ne',
      div_self hp2.ne', sqrt_one, one_mul]
  ext i
  rw [rescaleVector, hA, hq23, hP]
  fin_cases i <;> simp [q, rescaleVector, hkk, b]

end Canon.CapSqueeze
