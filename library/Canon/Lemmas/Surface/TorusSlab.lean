/-
The standard torus between two parallel planes: a surface of genus one with two boundary circles.
-/
import Canon.Lemmas.Surface.HoledTorus

/-!
# The torus between two planes

The planes `y = √3 / 2` and `y = -√3 / 2` cut two open discs from the standard surface of genus
one, the torus of revolution `z² = (1 - x² - y²) (x² + y² - 1/9)`.  The part between them is a
surface of genus one with two boundary circles.

## Main results

* `Surface.isOfType_standard_one_slab`: the part `|y| ≤ √3 / 2` of the standard surface of genus
  one has type `(1, 2, 0)`.
-/

noncomputable section

namespace Surface

open Metric

/-- The parametrization of the cap `s * y > 1 / 2` of the torus: the point `(a, b)` goes to the
point with `x = a / 2`, `s * y = √(1 - x² - w²)` and `z = w √(8/9 - w²)`, where `w = b / 2`. -/
def slabParam (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  point₃ (v 0 / 2) (s * √(1 - (v 0 / 2) ^ 2 - (v 1 / 2) ^ 2))
    (v 1 / 2 * √(8 / 9 - (v 1 / 2) ^ 2))

/-- The chart that inverts `Surface.slabParam`. -/
def slabChart (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (2 * q 0) (2 * q 2 / √(max (q 0 ^ 2 + q 1 ^ 2 - 1 / 9) (1 / 100)))

theorem continuous_slabParam (s : ℝ) : Continuous (slabParam s) := by
  have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact continuous_point₃ (by fun_prop) (by fun_prop) (by fun_prop)

theorem continuous_slabChart : Continuous slabChart := by
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  refine continuous_planePoint (continuous_const.mul h0) ((continuous_const.mul h2).div
    (((h0.pow 2).add (h1.pow 2)).sub continuous_const |>.max continuous_const).sqrt fun q => ?_)
  exact (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).ne'

variable {s : ℝ}

theorem slabParam_mem (hs : s * s = 1) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) :
    slabParam s v ∈ standard 1 ∩ {q | 1 / 2 < s * q 1} := by
  have hn : v 0 ^ 2 + v 1 ^ 2 < 9 / 4 := by
    rw [← norm_sq_fin_two]
    nlinarith [norm_nonneg v]
  have hA : 1 / 4 < 1 - (v 0 / 2) ^ 2 - (v 1 / 2) ^ 2 := by nlinarith
  have hB : 0 ≤ 8 / 9 - (v 1 / 2) ^ 2 := by nlinarith [sq_nonneg (v 0)]
  refine ⟨?_, ?_⟩
  · rw [mem_standard_one_iff]
    simp only [slabParam, point₃_zero, point₃_one, point₃_two]
    rw [mul_pow, mul_pow, pow_two s, hs, one_mul, Real.sq_sqrt hB, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - (v 0 / 2) ^ 2 - (v 1 / 2) ^ 2)]
    ring
  · change 1 / 2 < s * slabParam s v 1
    simp only [slabParam, point₃_one]
    rw [← mul_assoc, hs, one_mul, Real.lt_sqrt (by norm_num)]
    linarith

theorem slabChart_slabParam (hs : s * s = 1) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) :
    slabChart (slabParam s v) = v := by
  have hn : v 0 ^ 2 + v 1 ^ 2 < 9 / 4 := by
    rw [← norm_sq_fin_two]
    nlinarith [norm_nonneg v]
  have hA : 0 ≤ 1 - (v 0 / 2) ^ 2 - (v 1 / 2) ^ 2 := by nlinarith
  have hB : 1 / 100 < 8 / 9 - (v 1 / 2) ^ 2 := by nlinarith [sq_nonneg (v 0)]
  have hB' : √(8 / 9 - (v 1 / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have e : (v 0 / 2) ^ 2 + (s * √(1 - (v 0 / 2) ^ 2 - (v 1 / 2) ^ 2)) ^ 2 - 1 / 9 =
      8 / 9 - (v 1 / 2) ^ 2 := by
    rw [mul_pow, pow_two s, hs, one_mul, Real.sq_sqrt hA]
    ring
  refine Eq.trans ?_ (planePoint_eta v)
  simp only [slabChart, slabParam, point₃_zero, point₃_one, point₃_two]
  rw [e, max_eq_left hB.le]
  congr 1
  · ring
  · generalize √(8 / 9 - (v 1 / 2) ^ 2) = b at hB' ⊢
    field_simp

theorem slabParam_slabChart (hs : s * s = 1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ standard 1 ∩ {q | 1 / 2 < s * q 1}) : slabParam s (slabChart q) = q := by
  obtain ⟨hT, hy⟩ := hq
  have hy' : 1 / 2 < s * q 1 := hy
  rw [mem_standard_one_iff] at hT
  have hy2 : q 1 ^ 2 = (s * q 1) ^ 2 := by rw [mul_pow, pow_two s, hs, one_mul]
  have hu : 1 / 100 < q 0 ^ 2 + q 1 ^ 2 - 1 / 9 := by nlinarith [sq_nonneg (q 0)]
  set d := q 0 ^ 2 + q 1 ^ 2 - 1 / 9 with hd
  have hd0 : 0 < d := by linarith
  have hsd : √d ≠ 0 := (Real.sqrt_pos.2 hd0).ne'
  have ew : (2 * q 2 / √d / 2) ^ 2 = q 2 ^ 2 / d := by
    field_simp
    rw [Real.sq_sqrt hd0.le]
  have ew' : q 2 ^ 2 / d = 1 - q 0 ^ 2 - q 1 ^ 2 := by
    rw [hT, mul_div_assoc, div_self hd0.ne', mul_one]
  refine Eq.trans ?_ (point₃_eta q)
  simp only [slabParam, slabChart, planePoint_zero, planePoint_one]
  rw [← hd, max_eq_left hu.le, ew, ew']
  congr 1
  · ring
  · rw [show 1 - (2 * q 0 / 2) ^ 2 - (1 - q 0 ^ 2 - q 1 ^ 2) = (s * q 1) ^ 2 by
      rw [← hy2]; ring, Real.sqrt_sq (by linarith), ← mul_assoc, hs, one_mul]
  · rw [show 8 / 9 - (1 - q 0 ^ 2 - q 1 ^ 2) = d by rw [hd]; ring]
    field_simp

theorem lt_slabParam_one_iff (hs : s * s = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    (√3 / 2 < s * slabParam s v 1 ↔ ‖v‖ < 1) ∧ (√3 / 2 ≤ s * slabParam s v 1 ↔ ‖v‖ ≤ 1) := by
  have e : s * slabParam s v 1 = √(1 - ‖v‖ ^ 2 / 4) := by
    simp only [slabParam, point₃_one]
    rw [← mul_assoc, hs, one_mul, norm_sq_fin_two]
    ring_nf
  have e3 : √3 / 2 = √(3 / 4) := by
    rw [Real.sqrt_div (by norm_num) 4, show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [e, e3]
  constructor
  · rw [Real.sqrt_lt_sqrt_iff (by norm_num)]
    constructor <;> intro h <;> nlinarith [norm_nonneg v]
  · rcases le_or_gt 0 (1 - ‖v‖ ^ 2 / 4) with h0 | h0
    · rw [Real.sqrt_le_sqrt_iff h0]
      constructor <;> intro h <;> nlinarith [norm_nonneg v]
    · rw [Real.sqrt_eq_zero_of_nonpos h0.le]
      have : (0 : ℝ) < √(3 / 4) := Real.sqrt_pos.2 (by norm_num)
      constructor <;> intro h <;> nlinarith [norm_nonneg v]

/-- **The torus between two planes.**  The part `|y| ≤ √3 / 2` of the standard surface of genus
one is a surface of genus one with two boundary circles and no puncture. -/
theorem isOfType_standard_one_slab :
    IsOfType ↥{q : EuclideanSpace ℝ (Fin 3) | q ∈ standard 1 ∧ |q 1| ≤ √3 / 2} 1 2 0 := by
  have h12 : 1 / 2 < √3 / 2 := by
    have : (1 : ℝ) < √3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hW : ∀ t : ℝ, IsOpen {q : EuclideanSpace ℝ (Fin 3) | 1 / 2 < t * q 1} := fun t =>
    isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj (1 : Fin 3)).continuous)
  let σ : Fin 2 → ℝ := ![1, -1]
  have hσ : ∀ j, σ j * σ j = 1 := fun j => by fin_cases j <;> simp [σ]
  have hD : ∀ j, ∃ D : EuclideanSpace ℝ (Fin 2) → standard 1, Topology.IsOpenEmbedding D ∧
      (∀ q : standard 1, q ∈ D '' ball 0 1 ↔ √3 / 2 < σ j * q.1 1) ∧
      ∀ q : standard 1, q ∈ D '' closedBall 0 1 → √3 / 2 ≤ σ j * q.1 1 := by
    intro j
    obtain ⟨D, hD, hb, hc⟩ := exists_isOpenEmbedding_of_chart (S := standard 1) (hW (σ j))
      (continuous_slabParam (σ j)) continuous_slabChart (fun v hv => slabParam_mem (hσ j) hv)
      (fun v hv => slabChart_slabParam (hσ j) hv) (fun q hq => slabParam_slabChart (hσ j) hq)
    refine ⟨D, hD, fun q => ?_, fun q hq => ?_⟩
    · rw [hb]
      constructor
      · rintro ⟨v, hv, hvq⟩
        rw [← hvq]
        exact (lt_slabParam_one_iff (hσ j) v).1.2 (mem_ball_zero_iff.1 hv)
      · intro h
        have hq := slabParam_slabChart (hσ j)
          ⟨q.2, show 1 / 2 < σ j * q.1 1 from h12.trans h⟩
        refine ⟨slabChart q, mem_ball_zero_iff.2 ((lt_slabParam_one_iff (hσ j) _).1.1 ?_), hq⟩
        rw [hq]
        exact h
    · rw [hc] at hq
      obtain ⟨v, hv, hvq⟩ := hq
      rw [← hvq]
      exact (lt_slabParam_one_iff (hσ j) v).2.2 (mem_closedBall_zero_iff.1 hv)
  choose D hDo hball hclosed using hD
  have hcompl : ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard 1)) : Set (standard 1)))ᶜ =
      {q : standard 1 | |q.1 1| ≤ √3 / 2} := by
    ext q
    simp only [Finset.coe_empty, Set.union_empty, Set.mem_compl_iff, Set.mem_iUnion, hball,
      Fin.exists_fin_two, Set.mem_ofPred_eq, abs_le, σ, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, neg_one_mul, not_or, not_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  refine ⟨D, ∅, hDo, fun i j hij => Set.disjoint_left.2 fun q hi hj => ?_, fun _ => by simp, rfl,
    ⟨Homeomorph.trans ?_ (Homeomorph.setCongr hcompl.symm)⟩⟩
  · have hi' := hclosed i q hi
    have hj' := hclosed j q hj
    fin_cases i <;> fin_cases j <;> simp [σ] at hi' hj' hij ⊢ <;> linarith
  · exact
      { toFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩
        invFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
        left_inv := fun q => rfl
        right_inv := fun q => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }

end Surface
