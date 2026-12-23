/-
The triangles in the wall over an edge of the diagram.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Columns
import Mathlib.Topology.Order.IntermediateValue

/-!
# Triangles in a half wall

A half wall has coordinates `s ∈ [0, 1]` along the edge and `A ∈ [0, 1]` from the edge to a pole.
At an end where it has a triangle of the pole and the two points of the crossing this triangle
fills `D ≤ A (1 - A)`, with `D` the distance to the end; the triangle of the pole and the edge
fills the rest.

## Main definitions

* `QuantumHyperbolic.BraidComplex.cornerWall`, `middleWall`: the two kinds of triangle.
* `QuantumHyperbolic.BraidComplex.wallPoint`: a point of a half wall in a double cone.

## Main results

* `QuantumHyperbolic.BraidComplex.cornerWall_injOn`, `exists_cornerWall_eq`: the triangle at an
  end fills its region once.
* `QuantumHyperbolic.BraidComplex.middleWall_injOn`, `exists_middleWall_eq`: so does the other.
* `QuantumHyperbolic.BraidComplex.continuousOn_wallPoint`: the maps to the double cone are
  continuous.
-/

noncomputable section

open Metric Set
open scoped Topology

namespace QuantumHyperbolic.BraidComplex

/-- The triangle at an end, from its coordinates at the pole, at the end and at the other point
of the crossing, which is at the height `E`: the distance to the end and the height. -/
def cornerWall (E : ℝ) (x : Fin 3 → ℝ) : ℝ × ℝ := (x 0 * x 1, x 0 + x 2 * E)

/-- The width kept free at an end. -/
def margin (k : Bool) (A : ℝ) : ℝ := bif k then A * (1 - A) else 0

/-- The triangle of the pole and the edge, from its coordinates at the pole, at the start and at
the end: the place along the edge and the height. -/
def middleWall (k₀ k₁ : Bool) (x : Fin 3 → ℝ) : ℝ × ℝ :=
  (margin k₀ (x 0) + x 2 / (1 - x 0) * (1 - margin k₀ (x 0) - margin k₁ (x 0)), x 0)

/-- The height of a point of a half wall over an edge of height `η`, toward the pole `ε`. -/
def wallHeight (ε η A : ℝ) : ℝ := η + (ε - η) * A

/-- A point of a half wall in the double cone, for the place `arg s` of `s` on the circle. -/
def wallPoint (ε : ℝ) (η : ℝ → ℝ) (arg : ℝ → ℂ) (q : ℝ × ℝ) : ℝ × ℂ :=
  (wallHeight ε (η q.1) q.2, (1 - |wallHeight ε (η q.1) q.2|) • arg q.1)

/-- The margins are at most a quarter. -/
theorem margin_mem (k : Bool) {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1) :
    0 ≤ margin k A ∧ margin k A ≤ 1 / 4 := by
  cases k
  · simp [margin]
  · exact ⟨mul_nonneg h0 (sub_nonneg.2 h1), by simp only [margin, cond_true]
                                               nlinarith [sq_nonneg (A - 1 / 2)]⟩

/-- The coordinates of a point of a triangle. -/
theorem stdSimplex_three {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 := by
  obtain ⟨h0, h1⟩ := hx
  rw [Fin.sum_univ_three] at h1
  exact ⟨h0 0, h0 1, h0 2, h1⟩

variable {E : ℝ} {x : Fin 3 → ℝ}

/-- The triangle at an end lies in its region. -/
theorem cornerWall_mem (hE : 0 < E) (hE1 : E < 1) (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    (cornerWall E x).2 ∈ Icc (0 : ℝ) 1 ∧
      (cornerWall E x).1 ∈ Icc (0 : ℝ) (margin true (cornerWall E x).2) := by
  obtain ⟨a, p, q, hs⟩ := stdSimplex_three hx
  refine ⟨⟨by simp [cornerWall]; positivity, by simp [cornerWall]; nlinarith⟩,
    by simp [cornerWall]; positivity, ?_⟩
  simp only [cornerWall, margin, cond_true]
  rw [show x 1 = 1 - x 0 - x 2 by linarith] at p ⊢
  nlinarith [mul_nonneg (mul_nonneg q hE.le) p, mul_nonneg (mul_nonneg q hE.le) q,
    mul_nonneg (mul_nonneg a q) (sub_nonneg.2 hE1.le),
    mul_nonneg (mul_nonneg (mul_nonneg q q) hE.le) (sub_nonneg.2 hE1.le)]

/-- The triangle at an end meets the other triangle in its side without the other point. -/
theorem cornerWall_fst_eq_margin_iff (hE : 0 < E) (hE1 : E < 1) (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    (cornerWall E x).1 = margin true (cornerWall E x).2 ↔ x 2 = 0 := by
  obtain ⟨a, p, q, hs⟩ := stdSimplex_three hx
  have hid : margin true (cornerWall E x).2 - (cornerWall E x).1 =
      x 2 * (E * x 1 + x 2 * E * (1 - E) + x 0 * (1 - E)) := by
    simp only [cornerWall, margin, cond_true]
    linear_combination -(x 0 + x 2 * E) * hs
  constructor
  · intro h
    rw [h, sub_self, eq_comm, mul_eq_zero] at hid
    refine hid.resolve_right fun h0 => ?_
    nlinarith [mul_nonneg hE.le p, mul_nonneg (mul_nonneg q hE.le) (sub_nonneg.2 hE1.le),
      mul_nonneg a (sub_nonneg.2 hE1.le), mul_pos hE (sub_pos.2 hE1)]
  · intro h
    rw [h, zero_mul, sub_eq_zero] at hid
    exact hid.symm

/-- The triangle at an end meets the end only in its two sides there. -/
theorem cornerWall_fst_eq_zero_iff : (cornerWall E x).1 = 0 ↔ x 0 = 0 ∨ x 1 = 0 := mul_eq_zero

/-- **The triangle at an end fills its region once.** -/
theorem cornerWall_injOn (hE : 0 < E) (hE1 : E < 1) :
    InjOn (cornerWall E) (stdSimplex ℝ (Fin 3)) := by
  intro x hx y hy h
  obtain ⟨a, p, q, hs⟩ := stdSimplex_three hx
  obtain ⟨a', p', q', hs'⟩ := stdSimplex_three hy
  simp only [cornerWall, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h0 : x 0 = y 0 := by
    have key : (x 0 - y 0) * (x 0 * (1 - E) + E * y 1) = 0 := by
      linear_combination E * h1 + x 0 * h2 - x 0 * E * hs + x 0 * E * hs'
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · have ha : x 0 = 0 := by nlinarith
      have hb : y 1 = 0 := by nlinarith
      by_contra hne
      have hb' : 0 < y 0 := lt_of_le_of_ne a' (fun e => hne (ha.trans e))
      rw [ha] at h2
      nlinarith
  have hq : x 2 = y 2 := by
    rw [h0] at h2
    exact mul_right_cancel₀ hE.ne' (add_left_cancel h2)
  funext i
  fin_cases i
  exacts [h0, (by linarith : x 1 = y 1), hq]

/-- **The triangle at an end fills its region.** -/
theorem exists_cornerWall_eq (hE : 0 < E) (hE1 : E < 1) {D A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hD0 : 0 ≤ D) (hD : D ≤ margin true A) :
    ∃ y ∈ stdSimplex ℝ (Fin 3), cornerWall E y = (D, A) := by
  set lo := max 0 ((A - E) / (1 - E)) with hlo
  have h1E : (0 : ℝ) < 1 - E := sub_pos.2 hE1
  have hloA : lo ≤ A := max_le hA0 (by rw [div_le_iff₀ h1E]; nlinarith)
  have hf : Continuous fun a : ℝ => a * (1 - a - (A - a) / E) := by fun_prop
  have hlo0 : lo * (1 - lo - (A - lo) / E) ≤ D := by
    rcases max_cases 0 ((A - E) / (1 - E)) with ⟨e, -⟩ | ⟨e, -⟩
    · rw [hlo, e]; simpa using hD0
    · rw [hlo, e]
      have : 1 - (A - E) / (1 - E) - (A - (A - E) / (1 - E)) / E = 0 := by field_simp; ring
      rw [this, mul_zero]
      exact hD0
  obtain ⟨a, ⟨ha0, ha1⟩, haD⟩ := intermediate_value_Icc hloA hf.continuousOn
    (show D ∈ Icc _ _ from ⟨hlo0, by simpa [margin] using hD⟩)
  have hq : 0 ≤ (A - a) / E := div_nonneg (by linarith) hE.le
  have hp : 0 ≤ 1 - a - (A - a) / E := by
    have h2 : (A - E) / (1 - E) ≤ a := (le_max_right _ _).trans ha0
    rw [div_le_iff₀ h1E] at h2
    rw [sub_nonneg, div_le_iff₀ hE]
    linarith
  refine ⟨![a, 1 - a - (A - a) / E, (A - a) / E], ⟨fun i => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp
    exacts [(le_max_left _ _).trans ha0, by linarith, hq]
  · simp [Fin.sum_univ_three]; ring
  · simp only [cornerWall, Prod.mk.injEq]
    exact ⟨haD, by simp; field_simp; ring⟩

variable {k₀ k₁ : Bool}

/-- The triangle of the edge lies between the margins. -/
theorem middleWall_mem (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    x 0 ∈ Icc (0 : ℝ) 1 ∧ (middleWall k₀ k₁ x).1 ∈
      Icc (margin k₀ (x 0)) (1 - margin k₁ (x 0)) := by
  obtain ⟨a, p, q, hs⟩ := stdSimplex_three hx
  have ha : x 0 ∈ Icc (0 : ℝ) 1 := ⟨a, by linarith⟩
  obtain ⟨m0, m0'⟩ := margin_mem k₀ ha.1 ha.2
  obtain ⟨m1, m1'⟩ := margin_mem k₁ ha.1 ha.2
  have hr0 : 0 ≤ x 2 / (1 - x 0) := div_nonneg q (by linarith)
  have hr1 : x 2 / (1 - x 0) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  refine ⟨ha, ?_⟩
  simp only [middleWall, mem_Icc]
  constructor <;> nlinarith

/-- **The triangle of the edge fills its region once** off the pole. -/
theorem middleWall_injOn :
    InjOn (middleWall k₀ k₁) {x | x ∈ stdSimplex ℝ (Fin 3) ∧ x 0 < 1} := by
  rintro x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ h
  obtain ⟨a, p, q, hs⟩ := stdSimplex_three hx
  obtain ⟨a', p', q', hs'⟩ := stdSimplex_three hy
  simp only [middleWall, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← h2] at h1
  obtain ⟨m0, m0'⟩ := margin_mem k₀ a hx1.le
  obtain ⟨m1, m1'⟩ := margin_mem k₁ a hx1.le
  have h3 := mul_right_cancel₀ (by linarith : (1 - margin k₀ (x 0) - margin k₁ (x 0)) ≠ 0)
    (add_left_cancel h1)
  have h4 : x 2 = y 2 := by
    rwa [div_left_inj' (by linarith : 1 - x 0 ≠ 0)] at h3
  funext i
  fin_cases i
  exacts [h2, (by linarith : x 1 = y 1), h4]

/-- **The triangle of the edge fills its region.** -/
theorem exists_middleWall_eq {s A : ℝ} (hA0 : 0 ≤ A) (hA1 : A < 1) (h0 : margin k₀ A ≤ s)
    (h1 : s ≤ 1 - margin k₁ A) :
    ∃ y ∈ stdSimplex ℝ (Fin 3), middleWall k₀ k₁ y = (s, A) := by
  obtain ⟨m0, m0'⟩ := margin_mem k₀ hA0 hA1.le
  obtain ⟨m1, m1'⟩ := margin_mem k₁ hA0 hA1.le
  set σ := (s - margin k₀ A) / (1 - margin k₀ A - margin k₁ A) with hσ
  have hw : 0 < 1 - margin k₀ A - margin k₁ A := by linarith
  have hσ0 : 0 ≤ σ := div_nonneg (by linarith) hw.le
  have hσ1 : σ ≤ 1 := (div_le_one hw).2 (by linarith)
  refine ⟨![A, (1 - σ) * (1 - A), σ * (1 - A)], ⟨fun i => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp <;> nlinarith
  · simp [Fin.sum_univ_three]; ring
  · have h2 : σ * (1 - A) / (1 - A) = σ := mul_div_cancel_right₀ _ (by linarith)
    simp only [middleWall, Prod.mk.injEq]
    simp only [Matrix.cons_val]
    rw [h2, hσ, div_mul_cancel₀ _ hw.ne']
    exact ⟨by ring, trivial⟩

variable {ε : ℝ} {η : ℝ → ℝ} {arg : ℝ → ℂ}

/-- A height of a half wall is at most one. -/
theorem abs_wallHeight_le_one {e A : ℝ} (hε : |ε| = 1) (he : |e| ≤ 1) (h0 : 0 ≤ A) (h1 : A ≤ 1) :
    |wallHeight ε e A| ≤ 1 := by
  obtain ⟨e1, e2⟩ := abs_le.1 he
  obtain ⟨e3, e4⟩ := abs_le.1 hε.le
  rw [wallHeight, abs_le]
  constructor <;> nlinarith

/-- The height fixes the coordinate toward the pole. -/
theorem wallHeight_injective {e : ℝ} (hε : |ε| = 1) (he : |e| < 1) :
    Function.Injective (wallHeight ε e) := fun A B h =>
  mul_left_cancel₀ (sub_ne_zero.2 fun h' => by rw [h'] at hε; linarith)
    (add_left_cancel h)

/-- A half wall lies in the double cone. -/
theorem wallPoint_mem {q : ℝ × ℝ} (hε : |ε| = 1) (hη : ∀ s, |η s| < 1) (ha : ‖arg q.1‖ = 1)
    (hq : q.2 ∈ Icc (0 : ℝ) 1) : wallPoint ε η arg q ∈ biconeSet := by
  have h := abs_wallHeight_le_one hε (hη q.1).le hq.1 hq.2
  show |(wallPoint ε η arg q).1| + ‖(wallPoint ε η arg q).2‖ ≤ 1
  rw [wallPoint]
  simp only
  rw [norm_smul, ha, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h)]
  linarith

/-- **A map to a half wall is continuous** in the double cone, also where it reaches the pole. -/
theorem continuousOn_wallPoint {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℝ}
    {g : X → ℝ} (hε : |ε| = 1) (hη : ∀ t, |η t| < 1) (hηc : Continuous η)
    (hargc : Continuous arg) (harg : ∀ t, ‖arg t‖ = 1) (hg : ContinuousOn g s)
    (hg1 : ∀ x ∈ s, g x ∈ Icc (0 : ℝ) 1)
    (hf : ∀ x ∈ s, g x ≠ 1 → ContinuousWithinAt f s x) :
    ContinuousOn (fun x => wallPoint ε η arg (f x, g x)) s := by
  intro x hx
  by_cases h1 : g x = 1
  · have hv : wallPoint ε η arg (f x, g x) = ((ε, 0) : ℝ × ℂ) := by
      simp [wallPoint, wallHeight, h1, hε]
    suffices h : ContinuousWithinAt
        (fun y => wallPoint ε η arg (f y, g y) - ((ε, 0) : ℝ × ℂ)) s x by
      refine (h.add (continuousWithinAt_const (b := ((ε, 0) : ℝ × ℂ)))).congr (fun y _ => ?_) ?_ <;>
        simp only [Pi.add_apply, sub_add_cancel]
    refine continuousWithinAt_of_norm_le (g := fun y => 4 * (1 - g y))
      (continuousWithinAt_const.mul (continuousWithinAt_const.sub (hg x hx))) (by simp [h1])
      (by simp [hv]) fun y hy => ?_
    obtain ⟨e1, e2⟩ := abs_le.1 (hη (f y)).le
    obtain ⟨e3, e4⟩ := abs_le.1 hε.le
    have hd : |wallHeight ε (η (f y)) (g y) - ε| ≤ 2 * (1 - g y) := by
      rw [show wallHeight ε (η (f y)) (g y) - ε = (η (f y) - ε) * (1 - g y) by
        rw [wallHeight]; ring, abs_mul, abs_of_nonneg (sub_nonneg.2 (hg1 y hy).2)]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩)
        (sub_nonneg.2 (hg1 y hy).2)
    have hh := abs_wallHeight_le_one hε (hη (f y)).le (hg1 y hy).1 (hg1 y hy).2
    have hd2 : 1 - |wallHeight ε (η (f y)) (g y)| ≤ 2 * (1 - g y) := by
      linarith [abs_sub_abs_le_abs_sub ε (wallHeight ε (η (f y)) (g y)),
        abs_sub_comm ε (wallHeight ε (η (f y)) (g y))]
    rw [Prod.norm_def]
    simp only [wallPoint, Prod.fst_sub, Prod.snd_sub, sub_zero, norm_smul, harg, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hh)]
    exact max_le (by linarith [sub_nonneg.2 (hg1 y hy).2]) (by linarith [sub_nonneg.2 (hg1 y hy).2])
  · have hfc := hf x hx h1
    have hh : ContinuousWithinAt (fun y => wallHeight ε (η (f y)) (g y)) s x :=
      (hηc.continuousAt.comp_continuousWithinAt hfc).add
        ((continuousWithinAt_const.sub (hηc.continuousAt.comp_continuousWithinAt hfc)).mul (hg x hx))
    exact hh.prodMk ((continuousWithinAt_const.sub hh.abs).smul
      (hargc.continuousAt.comp_continuousWithinAt hfc))

/-- The triangle of the edge is continuous off the pole. -/
theorem continuousWithinAt_middleWall {x : Fin 3 → ℝ} (hx : x 0 ≠ 1) :
    ContinuousWithinAt (fun y => (middleWall k₀ k₁ y).1) (stdSimplex ℝ (Fin 3)) x := by
  have hm : ∀ k, Continuous fun y : Fin 3 → ℝ => margin k (y 0) := fun k => by
    cases k <;> simp only [margin, cond_true, cond_false] <;> fun_prop
  refine ((hm k₀).continuousWithinAt.add (ContinuousWithinAt.mul ?_
    (continuousWithinAt_const.sub (hm k₀).continuousWithinAt |>.sub (hm k₁).continuousWithinAt)))
  exact (continuous_apply 2).continuousWithinAt.div
    (continuousWithinAt_const.sub (continuous_apply 0).continuousWithinAt) (sub_ne_zero.2 (Ne.symm hx))

end QuantumHyperbolic.BraidComplex

end
