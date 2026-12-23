/-
Two arcs of the half-plane that end at one marked point: a product of their classes with its
exponent of Muller, and a ring over which the two orders of the product are different.
-/
import Canon.Skein.Muller.QuantumBracelet
import Canon.Lemmas.Skein.EndOrder
import Canon.Lemmas.Skein.HalfPlaneArcOrder
import Canon.Lemmas.Skein.HalfPlaneArcsCommute
import Canon.Lemmas.Skein.MullerAlgebra
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Two arcs that end at one marked point, and their product

In the closed half-plane with the three marked points `(0, -10)`, `(0, -8)`, `(0, 9)` on its
boundary line, the near arc runs from `(0, -8)` to `(0, 9)` and the far arc from `(0, -10)` to
`(0, 9)`.  They meet at the marked point `(0, 9)`, where the near arc lies clockwise of the far
arc.

## Main statements

* `Skein.MullerSkein.isProduct_zero_iff`, `Skein.MullerSkein.isBraceletClass_zero_iff`: the
  empty collection of curves has the one product `1`, with the exponent `0`, and the class `1`.
* `Skein.TwoArcsClass.isProduct_near_far`: the product of the class of the near arc and the class
  of the far arc is a product of bracelet factors of the two arcs with weight `1`, with the
  exponent `-1`.
* `Skein.TwoArcsClass.mk_nearArc_mul_mk_farArc_ne`: over the ring `(ℤ/3)[i]` at `q = -1` the two
  products of the classes of the two arcs are different.
-/

open scoped Manifold ContDiff
open Set Skein HalfPlaneBand HalfPlaneCrossing EndOrder MullerSkein

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R]

/-- The empty collection of curves has exactly one product of bracelet factors, the unit, and
its exponent is `0`. -/
theorem isProduct_zero_iff (q : Rˣ) (n : ℤ) (y : MullerSkein o P R q) :
    IsQuantumBracelet.IsProduct o P R q 0 n y ↔ n = 0 ∧ y = 1 := by
  constructor
  · rintro ⟨k, C, γ, η, r, T, hl, -, rfl, rfl⟩
    rw [Finsupp.support_zero, Finset.toList_empty, List.perm_nil, List.ofFn_eq_nil_iff] at hl
    subst hl
    simp [IsQuantumBracelet.exponent]
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, by simp, fun i => i.elim0, by simp [IsQuantumBracelet.exponent],
      by simp⟩

/-- The empty collection of curves has exactly one class of Muller, the unit. -/
theorem isBraceletClass_zero_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) (v : Rˣ)
    (x : MullerSkein o P R (v ^ 2)) :
    IsBraceletClass o P R v 0 x ↔ x = 1 := by
  constructor
  · rintro ⟨-, -, -, h⟩
    rw [h 0 1 ((isProduct_zero_iff o P R (v ^ 2) 0 1).2 ⟨rfl, rfl⟩), zpow_zero, Units.val_one,
      one_smul]
  · rintro rfl
    refine ⟨hPS, ⟨by simp, by simp⟩, ⟨0, 1, (isProduct_zero_iff o P R (v ^ 2) 0 1).2 ⟨rfl, rfl⟩⟩,
      fun n y hy => ?_⟩
    obtain ⟨rfl, rfl⟩ := (isProduct_zero_iff o P R (v ^ 2) n y).1 hy
    rw [zpow_zero, Units.val_one, one_smul]

end Skein.MullerSkein

namespace Skein.TwoArcsClass

/-- The three marked points `(0, -10)`, `(0, -8)`, `(0, 9)` on the boundary line of the closed
half-plane. -/
def threeMarks : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = -10 ∨ x.val 1 = -8 ∨ x.val 1 = 9)}

/-- The three marked points contain the end points of the near arc and of the far arc. -/
theorem pt_mem_threeMarks :
    pt 0 (-8) ∈ threeMarks ∧ pt 0 9 ∈ threeMarks ∧ pt 0 (-10) ∈ threeMarks ∧
      pt 0 9 ∈ threeMarks := by
  simp [threeMarks, pt_val_zero, pt_val_one]

/-- The second coordinates of the three marked points take finitely many values. -/
theorem countable_threeMarks :
    ((fun y : EuclideanHalfSpace 2 => y.val 1) '' threeMarks).Countable := by
  refine (Set.Finite.subset (s := ({-10, -8, 9} : Set ℝ)) (Set.toFinite _) ?_).countable
  rintro _ ⟨y, hy, rfl⟩
  rcases hy.2 with h | h | h <;> simp [h]

/-- The tangle `nearArc` is the vertical band over the near arc, run from `(0, -8)`. -/
theorem isBandOver_nearArc :
    IsQuantumBracelet.IsBandOver (nearArc pt_mem_threeMarks) nearParam
      (fun t => smoothAbs (param (-8) 9 t)) (1 / 4) := by
  have h : IsTangleParam (𝓡∂ 2) threeMarks (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand nearParam (fun t => smoothAbs (param (-8) 9 t)) (1 / 4)) :=
    isTangleParam_graphRibbon (X := fun w => Real.exp (-smoothAbs w)) (H := fun w => smoothAbs w)
      (p := -8) (q := 9) (Real.contDiff_exp.comp contDiff_smoothAbs.neg) (fun _ => Real.exp_pos _)
      contDiff_smoothAbs (by norm_num) half_lt_abs_near
      ⟨pt_mem_threeMarks.1, pt_mem_threeMarks.2.1⟩
  exact ⟨by norm_num, fun _ ht _ ht' e => Or.inl (injOn_nearParam ht ht' e),
    arcTangle_bands h () (), Or.inr h⟩

/-- The tangle `farArc` is the vertical band over the far arc, run from `(0, -10)`. -/
theorem isBandOver_farArc :
    IsQuantumBracelet.IsBandOver (farArc pt_mem_threeMarks) farParam
      (fun t => -smoothAbs (param (-10) 9 t)) (1 / 4) := by
  have h : IsTangleParam (𝓡∂ 2) threeMarks (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand farParam (fun t => -smoothAbs (param (-10) 9 t)) (1 / 4)) :=
    isTangleParam_graphRibbon (X := fun w => Real.exp (smoothAbs w)) (H := fun w => -smoothAbs w)
      (p := -10) (q := 9) (Real.contDiff_exp.comp contDiff_smoothAbs) (fun _ => Real.exp_pos _)
      contDiff_smoothAbs.neg (by norm_num) half_lt_abs_far
      ⟨pt_mem_threeMarks.2.2.1, pt_mem_threeMarks.2.2.2⟩
  exact ⟨by norm_num, fun _ ht _ ht' e => Or.inl (injOn_farParam ht ht' e),
    arcTangle_bands h () (), Or.inr h⟩

/-- The exponents of the ends of the near arc and of the far arc: their one common end is the
marked point `(0, 9)`, where the near arc lies clockwise of the far arc. -/
theorem exponents_near_far (η η' : ℝ → ℝ) :
    IsQuantumBracelet.crossExponent halfPlaneOrientation threeMarks nearParam farParam = -1 ∧
      IsQuantumBracelet.crossExponent halfPlaneOrientation threeMarks farParam nearParam = 1 ∧
      IsQuantumBracelet.selfExponent halfPlaneOrientation threeMarks nearParam η = 0 ∧
      IsQuantumBracelet.selfExponent halfPlaneOrientation threeMarks farParam η' = 0 := by
  classical
  have hcw : IsQuantumBracelet.IsClockwiseAt halfPlaneOrientation (pt 0 9)
      (IsQuantumBracelet.endGerm nearParam true) (IsQuantumBracelet.endGerm farParam true) :=
    (clockwise_halfPlane_iff _ _ _).2 clockwise_nearParam_farParam
  have hncw : ¬ IsQuantumBracelet.IsClockwiseAt halfPlaneOrientation (pt 0 9)
      (IsQuantumBracelet.endGerm farParam true) (IsQuantumBracelet.endGerm nearParam true) :=
    fun h => not_clockwise_farParam_nearParam ((clockwise_halfPlane_iff _ _ _).1 h)
  have h1 : pt 0 (-8) ≠ pt 0 9 := fun h => by
    rw [pt_eq_iff] at h
    norm_num at h
  have h2 : pt 0 (-10) ≠ pt 0 9 := fun h => by
    rw [pt_eq_iff] at h
    norm_num at h
  have h3 : pt 0 (-8) ≠ pt 0 (-10) := fun h => by
    rw [pt_eq_iff] at h
    norm_num at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [IsQuantumBracelet.crossExponent, IsQuantumBracelet.endGerm,
      IsQuantumBracelet.endPairExponent, nearParam_zero, nearParam_one, farParam_zero,
      farParam_one, h1, h3, h2.symm, pt_mem_threeMarks.2.1, hcw]
  · simp [IsQuantumBracelet.crossExponent, IsQuantumBracelet.endGerm,
      IsQuantumBracelet.endPairExponent, nearParam_zero, nearParam_one, farParam_zero,
      farParam_one, h2, h1.symm, h3.symm, pt_mem_threeMarks.2.1, hcw, hncw]
  · simp [IsQuantumBracelet.selfExponent, nearParam_zero, nearParam_one, h1.symm]
  · simp [IsQuantumBracelet.selfExponent, farParam_zero, farParam_one, h2.symm]

/-- The near arc and the far arc contain the marked point `(0, 9)`: they are arcs. -/
theorem inter_threeMarks_ne_empty : nearSet ∩ threeMarks ≠ ∅ ∧ farSet ∩ threeMarks ≠ ∅ :=
  ⟨nonempty_iff_ne_empty.1
      ⟨pt 0 9, ⟨1, right_mem_Icc.2 zero_le_one, nearParam_one⟩, pt_mem_threeMarks.2.1⟩,
    nonempty_iff_ne_empty.1
      ⟨pt 0 9, ⟨1, right_mem_Icc.2 zero_le_one, farParam_one⟩, pt_mem_threeMarks.2.1⟩⟩

/-- **The product of the two arcs with the near arc above**: the product of the class of the
near arc and the class of the far arc is a product of bracelet factors of the two arcs with
weight `1`, with the exponent `-1`. -/
theorem isProduct_near_far (R : Type*) [CommRing R] (q : Rˣ) :
    IsQuantumBracelet.IsProduct halfPlaneOrientation threeMarks R q
      (Finsupp.single nearSet 1 + Finsupp.single farSet 1) (-1)
      (mk halfPlaneOrientation threeMarks R q (nearArc pt_mem_threeMarks) *
        mk halfPlaneOrientation threeMarks R q (farArc pt_mem_threeMarks)) := by
  classical
  obtain ⟨-, -, hperm, -⟩ := single_add_single nearSet_ne_farSet one_ne_zero one_ne_zero
  have e0 : (Finsupp.single farSet 1 : Set (EuclideanHalfSpace 2) →₀ ℕ) nearSet = 0 :=
    Finsupp.single_eq_of_ne nearSet_ne_farSet
  have e1 : (Finsupp.single nearSet 1 : Set (EuclideanHalfSpace 2) →₀ ℕ) farSet = 0 :=
    Finsupp.single_eq_of_ne nearSet_ne_farSet.symm
  obtain ⟨hc, -, hs, hs'⟩ := exponents_near_far (fun t => smoothAbs (param (-8) 9 t))
    (fun t => -smoothAbs (param (-10) 9 t))
  refine ⟨2, ![nearSet, farSet], ![nearParam, farParam],
    ![fun t => smoothAbs (param (-8) 9 t), fun t => -smoothAbs (param (-10) 9 t)],
    ![1 / 4, 1 / 4], ![nearArc pt_mem_threeMarks, farArc pt_mem_threeMarks], hperm,
    fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨rfl, isBandOver_nearArc⟩
    · exact ⟨rfl, isBandOver_farArc⟩
  · have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    simp [IsQuantumBracelet.exponent, Fin.sum_univ_two, h0, h1, e0, e1, hc, hs, hs']
  · simp [List.ofFn_succ, e0, e1, inter_threeMarks_ne_empty.1, inter_threeMarks_ne_empty.2]

/-- The unit `i` of the ring `(ℤ/3)[i]`, in which `i ^ 2 = -1` and `3 = 0`. -/
def gaussUnit : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩

/-- The square of the unit `i` of `(ℤ/3)[i]` is `-1`. -/
theorem val_gaussUnit_sq :
    ((gaussUnit ^ 2 : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ) :
      QuadraticAlgebra (ZMod 3) (-1) 0) = -1 := by
  decide

/-- **The two products of the two arcs are different** over the ring `(ℤ/3)[i]` at the parameter
`q = i ^ 2 = -1`: the class of the near arc times the class of the far arc is not the class of
the far arc times the class of the near arc. -/
theorem mk_nearArc_mul_mk_farArc_ne :
    mk halfPlaneOrientation threeMarks (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)
        (nearArc pt_mem_threeMarks) *
      mk halfPlaneOrientation threeMarks (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)
        (farArc pt_mem_threeMarks) ≠
    mk halfPlaneOrientation threeMarks (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)
        (farArc pt_mem_threeMarks) *
      mk halfPlaneOrientation threeMarks (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)
        (nearArc pt_mem_threeMarks) := by
  have hne := mk_stack_nearArc_farArc_ne pt_mem_threeMarks countable_threeMarks
    (fun _ hy => hy.1) halfPlaneOrientation (R := QuadraticAlgebra (ZMod 3) (-1) 0)
    (q := gaussUnit ^ 2) val_gaussUnit_sq (by decide)
  rwa [← mk_mul_mk, ← mk_mul_mk] at hne

end Skein.TwoArcsClass
