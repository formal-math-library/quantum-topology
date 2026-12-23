/-
The argument of a determinant, followed along the segment from the identity matrix.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UnitInterval

/-!
# The argument of a determinant

The determinant of a complex matrix has an argument if it is not zero.  Along the segment from the
identity matrix it can be followed continuously, as long as no eigenvalue is negative, and at the
end it is the sum of the arguments of the eigenvalues.  This number is still good when the matrix
has a kernel.

## Main definitions

* `ComparisonTheorems.Walker.phase`: the sum of the arguments of the eigenvalues.
* `ComparisonTheorems.Walker.IsContinued`: the matrices for which it depends continuously on the matrix.

## Main results

* `ComparisonTheorems.Walker.IsContinued.unitDirection_det`
* `ComparisonTheorems.Walker.continuous_phase`
-/

open Complex Set Matrix
open scoped ComplexConjugate ComplexOrder Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The argument of the determinant of `T`, followed along the segment from `1` to `T`: the sum of
the arguments of the eigenvalues of `T`.  An eigenvalue zero does not count. -/
def phase (T : Matrix n n ℂ) : ℝ := (T.charpoly.roots.map arg).sum

/-- The determinant along the segment from `1` to `T`. -/
lemma det_segment (T : Matrix n n ℂ) (r : ℂ) :
    ((1 - r) • (1 : Matrix n n ℂ) + r • T).det =
      (T.charpoly.roots.map fun h => 1 - r + r * h).prod := by
  have hs : T.charpoly.Splits := IsAlgClosed.splits _
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hc : Multiset.card T.charpoly.roots = Fintype.card n := by
    rw [← hs.natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  have h1 : (1 - r) • (1 : Matrix n n ℂ) + r • T =
      (-r) • (scalar n (-(1 - r) / r) - T) := by
    rw [scalar_apply, ← smul_one_eq_diagonal, smul_sub, smul_smul, neg_smul, sub_neg_eq_add]
    congr 2
    field_simp
  rw [h1, det_smul, ← eval_charpoly, hs.eval_eq_prod_roots_of_monic (charpoly_monic T), ← hc,
    ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun h _ => ?_
  field_simp
  ring

/-- A positive semidefinite matrix has the phase zero. -/
lemma phase_eq_zero {T : Matrix n n ℂ} (hT : T.PosSemidef) : phase T = 0 := by
  rw [phase, hT.isHermitian.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  exact arg_ofReal_of_nonneg (hT.eigenvalues_nonneg i)

/-- The complex number of absolute value one in the direction of `z`. -/
def unitDirection (z : ℂ) : Circle := Circle.exp z.arg

/-- The direction of a complex number is the exponential of its argument. -/
lemma coe_unitDirection (z : ℂ) : (unitDirection z : ℂ) = exp (arg z * I) := rfl

/-- The direction of `z` is `u` if `z` is a positive multiple of `u`. -/
lemma unitDirection_eq_iff {z : ℂ} (hz : z ≠ 0) (u : Circle) :
    unitDirection z = u ↔ ∃ r : ℝ, 0 < r ∧ z = r * u := by
  constructor
  · rintro rfl
    exact ⟨‖z‖, norm_pos_iff.2 hz, by rw [coe_unitDirection, norm_mul_exp_arg_mul_I]⟩
  · rintro ⟨r, hr, rfl⟩
    rw [unitDirection, arg_real_mul _ hr, Circle.exp_arg]

/-- The direction of a product. -/
lemma unitDirection_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    unitDirection (z * w) = unitDirection z * unitDirection w := by
  obtain ⟨r, hr, h1⟩ := (unitDirection_eq_iff hz _).1 rfl
  obtain ⟨t, ht, h2⟩ := (unitDirection_eq_iff hw _).1 rfl
  refine (unitDirection_eq_iff (mul_ne_zero hz hw) _).2 ⟨r * t, by positivity, ?_⟩
  rw [Circle.coe_mul, ofReal_mul]
  nth_rewrite 1 [h1, h2]
  ring

/-- The direction of the complex conjugate. -/
lemma unitDirection_conj {z : ℂ} (hz : z ≠ 0) : unitDirection (conj z) = (unitDirection z)⁻¹ := by
  obtain ⟨r, hr, h1⟩ := (unitDirection_eq_iff hz _).1 rfl
  refine (unitDirection_eq_iff (by simpa using hz) _).2 ⟨r, hr, ?_⟩
  nth_rewrite 1 [h1]
  rw [map_mul, conj_ofReal, Circle.coe_inv_eq_conj]

/-- The direction is continuous away from zero. -/
lemma continuous_unitDirection {S : Type*} [TopologicalSpace S] {f : S → ℂ} (hf : Continuous f)
    (h : ∀ s, f s ≠ 0) : Continuous fun s => unitDirection (f s) := by
  have h1 (s : S) : (‖f s‖ : ℂ) ≠ 0 := by simpa using h s
  refine (Continuous.subtype_mk (p := fun z => z ∈ Submonoid.unitSphere ℂ)
    (hf.div (by fun_prop) h1) fun s => ?_).congr fun s => Circle.ext ?_
  · exact mem_sphere_zero_iff_norm.2 (by simp [h s])
  · rw [coe_unitDirection]
    exact (div_eq_iff (h1 s)).2 (by rw [mul_comm, norm_mul_exp_arg_mul_I])

/-- The direction of a product of many numbers. -/
lemma unitDirection_prod (s : Multiset ℂ) (h : ∀ z ∈ s, z ≠ 0) :
    unitDirection s.prod = Circle.exp (s.map arg).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [unitDirection]
  | cons z s ih =>
    have h1 : ∀ w ∈ s, w ≠ 0 := fun w hw => h w (Multiset.mem_cons_of_mem hw)
    rw [Multiset.prod_cons, unitDirection_mul (h z (Multiset.mem_cons_self z s)), ih h1,
      Multiset.map_cons, Multiset.sum_cons, Circle.exp_add, unitDirection]
    exact Multiset.prod_ne_zero fun h0 => h1 0 h0 rfl

/-- For a projection `P` the determinant of `1 + c P` is positive, when `c` is. -/
lemma det_one_add_smul_pos {P : Matrix n n ℂ} (hP : P * P = P) {c : ℝ} (hc : 0 ≤ c) :
    ((1 : Matrix n n ℂ) + (c : ℂ) • P).det ≠ 0 ∧
      unitDirection ((1 : Matrix n n ℂ) + (c : ℂ) • P).det = 1 := by
  have h1 : (1 : Matrix n n ℂ) + (c : ℂ) • P = (1 - (c : ℂ)) • 1 + (c : ℂ) • (1 + P) := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  have h2 : ∀ h ∈ (1 + P).charpoly.roots,
      (1 - c + c * h : ℂ) = 1 ∨ (1 - c + c * h : ℂ) = 1 + c := by
    intro h hh
    have h3 := Polynomial.isRoot_of_mem_roots hh
    rw [Polynomial.IsRoot.def, eval_charpoly] at h3
    obtain ⟨v, hv, h4⟩ := exists_mulVec_eq_zero_iff.2 h3
    have h5 : P *ᵥ v = (h - 1) • v := by
      rw [sub_mulVec, add_mulVec, one_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec,
        one_mulVec] at h4
      rw [sub_smul, one_smul]
      linear_combination (exp := 1) -h4
    have h6 : ((h - 1) * (h - 1) - (h - 1)) • v = 0 := by
      rw [sub_smul, mul_smul, ← h5, ← mulVec_smul, ← h5, mulVec_mulVec, hP, sub_self]
    have h7 : (h - 1) * (h - 2) = 0 := by
      linear_combination (smul_eq_zero.1 h6).resolve_right hv
    rcases mul_eq_zero.1 h7 with h8 | h8
    · left; linear_combination c * h8
    · right; linear_combination c * h8
  have h3 : (0 : ℝ) ≤ 1 + c := by linarith
  have h4 : ∀ z ∈ (1 + P).charpoly.roots.map fun h => (1 - c + c * h : ℂ), z ≠ 0 := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.1 hx
    rcases h2 h hh with h4 | h4 <;> rw [h4]
    · exact one_ne_zero
    · exact_mod_cast (by linarith : (0 : ℝ) < 1 + c).ne'
  rw [h1, det_segment]
  refine ⟨Multiset.prod_ne_zero fun h0 => h4 0 h0 rfl, ?_⟩
  rw [unitDirection_prod _ h4, Multiset.map_map, Multiset.sum_eq_zero, Circle.exp_zero]
  intro x hx
  obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.1 hx
  rcases h2 h hh with h4 | h4 <;> rw [Function.comp_apply, h4]
  · exact arg_one
  · exact_mod_cast arg_ofReal_of_nonneg h3

/-- The matrix `T` has no negative eigenvalue, the projection `P` has the kernel of `T` as its
image, and zero is not a multiple eigenvalue beyond this kernel. -/
structure IsContinued (T P : Matrix n n ℂ) : Prop where
  /-- The image of the projection is in the kernel. -/
  mul_eq_zero : T * P = 0
  /-- The matrix `P` is a projection. -/
  mul_self : P * P = P
  /-- There are no negative eigenvalues. -/
  det_ne_zero : ∀ r ∈ Ico (0 : ℝ) 1, ((1 - (r : ℂ)) • (1 : Matrix n n ℂ) + (r : ℂ) • T).det ≠ 0
  /-- The kernel is not larger than the image of the projection. -/
  det_add_ne_zero : (T + P).det ≠ 0

namespace IsContinued

variable {T P : Matrix n n ℂ} (hT : IsContinued T P)
include hT

/-- The eigenvalues are zero or have a continuous argument. -/
lemma eq_zero_or_mem_slitPlane {h : ℂ} (hh : h ∈ T.charpoly.roots) : h = 0 ∨ h ∈ slitPlane := by
  by_contra! h0
  obtain ⟨h1, h2⟩ := h0
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h2
  have h3 : h = (h.re : ℂ) := Complex.ext (by simp) (by simp [h2.2])
  have h4 : h.re < 0 := lt_of_le_of_ne h2.1 fun h5 => h1 (by rw [h3, h5, ofReal_zero])
  refine hT.det_ne_zero (1 / (1 - h.re)) ⟨div_nonneg zero_le_one (by linarith), ?_⟩ ?_
  · rw [div_lt_one] <;> linarith
  · rw [det_segment]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨h, hh, ?_⟩)
    rw [h3]
    have h5 : (1 - (h.re : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 - h.re).ne'
    push_cast
    rw [ofReal_re]
    field_simp
    ring

/-- The sum of the arguments of the eigenvalues of `(1 - r) + r T` depends continuously on `r`. -/
lemma continuous_segment :
    Continuous fun r : unitInterval =>
      (T.charpoly.roots.map fun h => arg (1 - (r : ℝ) + (r : ℝ) * h)).sum := by
  refine continuous_multiset_sum _ fun h hh => ?_
  rcases hT.eq_zero_or_mem_slitPlane hh with rfl | h1
  · refine continuous_const.congr (f := fun _ => (0 : ℝ)) fun r => ?_
    rw [mul_zero, add_zero, eq_comm]
    exact_mod_cast arg_ofReal_of_nonneg (sub_nonneg.2 r.2.2)
  · refine continuous_iff_continuousAt.2 fun r => ContinuousAt.comp (g := arg) ?_ (by fun_prop)
    have h2 := starConvex_one_slitPlane h1 (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _)
    refine continuousAt_arg ?_
    simpa only [real_smul, mul_one, ofReal_sub, ofReal_one] using h2

/-- The determinant of `(1 - r) + r (T + P)` for `r < 1`. -/
lemma unitDirection_segment_of_lt {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ((1 - (r : ℂ)) • (1 : Matrix n n ℂ) + (r : ℂ) • (T + P)).det ≠ 0 ∧
      unitDirection ((1 - (r : ℂ)) • (1 : Matrix n n ℂ) + (r : ℂ) • (T + P)).det =
        Circle.exp (T.charpoly.roots.map fun h => arg (1 - (r : ℂ) + r * h)).sum := by
  have h1 : (1 - (r : ℂ)) • (1 : Matrix n n ℂ) + (r : ℂ) • (T + P) =
      ((1 - (r : ℂ)) • 1 + (r : ℂ) • T) * (1 + ((r / (1 - r) : ℝ) : ℂ) • P) := by
    have h2 : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.2 hr.2).ne'
    have h3 : (1 - (r : ℂ)) * ((r / (1 - r) : ℝ) : ℂ) = r := by
      push_cast
      field_simp
    rw [mul_add, mul_one, add_mul, smul_mul_smul_comm, smul_mul_smul_comm, hT.mul_eq_zero,
      smul_zero, add_zero, one_mul, h3, smul_add, add_assoc]
  have h4 := hT.det_ne_zero r hr
  have h5 := det_one_add_smul_pos hT.mul_self (div_nonneg hr.1 (sub_nonneg.2 hr.2.le))
  rw [h1, det_mul]
  refine ⟨mul_ne_zero h4 h5.1, ?_⟩
  rw [unitDirection_mul h4 h5.1, h5.2, mul_one, det_segment, unitDirection_prod, Multiset.map_map]
  · rfl
  · intro z hz h0
    rw [det_segment, Multiset.prod_eq_zero (h0 ▸ hz)] at h4
    exact h4 rfl

/-- The determinant does not vanish on the segment from `1` to `T + P`. -/
lemma segment_ne_zero (r : unitInterval) :
    ((1 - ((r : ℝ) : ℂ)) • (1 : Matrix n n ℂ) + ((r : ℝ) : ℂ) • (T + P)).det ≠ 0 := by
  rcases r.2.2.lt_or_eq with hr | hr
  · exact (hT.unitDirection_segment_of_lt ⟨r.2.1, hr⟩).1
  · simpa [hr] using hT.det_add_ne_zero

/-- The direction of the determinant on the segment from `1` to `T + P`. -/
lemma unitDirection_segment (r : unitInterval) :
    unitDirection ((1 - ((r : ℝ) : ℂ)) • (1 : Matrix n n ℂ) + ((r : ℝ) : ℂ) • (T + P)).det =
      Circle.exp (T.charpoly.roots.map fun h => arg (1 - ((r : ℝ) : ℂ) + (r : ℝ) * h)).sum := by
  have h1 : Continuous fun r : unitInterval =>
      unitDirection ((1 - ((r : ℝ) : ℂ)) • (1 : Matrix n n ℂ) + ((r : ℝ) : ℂ) • (T + P)).det :=
    continuous_unitDirection (by fun_prop) hT.segment_ne_zero
  have h2 := Circle.exp.continuous.comp hT.continuous_segment
  have h3 : Dense (Iio (1 : unitInterval)) := by
    rw [dense_iff_closure_eq, closure_Iio' ⟨0, zero_lt_one⟩]
    exact eq_univ_of_forall fun r => unitInterval.le_one'
  exact congrFun (h1.ext_on h3 h2 fun r hr => (hT.unitDirection_segment_of_lt ⟨r.2.1, hr⟩).2) r

/-- The phase is an argument of the determinant. -/
lemma unitDirection_det : unitDirection (T + P).det = Circle.exp (phase T) := by
  have h := hT.unitDirection_segment 1
  simpa [phase] using h

end IsContinued

/-- The phase depends continuously on the matrix, as long as the kernel does and no eigenvalue is
negative. -/
theorem continuous_phase {S : Type*} [TopologicalSpace S] {T P : S → Matrix n n ℂ}
    (hT : Continuous T) (hP : Continuous P) (h : ∀ s, IsContinued (T s) (P s)) :
    Continuous fun s => phase (T s) := by
  let f : C(unitInterval × S, Circle) :=
    ⟨fun x => unitDirection ((1 - ((x.1 : ℝ) : ℂ)) • (1 : Matrix n n ℂ) +
      ((x.1 : ℝ) : ℂ) • (T x.2 + P x.2)).det,
      continuous_unitDirection (by fun_prop) fun x => (h x.2).segment_ne_zero x.1⟩
  have h1 := isLocalHomeomorph_circleExp.continuous_lift (T2Space.isSeparatedMap _) f
    (g := fun x => ((T x.2).charpoly.roots.map fun h =>
      arg (1 - ((x.1 : ℝ) : ℂ) + (x.1 : ℝ) * h)).sum)
    (funext fun x => ((h x.2).unitDirection_segment x.1).symm) (by simpa using continuous_const)
    fun s => (h s).continuous_segment
  have h2 := h1.comp (Continuous.prodMk_right (1 : unitInterval))
  simpa [phase, Function.comp_def] using h2

end ComparisonTheorems.Walker
