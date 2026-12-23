/-
Zeros of a conjugation-invariant equation on tuples of `SU(2)` near a clean zero.
-/
import Canon.Lemmas.SU2Rep.GaugeSlice
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isolation of clean zeros

Let `E t x = 0` be an equation for a tuple `x` of matrices of `SU(2)`, with a parameter `t`, whose
solutions are permuted by conjugation.  A solution `x₀` at the time `t₀` is *clean* when the only
directions in which the equation stays solved to first order are those of conjugation.  Then every
solution `(t, x)` near `(t₀, x₀)` is conjugate to one that is fixed by the stabiliser of `x₀`.  So
near a clean abelian solution there are only abelian ones, and near a clean central solution only
central ones.

The tuples of an orbit that are closest to `x₀` form a slice; by cleanness the equation has at most
one solution in it at each time, and the stabiliser of `x₀` maps the slice to itself.

## Main results

* `ComparisonTheorems.Walker.eventually_fixed_of_clean`
-/

open Matrix Topology Filter SU2Rep
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {ι : Type*}

/-- The tuple whose members are those of `x` conjugated by `k`. -/
def conjAll (k : specialUnitaryGroup (Fin 2) ℂ) (x : ι → specialUnitaryGroup (Fin 2) ℂ) :
    ι → specialUnitaryGroup (Fin 2) ℂ :=
  fun i => k * x i * k⁻¹

/-- The members of a conjugated tuple. -/
theorem conjAll_apply (k : specialUnitaryGroup (Fin 2) ℂ)
    (x : ι → specialUnitaryGroup (Fin 2) ℂ) (i : ι) : conjAll k x i = k * x i * k⁻¹ := rfl

/-- Conjugation by `1` changes nothing. -/
theorem conjAll_one (x : ι → specialUnitaryGroup (Fin 2) ℂ) : conjAll 1 x = x := by
  funext i
  simp [conjAll]

/-- Conjugation by a product is conjugation by its factors, one after the other. -/
theorem conjAll_mul (k l : specialUnitaryGroup (Fin 2) ℂ)
    (x : ι → specialUnitaryGroup (Fin 2) ℂ) : conjAll (k * l) x = conjAll k (conjAll l x) := by
  funext i
  simp [conjAll, mul_assoc]

/-- The velocity of conjugation at the tuple `x` in the direction of the matrix `X` of `su(2)` with
coordinates `ξ`: the coordinates of the matrices `X - x i * X * (x i)⁻¹`. -/
def orbitVector (x : ι → specialUnitaryGroup (Fin 2) ℂ) (ξ : Fin 3 → ℝ) : ι × Fin 3 → ℝ :=
  fun p => su2CoordLin p.2 (su2Mat (ξ 0) (ξ 1) (ξ 2) -
    (x p.1).1 * su2Mat (ξ 0) (ξ 1) (ξ 2) * (x p.1)⁻¹.1)

/-! ### Closeness of tuples -/

/-- A number that measures how close the tuple `x` is to `x₀`, at most `2 * |ι|`. -/
def closeness [Fintype ι] (x₀ x : ι → specialUnitaryGroup (Fin 2) ℂ) : ℝ :=
  ∑ i, ((x i * (x₀ i)⁻¹).1.trace).re

/-- The trace of a matrix of `SU(2)` is at most `2`. -/
theorem re_trace_le_two (A : specialUnitaryGroup (Fin 2) ℂ) : (A.1.trace).re ≤ 2 := by
  rw [re_trace_su2]
  have h := abs_le_of_sq_le_sq (a := (A.1 0 0).re) (b := 1) (by simpa using re_sq_le_one A)
    zero_le_one
  linarith [(abs_le.1 h).2]

/-- Only the identity of `SU(2)` has trace `2`. -/
theorem eq_one_of_re_trace_eq_two {A : specialUnitaryGroup (Fin 2) ℂ} (h : (A.1.trace).re = 2) :
    A = 1 := by
  rw [re_trace_su2] at h
  have h1 : (A.1 0 0).re = 1 := by linarith
  obtain ⟨-, -, h2⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  have h3 : Complex.normSq (A.1 0 0) + Complex.normSq (A.1 0 1) = 1 := by exact_mod_cast h2
  rw [Complex.normSq_apply, Complex.normSq_apply, h1] at h3
  have h4 : (A.1 0 0).im = 0 := by nlinarith [sq_nonneg (A.1 0 1).re, sq_nonneg (A.1 0 1).im]
  have h5 : (A.1 0 1).re = 0 := by nlinarith [sq_nonneg (A.1 0 0).im, sq_nonneg (A.1 0 1).im]
  have h6 : (A.1 0 1).im = 0 := by nlinarith [sq_nonneg (A.1 0 0).im, sq_nonneg (A.1 0 1).re]
  refine su2_ext ?_ ?_
  · simpa using Complex.ext h1 h4
  · simpa using Complex.ext h5 h6

variable [Fintype ι]

/-- The closeness to `x₀` is continuous. -/
theorem continuous_closeness (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) :
    Continuous (closeness x₀) := by
  refine continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (Continuous.matrix_trace ?_)
  exact continuous_subtype_val.comp ((continuous_apply i).mul continuous_const)

/-- The tuple `x₀` has the greatest closeness. -/
theorem closeness_self (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) :
    closeness x₀ x₀ = 2 * Fintype.card ι := by
  simp [closeness, mul_comm]

/-- Only `x₀` has the greatest closeness. -/
theorem closeness_lt {x₀ x : ι → specialUnitaryGroup (Fin 2) ℂ} (h : x ≠ x₀) :
    closeness x₀ x < 2 * Fintype.card ι := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h2 : (2 * Fintype.card ι : ℝ) = ∑ _i : ι, (2 : ℝ) := by simp [mul_comm]
  rw [h2]
  refine Finset.sum_lt_sum (fun j _ => re_trace_le_two _) ⟨i, Finset.mem_univ i, ?_⟩
  refine lt_of_le_of_ne (re_trace_le_two _) fun he => hi ?_
  exact mul_inv_eq_one.1 (eq_one_of_re_trace_eq_two he)

/-- Tuples that are close enough to `x₀` lie in a given neighbourhood. -/
theorem exists_closeness {x₀ : ι → specialUnitaryGroup (Fin 2) ℂ}
    {W : Set (ι → specialUnitaryGroup (Fin 2) ℂ)} (hW : W ∈ 𝓝 x₀) :
    ∃ c < (2 * Fintype.card ι : ℝ), ∀ x, c < closeness x₀ x → x ∈ W := by
  have := compactSpace_su2
  by_cases hne : (interior W)ᶜ.Nonempty
  · obtain ⟨x₁, hx₁, hmax⟩ := (isOpen_interior (s := W)).isClosed_compl.isCompact.exists_isMaxOn hne
      (continuous_closeness x₀).continuousOn
    refine ⟨closeness x₀ x₁, closeness_lt fun h => hx₁ (h ▸ mem_interior_iff_mem_nhds.2 hW),
      fun x hx => by_contra fun hxW => ?_⟩
    exact absurd (hmax (show x ∈ (interior W)ᶜ from fun h => hxW (interior_subset h))) (not_le.2 hx)
  · refine ⟨2 * Fintype.card ι - 1, by linarith, fun x _ => ?_⟩
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    exact interior_subset (hne ▸ Set.mem_univ x)

/-- Every orbit of conjugation has a point closest to `x₀`. -/
theorem exists_closest (x₀ x : ι → specialUnitaryGroup (Fin 2) ℂ) :
    ∃ k, ∀ l, closeness x₀ (conjAll l x) ≤ closeness x₀ (conjAll k x) := by
  have := compactSpace_su2
  have hc : Continuous fun k : specialUnitaryGroup (Fin 2) ℂ => closeness x₀ (conjAll k x) := by
    refine (continuous_closeness x₀).comp (continuous_pi fun i => ?_)
    exact (continuous_id.mul continuous_const).mul continuous_inv_su2
  obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMaxOn ⟨1, Set.mem_univ _⟩ hc.continuousOn
  exact ⟨k, fun l => hk (Set.mem_univ l)⟩

/-- The stabiliser of `x₀` does not change the closeness to `x₀`. -/
theorem closeness_conjAll {x₀ : ι → specialUnitaryGroup (Fin 2) ℂ}
    {s : specialUnitaryGroup (Fin 2) ℂ} (hs : conjAll s x₀ = x₀)
    (x : ι → specialUnitaryGroup (Fin 2) ℂ) : closeness x₀ (conjAll s x) = closeness x₀ x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : s * x i * s⁻¹ * (x₀ i)⁻¹ = s * (x i * (x₀ i)⁻¹) * s⁻¹ := by
    have h1 : s * x₀ i * s⁻¹ = x₀ i := congrFun hs i
    conv_lhs => rw [← h1]
    group
  rw [conjAll_apply, h, trace_conj]

/-! ### The slice -/

/-- The derivative of the closeness to `x₀` along conjugation by the curve through `1` in the
direction of `ξ`, as a function of the matrices of the tuple. -/
def sliceForm (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) (ξ : Fin 3 → ℝ)
    (y : ι → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i, (((su2Mat (ξ 0) (ξ 1) (ξ 2) * y i - y i * su2Mat (ξ 0) (ξ 1) (ξ 2)) *
    (x₀ i)⁻¹.1).trace).re

/-- The derivative of the closeness to `x₀` along conjugation. -/
theorem hasDerivAt_closeness (x₀ y : ι → specialUnitaryGroup (Fin 2) ℂ) (ξ : Fin 3 → ℝ) :
    HasDerivAt (fun t => closeness x₀ (conjAll (su2Curve ξ t) y))
      (sliceForm x₀ ξ fun i => (y i).1) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hconst : ∀ (A : specialUnitaryGroup (Fin 2) ℂ) (p q : Fin 2),
      HasDerivAt (fun _ : ℝ => A.1 p q) ((0 : Matrix (Fin 2) (Fin 2) ℂ) p q) 0 := fun A p q => by
    simpa using hasDerivAt_const (0 : ℝ) (A.1 p q)
  have h1 := hasDerivAt_mul_apply (g := su2Curve ξ) (h := fun _ => y i) (hasDerivAt_su2Curve ξ)
    (hconst (y i))
  have h2 := hasDerivAt_mul_apply (g := fun t => su2Curve ξ t * y i)
    (h := fun t => (su2Curve ξ t)⁻¹) h1 (hasDerivAt_inv_apply (hasDerivAt_su2Curve ξ))
  have h3 := hasDerivAt_mul_apply (g := fun t => su2Curve ξ t * y i * (su2Curve ξ t)⁻¹)
    (h := fun _ => (x₀ i)⁻¹) h2 (hconst (x₀ i)⁻¹)
  have h4 : HasDerivAt
      (fun t => ((su2Curve ξ t * y i * (su2Curve ξ t)⁻¹ * (x₀ i)⁻¹).1).trace) _ 0 :=
    (h3 0 0).add (h3 1 1) |>.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [Matrix.trace, Fin.sum_univ_two])
  have h5 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4)
  refine h5.congr_deriv ?_
  have hs : star (su2Mat (ξ 0) (ξ 1) (ξ 2)) = -su2Mat (ξ 0) (ξ 1) (ξ 2) :=
    (su2Mat_mem (ξ 0) (ξ 1) (ξ 2)).1
  have he : ((su2Mat (ξ 0) (ξ 1) (ξ 2) * y i - y i * su2Mat (ξ 0) (ξ 1) (ξ 2)) *
    (x₀ i)⁻¹.1) = ((su2Mat (ξ 0) (ξ 1) (ξ 2) * (y i).1 + (su2Curve ξ 0).1 * 0) *
      ((su2Curve ξ 0)⁻¹).1 + (su2Curve ξ 0 * y i).1 * star (su2Mat (ξ 0) (ξ 1) (ξ 2))) *
        (x₀ i)⁻¹.1 + (su2Curve ξ 0 * y i * (su2Curve ξ 0)⁻¹).1 * 0 := by
    rw [hs, su2Curve_zero]
    simp [sub_eq_add_neg]
  rw [he, Matrix.trace_fin_two]
  rfl

/-- The tuples of an orbit that are closest to `x₀` lie in the slice, where `sliceForm` vanishes. -/
theorem sliceForm_eq_zero {x₀ y : ι → specialUnitaryGroup (Fin 2) ℂ}
    (hy : ∀ l, closeness x₀ (conjAll l y) ≤ closeness x₀ y) (ξ : Fin 3 → ℝ) :
    sliceForm x₀ ξ (fun i => (y i).1) = 0 := by
  refine IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall fun t => ?_)
    (hasDerivAt_closeness x₀ y ξ)
  rw [su2Curve_zero, conjAll_one]
  exact hy _

/-- `sliceForm` is linear in the direction of conjugation. -/
theorem sliceForm_eq_sum (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) (ξ : Fin 3 → ℝ)
    (y : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    sliceForm x₀ ξ y = ∑ e, ξ e * sliceForm x₀ (Pi.single e 1) y := by
  have hX : su2Mat (ξ 0) (ξ 1) (ξ 2) = ∑ e, ξ e • su2Mat ((Pi.single e 1 : Fin 3 → ℝ) 0)
      ((Pi.single e 1 : Fin 3 → ℝ) 1) ((Pi.single e 1 : Fin 3 → ℝ) 2) := by
    ext p q
    fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_three, su2Mat]
  simp only [sliceForm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hX, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc, Matrix.trace_smul]
  simp

/-- The functions that cut out the slice, on the tuples with parameter `z` around `x₀`. -/
def sliceMap (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) (z : ι × Fin 3 → ℝ) (e : Fin 3) : ℝ :=
  sliceForm x₀ (Pi.single e 1) fun i => (genFamily x₀ z i).1

/-- `sliceForm` as a linear form in the entries of the tuple. -/
def sliceLin (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) (ξ : Fin 3 → ℝ) :
    (ι → Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] ℝ where
  toFun y := sliceForm x₀ ξ fun i => Matrix.of (y i)
  map_add' y w := by
    simp only [sliceForm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.add_re, ← Matrix.trace_add, ← add_mul, show Matrix.of ((y + w) i) =
      Matrix.of (y i) + Matrix.of (w i) from rfl, mul_add, add_mul]
    congr 4
    abel
  map_smul' c y := by
    simp only [sliceForm, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Matrix.of ((c • y) i) = c • Matrix.of (y i) from rfl, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, smul_mul_assoc, Matrix.trace_smul]
    simp

/-- The entries of the tuple with parameter `z` around `x₀`. -/
def entryFamily (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) (z : ι × Fin 3 → ℝ) :
    ι → Fin 2 → Fin 2 → ℂ :=
  fun i p q => (genFamily x₀ z i).1 p q

/-- The entries depend smoothly on the parameter. -/
theorem contDiff_entryFamily (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) :
    ContDiff ℝ ∞ (entryFamily x₀) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun p => contDiff_pi.2 fun q => ?_
  simpa [wordFamily_of, genFamily, entryFamily] using contDiff_wordFamily x₀ (FreeGroup.of i) p q

omit [Fintype ι] in
/-- The derivative of the entries at the parameter `0`. -/
theorem hasDerivAt_entryFamily (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) (z : ι × Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => entryFamily x₀ (t • z))
      (fun i p q => (su2Family ι z i * (x₀ i).1) p q) 0 := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun p => hasDerivAt_pi.2 fun q => ?_
  have h := hasDerivAt_wordFamily_smul (FreeGroup.lift x₀) z (FreeGroup.of i) p q
  simpa [wordFamily_of, genFamily, entryFamily, freeCocycle_of] using h

/-- The functions that cut out the slice are smooth. -/
theorem contDiff_sliceMap (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) :
    ContDiff ℝ ∞ (sliceMap x₀) :=
  contDiff_pi.2 fun e => (sliceLin x₀ (Pi.single e 1)).toContinuousLinearMap.contDiff.comp
    (contDiff_entryFamily x₀)

/-- The derivative at `x₀` of the functions that cut out the slice. -/
theorem fderiv_sliceMap (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) (z : ι × Fin 3 → ℝ) (e : Fin 3) :
    fderiv ℝ (sliceMap x₀) 0 z e =
      sliceForm x₀ (Pi.single e 1) fun i => su2Family ι z i * (x₀ i).1 := by
  have h1 : HasDerivAt (fun t : ℝ => sliceMap x₀ (t • z)) (fderiv ℝ (sliceMap x₀) 0 z) 0 := by
    have h := ((contDiff_sliceMap x₀).differentiable (by simp) ((0 : ℝ) • z)).hasFDerivAt
    have h2 := h.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const z)
    simpa [Function.comp_def] using h2
  have h2 : HasDerivAt (fun t : ℝ => sliceMap x₀ (t • z) e)
      (sliceForm x₀ (Pi.single e 1) fun i => su2Family ι z i * (x₀ i).1) 0 :=
    (sliceLin x₀ (Pi.single e 1)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_entryFamily x₀ z)
  exact (hasDerivAt_pi.1 h1 e).unique h2

omit [Fintype ι] in
/-- The matrices with the coordinates `orbitVector x₀ ξ`. -/
theorem su2Family_orbitVector (x₀ : ι → specialUnitaryGroup (Fin 2) ℂ) (ξ : Fin 3 → ℝ) (i : ι) :
    su2Family ι (orbitVector x₀ ξ) i = su2Mat (ξ 0) (ξ 1) (ξ 2) -
      (x₀ i).1 * su2Mat (ξ 0) (ξ 1) (ξ 2) * (x₀ i)⁻¹.1 :=
  su2Mat_su2CoordLin (su2.sub_mem (su2Mat_mem _ _ _) (conj_mem_su2 _ (su2Mat_mem _ _ _)))

/-- The trace form of `su(2)` is negative definite. -/
theorem re_trace_su2Mat_mul_self (a b c : ℝ) :
    ((su2Mat a b c * su2Mat a b c).trace).re = -2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  simp [Matrix.trace_fin_two, su2Mat]
  ring

/-- The slice is transverse to the orbit. -/
theorem orbitVector_eq_zero {x₀ : ι → specialUnitaryGroup (Fin 2) ℂ} {ξ : Fin 3 → ℝ}
    (h : fderiv ℝ (sliceMap x₀) 0 (orbitVector x₀ ξ) = 0) : orbitVector x₀ ξ = 0 := by
  have h0 : sliceForm x₀ ξ (fun i => su2Family ι (orbitVector x₀ ξ) i * (x₀ i).1) = 0 := by
    rw [sliceForm_eq_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← fderiv_sliceMap, h, Pi.zero_apply, mul_zero]
  have h1 : ∀ i, (((su2Mat (ξ 0) (ξ 1) (ξ 2) * (su2Family ι (orbitVector x₀ ξ) i * (x₀ i).1) -
      su2Family ι (orbitVector x₀ ξ) i * (x₀ i).1 * su2Mat (ξ 0) (ξ 1) (ξ 2)) *
        (x₀ i)⁻¹.1).trace).re = -2 * (orbitVector x₀ ξ (i, 0) ^ 2 + orbitVector x₀ ξ (i, 1) ^ 2 +
          orbitVector x₀ ξ (i, 2) ^ 2) := by
    intro i
    rw [← re_trace_su2Mat_mul_self, ← su2Family_apply]
    set Z := su2Family ι (orbitVector x₀ ξ) i with hZ
    set X := su2Mat (ξ 0) (ξ 1) (ξ 2) with hX
    have hinv : (x₀ i).1 * (x₀ i)⁻¹.1 = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    have hZX : Z = X - (x₀ i).1 * X * (x₀ i)⁻¹.1 := su2Family_orbitVector x₀ ξ i
    have e1 : (X * (Z * (x₀ i).1) - Z * (x₀ i).1 * X) * (x₀ i)⁻¹.1 =
        X * Z * ((x₀ i).1 * (x₀ i)⁻¹.1) - Z * ((x₀ i).1 * X * (x₀ i)⁻¹.1) := by
      noncomm_ring
    rw [e1, hinv, mul_one, Matrix.trace_sub, Matrix.trace_mul_comm X Z, ← Matrix.trace_sub,
      ← mul_sub, ← hZX]
  rw [sliceForm, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum] at h0
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1
    ((mul_eq_zero.1 h0).resolve_left (by norm_num))
  funext ⟨i, e⟩
  have h3 := h2 i (Finset.mem_univ i)
  have e0 : orbitVector x₀ ξ (i, 0) = 0 := by
    nlinarith [sq_nonneg (orbitVector x₀ ξ (i, 1)), sq_nonneg (orbitVector x₀ ξ (i, 2))]
  have e1 : orbitVector x₀ ξ (i, 1) = 0 := by
    nlinarith [sq_nonneg (orbitVector x₀ ξ (i, 0)), sq_nonneg (orbitVector x₀ ξ (i, 2))]
  have e2 : orbitVector x₀ ξ (i, 2) = 0 := by
    nlinarith [sq_nonneg (orbitVector x₀ ξ (i, 0)), sq_nonneg (orbitVector x₀ ξ (i, 1))]
  fin_cases e
  · exact e0
  · exact e1
  · exact e2

/-- Near a clean solution the equation has at most one solution in the slice at each time. -/
theorem exists_nhds_slice_unique {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {E : T → (ι → specialUnitaryGroup (Fin 2) ℂ) → V}
    {t₀ : T} {x₀ : ι → specialUnitaryGroup (Fin 2) ℂ} {E' : T × (ι × Fin 3 → ℝ) →L[ℝ] V}
    (hE : HasStrictFDerivAt (fun q : T × (ι × Fin 3 → ℝ) => E q.1 (genFamily x₀ q.2)) E' (t₀, 0))
    (hker : ∀ z, E' (0, z) = 0 → ∃ ξ, z = orbitVector x₀ ξ) :
    ∃ N ∈ 𝓝 t₀, ∃ W ∈ 𝓝 (0 : ι × Fin 3 → ℝ), ∀ t ∈ N, ∀ z ∈ W, ∀ z' ∈ W,
      E t (genFamily x₀ z) = E t (genFamily x₀ z') → sliceMap x₀ z = sliceMap x₀ z' → z = z' := by
  have hS : HasStrictFDerivAt (fun q : T × (ι × Fin 3 → ℝ) => sliceMap x₀ q.2)
      ((fderiv ℝ (sliceMap x₀) 0).comp (ContinuousLinearMap.snd ℝ T (ι × Fin 3 → ℝ))) (t₀, 0) :=
    ((contDiff_sliceMap x₀).contDiffAt.hasStrictFDerivAt (by simp)).comp (t₀, 0)
      hasStrictFDerivAt_snd
  have hH := hE.prodMk hS
  set H' := E'.prod
    ((fderiv ℝ (sliceMap x₀) 0).comp (ContinuousLinearMap.snd ℝ T (ι × Fin 3 → ℝ)))
  let L : (ι × Fin 3 → ℝ) →ₗ[ℝ] V × (Fin 3 → ℝ) :=
    (H'.comp (ContinuousLinearMap.inr ℝ T (ι × Fin 3 → ℝ))).toLinearMap
  have hL : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun z hz => ?_
    have h1 : E' (0, z) = 0 := congrArg Prod.fst hz
    have h2 : fderiv ℝ (sliceMap x₀) 0 z = 0 := congrArg Prod.snd hz
    obtain ⟨ξ, rfl⟩ := hker z h1
    exact orbitVector_eq_zero h2
  obtain ⟨K, hK0, hK⟩ := L.exists_antilipschitzWith hL
  have hc : (0 : ℝ) < (2 * K : ℝ)⁻¹ := by positivity
  have hlit := hH.isLittleO.def hc
  rw [nhds_prod_eq] at hlit
  obtain ⟨A, hA, hAlit⟩ := eventually_prod_self_iff'.1 hlit
  obtain ⟨N, hN, W, hW, hNW⟩ := mem_nhds_prod_iff.1 hA
  refine ⟨N, hN, W, hW, fun t ht z hz z' hz' h1 h2 => ?_⟩
  have h3 := hAlit (t, z) (hNW ⟨ht, hz⟩) (t, z') (hNW ⟨ht, hz'⟩)
  have h4 : (E t (genFamily x₀ z), sliceMap x₀ z) -
      (E t (genFamily x₀ z'), sliceMap x₀ z') = 0 := by
    rw [h1, h2, sub_self]
  have h5 : ((t, z) : T × (ι × Fin 3 → ℝ)) - (t, z') = (0, z - z') := by simp
  have h5n : ‖((0, z - z') : T × (ι × Fin 3 → ℝ))‖ = ‖z - z'‖ := by simp [Prod.norm_def]
  rw [h4, h5, zero_sub, norm_neg, h5n] at h3
  have h6 : ‖z - z'‖ ≤ K * ‖H' (0, z - z')‖ := by
    have h := hK.le_mul_dist z z'
    rwa [dist_eq_norm, dist_eq_norm, ← map_sub] at h
  have h7 : ‖z - z'‖ ≤ K * ((2 * K : ℝ)⁻¹ * ‖z - z'‖) :=
    h6.trans (mul_le_mul_of_nonneg_left h3 K.2)
  have h8 : (K : ℝ) * ((2 * K : ℝ)⁻¹ * ‖z - z'‖) = ‖z - z'‖ / 2 := by
    have : (K : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h8] at h7
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

/-- **Isolation of clean zeros.**  Let `E t x = 0` be an equation for tuples `x`, with a parameter
`t`, whose solutions are permuted by conjugation, and let `x₀` be a clean solution at the time `t₀`:
to first order the equation stays solved only in the directions of conjugation.  Then all solutions
`(t, x)` near `(t₀, x₀)` are conjugate to solutions fixed by the stabiliser of `x₀`. -/
theorem eventually_fixed_of_clean {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {E : T → (ι → specialUnitaryGroup (Fin 2) ℂ) → V}
    {t₀ : T} {x₀ : ι → specialUnitaryGroup (Fin 2) ℂ} {E' : T × (ι × Fin 3 → ℝ) →L[ℝ] V}
    (hE : HasStrictFDerivAt (fun q : T × (ι × Fin 3 → ℝ) => E q.1 (genFamily x₀ q.2)) E' (t₀, 0))
    (hker : ∀ z, E' (0, z) = 0 → ∃ ξ, z = orbitVector x₀ ξ)
    (hconj : ∀ t k x, E t x = 0 → E t (conjAll k x) = 0) :
    ∀ᶠ q in 𝓝 (t₀, x₀), E q.1 q.2 = 0 →
      ∃ k, ∀ s, conjAll s x₀ = x₀ → conjAll s (conjAll k q.2) = conjAll k q.2 := by
  obtain ⟨N, hN, W, hW, huniq⟩ := exists_nhds_slice_unique hE hker
  -- the tuples with parameter in `W` contain all those that are close enough to `x₀`
  have hpos : {x : ι → specialUnitaryGroup (Fin 2) ℂ | ∀ i, 0 < ((x i * (x₀ i)⁻¹).1 0 0).re} ∈
      𝓝 x₀ := (isOpen_setOf_forall_re_pos x₀).mem_nhds fun i => by simp
  have hU : {x | (∀ i, 0 < ((x i * (x₀ i)⁻¹).1 0 0).re) ∧ tupleChart x₀ x ∈ W} ∈ 𝓝 x₀ := by
    refine inter_mem hpos (((continuousOn_tupleChart x₀).continuousAt hpos) ?_)
    have h0 : tupleChart x₀ x₀ = 0 := by
      have h := tupleChart_genFamily x₀ 0
      rwa [genFamily_zero] at h
    rwa [h0]
  obtain ⟨c, hc, hcU⟩ := exists_closeness hU
  have hnear : {x : ι → specialUnitaryGroup (Fin 2) ℂ | c < closeness x₀ x} ∈ 𝓝 x₀ :=
    (isOpen_lt continuous_const (continuous_closeness x₀)).mem_nhds (by simpa [closeness_self])
  filter_upwards [prod_mem_nhds hN hnear] with q hq hq0
  -- the point of the orbit closest to `x₀`, and its image under the stabiliser
  obtain ⟨k, hk⟩ := exists_closest x₀ q.2
  refine ⟨k, fun s hs => ?_⟩
  set y := conjAll k q.2
  have hyc : c < closeness x₀ y := lt_of_lt_of_le hq.2 (by simpa only [conjAll_one] using hk 1)
  have hymax : ∀ l, closeness x₀ (conjAll l y) ≤ closeness x₀ y := fun l => by
    rw [← conjAll_mul]
    exact hk _
  have hsc : c < closeness x₀ (conjAll s y) := by rwa [closeness_conjAll hs]
  have hsmax : ∀ l, closeness x₀ (conjAll l (conjAll s y)) ≤ closeness x₀ (conjAll s y) :=
    fun l => by
      rw [← conjAll_mul, closeness_conjAll hs]
      exact hymax _
  have hy0 : E q.1 y = 0 := hconj _ _ _ hq0
  have hs0 : E q.1 (conjAll s y) = 0 := hconj _ _ _ hy0
  obtain ⟨hy1, hyW⟩ := hcU _ hyc
  obtain ⟨hs1, hsW⟩ := hcU _ hsc
  have hyg := genFamily_tupleChart x₀ hy1
  have hsg := genFamily_tupleChart x₀ hs1
  refine hsg.symm.trans ((congrArg _ (huniq q.1 hq.1 _ hsW _ hyW (by rw [hyg, hsg, hy0, hs0])
    (funext fun e => ?_))).trans hyg)
  rw [sliceMap, sliceMap, hyg, hsg, sliceForm_eq_zero hymax, sliceForm_eq_zero hsmax]

end ComparisonTheorems.Walker
