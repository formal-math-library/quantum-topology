import Canon.Lemmas.SymplecticKhovanov.Potential.Laplacian
import Canon.SymplecticKhovanov.Invariant.Potential

/-!
# Potentials on the slice: first properties

An asymptotically homogeneous potential on the slice is smooth and strictly plurisubharmonic.  Up to
a constant it is the sum of powers of the moduli of the entries; so it is proper, and the square of
the norm of its differential in its own Kähler metric is bounded by the potential plus a constant.

## Main results

* `SymplecticKhovanov.IsSlicePotential.levi_pos`
* `SymplecticKhovanov.IsSlicePotential.exists_abs_sub_le`
* `SymplecticKhovanov.IsSlicePotential.isCompact_sublevel`
* `SymplecticKhovanov.IsSlicePotential.exists_sq_fderiv_le`
-/

open Filter Set Topology SeidelSmith
open scoped ContDiff InnerProductSpace Laplacian

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ}

/-- The entries of the blocks are linear functions on the slice. -/
def entry (p : Fin n × Fin 2 × Fin 2) : Slice n →L[ℂ] ℂ :=
  (EuclideanSpace.proj p).comp (sliceDirection n).subtypeL

theorem entry_apply (p : Fin n × Fin 2 × Fin 2) (y : Slice n) : entry p y = y.1 p := rfl

/-- The norm is at most the sum of the moduli of the entries. -/
theorem norm_le_sum_entry (y : Slice n) : ‖y‖ ≤ ∑ p, ‖entry p y‖ := by
  have h : (y.1 : EuclideanSpace ℂ (Fin n × Fin 2 × Fin 2)) =
      ∑ p, EuclideanSpace.single p (y.1 p) := by
    ext q
    simp [Pi.single_apply]
  calc ‖y‖ = ‖∑ p, EuclideanSpace.single p (y.1 p)‖ := by rw [← h]; rfl
    _ ≤ _ := (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ => by
        rw [PiLp.norm_single, entry_apply])

/-- The derivative of a sum of functions of the entries. -/
theorem fderiv_sum_entry {φ : Fin n × Fin 2 × Fin 2 → ℂ → ℝ} (hφ : ∀ p, Differentiable ℝ (φ p))
    (y v : Slice n) : fderiv ℝ (fun y => ∑ p, φ p (entry p y)) y v =
      ∑ p, fderiv ℝ (φ p) (entry p y) (entry p v) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun p (_ : p ∈ Finset.univ) =>
    ((hφ p (entry p y)).hasFDerivAt.comp y ((entry p).restrictScalars ℝ).hasFDerivAt)
  rw [show fderiv ℝ (fun y => ∑ p, φ p (entry p y)) y = _ from h.fderiv]
  simp

/-- The Levi form of a sum of functions of the entries. -/
theorem levi_sum_entry {φ : Fin n × Fin 2 × Fin 2 → ℂ → ℝ} (hφ : ∀ p, ContDiff ℝ 2 (φ p))
    (y v : Slice n) :
    levi (fun y => ∑ p, φ p (entry p y)) y v = ∑ p, levi (φ p) (entry p y) (entry p v) := by
  have h1 : ∀ p, ContDiff ℝ 2 fun y => φ p (entry p y) := fun p =>
    (hφ p).comp ((entry p).restrictScalars ℝ).contDiff
  have h2 : ∀ s : Finset (Fin n × Fin 2 × Fin 2), levi (fun y => ∑ p ∈ s, φ p (entry p y)) y v =
      ∑ p ∈ s, levi (φ p) (entry p y) (entry p v) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [levi]
    | insert q s hq ih =>
      simp only [Finset.sum_insert hq]
      rw [levi_add (h1 q) (ContDiff.sum fun p _ => h1 p), ih, levi_comp (hφ q) (f := entry q)
        ((entry q).restrictScalars ℝ).contDiff (entry q).differentiable, (entry q).fderiv]
  exact h2 _

/-- A smooth function on the complex line that has a positive Laplacian and far out is a power of
the modulus with an exponent above one. -/
structure IsSummand (β : ℝ) (φ : ℂ → ℝ) : Prop where
  one_lt : 1 < β
  contDiff : ContDiff ℝ ∞ φ
  hasCompactSupport : HasCompactSupport fun z => φ z - ‖z‖ ^ β
  laplacian_pos : ∀ z, 0 < Δ φ z

namespace IsSummand

variable {β : ℝ} {φ : ℂ → ℝ}

/-- Up to a constant the summand is the power of the modulus. -/
theorem exists_abs_sub_le (h : IsSummand β φ) : ∃ C, ∀ z, |φ z - ‖z‖ ^ β| ≤ C := by
  obtain ⟨C, hC⟩ := (h.contDiff.continuous.sub
    (continuous_norm.rpow_const fun _ => Or.inr (zero_le_one.trans h.one_lt.le))
    ).bounded_above_of_compact_support h.hasCompactSupport
  exact ⟨C, fun z => hC z⟩

theorem levi_pos (h : IsSummand β φ) (z : ℂ) {w : ℂ} (hw : w ≠ 0) : 0 < levi φ z w := by
  rw [levi_eq_laplacian (contDiff_infty.1 h.contDiff 2)]
  have := norm_pos_iff.2 hw
  have := h.laplacian_pos z
  positivity

theorem levi_nonneg (h : IsSummand β φ) (z w : ℂ) : 0 ≤ levi φ z w := by
  rw [levi_eq_laplacian (contDiff_infty.1 h.contDiff 2)]
  have := h.laplacian_pos z
  positivity

/-- The differential of the summand in its own Kähler metric. -/
theorem exists_sq_fderiv_le (h : IsSummand β φ) :
    ∃ C, ∀ z w, 0 ≤ φ z + C ∧ fderiv ℝ φ z w ^ 2 ≤ (φ z + C) * levi φ z w := by
  obtain ⟨C₀, hC₀⟩ := h.exists_abs_sub_le
  have hβ : ∀ z : ℂ, 0 ≤ ‖z‖ ^ β := fun z => by positivity
  have hφ2 : ContDiff ℝ 2 φ := contDiff_infty.1 h.contDiff 2
  -- near the support a constant does it
  have hcont : Continuous fun z => ‖fderiv ℝ φ z‖ ^ 2 / Δ φ z := by
    refine ((h.contDiff.continuous_fderiv (by simp)).norm.pow 2).div ?_ fun z =>
      (h.laplacian_pos z).ne'
    have h1 : Δ φ = fun z => levi φ z 1 := funext fun z => by
      rw [levi_eq_laplacian hφ2]
      simp
    rw [h1]
    have h2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
      (hφ2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)
    exact (((h2.clm_apply continuous_const).clm_apply continuous_const).add
      ((h2.clm_apply continuous_const).clm_apply continuous_const))
  obtain ⟨M, hM⟩ := h.hasCompactSupport.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨C₀ + |M|, fun z w => ?_⟩
  have h0 := abs_le.1 (hC₀ z)
  have h1 : ‖z‖ ^ β + |M| ≤ φ z + (C₀ + |M|) := by linarith [h0.1]
  have h2 : 0 ≤ φ z + (C₀ + |M|) := by
    have := hβ z
    have := abs_nonneg M
    linarith
  refine ⟨h2, le_trans ?_ (mul_le_mul_of_nonneg_right h1 (h.levi_nonneg z w))⟩
  by_cases hz : z ∈ tsupport fun z => φ z - ‖z‖ ^ β
  · have h3 := hM z hz
    rw [Real.norm_of_nonneg (by have := h.laplacian_pos z; positivity),
      div_le_iff₀ (h.laplacian_pos z)] at h3
    have h4 : fderiv ℝ φ z w ^ 2 ≤ ‖fderiv ℝ φ z‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((fderiv ℝ φ z).le_opNorm w) 2
    rw [levi_eq_laplacian hφ2]
    calc _ ≤ M * Δ φ z * ‖w‖ ^ 2 := h4.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
      _ ≤ (‖z‖ ^ β + |M|) * Δ φ z * ‖w‖ ^ 2 := by
        have := h.laplacian_pos z
        gcongr
        linarith [hβ z, le_abs_self M]
      _ = _ := by ring
  · have h3 : φ =ᶠ[𝓝 z] fun z => ‖z‖ ^ β := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with x hx
      exact sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun z => φ z - ‖z‖ ^ β) hx)
    rw [h3.fderiv_eq, levi_congr h3, fderiv_norm_rpow' h.one_lt]
    rcases eq_or_ne z 0 with rfl | hz0
    · simpa using mul_nonneg (add_nonneg (hβ 0) (abs_nonneg M))
        ((h.levi_nonneg 0 w).trans_eq (levi_congr h3))
    rw [levi_norm_rpow hz0]
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have h4 : ⟪z, w⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z w) 2
    have h5 : ‖z‖ ^ β = ‖z‖ ^ (β - 2) * ‖z‖ ^ 2 := by
      rw [← Real.rpow_add_natCast hz'.ne']
      congr 1
      push_cast
      ring
    calc _ = (β * ‖z‖ ^ (β - 2)) ^ 2 * ⟪z, w⟫_ℝ ^ 2 := by ring
      _ ≤ (β * ‖z‖ ^ (β - 2)) ^ 2 * (‖z‖ ^ 2 * ‖w‖ ^ 2) := by gcongr
      _ = ‖z‖ ^ β * (β ^ 2 * ‖z‖ ^ (β - 2) * ‖w‖ ^ 2) := by rw [h5]; ring
      _ ≤ _ := by
        gcongr
        linarith [abs_nonneg M]

end IsSummand

namespace IsSlicePotential

/-- The summands of the potential. -/
theorem isSummand (h : IsSlicePotential n α φ) (i : Fin n) : IsSummand (α / (i + 1)) (φ i) := by
  refine ⟨?_, h.contDiff i i.isLt, h.hasCompactSupport i i.isLt, h.laplacian_pos i i.isLt⟩
  have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  rw [one_lt_div (by positivity)]
  exact h1.trans_lt h.lt_exponent

theorem contDiff_slicePotential (h : IsSlicePotential n α φ) :
    ContDiff ℝ ∞ (slicePotential n φ) :=
  ContDiff.sum fun p _ =>
    (h.isSummand p.1).contDiff.comp ((entry p).restrictScalars ℝ).contDiff

theorem fderiv_slicePotential (h : IsSlicePotential n α φ) (y v : Slice n) :
    fderiv ℝ (slicePotential n φ) y v = ∑ p, fderiv ℝ (φ p.1) (entry p y) (entry p v) :=
  fderiv_sum_entry (φ := fun p => φ p.1)
    (fun p => (h.isSummand p.1).contDiff.differentiable (by simp)) y v

theorem levi_slicePotential (h : IsSlicePotential n α φ) (y v : Slice n) :
    levi (slicePotential n φ) y v = ∑ p, levi (φ p.1) (entry p y) (entry p v) :=
  levi_sum_entry (φ := fun p => φ p.1) (fun p => contDiff_infty.1 (h.isSummand p.1).contDiff 2) y v

/-- The potential is strictly plurisubharmonic. -/
theorem levi_pos (h : IsSlicePotential n α φ) (y : Slice n) {v : Slice n} (hv : v ≠ 0) :
    0 < levi (slicePotential n φ) y v := by
  rw [h.levi_slicePotential]
  obtain ⟨p, hp⟩ : ∃ p, entry p v ≠ 0 := by
    by_contra! h0
    exact hv (norm_le_zero_iff.1 ((norm_le_sum_entry v).trans_eq (by simp [h0])))
  exact Finset.sum_pos' (fun p _ => (h.isSummand p.1).levi_nonneg _ _)
    ⟨p, Finset.mem_univ p, (h.isSummand p.1).levi_pos _ hp⟩

/-- Up to a constant the potential is the sum of powers of the moduli of the entries. -/
theorem exists_abs_sub_le (h : IsSlicePotential n α φ) :
    ∃ C, ∀ y, |slicePotential n φ y - ∑ p, ‖entry p y‖ ^ (α / (p.1 + 1))| ≤ C := by
  choose C hC using fun i => (h.isSummand i).exists_abs_sub_le
  refine ⟨∑ p : Fin n × Fin 2 × Fin 2, C p.1, fun y => ?_⟩
  rw [slicePotential, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hC p.1 _)

/-- The norm is at most the sum of powers of the moduli of the entries plus a constant. -/
theorem norm_le_sum_rpow (h : IsSlicePotential n α φ) (y : Slice n) :
    ‖y‖ ≤ ∑ p, ‖entry p y‖ ^ (α / (p.1 + 1)) + ∑ _p : Fin n × Fin 2 × Fin 2, (1 : ℝ) := by
  refine (norm_le_sum_entry y).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rcases le_total ‖entry p y‖ 1 with h0 | h0
  · have : 0 ≤ ‖entry p y‖ ^ (α / (p.1 + 1)) := by positivity
    linarith
  · have := Real.self_le_rpow_of_one_le h0 (h.isSummand p.1).one_lt.le
    linarith

/-- The norm is at most the potential plus a constant. -/
theorem exists_norm_le (h : IsSlicePotential n α φ) : ∃ C, ∀ y, ‖y‖ ≤ slicePotential n φ y + C := by
  obtain ⟨C, hC⟩ := h.exists_abs_sub_le
  refine ⟨C + ∑ _p : Fin n × Fin 2 × Fin 2, (1 : ℝ), fun y => (h.norm_le_sum_rpow y).trans ?_⟩
  have := (abs_le.1 (hC y)).1
  linarith

/-- The potential is proper. -/
theorem isCompact_sublevel (h : IsSlicePotential n α φ) (a : ℝ) :
    IsCompact {y | slicePotential n φ y ≤ a} := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le h.contDiff_slicePotential.continuous continuous_const)
    (isBounded_iff_forall_norm_le.2 ⟨a + C, fun y hy => (hC y).trans ?_⟩)
  have : slicePotential n φ y ≤ a := hy
  linarith

/-- **The differential of the potential in its own Kähler metric**: the square of its norm is at
most the potential plus a constant. -/
theorem exists_sq_fderiv_le (h : IsSlicePotential n α φ) :
    ∃ C, ∀ y v, 0 ≤ slicePotential n φ y + C ∧ fderiv ℝ (slicePotential n φ) y v ^ 2 ≤
      (slicePotential n φ y + C) * levi (slicePotential n φ) y v := by
  choose C hC using fun i => (h.isSummand i).exists_sq_fderiv_le
  refine ⟨∑ p : Fin n × Fin 2 × Fin 2, C p.1, fun y v => ?_⟩
  rw [h.levi_slicePotential, h.fderiv_slicePotential, slicePotential, ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_nonneg fun p _ => (hC p.1 _ 0).1,
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => (hC p.1 _ 0).1)
      (fun p _ => (h.isSummand p.1).levi_nonneg _ _) fun p _ => (hC p.1 _ _).2⟩

end IsSlicePotential

/-- On the matrices with a zero block at the bottom the potential is that of the smaller slice, up
to a constant. -/
theorem slicePotential_extendByZero (φ : ℕ → ℂ → ℝ) (y : Slice n) :
    slicePotential (n + 1) φ (extendByZero n y) = slicePotential n φ y + 4 * φ n 0 := by
  rw [slicePotential, slicePotential, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_castSucc]
  simp [extendByZero, Fintype.sum_prod_type]

end SymplecticKhovanov
