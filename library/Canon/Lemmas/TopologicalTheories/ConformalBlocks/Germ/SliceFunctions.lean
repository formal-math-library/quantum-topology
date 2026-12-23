/-
Functions on slices with uniform bounds, and the curves of the connection over them.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnCoefficients
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Convergence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.MotionCurves
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PuncturedDiscs

/-!
# Functions over a set of slices

Over a set of slices the functions of a parameter are those analytic on one disc in each slice and
bounded by one bound in all.  Series with coefficients growing at most geometrically, uniformly in
the slices, are such functions, so the operators of a series of motions with such coefficients,
plus such scalars, make a curve at each tensor; its pairing with a formal form is the convolution
of the orders.

## Main definitions

* `FarTopology.ConformalBlocks.sliceFunctions`, with `slicesHom`: the ring and the expansions.

## Main results

* `FarTopology.ConformalBlocks.exists_connectionCurve`: the curve of the connection.
-/

noncomputable section

open scoped TensorProduct Topology
open BordismB CFT LieAlgebra Filter Metric TopologicalRecursion

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FarTopology.ConformalBlocks.parameterCommRing

namespace FarTopology.ConformalBlocks

/-- The functions analytic on the disc of radius `r` in each slice, bounded by one bound. -/
def sliceFunctions (X : Type*) (r : ℝ) : Subalgebra ℂ (X × ℂ → ℂ) where
  carrier := {f | (∀ x, AnalyticOnNhd ℂ (fun z => f (x, z)) (ball 0 r)) ∧
    ∃ B, ∀ x, ∀ z ∈ ball (0 : ℂ) r, ‖f (x, z)‖ ≤ B}
  mul_mem' := by
    rintro f g ⟨hf, A, hA⟩ ⟨hg, B, hB⟩
    exact ⟨fun x => (hf x).mul (hg x), A * B, fun x z hz => (norm_mul_le _ _).trans
      (mul_le_mul (hA x z hz) (hB x z hz) (norm_nonneg _) ((norm_nonneg _).trans (hA x z hz)))⟩
  add_mem' := by
    rintro f g ⟨hf, A, hA⟩ ⟨hg, B, hB⟩
    exact ⟨fun x => (hf x).add (hg x), A + B, fun x z hz => norm_add_le_of_le (hA x z hz)
      (hB x z hz)⟩
  algebraMap_mem' a := ⟨fun _ => analyticOnNhd_const, ‖a‖, fun _ _ _ => le_rfl⟩

variable {X : Type*} {r : ℝ} (hr : 0 < r)

include hr in
/-- A function of the ring is analytic at zero in each slice. -/
theorem analyticAt_slice_zero (f : sliceFunctions X r) (x : X) :
    AnalyticAt ℂ (fun z => f.1 (x, z)) 0 :=
  f.2.1 x 0 (mem_ball_self hr)

/-- The expansion in the slice `x`. -/
def slicesHom (x : X) : sliceFunctions X r →ₐ[ℂ] PowerSeries ℂ where
  toFun f := taylorSeries fun z => f.1 (x, z)
  map_one' := (taylorSeries_const 1).trans (map_one _)
  map_mul' f g := taylorSeries_mul (analyticAt_slice_zero hr f x) (analyticAt_slice_zero hr g x)
  map_zero' := (taylorSeries_const 0).trans (map_zero _)
  map_add' f g := taylorSeries_add (analyticAt_slice_zero hr f x) (analyticAt_slice_zero hr g x)
  commutes' c := taylorSeries_const c

@[simp]
theorem slicesHom_apply (x : X) (f : sliceFunctions X r) :
    slicesHom hr x f = taylorSeries fun z => f.1 (x, z) := rfl

/-- **Cauchy's estimate**, uniform in the slices. -/
theorem exists_norm_coeff_slicesHom_le (f : sliceFunctions X r) :
    ∃ M, ∀ x k, ‖PowerSeries.coeff k (slicesHom hr x f)‖ ≤ M * (r / 2)⁻¹ ^ k := by
  obtain ⟨B, hB⟩ := f.2.2
  refine ⟨B, fun x k => ?_⟩
  have hd : DiffContOnCl ℂ (fun z => f.1 (x, z)) (ball 0 (r / 2)) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball (0 : ℂ) (half_pos hr).ne'] at hz
    exact (f.2.1 x z (closedBall_subset_ball (half_lt_self hr) hz)).differentiableAt
      |>.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (half_pos hr) hd
    fun z hz => hB x z (closedBall_subset_ball (half_lt_self hr) (sphere_subset_closedBall hz))
  simp only [slicesHom_apply, taylorSeries, PowerSeries.coeff_mk, norm_div, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity), inv_pow]
  exact h.trans_eq (by field_simp)

/-- **Series with uniformly geometric coefficients** are functions of the ring, with these as
coefficients. -/
theorem exists_sliceFunction {a : X → ℕ → ℂ} {A T : ℝ} (hT : 0 ≤ T)
    (ha : ∀ x k, ‖a x k‖ ≤ A * T ^ k) (hrT : r * T < 1) :
    ∃ f : sliceFunctions X r, (∀ x z, f.1 (x, z) = ∑' k, a x k * z ^ k) ∧
      ∀ x, slicesHom hr x f = PowerSeries.mk (a x) := by
  refine ⟨⟨fun p => ∑' k, a p.1 k * p.2 ^ k, fun x =>
    (analyticOnNhd_tsum_pow hT (ha x) hrT).1, A * (1 - r * T)⁻¹, fun x z hz => ?_⟩,
    fun _ _ => rfl, fun x => (analyticOnNhd_tsum_pow hT (ha x) hrT).2.2 hr⟩
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by positivity) hrT).mul_left A)
    fun k => ?_
  rw [norm_mul, norm_pow, mul_pow, mul_comm (r ^ k), ← mul_assoc]
  exact mul_le_mul (ha x k) (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le k)
    (by positivity) ((norm_nonneg _).trans (ha x k))

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m : ℕ}

/-- **The curve of the connection.**  Series of motions with poles of bounded order and of
scalars, growing geometrically uniformly in the slices, give at each tensor a curve with values
the operators of their sums, whose pairings are the convolutions of the orders. -/
theorem exists_connectionCurve {l : S.points → Weight N K}
    {L : X → ℕ → PointIndex S m → LaurentSeries ℂ} {s : X → ℕ → ℂ} {n : ℕ} {M R : ℝ}
    (hR : 1 ≤ R) (hL : ∀ x k i, ∀ j < -(n : ℤ), (L x k i).coeff j = 0)
    (hLb : ∀ x k i (j : ℤ), ‖(L x k i).coeff j‖ ≤ M * R ^ (k + j.natAbs))
    (hs : ∀ x k, ‖s x k‖ ≤ M * R ^ k) (hrR : r * R < 1) (w : StateSpace hN l m) :
    ∃ G : parameterCurves (sliceFunctions X r) (StateSpace hN l m),
      (∀ x z, G.1 (x, z) = motionOperator hN l (liftSum (L x) n z) w +
        (∑' k, s x k * z ^ k) • w) ∧
      ∀ (x : X) (φ : StateSpace hN l m →ₗ[ℂ] PowerSeries ℂ) (D : ℕ),
        PowerSeries.coeff D (curvePairing (slicesHom hr x) φ G) =
          ∑ k ∈ Finset.range (D + 1),
            (PowerSeries.coeff (D - k) (φ (motionOperator hN l (L x k) w)) +
              s x k * PowerSeries.coeff (D - k) (φ w)) := by
  obtain ⟨e', B, hB⟩ := exists_motionOperator_eq_sum w
  set T := (Finset.univ : Finset (PointIndex S m)) ×ˢ Finset.Icc (-(n : ℤ)) B
  set e := fun p : PointIndex S m × ℤ => e' p.1 p.2
  have hT : ∀ ℓ : PointIndex S m → LaurentSeries ℂ, (∀ i, ∀ j < -(n : ℤ), (ℓ i).coeff j = 0) →
      motionOperator hN l ℓ w = ∑ p ∈ T, (ℓ p.1).coeff p.2 • e p := fun ℓ hℓ => by
    rw [hB _ B le_rfl ℓ hℓ, Finset.sum_product]
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  choose F hF hFc using fun p : PointIndex S m × ℤ =>
    exists_sliceFunction hr (a := fun x k => (L x k p.1).coeff p.2) (A := M * R ^ p.2.natAbs) hR0
      (fun x k => (hLb x k p.1 p.2).trans_eq (by rw [pow_add]; ring)) hrR
  obtain ⟨g, hg, hgc⟩ := exists_sliceFunction hr (a := s) hR0 hs hrR
  refine ⟨(∑ p ∈ T, F p • constCurve _ (if p.2 < -(n : ℤ) then 0 else e p)) +
    g • constCurve _ w, fun x z => ?_, fun x φ D => ?_⟩
  · rw [hT (liftSum (L x) n z) fun i j hj => by rw [coeff_liftSum, if_pos hj]]
    simp only [Submodule.coe_add, Pi.add_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      smul_curve_apply, constCurve_apply, hF, hg]
    refine congrArg (· + _) (Finset.sum_congr rfl fun p _ => ?_)
    rw [coeff_liftSum]
    split_ifs with hj
    · rw [smul_zero, zero_smul]
    · exact congrArg (· • _) (tsum_congr fun k => mul_comm _ _)
  · simp only [curvePairing_add, curvePairing_sum, curvePairing_smul, curvePairing_constCurve,
      map_add, map_sum, PowerSeries.coeff_mul, hFc, hgc, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT (L x k) fun i => hL x k i, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    split_ifs with hj
    · rw [hL x k p.1 p.2 hj]
      simp
    · rfl

end FarTopology.ConformalBlocks

end
