/-
Continuous functions of the coefficients of a monic polynomial that are holomorphic where the
roots are simple.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CircleParameter
import Canon.Lemmas.SymmetricProduct.RootsOpen
import Canon.Lemmas.SymmetricProduct.Topology
import Canon.Lemmas.SymmetricProduct.Vieta
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Holomorphy across the discriminant

A continuous map on an open set of a finite-dimensional complex space, holomorphic off a closed
set that meets each line of one direction in a finite set, is holomorphic: the value at a point is
then a Cauchy integral over a circle in such a line.  The monic polynomials with a repeated root
form such a set for the direction of the constant coefficient, as `P + t` has a repeated root only
if `-t` is a critical value of `P`.

## Main results

* `differentiableOn_of_continuousOn_diff_of_finite_lines`
* `SymmetricProductSpace.differentiableOn_of_differentiableOn_nodup_roots`
-/

open Set Filter Topology Metric Polynomial

universe u

/-- A continuous map which is complex differentiable off a closed set meeting every line of one
direction in a finite set is complex differentiable. -/
theorem differentiableOn_of_continuousOn_diff_of_finite_lines {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {U Z : Set E} {v : E} (hU : IsOpen U) (hZ : IsClosed Z)
    (hfin : ∀ x, {t : ℂ | x + t • v ∈ Z}.Finite) (hc : ContinuousOn f U)
    (hd : DifferentiableOn ℂ f (U \ Z)) : DifferentiableOn ℂ f U := by
  intro x₀ hx₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have := FiniteDimensional.proper ℂ E
  have := FiniteDimensional.complete ℂ F
  have hUZ : IsOpen (U \ Z) := hU.sdiff hZ
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  have hb : 0 < r / 2 / (‖v‖ + 1) := by positivity
  obtain ⟨R, ⟨hR, hRb⟩, hRZ⟩ := ((Ioc_infinite hb).sdiff ((hfin x₀).image norm)).nonempty
  have hline : ∀ x ∈ ball x₀ (r / 2), ∀ t : ℂ, ‖t‖ ≤ R → x + t • v ∈ U := by
    intro x hx t ht
    refine hrU (mem_closedBall_iff_norm.2 ?_)
    have h1 := mem_ball_iff_norm.1 hx
    calc ‖x + t • v - x₀‖ = ‖(x - x₀) + t • v‖ := by rw [show x + t • v - x₀ = x - x₀ + t • v by abel]
      _ ≤ r / 2 + R * (‖v‖ + 1) := by
          refine (norm_add_le _ _).trans (add_le_add h1.le ?_)
          rw [norm_smul]
          exact mul_le_mul ht (by linarith) (norm_nonneg _) hR.le
      _ ≤ r / 2 + r / 2 := by
          have := (le_div_iff₀ (by positivity)).1 hRb
          linarith
      _ = r := by ring
  set W : Set (E × ℂ) := {p | p.2 ≠ 0} ∩ (fun p => p.1 + p.2 • v) ⁻¹' (U \ Z)
  have hW : IsOpen W :=
    (isOpen_ne_fun continuous_snd continuous_const).inter (hUZ.preimage (by fun_prop))
  have hΦ : DifferentiableOn ℂ (fun p : E × ℂ => p.2⁻¹ • f (p.1 + p.2 • v)) W :=
    DifferentiableOn.smul (DifferentiableOn.fun_inv (by fun_prop) fun p hp => hp.1)
      (hd.comp (by fun_prop) fun p hp => hp.2)
  have hcirc : ∀ t ∈ sphere (0 : ℂ) R, (x₀, t) ∈ W := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    exact ⟨norm_ne_zero_iff.1 (ht.trans_ne hR.ne'),
      hline x₀ (mem_ball_self (by positivity)) t ht.le, fun h => hRZ ⟨t, h, ht⟩⟩
  obtain ⟨L, key, -⟩ :=
    StableMappingClass.Moduli.hasFDerivAt_circleIntegral_param hW hΦ hR.le hcirc
  refine (key.differentiableAt.const_smul (2 * Real.pi * Complex.I)⁻¹).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x₀ (half_pos hr)] with x hx
  have h := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable hR
    (f := fun t : ℂ => f (x + t • v)) (c := 0) (hfin x).countable
    (hc.comp (by fun_prop) fun t ht => hline x hx t (mem_closedBall_zero_iff.1 ht))
    fun t ht => by
      have hmem : x + t • v ∈ U \ Z := ⟨hline x hx t (mem_ball_zero_iff.1 ht.1).le, ht.2⟩
      exact ((hd _ hmem).differentiableAt (hUZ.mem_nhds hmem)).comp t (by fun_prop)
  simp only [sub_zero, zero_smul, add_zero] at h
  simp only [Pi.smul_apply]
  rw [h, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]

namespace SymmetricProductSpace

variable {d : ℕ}

/-- The monic polynomials without a repeated root form an open set of coefficients. -/
theorem isOpen_setOf_nodup_roots :
    IsOpen {e : Fin d → ℂ | (monicPolynomial e).roots.Nodup} := by
  have h : {e : Fin d → ℂ | (monicPolynomial e).roots.Nodup} =
      ofCoefficients (id : ℂ → ℂ) ⁻¹' {s | (points s).Nodup} := by
    ext e
    simp only [mem_preimage, mem_ofPred_eq, points_ofCoefficients, Multiset.map_id]
  rw [h]
  exact isOpen_setOf_nodup.preimage continuous_ofCoefficients_id

/-- Changing the constant coefficient gives a repeated root for finitely many values only. -/
theorem finite_setOf_not_nodup_roots [NeZero d] (e : Fin d → ℂ) :
    {t : ℂ | ¬ (monicPolynomial (e + t • Pi.single 0 1)).roots.Nodup}.Finite := by
  classical
  set P := monicPolynomial e
  have hadd : ∀ t : ℂ, monicPolynomial (e + t • Pi.single 0 1) = P + C t := by
    intro t
    show _ = monicPolynomial e + C t
    simp only [monicPolynomial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      add_mul, Finset.sum_add_distrib, ← add_assoc]
    congr 1
    rw [Finset.sum_eq_single (0 : Fin d) (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
      (by simp)]
    simp
  have hP : derivative P ≠ 0 := by
    intro h
    have h1 := natDegree_monicPolynomial e
    rw [derivative_eq_zero.1 h] at h1
    exact NeZero.ne d h1.symm
  refine ((derivative P).roots.toFinset.finite_toSet.image fun c => -P.eval c).subset ?_
  intro t ht
  simp only [mem_ofPred_eq, hadd, Multiset.nodup_iff_count_le_one, not_forall, not_le] at ht
  obtain ⟨c, hc⟩ := ht
  rw [count_roots] at hc
  have hne : P + C t ≠ 0 := hadd t ▸ (monic_monicPolynomial _).ne_zero
  obtain ⟨h0, h1⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).1 hc
  rw [derivative_add, derivative_C, add_zero] at h1
  refine ⟨c, by simpa [mem_roots hP] using h1, ?_⟩
  simp only [IsRoot.def, eval_add, eval_C] at h0
  linear_combination -h0

/-- A continuous function of the coefficients which is holomorphic where the monic polynomial
has simple roots is holomorphic. -/
theorem differentiableOn_of_differentiableOn_nodup_roots [NeZero d] {g : (Fin d → ℂ) → ℂ}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (hc : ContinuousOn g U)
    (hd : ∀ e ∈ U, (monicPolynomial e).roots.Nodup → DifferentiableAt ℂ g e) :
    DifferentiableOn ℂ g U :=
  differentiableOn_of_continuousOn_diff_of_finite_lines (v := Pi.single 0 1) hU
    isOpen_setOf_nodup_roots.isClosed_compl finite_setOf_not_nodup_roots hc fun e he =>
    (hd e he.1 (not_not.1 he.2)).differentiableWithinAt

end SymmetricProductSpace
