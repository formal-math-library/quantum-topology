/-
The form of the gap of the angular operator.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Extension

/-!
# The form of the gap

On test functions of the half space the difference of the angular energy and a multiple of the
mass is a quadratic form.  Where it is not negative, its bilinear form obeys the inequality of
Cauchy and Schwarz.

## Main definitions

* `KapustinWitten.KnotEstimate.IsTest`: smooth with compact support in the half space.
* `KapustinWitten.KnotEstimate.System.gapForm`: the bilinear form.

## Main results

* `KapustinWitten.KnotEstimate.System.gapForm_sq_le`: the inequality.
* `KapustinWitten.KnotEstimate.System.gapForm_sub_le`: the bound of a difference.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A smooth function with compact support in the half space. -/
def IsTest (u : (Fin 3 → ℝ) → F) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ upperThree

/-- Test functions form a space. -/
theorem IsTest.add_smul {u v : (Fin 3 → ℝ) → F} (hu : IsTest u) (hv : IsTest v) (t : ℝ) :
    IsTest (u + t • v) :=
  ⟨hu.1.add (hv.1.const_smul t), hu.2.1.add hv.2.1.smul_left, (tsupport_add u (t • v)).trans
    (union_subset hu.2.2 ((tsupport_smul_subset_right (fun _ => t) v).trans hv.2.2))⟩

/-- A function continuous on the half space against another, both zero off a compact subset. -/
theorem integrable_weighted_inner {p q : (Fin 3 → ℝ) → F} {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ upperThree) (hp : ContinuousOn p upperThree) (hq : ContinuousOn q upperThree)
    (hq0 : ∀ x ∉ K, q x = 0) : Integrable fun x => (radius x)⁻¹ * ⟪p x, q x⟫ := by
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun x hx => ?_).1
    (((continuousOn_of_forall_continuousAt fun x hx => continuousAt_inv_radius (hKU hx)).mul
      ((hp.mono hKU).inner (hq.mono hKU))).integrableOn_compact hK)
  by_contra h
  exact hx (by simp [hq0 x h])

/-- The expansion of the square. -/
theorem mass_add_smul {p q : (Fin 3 → ℝ) → F} {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ upperThree) (hp : ContinuousOn p upperThree) (hq : ContinuousOn q upperThree)
    (hp0 : ∀ x ∉ K, p x = 0) (hq0 : ∀ x ∉ K, q x = 0) (t : ℝ) :
    mass (p + t • q) =
      mass p + 2 * t * (∫ x, (radius x)⁻¹ * ⟪p x, q x⟫) + t ^ 2 * mass q := by
  have i1 : Integrable fun x => (radius x)⁻¹ * ‖p x‖ ^ 2 := by
    simpa [real_inner_self_eq_norm_sq] using integrable_weighted_inner hK hKU hp hp hp0
  have i2 : Integrable fun x => t ^ 2 * ((radius x)⁻¹ * ‖q x‖ ^ 2) := by
    simpa [real_inner_self_eq_norm_sq] using
      (integrable_weighted_inner hK hKU hq hq hq0).const_mul (t ^ 2)
  have i3 : Integrable fun x => 2 * t * ((radius x)⁻¹ * ⟪p x, q x⟫) :=
    (integrable_weighted_inner hK hKU hp hq hq0).const_mul _
  have i4 : Integrable fun x => (radius x)⁻¹ * ‖p x‖ ^ 2 +
      2 * t * ((radius x)⁻¹ * ⟪p x, q x⟫) := i1.add i3
  rw [mass, mass, mass, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i3,
    ← integral_add i4 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- A smooth cut-off that is one on an interval of positive numbers. -/
theorem exists_cutoff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Icc (a / 2) (b + a / 2) ∧ ∀ r ∈ Icc a b, χ r = 1 := by
  set c : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2 + a / 4, (b - a) / 2 + a / 2, by linarith, by linarith⟩
  refine ⟨c, c.contDiff, c.hasCompactSupport, ?_, fun r hr => c.one_of_mem_closedBall ?_⟩
  · rw [c.tsupport_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (le_of_eq (by ring)) (le_of_eq (by ring))
  · rw [Real.closedBall_eq_Icc]
    show r ∈ Icc ((a + b) / 2 - ((b - a) / 2 + a / 4)) ((a + b) / 2 + ((b - a) / 2 + a / 4))
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The angular operator is linear. -/
theorem angular_add_smul {u v : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (t : ℝ) :
    S.angular (u + t • v) x = S.angular u x + t • S.angular v x := by
  simp only [angular, fderiv_add hu (hv.const_smul t), fderiv_const_smul hv, add_apply, smul_apply,
    map_add, map_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  module

/-- The bilinear form of the angular energy less `G` times the mass. -/
def gapForm (G : ℝ) (u v : (Fin 3 → ℝ) → F) : ℝ :=
  (∫ x, (radius x)⁻¹ * ⟪S.angular u x, S.angular v x⟫) - G * ∫ x, (radius x)⁻¹ * ⟪u x, v x⟫

/-- Its diagonal. -/
theorem gapForm_self (G : ℝ) (u : (Fin 3 → ℝ) → F) :
    S.gapForm G u u = S.angularEnergy u - G * mass u := by
  simp [gapForm, angularEnergy, mass]

/-- Its quadratic expansion. -/
theorem gapForm_add_smul {u v : (Fin 3 → ℝ) → F} (hu : IsTest u) (hv : IsTest v) (G t : ℝ) :
    S.gapForm G (u + t • v) (u + t • v) =
      S.gapForm G u u + 2 * t * S.gapForm G u v + t ^ 2 * S.gapForm G v v := by
  have hK := hu.2.1.isCompact.union hv.2.1.isCompact
  have hKU : tsupport u ∪ tsupport v ⊆ upperThree := union_subset hu.2.2 hv.2.2
  have e : S.angular (u + t • v) = S.angular u + t • S.angular v := funext fun x =>
    S.angular_add_smul (hu.1.differentiable (by simp) x) (hv.1.differentiable (by simp) x) t
  simp only [gapForm_self, angularEnergy, e]
  rw [mass_add_smul hK hKU hu.1.continuous.continuousOn hv.1.continuous.continuousOn
      (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (Or.inl h))
      (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (Or.inr h)),
    mass_add_smul hK hKU (S.continuousOn_angular (hu.1.of_le (by simp)).contDiffOn)
      (S.continuousOn_angular (hv.1.of_le (by simp)).contDiffOn)
      (fun x hx => S.angular_eq_zero fun h => hx (Or.inl h))
      (fun x hx => S.angular_eq_zero fun h => hx (Or.inr h))]
  simp only [gapForm]
  ring

/-- **The inequality of Cauchy and Schwarz.** -/
theorem gapForm_sq_le {G : ℝ} (hG : ∀ u, IsTest u → G * mass u ≤ S.angularEnergy u)
    {u v : (Fin 3 → ℝ) → F} (hu : IsTest u) (hv : IsTest v) :
    S.gapForm G u v ^ 2 ≤ S.gapForm G u u * S.gapForm G v v := by
  have h : ∀ t : ℝ, 0 ≤ S.gapForm G v v * (t * t) + 2 * S.gapForm G u v * t +
      S.gapForm G u u := fun t => by
    have h1 := hG _ (hu.add_smul hv t)
    rw [← sub_nonneg, ← S.gapForm_self, S.gapForm_add_smul hu hv] at h1
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- **The form of a difference.** -/
theorem gapForm_sub_le {G : ℝ} (hG : ∀ u, IsTest u → G * mass u ≤ S.angularEnergy u)
    {u v : (Fin 3 → ℝ) → F} (hu : IsTest u) (hv : IsTest v) :
    S.gapForm G (u - v) (u - v) ≤ 2 * S.gapForm G u u + 2 * S.gapForm G v v := by
  have h1 := hG _ (hu.add_smul hv 1)
  rw [← sub_nonneg, ← S.gapForm_self, S.gapForm_add_smul hu hv] at h1
  have h2 := S.gapForm_add_smul hu hv G (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at h2
  rw [h2]
  linarith

end KapustinWitten.KnotEstimate.System

end
