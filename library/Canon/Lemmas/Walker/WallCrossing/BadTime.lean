/-
The kernel of a pencil of linear maps at the time at which it is not clean.
-/
import Canon.Lemmas.Walker.WallCrossing.FrozenDeterminant
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The linearised equation at a bad time

At an abelian representation the linearised equation for the meetings of a handlebody, twisted for
the time `t`, with another one is `L z + t * e z • a = 0`, where `z` lists the upper right entries,
`e z` is the value at the curve of the twist and `a` the velocity of the twist.  It always has the
solution `n` of conjugation.  Suppose that for one time it has no others.  Then there is at most one
*bad* time with another solution `w`, and the equation `L z + τ • a + k • d = 0` with unknown
complex time `τ` and a direction `d` that does not respect the relation of the surface is regular at
`w`.

## Main results

* `ComparisonTheorems.Walker.IsTwistPencil`: the properties of the linearised equation.
* `ComparisonTheorems.Walker.IsTwistPencil.exists_kernel`: the solution `w` at the bad time.
* `ComparisonTheorems.Walker.IsTwistPencil.exists_det_eq`: the sign of the determinant of the real
  equation.
-/

open Complex

namespace ComparisonTheorems.Walker

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The linearised equations `L z + t * e z • a = 0` of the twists of a handlebody: they have the
solution `n`, with `γ n ≠ 0`; their values satisfy the linear condition `l`, which `d` violates; and
at some time they have no solutions but the multiples of `n`. -/
structure IsTwistPencil (L : V →ₗ[ℂ] V) (e γ l : V →ₗ[ℂ] ℂ) (a d n : V) : Prop where
  /-- The values of the equation satisfy the linear condition. -/
  condition : ∀ z, l (L z) = 0
  /-- The velocity of the twist satisfies the linear condition. -/
  condition_twist : l a = 0
  /-- The additional direction violates the linear condition. -/
  condition_ne : l d ≠ 0
  /-- The direction of conjugation is a solution. -/
  map_eq_zero : L n = 0
  /-- The curve of the twist does not see conjugation. -/
  twist_eq_zero : e n = 0
  /-- The gauge condition fixes the direction of conjugation. -/
  gauge_ne : γ n ≠ 0
  /-- The equation is clean at some time. -/
  clean : ∃ t : ℂ, ∀ z, L z + (t * e z) • a = 0 → ∃ c : ℂ, z = c • n

namespace IsTwistPencil

variable {L : V →ₗ[ℂ] V} {e γ l : V →ₗ[ℂ] ℂ} {a d n : V} (h : IsTwistPencil L e γ l a d n)

include h

/-- A solution that satisfies the gauge condition and is invisible to the curve of the twist is
zero, even if the time is unknown. -/
theorem eq_zero {t τ : ℂ} {w z : V} (hw : L w + (t * e w) • a = 0) (hγw : γ w = 0) (hew : e w ≠ 0)
    (hz : L z + τ • a = 0) (hγ : γ z = 0) (he : e z = 0) : z = 0 ∧ τ = 0 := by
  obtain ⟨t', ht'⟩ := h.clean
  -- at the clean time a combination of `z` and `w` is a solution
  have hne : t' - t ≠ 0 := fun h0 => by
    obtain ⟨c, rfl⟩ := ht' w (by rwa [sub_eq_zero.1 h0])
    exact hew (by rw [map_smul, h.twist_eq_zero, smul_zero])
  have h1 : L (z + (τ / ((t' - t) * e w)) • w) +
      (t' * e (z + (τ / ((t' - t) * e w)) • w)) • a = 0 := by
    have h2 : L w = -((t * e w) • a) := eq_neg_of_add_eq_zero_left hw
    have h3 : L z = -(τ • a) := eq_neg_of_add_eq_zero_left hz
    rw [map_add, map_smul, h2, h3, map_add, map_smul, he, zero_add, smul_eq_mul, smul_neg,
      smul_smul, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
    convert zero_smul ℂ a using 2
    field_simp
    ring
  obtain ⟨c, hc⟩ := ht' _ h1
  have h2 := congrArg γ hc
  rw [map_add, map_smul, map_smul, hγ, hγw, smul_zero, add_zero, smul_eq_mul] at h2
  have hc0 : c = 0 := (mul_eq_zero.1 h2.symm).resolve_right h.gauge_ne
  rw [hc0, zero_smul] at hc
  have h3 := congrArg e hc
  rw [map_add, map_smul, he, zero_add, map_zero, smul_eq_mul, mul_eq_zero, or_iff_left hew,
    div_eq_zero_iff, or_iff_left (mul_ne_zero hne hew)] at h3
  rw [h3, zero_div, zero_smul, add_zero] at hc
  exact ⟨hc, h3⟩

/-- **The kernel at a bad time**: if the equation has at the time `t` a solution that is not a
multiple of that of conjugation, it has one, `w`, with `γ w = 0` and `e w = 1`. -/
theorem exists_kernel {t : ℂ} {z : V} (hz : L z + (t * e z) • a = 0) (hn : ∀ c : ℂ, z ≠ c • n) :
    ∃ w, L w + (t * e w) • a = 0 ∧ γ w = 0 ∧ e w = 1 := by
  obtain ⟨t', ht'⟩ := h.clean
  have hez : e z ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hz
    obtain ⟨c, hc⟩ := ht' z (by rwa [h0, mul_zero])
    exact hn c hc
  refine ⟨(e z)⁻¹ • (z - (γ z / γ n) • n), ?_, ?_, ?_⟩
  · rw [map_smul, map_smul, map_sub, map_sub, map_smul, map_smul, h.map_eq_zero, h.twist_eq_zero,
      smul_zero, smul_zero, sub_zero, sub_zero, smul_eq_mul, mul_left_comm, mul_smul, ← smul_add,
      hz, smul_zero]
  · rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ h.gauge_ne,
      sub_self, mul_zero]
  · rw [map_smul, map_sub, map_smul, h.twist_eq_zero, smul_zero, sub_zero, smul_eq_mul,
      inv_mul_cancel₀ hez]

/-- At the bad time all solutions that satisfy the gauge condition are multiples of one. -/
theorem eq_smul_of_kernel {t : ℂ} {w z : V} (hw : L w + (t * e w) • a = 0) (hγw : γ w = 0)
    (hew : e w = 1) (hz : L z + (t * e z) • a = 0) (hγ : γ z = 0) : z = e z • w := by
  refine sub_eq_zero.1 (h.eq_zero hw hγw (hew ▸ one_ne_zero) (τ := 0) ?_ ?_ ?_).1
  · have h1 : e (z - e z • w) = 0 := by
      rw [map_sub, map_smul, hew, smul_eq_mul, mul_one, sub_self]
    have h2 : L (z - e z • w) + (t * e (z - e z • w)) • a = 0 := by
      rw [map_sub, map_smul, map_sub, map_smul, mul_sub, sub_smul, smul_eq_mul,
        mul_left_comm t (e z), mul_smul (e z), sub_add_sub_comm, hz, ← smul_add, hw, smul_zero,
        sub_zero]
    rwa [h1, mul_zero] at h2
  · rw [map_sub, map_smul, hγ, hγw, smul_zero, sub_zero]
  · rw [map_sub, map_smul, hew, smul_eq_mul, mul_one, sub_self]

/-- There is at most one bad time. -/
theorem time_unique {t t' : ℂ} {w z : V} (hw : L w + (t * e w) • a = 0) (hγw : γ w = 0)
    (hew : e w = 1) (hz : L z + (t' * e z) • a = 0) (hγ : γ z = 0) (h0 : z ≠ 0) : t' = t := by
  have h1 : L (z - e z • w) + ((t' - t) * e z) • a = 0 := by
    have h2 : L w = -((t * e w) • a) := eq_neg_of_add_eq_zero_left hw
    have h3 : L z = -((t' * e z) • a) := eq_neg_of_add_eq_zero_left hz
    rw [map_sub, map_smul, h2, h3, hew, mul_one, smul_neg, smul_smul, sub_neg_eq_add, ← neg_smul,
      ← add_smul, ← add_smul]
    convert zero_smul ℂ a using 2
    ring
  have h4 := h.eq_zero hw hγw (hew ▸ one_ne_zero) h1
    (by rw [map_sub, map_smul, hγ, hγw, smul_zero, sub_zero])
    (by rw [map_sub, map_smul, hew, smul_eq_mul, mul_one, sub_self])
  have h5 : e z ≠ 0 := fun h5 => h0 (by simpa [h5] using h4.1)
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4.2).resolve_right h5)

variable [FiniteDimensional ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- **The determinant at the bad time.**  Let the time vary with the real function `r` of `z`, let
its imaginary part `k` and the coefficient `u` of the direction `d` be unknown, and let the gauge
condition and the phase of `z` be prescribed.  The determinant of this real system is `-r w` times a
positive number that does not depend on `r`. -/
theorem exists_det_eq {t : ℂ} {w : V} (hw : L w + (t * e w) • a = 0) (hγw : γ w = 0)
    (hew : e w = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : V →ₗ[ℝ] ℝ) (M : (V × ℂ) × ℝ →ₗ[ℝ] (V × ℂ) × ℝ),
      (∀ z u k, M ((z, u), k) =
        ((L z + (t * e z) • a + (r z + k * I) • a + u • d, γ z), (e z).im)) → M.det = -r w * c := by
  let A : (V × ℂ) × ℂ →ₗ[ℂ] V × ℂ :=
    ((L + (t • e).smulRight a) ∘ₗ LinearMap.fst ℂ V ℂ ∘ₗ LinearMap.fst ℂ (V × ℂ) ℂ +
      LinearMap.toSpanSingleton ℂ V a ∘ₗ LinearMap.snd ℂ (V × ℂ) ℂ +
      LinearMap.toSpanSingleton ℂ V d ∘ₗ LinearMap.snd ℂ V ℂ ∘ₗ LinearMap.fst ℂ (V × ℂ) ℂ).prod
    (γ ∘ₗ LinearMap.fst ℂ V ℂ ∘ₗ LinearMap.fst ℂ (V × ℂ) ℂ)
  have hA : ∀ z u τ, A ((z, u), τ) = (L z + (t * e z) • a + τ • a + u • d, γ z) := fun z u τ => rfl
  obtain ⟨c, hc, hdet⟩ := exists_det_eq_neg_mul (A := A) (p := e ∘ₗ LinearMap.fst ℂ V ℂ)
    (w := (w, 0))
    (by rw [hA, hw, hγw, zero_smul, zero_smul, add_zero, add_zero]; rfl) hew (by
      rintro ⟨z, u⟩ τ h0 he
      rw [hA] at h0
      have h1 := congrArg Prod.fst h0
      have h2 : γ z = 0 := congrArg Prod.snd h0
      have h3 : e z = 0 := he
      simp only [h3, mul_zero, zero_smul, add_zero, Prod.fst_zero] at h1
      have h4 := congrArg l h1
      rw [map_add, map_add, map_smul, map_smul, h.condition, h.condition_twist, smul_zero, zero_add,
        zero_add, map_zero, smul_eq_mul, mul_eq_zero, or_iff_left h.condition_ne] at h4
      rw [h4, zero_smul, add_zero] at h1
      obtain ⟨rfl, rfl⟩ := h.eq_zero hw hγw (hew ▸ one_ne_zero) h1 h2 h3
      exact ⟨Prod.ext rfl h4, rfl⟩)
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  refine ⟨c, hc, fun r M hM => ?_⟩
  have hMw : M ((w, 0), 0) = ((((r w : ℝ) : ℂ) • a, 0), 0) := by
    rw [hM, hw, hγw, hew]
    simp
  by_cases hr : r w = 0
  · rw [hr, neg_zero, zero_mul]
    by_contra hne
    have h1 := (LinearMap.equivOfDetNeZero M hne).injective (a₁ := ((w, 0), 0)) (a₂ := 0) (by
      rw [map_zero]
      refine hMw.trans ?_
      rw [hr, ofReal_zero, zero_smul]
      rfl)
    have h2 : w = 0 := congrArg (fun x => x.1.1) h1
    rw [h2, map_zero] at hew
    exact zero_ne_one hew
  -- a transvection makes `r` a multiple of the real part of `e`
  let f : Module.Dual ℝ ((V × ℂ) × ℝ) :=
    (reLm ∘ₗ e.restrictScalars ℝ - (r w)⁻¹ • r) ∘ₗ LinearMap.fst ℝ V ℂ ∘ₗ LinearMap.fst ℝ (V × ℂ) ℝ
  have hf : ∀ z u k, f ((z, u), k) = (e z).re - (r w)⁻¹ * r z := fun z u k => rfl
  have h1 := hdet (r w) (M ∘ₗ LinearMap.transvection f ((w, 0), 0)) fun ⟨z, u⟩ k => by
    rw [LinearMap.comp_apply, LinearMap.transvection.apply, map_add, map_smul, hMw, hM, hA, hf]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change L z + (t * e z) • a + (r z + k * I : ℂ) • a + u • d +
        ((e z).re - (r w)⁻¹ * r z) • ((r w : ℂ) • a) =
          L z + (t * e z) • a + ((r w : ℂ) * ((e z).re : ℂ) + k * I) • a + u • d
      rw [← algebraMap_smul ℂ ((e z).re - (r w)⁻¹ * r z) ((r w : ℂ) • a), smul_smul]
      have h2 : (r w : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
      have h3 : (r w : ℂ) * ((e z).re : ℂ) + k * I = (r z + k * I : ℂ) +
          algebraMap ℝ ℂ ((e z).re - (r w)⁻¹ * r z) * (r w : ℂ) := by
        simp only [coe_algebraMap, ofReal_sub, ofReal_mul, ofReal_inv]
        field_simp
        ring
      rw [h3, add_smul _ (algebraMap ℝ ℂ _ * _)]
      abel
    · simp
    · simp
  rw [LinearMap.det_comp, LinearMap.transvection.det, hf, hew, one_re, inv_mul_cancel₀ hr, sub_self,
    add_zero, mul_one] at h1
  exact h1

end IsTwistPencil

end ComparisonTheorems.Walker
