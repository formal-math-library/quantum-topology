import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.SmoothIntegerSurgery
import Canon.Other.Proofs.Lemmas.Manifold.CyclicLift.CircleCover
import Canon.Other.Proofs.Lemmas.Manifold.CyclicLift.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.RealLift

/-!
# Comparing maps to the circle with surjective degree

In zero surgery on a knot two maps to the circle with surjective degree on loops differ, up to
inversion, by a real function. Hence the fibre of one lifts to the cyclic cover of the other as the
zero set of a function a bounded distance from the height, which separates the two ends.

## Main results

* `Canon.exists_exp_mul_eq_zpow`
* `Canon.IsZeroSurgery.exists_exp_mul_eq_zpow`
* `Canon.CircleCover.exists_bound_height_add`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

/-- Two maps onto the integers of a group with infinite cyclic abelianization differ by a sign. -/
theorem exists_sign_of_surjective {G : Type*} [Group G]
    (e : Abelianization G ≃* Multiplicative ℤ) {φ ψ : G →* Multiplicative ℤ}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ ∀ g, (φ g).toAdd = sgn * (ψ g).toAdd := by
  have key : ∀ χ : G →* Multiplicative ℤ, Function.Surjective χ →
      ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ ∀ g, (χ g).toAdd = m * (e (Abelianization.of g)).toAdd := by
    intro χ hχ
    let χ' := (Abelianization.lift χ).comp e.symm.toMonoidHom
    have h : ∀ g, χ g = χ' (e (Abelianization.of g)) := fun g => by simp [χ']
    have hm : ∀ n : Multiplicative ℤ,
        (χ' n).toAdd = (χ' (Multiplicative.ofAdd 1)).toAdd * n.toAdd := fun n => by
      conv_lhs => rw [show n = Multiplicative.ofAdd (1 : ℤ) ^ n.toAdd by
        simp [← ofAdd_zsmul]]
      rw [map_zpow, toAdd_zpow, smul_eq_mul, mul_comm]
    refine ⟨(χ' (Multiplicative.ofAdd 1)).toAdd, ?_, fun g => by rw [h, hm]⟩
    obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd 1)
    exact Int.eq_one_or_neg_one_of_mul_eq_one (u := (χ' (Multiplicative.ofAdd 1)).toAdd)
      (v := (e (Abelianization.of g)).toAdd) (by rw [← hm, ← h, hg, toAdd_ofAdd])
  obtain ⟨m, hm, hφm⟩ := key φ hφ
  obtain ⟨m', hm', hψm⟩ := key ψ hψ
  refine ⟨m * m', ?_, fun g => ?_⟩
  · rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl <;> simp
  · rw [hφm, hψm, ← mul_assoc, mul_assoc m m', show m' * m' = 1 by
      rcases hm' with rfl | rfl <;> simp, mul_one]

variable {N : Type} [TopologicalSpace N]

/-- Maps to the circle with surjective degree, on a space whose first homology is infinite cyclic,
differ up to inversion by a real function. -/
theorem exists_exp_mul_eq_zpow [PathConnectedSpace N] [LocallyPathConnectedSpace N] {x₀ : N}
    (e : Abelianization (FundamentalGroup N x₀) ≃* Multiplicative ℤ) (φ g : C(N, Circle))
    (hφ : Function.Surjective (circleDegreeHom φ x₀))
    (hg : Function.Surjective (circleDegreeHom g x₀)) :
    ∃ (sgn : ℤ) (h : C(N, ℝ)), (sgn = 1 ∨ sgn = -1) ∧
      ∀ x, Circle.exp (h x) * φ x = g x ^ sgn := by
  obtain ⟨sgn, hsgn, hdeg⟩ := exists_sign_of_surjective e hφ hg
  let q : C(N, Circle) := ⟨fun x => g x ^ sgn / φ x, by fun_prop⟩
  let T := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)
  obtain ⟨h, hh⟩ := FibredClass.exists_real_lift (⟨fun x => T.symm (q x), by fun_prop⟩) x₀
    fun γ θ hθ => by
      have hθ' : ∀ s, Circle.exp (2 * Real.pi * θ s) = q (γ s) := fun s => by
        rw [← T.apply_symm_apply (q (γ s)), ← show ((θ s : UnitAddCircle)) = T.symm (q (γ s))
          from hθ s]
        simp [T, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      obtain ⟨L, k, hL, hk⟩ := exists_loop_lift g γ
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
        (show ((θ 1 - θ 0 : ℝ) : UnitAddCircle) = 0 by
          rw [AddCircle.coe_sub, hθ, hθ, γ.target, γ.source, sub_self])
      rw [zsmul_eq_mul, mul_one] at hm
      have hφγ := circleDegreeHom_of_lift φ (p := γ)
        ⟨fun s => sgn * L s - 2 * Real.pi * θ s, by fun_prop⟩ (k := sgn * k - m)
        (fun s => by
          show Circle.exp (sgn * L s - 2 * Real.pi * θ s) = φ (γ s)
          rw [Circle.exp_sub, ← smul_eq_mul (sgn : ℝ), Int.cast_smul_eq_zsmul, Circle.exp_zsmul,
            hL, hθ']
          exact div_div_self' _ _)
        (by
          push_cast
          simp only [ContinuousMap.coe_mk]
          linear_combination (sgn : ℝ) * hk + 2 * Real.pi * hm)
      have h1 := hdeg (FundamentalGroup.fromPath (.mk γ))
      rw [hφγ, circleDegreeHom_of_lift g L hL hk, toAdd_ofAdd, toAdd_ofAdd] at h1
      have h2 : m = 0 := by linarith
      rw [h2, Int.cast_zero] at hm
      linarith
  refine ⟨sgn, ⟨fun x => 2 * Real.pi * h x, by fun_prop⟩, hsgn, fun x => ?_⟩
  have h1 : T (h x : UnitAddCircle) = q x := by rw [hh]; exact T.apply_symm_apply _
  simp only [T, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one] at h1
  show Circle.exp (2 * Real.pi * h x) * φ x = _
  rw [h1]
  exact div_mul_cancel _ _

/-- In zero surgery on a knot two maps to the circle with surjective degree differ up to inversion
by a real function. -/
theorem IsZeroSurgery.exists_exp_mul_eq_zpow [T2Space N] {K : Knot}
    (hN : IsZeroSurgery K.1.sphereImage N) [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    {x₀ : N} (φ g : C(N, Circle))
    (hφ : Function.Surjective (circleDegreeHom φ x₀))
    (hg : Function.Surjective (circleDegreeHom g x₀)) :
    ∃ (sgn : ℤ) (h : C(N, ℝ)), (sgn = 1 ∨ sgn = -1) ∧
      ∀ x, Circle.exp (h x) * φ x = g x ^ sgn := by
  obtain ⟨a⟩ := IsRationalSurgery.nonempty_abelianization_mulEquiv (K := K) (p := 0) (q := 1)
    isCoprime_one_right (N := N) (by simpa [IsZeroSurgery] using hN) x₀
  exact Canon.exists_exp_mul_eq_zpow a φ g hφ hg

/-- Over a compact base the zero set of a corrected height separates the two ends. -/
theorem CircleCover.exists_bound_height_add [CompactSpace N] (φ : C(N, Circle)) (h : C(N, ℝ)) :
    ∃ B, ∀ e, (B < height φ e → 0 < height φ e + h (proj φ e)) ∧
      (height φ e < -B → height φ e + h (proj φ e) < 0) := by
  obtain ⟨B, hB⟩ := (isCompact_range h.continuous.abs).bddAbove
  refine ⟨B, fun e => ?_⟩
  have := abs_le.1 (hB ⟨proj φ e, rfl⟩)
  exact ⟨fun _ => by linarith [this.1, this.2], fun _ => by linarith [this.1, this.2]⟩

end Canon

end
