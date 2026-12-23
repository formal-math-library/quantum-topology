import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Euler

/-!
# A negative twist has no functions

On a curve with two charts a function on the first chart that, multiplied by a positive power of
the coordinate, extends to the second chart is zero.

* `ClassicalLanglands.Picard.TwoChartCurve.eq_zero_of_pow_mul_eq`: the statement over the field.
* `ClassicalLanglands.Picard.TwoChartCurve.eq_zero_of_coord_pow_mul_eq`: the statement for families
  of functions.
-/

open TensorProduct Polynomial

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k)

/-- The functions on the first chart that extend to the second form a finite-dimensional space. -/
theorem finite_globalFunctions :
    Module.Finite k ((LinearMap.range C.i₁.toLinearMap).comap C.i₀.toLinearMap) := by
  have hfin := (Bundle.trivial C k).finite_ker
  let f : LinearMap.ker (Bundle.trivial C k).cech →ₗ[k] C.A₀ :=
    (TensorProduct.lid k C.A₀).toLinearMap ∘ₗ LinearMap.fst k _ _ ∘ₗ
      (LinearMap.ker (Bundle.trivial C k).cech).subtype
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range f) fun a ⟨b, hb⟩ ↦ ?_
  refine ⟨⟨((1 : k) ⊗ₜ[k] a, -((1 : k) ⊗ₜ[k] b)), LinearMap.mem_ker.2 ?_⟩,
    (TensorProduct.lid_tmul _ _).trans (one_smul k a)⟩
  refine (LinearMap.coprod_apply _ _ _).trans ?_
  refine (congrArg₂ (· + ·) (Algebra.TensorProduct.map_tmul _ _ _ _)
    ((map_neg (C.res₁ k) _).trans (congrArg _ (Algebra.TensorProduct.map_tmul _ _ _ _)))).trans ?_
  rw [show C.i₁ b = C.i₀ a from hb]
  exact add_neg_cancel _

/-- A function on the first chart whose product with a positive power of the coordinate extends to
the second chart vanishes. -/
theorem eq_zero_of_pow_mul_eq {j : ℕ} (hj : 0 < j) {a₀ : C.A₀} {a₁ : C.A₁}
    (h : C.i₀ C.t ^ j * C.i₀ a₀ = C.i₁ a₁) : a₀ = 0 := by
  let V := (LinearMap.range C.i₁.toLinearMap).comap C.i₀.toLinearMap
  have : Module.Finite k V := C.finite_globalFunctions
  by_contra h0
  let N := Module.finrank k V
  have hmem : ∀ i : Fin (N + 1), C.t ^ (i : ℕ) * a₀ ^ N ∈ V := fun i ↦ by
    have hi : (i : ℕ) ≤ j * N := (Nat.lt_succ_iff.1 i.2).trans (Nat.le_mul_of_pos_left N hj)
    refine ⟨C.s ^ (j * N - i) * a₁ ^ N, ?_⟩
    change C.i₁ _ = C.i₀ _
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, ← h, mul_pow, ← pow_mul, ← mul_assoc]
    congr 1
    nth_rw 2 [← Nat.sub_add_cancel hi]
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm (C.i₁ C.s), C.mul_eq_one, one_pow, one_mul]
  have hx : LinearIndependent k fun i : Fin (N + 1) ↦ (⟨_, hmem i⟩ : V) := by
    refine LinearIndependent.of_comp V.subtype ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : aeval C.t (∑ i : Fin (N + 1), monomial (i : ℕ) (g i)) = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right (pow_ne_zero N h0)
      rw [← hg, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [aeval_monomial, ← Algebra.smul_def, smul_mul_assoc]
        rfl
    have h2 := congrArg (coeff · i) (transcendental_iff.1 C.transcendental₀ _ h1)
    simpa [coeff_monomial, Fin.val_inj] using h2
  have := hx.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

/-- Over an algebra too, a function on the first chart whose product with a positive power of the
coordinate extends to the second chart vanishes. -/
theorem eq_zero_of_coord_pow_mul_eq {R : Type u} [CommRing R] [Algebra k R] {j : ℕ} (hj : 0 < j)
    {p : R ⊗[k] C.A₀} {q : R ⊗[k] C.A₁}
    (h : (C.coord R : R ⊗[k] C.A) ^ j * C.res₀ R p = C.res₁ R q) : p = 0 := by
  let π := (LinearMap.range C.i₁.toLinearMap).mkQ
  let φ : C.A₀ →ₗ[k] C.A ⧸ LinearMap.range C.i₁.toLinearMap :=
    π ∘ₗ LinearMap.mulLeft k (C.i₀ C.t ^ j) ∘ₗ C.i₀.toLinearMap
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun a ha ↦ by
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
    exact C.eq_zero_of_pow_mul_eq hj hb.symm
  refine Module.Flat.lTensor_preserves_injective_linearMap (M := R) φ hφ ?_
  have h₀ : ∀ x : R ⊗[k] C.A₀, φ.lTensor R x =
      π.lTensor R ((C.coord R : R ⊗[k] C.A) ^ j * C.res₀ R x) := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add, mul_add, map_add]
    | tmul r a => simp [φ, coord]
  have h₁ : ∀ y : R ⊗[k] C.A₁, π.lTensor R (C.res₁ R y) = 0 := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul r b =>
      have hb : π (C.i₁ b) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨b, rfl⟩
      simp [hb]
  rw [h₀, h, h₁, map_zero]

end ClassicalLanglands.Picard.TwoChartCurve
