import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.FrameChanges

/-!
# Constant changes of level frames

The matrices over the polynomials modulo a positive power of the variable are the sum of the
constant matrices and of a nilpotent ideal.

## Main results

* `SatakeTheory.MainEquivalence.exists_isCompl_levelAlgebra`
-/

open Polynomial

namespace SatakeTheory.MainEquivalence

variable (k : Type*) [Field k] {N : ℕ} (ℓ : ℕ)

instance : Module.Finite k (LevelAlgebra k N ℓ) :=
  have : Module.Finite k (k[X] ⧸ Ideal.span {(X : k[X]) ^ N}) := (monic_X_pow N).finite_quotient
  Module.Finite.matrix

instance : IsScalarTower k (LevelAlgebra k N ℓ) (LevelAlgebra k N ℓ) :=
  ⟨Matrix.smul_mul⟩

/-- **The changes of level frames** are the sum of the constant matrices and a nilpotent ideal. -/
theorem exists_isCompl_levelAlgebra (hN : 0 < N) :
    ∃ (I : Ideal (LevelAlgebra k N ℓ)) (_ : I.IsTwoSided)
      (s : Matrix (Fin ℓ) (Fin ℓ) k →ₐ[k] LevelAlgebra k N ℓ), IsNilpotent I ∧
        Function.Injective s ∧ IsCompl (LinearMap.range s.toLinearMap) (I.restrictScalars k) := by
  let Q := k[X] ⧸ Ideal.span {(X : k[X]) ^ N}
  let π : Q →ₐ[k] k := Ideal.Quotient.liftₐ _ (aeval 0) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [hN.ne']
  let p : LevelAlgebra k N ℓ →ₐ[k] Matrix (Fin ℓ) (Fin ℓ) k := π.mapMatrix
  let s : Matrix (Fin ℓ) (Fin ℓ) k →ₐ[k] LevelAlgebra k N ℓ := (Algebra.ofId k Q).mapMatrix
  have hps (b) : p (s b) = b := by
    ext i j
    simp [p, s, Algebra.ofId_apply]
  let J : Ideal Q := Ideal.span {Ideal.Quotient.mk _ X}
  have hJ : J ^ N = ⊥ := by
    rw [Ideal.span_singleton_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton_self _), Ideal.span_singleton_eq_bot]
  have hπ (a : Q) (ha : π a = 0) : a ∈ J := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have ha' : aeval (0 : k) a = 0 := ha
    obtain ⟨b, rfl⟩ := X_dvd_iff.2 ((coeff_zero_eq_aeval_zero a).trans ha')
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  refine ⟨RingHom.ker p, inferInstance, s, ⟨N, ?_⟩, Function.LeftInverse.injective hps, ?_⟩
  · have h (m : ℕ) : ∀ x ∈ RingHom.ker p ^ m, ∀ i j, x i j ∈ J ^ m := by
      induction m with
      | zero => exact fun x _ i j => by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
      | succ m ih =>
        intro x hx i j
        rw [Submodule.pow_succ] at hx ⊢
        refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb =>
          (J ^ m * J).add_mem ha hb
        rw [Matrix.mul_apply]
        exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih a ha i l)
          (hπ _ (congrFun (congrFun (show p b = 0 from hb) l) j))
    exact eq_bot_iff.2 fun x hx => Matrix.ext fun i j => by simpa [hJ] using h N x hx i j
  · refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
    · rintro _ ⟨b, rfl⟩ hb
      have : p (s b) = 0 := hb
      rw [hps] at this
      simp [this]
    · exact Submodule.mem_sup.2 ⟨s (p x), ⟨p x, rfl⟩, x - s (p x), by
        change p (x - s (p x)) = 0
        rw [map_sub, hps, sub_self], add_sub_cancel _ _⟩

end SatakeTheory.MainEquivalence
