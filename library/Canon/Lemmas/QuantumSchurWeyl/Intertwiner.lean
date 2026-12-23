/-
Maps between tensor powers that commute with the action of quantum sl_N.
-/
import Canon.Lemmas.QuantumSchurWeyl.SpecialTorus

/-!
# Intertwiners between tensor powers for the quantum group of `sl_N`

Let `q ≠ 0` be no root of unity.  A map from the words of length `n` to those of length `m` is an
intertwiner when it commutes with the torus ratios of neighbouring letters and with the raising
and lowering operators.

* `QuantumSchurWeyl.eq_zero_of_commute_torus`: it is zero unless `N` divides `n - m`.
* `QuantumSchurWeyl.exists_rep_eq_of_commute`: for `n = m` it is the action of an element of the
  Hecke algebra.
-/

namespace QuantumSchurWeyl

open HeckeAlgebraB HeckeAlgebraB.TensorRep

variable {K : Type*} [Field K] {N n m : ℕ} {q : K}

/-- A map that commutes with the torus ratios vanishes between lengths that are incongruent
modulo `N`. -/
theorem eq_zero_of_commute_torus (hq : q ≠ 0) (hroot : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (hN : 0 < N)
    (hnm : ¬ (N : ℤ) ∣ (n : ℤ) - m)
    (X : ((Fin n → Fin N) →₀ K) →ₗ[K] ((Fin m → Fin N) →₀ K))
    (hK : ∀ a b : Fin N, (b : ℕ) = a + 1 →
      X ∘ₗ diagonal (fun g => q ^ ((letterCount g a : ℤ) - letterCount g b)) =
        diagonal (fun g => q ^ ((letterCount g a : ℤ) - letterCount g b)) ∘ₗ X) :
    X = 0 := by
  refine hom_ext_bas fun f => Finsupp.ext fun g => ?_
  by_contra hne
  refine hnm ⟨(letterCount f ⟨0, hN⟩ : ℤ) - letterCount g ⟨0, hN⟩, ?_⟩
  refine (letterCount_sub_const (fun a b hab => ?_) _).symm
  have h := congrArg (fun A => A (bas f) g) (hK a b hab)
  simp only [LinearMap.comp_apply, diagonal_bas, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  have hd : ∀ (φ : (Fin m → Fin N) → K) (y : (Fin m → Fin N) →₀ K),
      diagonal φ y g = φ g * y g := by
    intro φ y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp [map_add, hy, hz, mul_add]
    | single w c =>
      rw [show Finsupp.single w c = c • bas w by simp [bas], map_smul, diagonal_bas]
      by_cases hw : w = g
      · subst hw
        simp [bas, mul_comm]
      · simp [bas, Finsupp.single_eq_of_ne (Ne.symm hw)]
  rw [hd] at h
  exact zpow_injective_of_root hq hroot (mul_right_cancel₀ hne h)

/-- An endomorphism of tensor space that commutes with the torus ratios and with the raising and
lowering operators is the action of an element of the Hecke algebra. -/
theorem exists_rep_eq_of_commute (hq : q ≠ 0) (hroot : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) {t : K}
    (ht : q * q = t) (X : Module.End K ((Fin n → Fin N) →₀ K))
    (hK : ∀ a b : Fin N, (b : ℕ) = a + 1 →
      Commute X (diagonal fun g => q ^ ((letterCount g a : ℤ) - letterCount g b)))
    (hE : ∀ a b : Fin N, (b : ℕ) = a + 1 → Commute X (raise q a b))
    (hF : ∀ a b : Fin N, (b : ℕ) = a + 1 → Commute X (lower q a b)) :
    ∃ x : HeckeAlgebraB K (t - 1) t n,
      rep (I := Fin N) t q (fun _ => t) ht (fun _ => Or.inl rfl) n x = X := by
  subst ht
  have h : X ∈ exchangeAlgebra q := by
    refine (mem_exchangeAlgebra_iff hq hroot).2 fun x hx => ?_
    have hX : ∀ {y : Module.End K ((Fin n → Fin N) →₀ K)}, Commute X y →
        y ∈ Subalgebra.centralizer K {X} :=
      fun hy => (Subalgebra.mem_centralizer_iff K).2 (by rintro _ rfl; exact hy.eq)
    have hle := actionAlgebra_le hq hroot (Subalgebra.centralizer K {X})
      (fun a b hab => hX (hK a b hab)) (fun a b hab => hX (hE a b hab))
      (fun a b hab => hX (hF a b hab))
    exact (Subalgebra.mem_centralizer_iff K).1 (hle hx) X rfl
  rw [exchangeAlgebra_eq_range hq] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx⟩

end QuantumSchurWeyl
