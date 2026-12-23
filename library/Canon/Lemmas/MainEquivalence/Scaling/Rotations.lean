import Canon.Lemmas.MainEquivalence.Scaling.SmoothScaling

/-!
# Rotations of Laurent polynomials

Let an endomorphism of an algebra of Laurent polynomials fix the coefficients and multiply the
variable by a constant `ζ`. It multiplies the terms of degree `i` by `ζ ^ i`, and it fixes the
elements killed by the derivation along the variable. On a map that multiplies coordinates by powers
of the variable this derivation is the Euler field of the coordinates.

## Main results

* `LaurentPolynomial.map_single_of_map_T`
* `LaurentPolynomial.map_eq_of_conj_eq_zero`
* `LaurentPolynomial.conj_of_scaling`
-/

noncomputable section

open LaurentPolynomial

namespace LaurentPolynomial

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {e : A[T;T⁻¹] ≃ₐ[k] B} {t : B →ₐ[k] B} {ζ : kˣ}

/-- An algebra map that multiplies the variable by a constant. -/
theorem map_single_of_map_T (h₁ : ∀ r, t (e (C r)) = e (C r)) (h₂ : t (e (T 1)) = (ζ : k) • e (T 1))
    (i : ℤ) (r : A) : t (e (.single i r)) = ((ζ ^ i : kˣ) : k) • e (.single i r) := by
  let f : Multiplicative ℤ →* B := (t.toMonoidHom.comp e.toAlgHom.toMonoidHom).comp
    (AddMonoidAlgebra.of A ℤ)
  let g : Multiplicative ℤ →* B :=
    { toFun := fun i => ((ζ ^ i.toAdd : kˣ) : k) • e (T i.toAdd)
      map_one' := by simp
      map_mul' := fun i j => by
        rw [toAdd_mul, zpow_add, T_add, map_mul, Units.val_mul, smul_mul_smul_comm] }
  have h : f = g := MonoidHom.ext_mint (by simpa [f, g] using h₂)
  have hi : t (e (T i)) = ((ζ ^ i : kˣ) : k) • e (T i) := DFunLike.congr_fun h (.ofAdd i)
  rw [show (.single i r : A[T;T⁻¹]) = C r * T i from single_eq_C_mul_T r i, map_mul, map_mul, h₁,
    hi, mul_smul_comm]

/-- Such a map is bijective. -/
theorem bijective_of_map_T (h₁ : ∀ r, t (e (C r)) = e (C r))
    (h₂ : t (e (T 1)) = (ζ : k) • e (T 1)) : Function.Bijective t := by
  have h (f : A[T;T⁻¹]) (i : ℤ) :
      (e.symm (t (e f))).coeff i = ((ζ ^ i : kˣ) : k) • f.coeff i := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single j r =>
      rw [map_single_of_map_T h₁ h₂, map_smul, e.symm_apply_apply, AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hj
      · rw [hj]
      · simp
  refine ⟨(injective_iff_map_eq_zero t).2 fun b hb => ?_, fun b => ?_⟩
  · obtain ⟨f, rfl⟩ := e.surjective b
    refine (congrArg e (AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_))).trans (map_zero e)
    have h' := (h f i).symm.trans (congrArg (fun b => (e.symm b).coeff i) hb)
    rw [map_zero] at h'
    exact (smul_eq_zero_iff_eq (ζ ^ i)).1 h'
  · obtain ⟨f, rfl⟩ := e.surjective b
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add f g hf hg =>
      obtain ⟨⟨b, hb⟩, c, hc⟩ := hf, hg
      exact ⟨b + c, by rw [map_add, map_add, hb, hc]⟩
    | single i r =>
      refine ⟨((ζ ^ (-i) : kˣ) : k) • e (.single i r), ?_⟩
      rw [map_smul, map_single_of_map_T h₁ h₂, smul_smul, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- An element killed by the derivation along the variable is fixed. -/
theorem map_eq_of_conj_eq_zero [CharZero k] (h₁ : ∀ r, t (e (C r)) = e (C r)) {b : B}
    (hb : (extendDerivation (0 : Derivation k A A) 1).conj e b = 0) : t b = b := by
  obtain ⟨f, rfl⟩ := e.surjective b
  replace hb : extendDerivation (0 : Derivation k A A) 1 f = 0 :=
    e.injective ((Derivation.conj_apply e _ f).symm.trans (hb.trans (map_zero e).symm))
  have h (f : A[T;T⁻¹]) (i : ℤ) :
      (extendDerivation (0 : Derivation k A A) 1 f).coeff i = i • f.coeff i := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single j r =>
      rw [extendDerivation_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with hj
      · simp [hj]
      · simp
  have hf : f = .single 0 (f.coeff 0) := by
    ext i
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hi
    · rw [hi]
    · have h' := (h f i).symm.trans (congrArg (fun g => g.coeff i) hb)
      have hk : ((i : k)⁻¹ : k) • i • f.coeff i = f.coeff i := by
        rw [← Int.cast_smul_eq_zsmul k, smul_smul,
          inv_mul_cancel₀ (Int.cast_ne_zero.2 (Ne.symm hi)), one_smul]
      rw [← hk, h']
      exact smul_zero _
  rw [hf]
  exact h₁ _

section Scaling

variable {n : ℕ} {x : Fin n → A} (hx : Function.Surjective (MvPolynomial.aeval (R := k) x))
  {f : A →ₐ[k] B} {m : ℤ} {c : Fin n → ℤ} (hf : ∀ q, f (x q) = e (.single (m * c q) (x q)))

include hx hf

/-- A map that scales coordinates is undone where the variable is one. -/
theorem eval₂_symm_of_scaling (r : A) : eval₂ (.id A) 1 (e.symm (f r)) = r := by
  obtain ⟨r, rfl⟩ := hx r
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes]
    exact eval₂_C _ _ _
  | add r s hr hs => simp only [map_add, hr, hs]
  | mul_X r q hr =>
    rw [map_mul, map_mul, map_mul, map_mul, hr, MvPolynomial.aeval_X, hf, e.symm_apply_apply,
      single_eq_C_mul_T, eval₂_C_mul_T, one_zpow, Units.val_one, mul_one]
    rfl

/-- The derivation along the variable on such a map. -/
theorem conj_of_scaling {E : Derivation k A A} (hE : ∀ q, E (x q) = c q • x q) (r : A) :
    (extendDerivation (0 : Derivation k A A) 1).conj e (f r) = m • f (E r) := by
  obtain ⟨r, rfl⟩ := hx r
  induction r using MvPolynomial.induction_on with
  | C c => simp [← MvPolynomial.algebraMap_eq]
  | add r s hr hs => simp only [map_add, hr, hs, smul_add]
  | mul_X r q hr =>
    have hq : (extendDerivation (0 : Derivation k A A) 1).conj e (f (x q)) = m • f (E (x q)) := by
      rw [hf, hE, map_zsmul, hf, Derivation.conj_apply, extendDerivation_single, smul_smul,
        ← map_zsmul, AddMonoidAlgebra.smul_single]
      simp
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, hr, MvPolynomial.aeval_X, hq,
      smul_add, mul_smul_comm]

end Scaling

end LaurentPolynomial
end
