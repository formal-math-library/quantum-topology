import Canon.Other.Proofs.Lemmas.KnotPolynomial.FittingIdeal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Div

/-!
# Modules over the group ring of an infinite cyclic group

An isomorphism `a` of a group with the infinite cyclic group turns its integral group ring into
`ℤ[T;T⁻¹]`. An additive map that carries one generator to the variable is semilinear along this
isomorphism, and semilinear isomorphisms carry Fitting ideals along.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Canon

/-- A surjective semilinear map carries the Fitting ideal into that of its target. -/
theorem map_fittingIdeal_le_of_semilinear {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (e : R →+* S) (g : M →+ N)
    (hg : ∀ (r : R) (m : M), g (r • m) = e r • g m) (hsurj : Function.Surjective g) :
    (fittingIdeal R M).map e ≤ fittingIdeal S N := by
  rw [fittingIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨n, x, A, hx, hA, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨n, g ∘ x, e.mapMatrix A, ?_, fun k => ?_, (e.map_det A).symm⟩
  · refine Submodule.eq_top_iff'.2 fun y => ?_
    obtain ⟨m, rfl⟩ := hsurj y
    obtain ⟨c, rfl⟩ :=
      (Submodule.mem_span_range_iff_exists_fun R).1 (hx ▸ Submodule.mem_top (x := m))
    exact (Submodule.mem_span_range_iff_exists_fun S).2 ⟨e ∘ c, by simp [map_sum, hg]⟩
  · simpa [map_sum, hg] using congrArg g (hA k)

/-- A semilinear isomorphism carries the Fitting ideal onto that of its target. -/
theorem fittingIdeal_eq_map_of_semilinear {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (e : R ≃+* S) (g : M ≃+ N)
    (hg : ∀ (r : R) (m : M), g (r • m) = e r • g m) :
    fittingIdeal S N = (fittingIdeal R M).map e := by
  refine le_antisymm (fun s hs => ?_)
    (map_fittingIdeal_le_of_semilinear e.toRingHom g.toAddMonoidHom hg g.surjective)
  have h := map_fittingIdeal_le_of_semilinear e.symm.toRingHom g.symm.toAddMonoidHom
    (fun r m => g.injective (by
      show g (g.symm (r • m)) = g (e.symm r • g.symm m)
      rw [hg, RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]))
    g.symm.surjective (Ideal.mem_map_of_mem _ hs)
  rw [← e.apply_symm_apply s]
  exact Ideal.mem_map_of_mem _ h

/-- The Laurent polynomials that vanish at one are the multiples of `T - 1`. -/
theorem ker_eval₂_one : RingHom.ker (eval₂ (RingHom.id ℤ) 1) =
    Ideal.span {(LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) - 1} := by
  refine le_antisymm (fun p hp => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  · obtain ⟨n, q, hq⟩ := p.exists_T_pow
    have hq1 : q.IsRoot 1 := by
      have h := congrArg (eval₂ (RingHom.id ℤ) 1) hq
      rw [map_mul, RingHom.mem_ker.1 hp, zero_mul, eval₂_toLaurent] at h
      simpa [Polynomial.IsRoot, Polynomial.eval₂_id] using h
    obtain ⟨c, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hq1
    refine Ideal.mem_span_singleton.2
      ⟨Polynomial.toLaurent c * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
    rw [← mul_assoc, show (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) - 1 =
      Polynomial.toLaurent (Polynomial.X - Polynomial.C 1) by simp, ← map_mul, hq, mul_T_assoc,
      add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  · simp [RingHom.mem_ker]

variable {H : Type*} [CommGroup H] (a : H ≃* Multiplicative ℤ)

/-- The group ring of an infinite cyclic group, as the Laurent polynomials in a variable for the
chosen generator. -/
def groupRingEquivLaurent : MonoidAlgebra ℤ H ≃ₐ[ℤ] ℤ[T;T⁻¹] :=
  AlgEquiv.ofAlgHom
    (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] H
      ((AddMonoidAlgebra.of ℤ ℤ).comp a.toMonoidHom))
    (AddMonoidAlgebra.lift ℤ (MonoidAlgebra ℤ H) ℤ
      ((MonoidAlgebra.of ℤ H).comp a.symm.toMonoidHom))
    (AddMonoidAlgebra.algHom_ext (fun n => by
      rw [AlgHom.comp_apply, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply,
        MonoidAlgebra.lift_of]
      show AddMonoidAlgebra.of ℤ ℤ (a (a.symm (Multiplicative.ofAdd n))) = _
      rw [MulEquiv.apply_symm_apply]
      rfl) (Subsingleton.elim _ _))
    (MonoidAlgebra.algHom_ext (fun h => by
      rw [AlgHom.comp_apply, MonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply,
        AddMonoidAlgebra.lift_of]
      show MonoidAlgebra.of ℤ H (a.symm (a h)) = _
      rw [MulEquiv.symm_apply_apply]
      rfl) (Subsingleton.elim _ _))

theorem groupRingEquivLaurent_of (h : H) :
    groupRingEquivLaurent a (MonoidAlgebra.of ℤ H h) = LaurentPolynomial.T (a h).toAdd := by
  show MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] H _ (MonoidAlgebra.of ℤ H h) = _
  rw [MonoidAlgebra.lift_of]
  rfl

/-- An additive map that carries the generator to the action of a unit is semilinear along any
ring homomorphism that carries the generator to that unit. -/
theorem semilinear_of_generator {S M N : Type*} [CommRing S] [AddCommGroup M]
    [Module (MonoidAlgebra ℤ H) M] [AddCommGroup N] [Module S N] (σ : MonoidAlgebra ℤ H →+* S)
    (g : M →+ N)
    (hg : ∀ m, g (MonoidAlgebra.of ℤ H (a.symm (Multiplicative.ofAdd 1)) • m) =
      σ (MonoidAlgebra.of ℤ H (a.symm (Multiplicative.ofAdd 1))) • g m)
    (r : MonoidAlgebra ℤ H) : ∀ m : M, g (r • m) = σ r • g m := by
  induction r using MonoidAlgebra.induction_on with
  | of h =>
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, a.symm (Multiplicative.ofAdd 1) ^ n = h :=
      ⟨(a h).toAdd, a.injective (Multiplicative.toAdd.injective (by simp))⟩
    generalize a.symm (Multiplicative.ofAdd 1) = g₁ at hg
    have hinv : ∀ m, g (MonoidAlgebra.of ℤ H g₁⁻¹ • m) =
        σ (MonoidAlgebra.of ℤ H g₁⁻¹) • g m := fun m => by
      conv_rhs => rw [show m = MonoidAlgebra.of ℤ H g₁ • MonoidAlgebra.of ℤ H g₁⁻¹ • m by
        rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]]
      rw [hg, smul_smul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_smul]
    induction n using Int.induction_on with
    | zero => intro m; rw [zpow_zero, map_one, one_smul, map_one, one_smul]
    | succ n ih =>
      intro m
      rw [zpow_add_one, map_mul, mul_smul, ih, hg, map_mul, mul_smul]
    | pred n ih =>
      intro m
      rw [zpow_sub_one, map_mul, mul_smul, ih, hinv, map_mul, mul_smul]
  | add x y hx hy => intro m; rw [add_smul, map_add, hx, hy, map_add, add_smul]
  | smul k x hx =>
    intro m
    rw [zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul, hx, map_mul, map_intCast,
      mul_smul, Int.cast_smul_eq_zsmul]

end Canon
