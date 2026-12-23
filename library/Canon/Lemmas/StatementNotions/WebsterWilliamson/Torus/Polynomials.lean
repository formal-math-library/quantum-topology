import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Evaluation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.LinearForm
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Polynomials on the Lie algebra of a torus

The characters of a torus are linear polynomials. The cohomology of its classifying space is the
ring of polynomials, with the variables in degree two. This file contains the algebra for the
cohomology of closed substacks of a linear stack: groups that are given by their values at the
cocharacters are polynomials, compatibly with restriction.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.exists_equiv_of_hasValues`: groups that are given by their
  values.
* `StatementNotions.WebsterWilliamson.Edge.exists_natural_equiv_killCompl`: polynomials modulo a
  variable.
-/

open MvPolynomial

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {κ : Type} {R : Type} [CommRing R]

section EvenPolynomials

theorem evenPolynomials_eq_bot_of_odd {a : ℤ} (ha : Odd a) : evenPolynomials κ R a = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun p hp ↦ ?_
  ext d
  rw [coeff_zero]
  by_contra h
  exact Int.not_even_iff_odd.2 ha (hp h ▸ weight_two d ▸ even_two_mul _)

theorem aeval_mem_evenPolynomials {τ : Type} {g : κ → MvPolynomial τ R}
    (hg : ∀ l, g l ∈ evenPolynomials τ R 2) {a : ℤ} {p : MvPolynomial κ R}
    (hp : p ∈ evenPolynomials κ R a) : aeval g p ∈ evenPolynomials τ R a := by
  refine IsWeightedHomogeneous.induction_on (motive := fun p _ ↦ aeval g p ∈ evenPolynomials τ R a)
    (by simp) (fun p q _ _ hp hq ↦ by simpa using add_mem hp hq) (fun d r hd ↦ ?_) hp
  rw [aeval_monomial]
  refine IsWeightedHomogeneous.C_mul ?_ r
  have h := IsWeightedHomogeneous.prod d.support (fun l ↦ g l ^ d l) (fun l ↦ d l • (2 : ℤ))
    fun l _ ↦ (hg l).pow (d l)
  rwa [← hd]

theorem mem_of_X_mul_mem {a : ℤ} {p : MvPolynomial κ R} {l : κ}
    (hp : X l * p ∈ evenPolynomials κ R a) : p ∈ evenPolynomials κ R (a - 2) := by
  intro d hd
  have h := hp (d := Finsupp.single l 1 + d) (by rwa [coeff_X_mul])
  rw [map_add, Finsupp.weight_single, one_smul] at h
  lia

end EvenPolynomials

section LinearForm

variable [Fintype κ] [IsDomain R] [CharZero R] {ι : Type*} [DecidableEq ι]
  {χ : ι → κ → ℤ} {M : Finset ι → Type*} [∀ J, AddCommGroup (M J)] [∀ J, Module R (M J)]

/-- Groups that are given by their values at the cocharacters are polynomials, compatibly with
restriction. -/
theorem exists_equiv_of_hasValues (hχ : ∀ i, χ i ≠ 0) {a : ℤ} {v : (κ → ℤ) → M ∅ →ₗ[R] R}
    {r : ∀ {J J' : Finset ι}, J ≤ J' → M J' →ₗ[R] M J}
    (hr : ∀ {J J' : Finset ι} (h : J ≤ J') x, r J.empty_subset (r h x) = r J'.empty_subset x)
    (h : ∀ J : Finset ι, HasValues (fun ψ ↦ v ψ ∘ₗ r J.empty_subset)
      (∏ j ∈ J, linearForm R (χ j)) (evenPolynomials κ R (a - 2 * J.card))) :
    ∃ e : ∀ J : Finset ι, M J ≃ₗ[R] evenPolynomials κ R (a - 2 * J.card),
      (∀ J x ψ, eval (fun t ↦ (ψ t : R)) ((∏ j ∈ J, linearForm R (χ j)) * (e J x).1) =
        v ψ (r J.empty_subset x)) ∧
      ∀ {J J' : Finset ι} (h : J ≤ J') x,
        (e J (r h x)).1 = (∏ j ∈ J' \ J, linearForm R (χ j)) * (e J' x).1 := by
  have hf (J : Finset ι) : ∏ j ∈ J, linearForm R (χ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ ↦ linearForm_ne_zero (hχ j)
  refine ⟨fun J ↦ (h J).equiv (hf J), fun J x ψ ↦ (h J).eval_equiv (hf J) x ψ,
    fun {J J'} hJ x ↦ ?_⟩
  refine mul_left_cancel₀ (hf J) (eq_of_eval_eq fun ψ ↦ ?_)
  rw [(h J).eval_equiv (hf J), ← mul_assoc, ← Finset.prod_union Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset hJ, (h J').eval_equiv (hf J')]
  exact congrArg (v ψ) (hr hJ x)

end LinearForm

section Option

theorem killCompl_X_none : killCompl (Option.some_injective κ) (X none : MvPolynomial _ R) = 0 := by
  simp [killCompl]

theorem killCompl_linearForm [Fintype κ] (χ : Option κ → ℤ) :
    killCompl (Option.some_injective κ) (linearForm R χ) = linearForm R fun l ↦ χ (some l) := by
  simp_rw [linearForm, Fintype.sum_option, map_add, map_sum, map_mul, killCompl_C, killCompl_X_none,
    mul_zero, zero_add, ← rename_X (some : κ → Option κ), killCompl_rename_app]

theorem killCompl_eq_zero_iff (p : MvPolynomial (Option κ) R) :
    killCompl (Option.some_injective κ) p = 0 ↔ X none ∣ p := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let I := Ideal.span {(X none : MvPolynomial (Option κ) R)}
    have key : ((Ideal.Quotient.mkₐ R I).comp (rename some)).comp
        (killCompl (Option.some_injective κ)) = Ideal.Quotient.mkₐ R I := by
      ext (_ | l)
      · rw [AlgHom.comp_apply, killCompl_X_none, map_zero, eq_comm]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      · rw [← rename_X (some : κ → Option κ), AlgHom.comp_apply, killCompl_rename_app]
        rfl
    have := congr($key p)
    rw [AlgHom.comp_apply, h, map_zero, eq_comm] at this
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
  · rintro ⟨q, rfl⟩
    rw [map_mul, killCompl_X_none, zero_mul]

theorem killCompl_mem {a : ℤ} {p : MvPolynomial (Option κ) R}
    (hp : p ∈ evenPolynomials (Option κ) R a) :
    killCompl (Option.some_injective κ) p ∈ evenPolynomials κ R a :=
  aeval_mem_evenPolynomials (fun l ↦ by
    split_ifs
    · exact isWeightedHomogeneous_X R _ _
    · exact zero_mem _) hp

/-- Let a module be a module of polynomials. If the kernel of a map from it onto another module
consists of the multiples of a variable, then the other module consists of polynomials in the other
variables. -/
theorem exists_equiv_killCompl {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {a : ℤ} (e : M ≃ₗ[R] evenPolynomials (Option κ) R a) {r : M →ₗ[R] N}
    (hr : Function.Surjective r) (hr' : ∀ x, r x = 0 ↔ X none ∣ (e x).1) :
    ∃ e' : N ≃ₗ[R] evenPolynomials κ R a,
      ∀ x, (e' (r x)).1 = killCompl (Option.some_injective κ) (e x).1 := by
  let g := (killCompl (Option.some_injective κ)).toLinearMap.restrict
    fun p (hp : p ∈ evenPolynomials (Option κ) R a) ↦ killCompl_mem hp
  have hg : Function.Surjective g := fun p ↦ by
    have hp : rename some p.1 ∈ evenPolynomials (Option κ) R a := by
      rw [rename_eq_aeval]
      exact aeval_mem_evenPolynomials (fun l ↦ isWeightedHomogeneous_X R _ (some l)) p.2
    exact ⟨⟨_, hp⟩, Subtype.ext (killCompl_rename_app _ p.1)⟩
  have hk : LinearMap.ker r = LinearMap.ker (g ∘ₗ e.toLinearMap) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hr', ← killCompl_eq_zero_iff]
    exact (Subtype.ext_iff (a1 := g (e x)) (a2 := 0)).symm
  refine ⟨(r.quotKerEquivOfSurjective hr).symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans
    ((g ∘ₗ e.toLinearMap).quotKerEquivOfSurjective (hg.comp e.surjective))), fun x ↦ ?_⟩
  have h : (r.quotKerEquivOfSurjective hr).symm (r x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [LinearEquiv.trans_apply, h]
  rfl

/-- The same for a family of modules, compatibly with restriction. -/
theorem exists_natural_equiv_killCompl [Fintype κ] {ι : Type*} [DecidableEq ι]
    {χ : ι → Option κ → ℤ} {a : ℤ} {M N : Finset ι → Type*} [∀ J, AddCommGroup (M J)]
    [∀ J, Module R (M J)] [∀ J, AddCommGroup (N J)] [∀ J, Module R (N J)]
    {ρ : ∀ {J J' : Finset ι}, J ≤ J' → M J' → M J} {σ : ∀ {J J' : Finset ι}, J ≤ J' → N J' → N J}
    {e : ∀ J : Finset ι, M J ≃ₗ[R] evenPolynomials (Option κ) R (a - 2 * J.card)}
    (he : ∀ {J J' : Finset ι} (h : J ≤ J') x,
      (e J (ρ h x)).1 = (∏ j ∈ J' \ J, linearForm R (χ j)) * (e J' x).1)
    {r : ∀ J, M J →ₗ[R] N J} (hr : ∀ J, Function.Surjective (r J))
    (hr' : ∀ J x, r J x = 0 ↔ X none ∣ (e J x).1)
    (hρ : ∀ {J J' : Finset ι} (h : J ≤ J') x, r J (ρ h x) = σ h (r J' x)) :
    ∃ e' : ∀ J : Finset ι, N J ≃ₗ[R] evenPolynomials κ R (a - 2 * J.card),
      ∀ {J J' : Finset ι} (h : J ≤ J') x,
        (e' J (σ h x)).1 = (∏ j ∈ J' \ J, linearForm R fun l ↦ χ j (some l)) * (e' J' x).1 := by
  choose e' he' using fun J ↦ exists_equiv_killCompl (e J) (hr J) (hr' J)
  refine ⟨e', fun {J J'} h x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hr J' x
  simp_rw [← hρ, he', he, map_mul, map_prod, killCompl_linearForm]

end Option

end StatementNotions.WebsterWilliamson.Edge
