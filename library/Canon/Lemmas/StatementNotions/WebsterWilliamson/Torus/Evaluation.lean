import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Modules whose elements are polynomial functions

The cohomology classes of the classifying space of a torus have values at the cocharacters. This
file contains the algebra behind the theorem that a class is given by its values and that these are
the values of a homogeneous polynomial.

## Main definitions

* `StatementNotions.WebsterWilliamson.IsPolynomial`: the elements of a graded module are given by
  their values, which are those of homogeneous polynomials.
* `StatementNotions.WebsterWilliamson.HasValues`: the elements of a module are given by their values,
  which are those of the multiples of a polynomial.

## Main results

* `StatementNotions.WebsterWilliamson.IsPolynomial.of_restriction`: the induction step. The kernel of
  a restriction consists of the multiples of a coordinate.
* `StatementNotions.WebsterWilliamson.HasValues.equiv`: the isomorphism with a module of polynomials.
-/

open MvPolynomial

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {R : Type*} [CommRing R] {κ : Type*} {E E' : ℕ → Type*} [∀ n, AddCommGroup (E n)]
  [∀ n, Module R (E n)] [∀ n, AddCommGroup (E' n)] [∀ n, Module R (E' n)] {Ψ Ψ' : Set (κ → ℤ)}

/-- The elements of the graded module `E` are given by their values `v ψ` at the members `ψ` of `Ψ`,
and these are the values of a homogeneous polynomial. -/
structure IsPolynomial (Ψ : Set (κ → ℤ)) (v : ∀ n, (κ → ℤ) → E n →ₗ[R] R) : Prop where
  eq_zero {n : ℕ} (y : E n) (h : ∀ ψ ∈ Ψ, v n ψ y = 0) : y = 0
  exists_eval {n : ℕ} (y : E n) :
    ∃ p : MvPolynomial κ R, p.IsHomogeneous n ∧ ∀ ψ ∈ Ψ, v n ψ y = eval (fun t ↦ (ψ t : R)) p

variable {v : ∀ n, (κ → ℤ) → E n →ₗ[R] R} {v' : ∀ n, (κ → ℤ) → E' n →ₗ[R] R} {u : E 0}
  {m : κ → ∀ n, E n →ₗ[R] E (n + 1)}

section

variable (hu : ∀ ψ ∈ Ψ, v 0 ψ u = 1)
  (hm : ∀ ψ ∈ Ψ, ∀ t n y, v (n + 1) ψ (m t n y) = ψ t * v n ψ y)

include hu hm

theorem exists_eq_eval_monomial (n : ℕ) (d : κ →₀ ℕ) (hd : d.degree = n) :
    ∃ y : E n, ∀ ψ ∈ Ψ, v n ψ y = eval (fun t ↦ (ψ t : R)) (monomial d 1) := by
  classical
  induction n generalizing d with
  | zero =>
    obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd
    exact ⟨u, fun ψ hψ ↦ by simp [hu ψ hψ]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ : ∃ t, d t ≠ 0 := by
      by_contra! h
      obtain rfl : d = 0 := Finsupp.ext h
      simp at hd
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + Finsupp.single t 1 :=
      ⟨d - Finsupp.single t 1, (tsub_add_cancel_of_le (by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.2 ht)).symm⟩
    rw [map_add, Finsupp.degree_single, Nat.add_right_cancel_iff] at hd
    obtain ⟨y, hy⟩ := ih d hd
    refine ⟨m t n y, fun ψ hψ ↦ ?_⟩
    have h : (monomial (d + Finsupp.single t 1) 1 : MvPolynomial κ R) = monomial d 1 * X t := by
      rw [X, monomial_mul, one_mul]
    rw [hm ψ hψ, hy ψ hψ, h, map_mul, eval_X, mul_comm]

/-- If there are a unit and multiplications with the coordinates, then every homogeneous polynomial
occurs. -/
theorem exists_eq_eval {n : ℕ} {p : MvPolynomial κ R} (hp : p.IsHomogeneous n) :
    ∃ y : E n, ∀ ψ ∈ Ψ, v n ψ y = eval (fun t ↦ (ψ t : R)) p := by
  choose! y hy using exists_eq_eval_monomial hu hm n
  refine ⟨∑ d ∈ p.support, coeff d p • y d, fun ψ hψ ↦ ?_⟩
  conv_rhs => rw [p.as_sum, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd' : d.degree = n := by
    by_contra h
    exact mem_support_iff.1 hd (hp.coeff_eq_zero h)
  rw [map_smul, hy d hd' ψ hψ, smul_eq_mul, ← smul_eval, smul_monomial, smul_eq_mul, mul_one]

variable [IsDomain R] [CharZero R] [DecidableEq κ] {s : κ} {r : ∀ n, E n →ₗ[R] E' n}

/-- **The induction step.** -/
theorem IsPolynomial.of_restriction (h : IsPolynomial Ψ' v') (hΨ : ∀ ψ ∈ Ψ', ψ ∈ Ψ ∧ ψ s = 0)
    (hΨ' : ∀ ψ ∈ Ψ, ∀ a : ℤ, ψ + Pi.single s a ∈ Ψ) (hr : ∀ ψ ∈ Ψ', ∀ n y, v' n ψ (r n y) = v n ψ y)
    (hr₀ : ∀ y, r 0 y = 0 → y = 0) (hr' : ∀ n y, r (n + 1) y = 0 → ∃ z, m s n z = y) :
    IsPolynomial Ψ v := by
  suffices ∀ n, (∀ y : E n, (∀ ψ ∈ Ψ, v n ψ y = 0) → y = 0) ∧ ∀ y : E n,
      ∃ p : MvPolynomial κ R, p.IsHomogeneous n ∧
        ∀ ψ ∈ Ψ, v n ψ y = eval (fun t ↦ (ψ t : R)) p from
    ⟨fun y ↦ (this _).1 y, fun y ↦ (this _).2 y⟩
  have key (n : ℕ) (y : E n) (hy : ∀ ψ ∈ Ψ', v n ψ y = 0) : r n y = 0 :=
    h.eq_zero _ fun ψ hψ ↦ (hr ψ hψ n y).trans (hy ψ hψ)
  intro n
  induction n with
  | zero =>
    have h₀ (y : E 0) (hy : ∀ ψ ∈ Ψ', v 0 ψ y = 0) : y = 0 := hr₀ y (key 0 y hy)
    refine ⟨fun y hy ↦ h₀ y fun ψ hψ ↦ hy ψ (hΨ ψ hψ).1, fun y ↦ ?_⟩
    obtain ⟨p, hp, hp'⟩ := h.exists_eval (r 0 y)
    obtain ⟨z, hz⟩ := exists_eq_eval hu hm hp
    obtain rfl : y = z := by
      rw [← sub_eq_zero]
      exact h₀ _ fun ψ hψ ↦ by rw [map_sub, ← hr ψ hψ, hp' ψ hψ, hz ψ (hΨ ψ hψ).1, sub_self]
    exact ⟨p, hp, hz⟩
  | succ n ih =>
    constructor
    · intro y hy
      obtain ⟨z, rfl⟩ := hr' n y (key _ y fun ψ hψ ↦ hy ψ (hΨ ψ hψ).1)
      obtain ⟨p, hp, hp'⟩ := ih.2 z
      suffices z = 0 by rw [this, map_zero]
      have h₀ {ψ : κ → ℤ} (hψ : ψ ∈ Ψ) (hs : ψ s ≠ 0) : v n ψ z = 0 := by
        have := hy ψ hψ
        rw [hm ψ hψ] at this
        exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 hs)
      refine ih.1 z fun ψ hψ ↦ ?_
      by_cases hs : ψ s = 0
      · let q : Polynomial R := eval₂ Polynomial.C (fun t ↦ Polynomial.C (ψ t : R) +
          if t = s then Polynomial.X else 0) p
        have hq (a : ℤ) : q.eval (a : R) = v n (ψ + Pi.single s a) z := by
          rw [hp' _ (hΨ' ψ hψ a), polynomial_eval_eval₂]
          refine congrArg₂ (eval₂ · · p) (RingHom.ext fun c ↦ Polynomial.eval_C) (funext fun t ↦ ?_)
          by_cases h : t = s
          · subst h
            simp
          · simp [h]
        have hq₀ : q = 0 := by
          refine q.eq_zero_of_infinite_isRoot (((Set.finite_singleton (0 : ℤ)).infinite_compl.image
            (Int.cast_injective (α := R)).injOn).mono ?_)
          rintro _ ⟨a, ha, rfl⟩
          exact (hq a).trans (h₀ (hΨ' ψ hψ a) (by simpa [hs] using ha))
        simpa [hq₀] using (hq 0).symm
      · exact h₀ hψ hs
    · intro y
      obtain ⟨p, hp, hp'⟩ := h.exists_eval (r (n + 1) y)
      obtain ⟨y', hy'⟩ := exists_eq_eval hu hm hp
      obtain ⟨z, hz⟩ := hr' n (y - y') (key _ _ fun ψ hψ ↦ by
        rw [map_sub, ← hr ψ hψ, hp' ψ hψ, hy' ψ (hΨ ψ hψ).1, sub_self])
      obtain ⟨q, hq, hq'⟩ := ih.2 z
      refine ⟨p + q * X s, hp.add (hq.mul (isHomogeneous_X _ _)), fun ψ hψ ↦ ?_⟩
      rw [← sub_add_cancel y y', map_add, ← hz, hm ψ hψ, hq' ψ hψ, hy' ψ hψ, map_add, map_mul,
        eval_X, mul_comm, add_comm]

end

section Module

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The elements of the module `M` are given by their values at the cocharacters, and these values
are those of the products of `f` with the polynomials in `V`. -/
structure HasValues (v : (κ → ℤ) → M →ₗ[R] R) (f : MvPolynomial κ R)
    (V : Submodule R (MvPolynomial κ R)) : Prop where
  eq_zero (y : M) (h : ∀ ψ, v ψ y = 0) : y = 0
  exists_eval (y : M) : ∃ p ∈ V, ∀ ψ, v ψ y = eval (fun t ↦ (ψ t : R)) (f * p)
  exists_eq (p : MvPolynomial κ R) (hp : p ∈ V) :
    ∃ y, ∀ ψ, v ψ y = eval (fun t ↦ (ψ t : R)) (f * p)

variable {v : (κ → ℤ) → M →ₗ[R] R} {f : MvPolynomial κ R} {V W : Submodule R (MvPolynomial κ R)}

/-- An injective map whose image consists of the multiples of a polynomial. -/
theorem HasValues.of_injective (h : HasValues v f V) {g : MvPolynomial κ R} (i : N →ₗ[R] M)
    (hi : Function.Injective i) (hi' : ∀ y, y ∈ LinearMap.range i ↔
      ∃ p ∈ W, ∀ ψ, v ψ y = eval (fun t ↦ (ψ t : R)) (f * (g * p))) (hW : ∀ p ∈ W, g * p ∈ V) :
    HasValues (fun ψ ↦ v ψ ∘ₗ i) (f * g) W where
  eq_zero y hy := (map_eq_zero_iff i hi).1 (h.eq_zero _ hy)
  exists_eval y := by
    obtain ⟨p, hp, hp'⟩ := (hi' (i y)).1 ⟨y, rfl⟩
    exact ⟨p, hp, fun ψ ↦ (hp' ψ).trans (by rw [mul_assoc])⟩
  exists_eq p hp := by
    obtain ⟨y, hy⟩ := h.exists_eq (g * p) (hW p hp)
    obtain ⟨z, rfl⟩ := (hi' y).2 ⟨p, hp, hy⟩
    exact ⟨z, fun ψ ↦ (hy ψ).trans (by rw [mul_assoc])⟩

/-- An isomorphic module. -/
theorem HasValues.comp_equiv (h : HasValues v f V) (e : N ≃ₗ[R] M) :
    HasValues (fun ψ ↦ v ψ ∘ₗ e.toLinearMap) f V where
  eq_zero y hy := e.map_eq_zero_iff.1 (h.eq_zero _ hy)
  exists_eval y := h.exists_eval (e y)
  exists_eq p hp := by
    obtain ⟨y, hy⟩ := h.exists_eq p hp
    exact ⟨e.symm y, fun ψ ↦ (congrArg (v ψ) (e.apply_symm_apply y)).trans (hy ψ)⟩

variable [IsDomain R] [CharZero R]

/-- Polynomials with the same values at all cocharacters are equal. -/
theorem eq_of_eval_eq {p q : MvPolynomial κ R}
    (h : ∀ ψ : κ → ℤ, eval (fun t ↦ (ψ t : R)) p = eval (fun t ↦ (ψ t : R)) q) : p = q := by
  refine funext_set (fun _ ↦ Set.range ((↑) : ℤ → R))
    (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective) fun x hx ↦ ?_
  choose ψ hψ using fun t ↦ hx t trivial
  obtain rfl : (fun t ↦ (ψ t : R)) = x := funext hψ
  exact h ψ

namespace HasValues

variable (h : HasValues v f V) (hf : f ≠ 0)

include h in
theorem existsUnique (y : M) (hf : f ≠ 0) :
    ∃! p : V, ∀ ψ, v ψ y = eval (fun t ↦ (ψ t : R)) (f * p.1) := by
  obtain ⟨p, hp, hp'⟩ := h.exists_eval y
  exact ⟨⟨p, hp⟩, hp', fun q hq ↦ Subtype.ext (mul_left_cancel₀ hf
    (eq_of_eval_eq fun ψ ↦ (hq ψ).symm.trans (hp' ψ)))⟩

/-- The isomorphism of a module with a module of polynomials. -/
def equiv : M ≃ₗ[R] V :=
  have hv (y : M) := (h.existsUnique y hf).choose_spec.1
  LinearEquiv.ofBijective
    { toFun y := (h.existsUnique y hf).choose
      map_add' x y := (h.existsUnique (x + y) hf).unique (hv _) fun ψ ↦ by
        rw [map_add, hv x, hv y, Submodule.coe_add, mul_add, map_add]
      map_smul' c y := (h.existsUnique (c • y) hf).unique (hv _) fun ψ ↦ by
        rw [map_smul, hv y, RingHom.id_apply, Submodule.coe_smul, mul_smul_comm, smul_eval,
          smul_eq_mul] }
    ⟨(injective_iff_map_eq_zero _).2 fun y (hy : (h.existsUnique y hf).choose = 0) ↦
      h.eq_zero y fun ψ ↦ by rw [hv y, hy, ZeroMemClass.coe_zero, mul_zero, map_zero],
      fun p ↦ by
        obtain ⟨y, hy⟩ := h.exists_eq p.1 p.2
        exact ⟨y, (h.existsUnique y hf).unique (hv y) hy⟩⟩

theorem eval_equiv (y : M) (ψ : κ → ℤ) :
    eval (fun t ↦ (ψ t : R)) (f * (h.equiv hf y).1) = v ψ y :=
  ((h.existsUnique y hf).choose_spec.1 ψ).symm

end HasValues

end Module

end StatementNotions.WebsterWilliamson
