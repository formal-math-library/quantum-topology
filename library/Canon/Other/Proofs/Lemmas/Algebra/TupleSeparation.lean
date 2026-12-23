import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Separating tuples by powers of an injective function

For an injective function `θ` on a finite type the products `∏ i, θ (x i) ^ j i` separate tuples,
so two weighted sums over tuples that agree for all exponents have equal weights. A polynomial
that is not constant takes distinct values on a finite set of natural points that no nonzero
polynomial of bounded degree vanishes on.

## Main results

* `Canon.eq_comp_of_sum_prod_pow_mul_eq`
* `Canon.exists_finset_injOn_eval`
* `Canon.exists_mul_mem_range_of_sum_prod_pow_mul`
-/

open Finset

namespace Canon

/-- Two weights on tuples with one twisted sum for every choice of exponents are equal, after the
renumbering of the factors. -/
theorem eq_comp_of_sum_prod_pow_mul_eq {S K : Type*} [Field K] [Fintype S] {θ : S → K}
    (hθ : Function.Injective θ) {n n' : ℕ} (π : Fin n ≃ Fin n') {P : (Fin n → S) → K}
    {P' : (Fin n' → S) → K}
    (h : ∀ j : Fin n → ℕ, ∑ x, (∏ i, θ (x i) ^ j i) * P x =
      ∑ y, (∏ i, θ (y i) ^ j (π.symm i)) * P' y) (x₀ : Fin n → S) :
    P x₀ = P' (x₀ ∘ π.symm) := by
  classical
  set D : (Fin n → S) → K := fun x => P x - P' (x ∘ π.symm)
  have hD : ∀ j : Fin n → ℕ, ∑ x, (∏ i, θ (x i) ^ j i) * D x = 0 := fun j => by
    simp only [D, mul_sub, sum_sub_distrib, h, sub_eq_zero]
    refine (Fintype.sum_equiv (π.arrowCongr (Equiv.refl S)) _ _ fun x => ?_).symm
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.id_comp]
    refine congrArg₂ _ (Fintype.prod_equiv π _ _ fun i => ?_) rfl
    simp
  set Q : S → Polynomial K := fun a => Lagrange.basis univ θ a
  have hQ : ∀ x : Fin n → S, ∏ i, (Q (x₀ i)).eval (θ (x i)) = if x = x₀ then 1 else 0 := fun x => by
    split_ifs with e
    · subst e
      exact prod_eq_one fun i _ => Lagrange.eval_basis_self hθ.injOn (mem_univ _)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 e
      exact prod_eq_zero (mem_univ i) (Lagrange.eval_basis_of_ne (Ne.symm hi) (mem_univ _))
  have key : ∑ x, (if x = x₀ then 1 else 0) * D x = 0 := by
    simp only [← hQ, Polynomial.eval_eq_sum_range, prod_univ_sum, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    simp only [prod_mul_distrib, mul_assoc, ← mul_sum, hD, mul_zero]
  simpa [D, sub_eq_zero] using key

/-- If every twisted sum of weights on tuples lies in the image of a domain that has the twists,
so does a non-zero multiple of every weight. -/
theorem exists_mul_mem_range_of_sum_prod_pow_mul {R A S : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [Fintype S] (ψ : R →+* A) {θ : S → R} (hθ : Function.Injective θ) {n : ℕ}
    {P : (Fin n → S) → A}
    (h : ∀ j : Fin n → ℕ, ∑ x, (∏ i, ψ (θ (x i)) ^ j i) * P x ∈ ψ.range) (x₀ : Fin n → S) :
    ∃ c, c ≠ 0 ∧ P x₀ * ψ c ∈ ψ.range := by
  classical
  set Q : S → Polynomial R := fun a => ∏ b ∈ univ.erase a, (Polynomial.X - Polynomial.C (θ b))
  have heval : ∀ a b, a ≠ b → (Q a).eval (θ b) = 0 := fun a b e => by
    simp only [Q, Polynomial.eval_prod]
    exact prod_eq_zero (mem_erase.2 ⟨e.symm, mem_univ b⟩) (by simp)
  refine ⟨∏ i, (Q (x₀ i)).eval (θ (x₀ i)), prod_ne_zero_iff.2 fun i _ => ?_, ?_⟩
  · simp only [Q, Polynomial.eval_prod]
    exact prod_ne_zero_iff.2 fun b hb => by
      simpa [sub_eq_zero, hθ.eq_iff] using (mem_erase.1 hb).1.symm
  have key : P x₀ * ψ (∏ i, (Q (x₀ i)).eval (θ (x₀ i))) =
      ∑ x, ψ (∏ i, (Q (x₀ i)).eval (θ (x i))) * P x := by
    rw [sum_eq_single x₀ (fun x _ hx => ?_) (by simp), mul_comm]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    rw [prod_eq_zero (mem_univ i) (heval _ _ (Ne.symm hi)), map_zero, zero_mul]
  rw [key]
  simp only [Polynomial.eval_eq_sum_range, prod_univ_sum, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_mem fun j _ => ?_
  obtain ⟨y, hy⟩ := h j
  refine ⟨(∏ i, (Q (x₀ i)).coeff (j i)) * y, ?_⟩
  simp only [map_mul, hy, mul_sum, map_prod, map_pow, prod_mul_distrib, mul_assoc]

/-- A polynomial that is not constant takes distinct values on some finite set of natural points
on which no nonzero polynomial of degree at most `G` vanishes. -/
theorem exists_finset_injOn_eval {σ K : Type*} [Finite σ] [Field K] [CharZero K]
    {q : MvPolynomial σ K} (hq : ∀ c, q ≠ MvPolynomial.C c) (G : ℕ) :
    ∃ S : Finset (σ → ℕ), Set.InjOn (fun x : σ → ℕ => MvPolynomial.eval (fun i => (x i : K)) q) S ∧
      ∀ p : MvPolynomial σ K, p.totalDegree ≤ G →
        (∀ x ∈ S, MvPolynomial.eval (fun i => (x i : K)) p = 0) → p = 0 := by
  classical
  let ev (x : σ → ℕ) : MvPolynomial σ K →ₗ[K] K :=
    (MvPolynomial.aeval fun i => (x i : K)).toLinearMap
  have hev : ∀ x p, ev x p = MvPolynomial.eval (fun i => (x i : K)) p := fun _ _ => rfl
  let W (S : Finset (σ → ℕ)) : Submodule K (MvPolynomial.restrictTotalDegree σ K G) :=
    ⨅ x ∈ S, LinearMap.ker (ev x ∘ₗ Submodule.subtype _)
  suffices ∀ (m : ℕ) (S : Finset (σ → ℕ)),
      Set.InjOn (fun x : σ → ℕ => MvPolynomial.eval (fun i => (x i : K)) q) (S : Set (σ → ℕ)) →
      Module.finrank K (W S) ≤ m →
        ∃ S' : Finset (σ → ℕ),
          Set.InjOn (fun x : σ → ℕ => MvPolynomial.eval (fun i => (x i : K)) q) S' ∧ W S' = ⊥ by
    obtain ⟨S, hS, hW⟩ := this _ ∅ (by simp) le_rfl
    refine ⟨S, hS, fun p hp hvan => ?_⟩
    have hmem : (⟨p, (MvPolynomial.mem_restrictTotalDegree σ G p).2 hp⟩ :
        MvPolynomial.restrictTotalDegree σ K G) ∈ W S := by
      simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.subtype_apply, hev]
      exact hvan
    rw [hW, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  intro m
  induction m with
  | zero => exact fun S hS h => ⟨S, hS, Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h)⟩
  | succ m ih =>
    intro S hS h
    by_cases h0 : W S = ⊥
    · exact ⟨S, hS, h0⟩
    obtain ⟨⟨p, hp⟩, hpW, hp0⟩ := (Submodule.ne_bot_iff _).1 h0
    replace hp0 : p ≠ 0 := fun e => hp0 (Subtype.ext e)
    set F := p * ∏ s ∈ S, (q - MvPolynomial.C (MvPolynomial.eval (fun i => (s i : K)) q))
    have hF : F ≠ 0 := mul_ne_zero hp0 (prod_ne_zero_iff.2 fun s _ => sub_ne_zero.2 (hq _))
    obtain ⟨x, hx⟩ : ∃ x : σ → ℕ, MvPolynomial.eval (fun i => (x i : K)) F ≠ 0 := by
      by_contra hne
      push Not at hne
      refine hF (MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
        (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun y hy => ?_)
      choose x hx using fun i => hy i (Set.mem_univ i)
      rw [map_zero, ← hne x]
      simp only [hx]
    simp only [F, map_mul, map_prod, map_sub, MvPolynomial.eval_C, mul_ne_zero_iff,
      prod_ne_zero_iff, sub_ne_zero] at hx
    have hxS : x ∉ S := fun hm => hx.2 x hm rfl
    refine ih (insert x S) ?_ ?_
    · rw [coe_insert, Set.injOn_insert (by simpa using hxS)]
      exact ⟨hS, by rintro ⟨s, hs, e⟩; exact hx.2 s hs e.symm⟩
    · have hlt : W (insert x S) < W S := by
        refine lt_of_le_of_ne (le_iInf₂ fun y hy => iInf₂_le y (mem_insert_of_mem hy)) fun e => ?_
        rw [← e] at hpW
        simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.subtype_apply, hev] at hpW
        exact hx.1 (hpW x (mem_insert_self x S))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega

end Canon
