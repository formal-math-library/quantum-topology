/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.LinearSection

/-!
# Families of affine conditions

A condition on auxiliary unknowns is affine over a set when it is a combination of the unknowns
with rational coefficients plus a rational term.  Such conditions are built up by sums and by
products with rational functions, so that the points at which finitely many of them have a common
solution off the zeros of a polynomial form a constructible set, with rational solutions on
pieces, without writing the matrix of the system.

## Main definitions

* `SkeinStructure.Constructible.IsAffineOn`: affine conditions with rational coefficients.

## Main results

* `SkeinStructure.Constructible.exists_rational_affine_solution_pieces`.
* `SkeinStructure.Constructible.isConstructible_setOf_exists_affine`.
-/

open Set MvPolynomial

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type} {ι κ μ : Type*} [Fintype ι] {X : Set (σ → ℝ)}
  {φ ψ : (σ → ℝ) → (ι → ℂ) → ℂ}

/-- The function `φ` is affine in the unknowns, with rational coefficients on `X`. -/
def IsAffineOn (φ : (σ → ℝ) → (ι → ℂ) → ℂ) (X : Set (σ → ℝ)) : Prop :=
  ∃ (a : ι → (σ → ℝ) → ℂ) (c : (σ → ℝ) → ℂ), (∀ i, IsRationalOn (a i) X) ∧ IsRationalOn c X ∧
    ∀ x ∈ X, ∀ g : ι → ℂ, φ x g = ∑ i, a i x * g i + c x

/-- A rational function is affine in the unknowns. -/
theorem IsRationalOn.isAffineOn {f : (σ → ℝ) → ℂ} (hf : IsRationalOn f X) :
    IsAffineOn (fun x (_ : ι → ℂ) => f x) X :=
  ⟨fun _ _ => 0, f, fun _ => IsRationalOn.const 0 X, hf, fun x _ g => by simp⟩

/-- An unknown is affine in the unknowns. -/
theorem isAffineOn_unknown (i : ι) (X : Set (σ → ℝ)) :
    IsAffineOn (fun _ (g : ι → ℂ) => g i) X := by
  classical
  exact ⟨fun j _ => if j = i then 1 else 0, fun _ => 0, fun j => IsRationalOn.const _ X,
    IsRationalOn.const 0 X, fun x _ g => by simp⟩

namespace IsAffineOn

/-- A sum of affine conditions is affine. -/
theorem add (hφ : IsAffineOn φ X) (hψ : IsAffineOn ψ X) :
    IsAffineOn (fun x g => φ x g + ψ x g) X := by
  obtain ⟨a, c, ha, hc, h⟩ := hφ
  obtain ⟨a', c', ha', hc', h'⟩ := hψ
  exact ⟨fun i x => a i x + a' i x, fun x => c x + c' x, fun i => (ha i).add (ha' i), hc.add hc',
    fun x hx g => by
      simp only [h x hx g, h' x hx g]
      simp only [add_mul, Finset.sum_add_distrib]
      ring⟩

/-- A rational multiple of an affine condition is affine. -/
theorem rational_mul (hφ : IsAffineOn φ X) {f : (σ → ℝ) → ℂ} (hf : IsRationalOn f X) :
    IsAffineOn (fun x g => f x * φ x g) X := by
  obtain ⟨a, c, ha, hc, h⟩ := hφ
  exact ⟨fun i x => f x * a i x, fun x => f x * c x, fun i => hf.mul (ha i), hf.mul hc,
    fun x hx g => by
      simp only [h x hx g, mul_add, Finset.mul_sum, mul_assoc]⟩

/-- A difference of affine conditions is affine. -/
theorem sub (hφ : IsAffineOn φ X) (hψ : IsAffineOn ψ X) :
    IsAffineOn (fun x g => φ x g - ψ x g) X := by
  simpa [sub_eq_add_neg] using hφ.add (hψ.rational_mul (IsRationalOn.const (-1) X))

/-- A finite sum of affine conditions is affine. -/
theorem sum (T : Finset μ) {φ : μ → (σ → ℝ) → (ι → ℂ) → ℂ} (h : ∀ m ∈ T, IsAffineOn (φ m) X) :
    IsAffineOn (fun x g => ∑ m ∈ T, φ m x g) X := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (IsRationalOn.const 0 X).isAffineOn (ι := ι)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun m hm => h m (Finset.mem_insert_of_mem hm))

end IsAffineOn

/-- Finitely many affine conditions have rational solutions on finitely many pieces of the set
where they have a solution off the zeros of `p`. -/
theorem exists_rational_affine_solution_pieces [Fintype κ] (hX : IsConstructible X)
    {φ : κ → (σ → ℝ) → (ι → ℂ) → ℂ} (h : ∀ k, IsAffineOn (φ k) X) (p : MvPolynomial ι ℂ) :
    ∃ (N : ℕ) (S : Fin N → Set (σ → ℝ)) (g : Fin N → (σ → ℝ) → ι → ℂ),
      (∀ n, IsConstructible (S n)) ∧ (Pairwise fun m n => Disjoint (S m) (S n)) ∧
      {x ∈ X | ∃ g, (∀ k, φ k x g = 0) ∧ eval g p ≠ 0} = ⋃ n, S n ∧
      (∀ n i, IsRationalOn (fun x => g n x i) (S n)) ∧
      ∀ n, ∀ x ∈ S n, (∀ k, φ k x (g n x) = 0) ∧ eval (g n x) p ≠ 0 := by
  choose a c ha hc heq using h
  have key : ∀ x ∈ X, ∀ g : ι → ℂ, (∀ k, φ k x g = 0) ↔
      Matrix.mulVec (fun k i => a k i x) g = fun k => -c k x := fun x hx g => by
    rw [funext_iff]
    exact forall_congr' fun k => by
      rw [heq k x hx g]
      exact add_eq_zero_iff_eq_neg
  obtain ⟨N, S, g, hS, hd, hU, hg, hsol⟩ := exists_rational_solution_pieces hX
    (fun x k i => a k i x) (fun x k => -c k x) ha
    (fun k => ((IsRationalOn.const (-1) X).mul (hc k)).congr fun x _ => by simp) p
  have hSX : ∀ n, S n ⊆ X := fun n x hx => ((Set.ext_iff.1 hU x).2 (mem_iUnion.2 ⟨n, hx⟩)).1
  refine ⟨N, S, g, hS, hd, ?_, hg,
    fun n x hx => ⟨(key x (hSX n hx) _).2 (hsol n x hx).1, (hsol n x hx).2⟩⟩
  rw [← hU]
  ext x
  exact and_congr_right fun hx => exists_congr fun g => and_congr_left fun _ => key x hx g

/-- The points at which finitely many affine conditions have a common solution off the zeros of a
polynomial form a constructible set. -/
theorem isConstructible_setOf_exists_affine [Fintype κ] (hX : IsConstructible X)
    {φ : κ → (σ → ℝ) → (ι → ℂ) → ℂ} (h : ∀ k, IsAffineOn (φ k) X) (p : MvPolynomial ι ℂ) :
    IsConstructible {x ∈ X | ∃ g, (∀ k, φ k x g = 0) ∧ eval g p ≠ 0} := by
  obtain ⟨N, S, g, hS, -, hU, -⟩ := exists_rational_affine_solution_pieces hX h p
  rw [hU]
  simpa using IsConstructible.iUnion_finset Finset.univ fun n _ => hS n

end SkeinStructure.Constructible
