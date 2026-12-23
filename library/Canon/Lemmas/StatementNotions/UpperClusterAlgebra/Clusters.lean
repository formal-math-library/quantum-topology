/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StatementNotions.UpperClusterAlgebra

/-!
# The clusters of a seed over any ground ring

A mutation keeps the cluster of a seed algebraically independent unless the exchange relation makes
the new variable zero. So the rings that an upper cluster algebra is the intersection of are rings
of Laurent polynomials. Without coefficients the new variables are not zero when `2` is not zero in
the ground ring.

## Main results

* `StatementNotions.UpperClusterAlgebra.algebraicIndependent_mutate`
* `StatementNotions.UpperClusterAlgebra.algebraicIndependent_foldl_mutate`
-/

open Cluster ClusterAlgebra

namespace StatementNotions.UpperClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R K : Type*} [CommRing R] [Field K] [Algebra R K]

omit [Fintype ι] [DecidableEq ι] in
/-- A skew-symmetrizable matrix has zero diagonal. -/
theorem diagonal_eq_zero {B : Matrix ι ι ℤ} (hB : B.IsSkewSymmetrizable) (k : ι) : B k k = 0 := by
  obtain ⟨d, hd, h⟩ := hB
  exact (mul_eq_zero.1 (by linarith [h k k] : d k * B k k = 0)).resolve_left (hd k).ne'

/-- **A mutation keeps the cluster algebraically independent** when the right-hand side of the
exchange relation is not zero. -/
theorem algebraicIndependent_mutate {c : P →* R} {x : ι → K} {y : ι → P} {B : Matrix ι ι ℤ}
    (hx : AlgebraicIndependent R x) (hB : B.IsSkewSymmetrizable) (k : ι)
    (h0 : algebraMap R K (c (y k)) * ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat ≠ 0) :
    AlgebraicIndependent R (upperClusterAlgebra.mutate c (x, y, B) k).1 := by
  have := (algebraMap R K).domain_nontrivial
  let A := Algebra.adjoin R (x '' {k}ᶜ)
  have hk : Transcendental A (x k) := hx.transcendental_adjoin (by simp)
  have hc : ∀ p : P, algebraMap R K (c p) ≠ 0 := fun p =>
    (((Group.isUnit p).map c).map (algebraMap R K)).ne_zero
  have hA : ∀ (b : ι → ℤ), b k = 0 → ∏ i, x i ^ (b i).toNat ∈ A := fun b hb =>
    prod_mem fun i _ => by
      rcases eq_or_ne i k with rfl | hi
      · simp [hb, one_mem]
      · exact pow_mem (show x i ∈ A from Algebra.subset_adjoin ⟨i, by simpa using hi, rfl⟩) _
  have hE := add_mem (mul_mem (A.algebraMap_mem (c (y k))) (hA (fun i => B i k)
    (diagonal_eq_zero hB k))) (hA (fun i => -B i k) (by simp [diagonal_eq_zero hB k]))
  set E := algebraMap R K (c (y k)) * ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat
  set z := E / (algebraMap R K (c (y k + 1)) * x k) with hz
  have hz' : Transcendental A z := fun h => hk <| by
    have h1 : x k = E * (algebraMap R K (c (y k + 1)) * z)⁻¹ := by
      have h2 := hx.ne_zero k
      have h3 := hc (y k + 1)
      rw [hz]
      field_simp
    rw [h1]
    exact (isAlgebraic_algebraMap (⟨E, hE⟩ : A)).mul
      ((isAlgebraic_algebraMap (⟨_, A.algebraMap_mem (c (y k + 1))⟩ : A)).mul h).inv
  have hr : Set.range (fun i : ({k}ᶜ : Set ι) => x i) = x '' {k}ᶜ := (Set.image_eq_range x _).symm
  have hopt : AlgebraicIndependent R (fun o : Option ({k}ᶜ : Set ι) => o.elim z (fun i => x i)) :=
    ((hx.comp _ Subtype.val_injective).option_iff_transcendental _).2 (hr.symm ▸ hz')
  let e : ι → Option ({k}ᶜ : Set ι) := fun i => if h : i = k then none else some ⟨i, h⟩
  have he : Function.Injective e := by
    intro i j h
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp_all [e]
    exact congrArg Subtype.val h
  have hfun : (fun o : Option ({k}ᶜ : Set ι) => o.elim z (fun i => x i)) ∘ e =
      Function.update x k z := by
    funext i
    by_cases hi : i = k <;> simp [e, hi]
  change AlgebraicIndependent R (Function.update x k z)
  exact hfun ▸ hopt.comp e he

/-- **The clusters are algebraically independent**: without coefficients, over a ground ring in which
`2` is not zero, so are all clusters that mutations make of an algebraically independent one. -/
theorem algebraicIndependent_foldl_mutate (h2 : (2 : R) ≠ 0) {x : ι → K} {y : ι → P}
    {B : Matrix ι ι ℤ} (hx : AlgebraicIndependent R x) (hB : B.IsSkewSymmetrizable) (ks : List ι) :
    AlgebraicIndependent R
      (ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, B)).1 := by
  suffices h : AlgebraicIndependent R
        (ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, B)).1 ∧
      (ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, B)).2.2.IsSkewSymmetrizable from h.1
  induction ks using List.reverseRecOn with
  | nil => exact ⟨hx, hB⟩
  | append_singleton ks k ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize ks.foldl (upperClusterAlgebra.mutate (1 : P →* R)) (x, y, B) = s at ih
    obtain ⟨x', y', B'⟩ := s
    refine ⟨algebraicIndependent_mutate ih.1 ih.2 k fun h => h2 ?_,
      isSkewSymmetrizable_matrixMutation ih.2 k⟩
    let p : MvPolynomial ι R := ∏ i, MvPolynomial.X i ^ (B' i k).toNat +
      ∏ i, MvPolynomial.X i ^ (-B' i k).toNat
    have hp : p = 0 := ih.1 (by simpa [p, map_prod] using h)
    have h1 : MvPolynomial.eval (fun _ => (1 : R)) p = 2 := by simp [p, one_add_one_eq_two]
    rw [← h1, hp, map_zero]

end StatementNotions.UpperClusterAlgebra
