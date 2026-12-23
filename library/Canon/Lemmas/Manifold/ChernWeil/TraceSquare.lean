/-
The Chern-Weil form of the trace of the square.
-/
import Canon.Lemmas.Manifold.ChernWeil.Closed
import Canon.Lemmas.Manifold.ChernWeil.FormProduct

/-!
# The Chern-Weil form of the trace of the square

The polynomial `tr X²` belongs to the first Pontryagin class.  At a two-form `K` with values in the
endomorphisms of a space it has the four-form `tr (K ∧ K)`.

## Main results

* `ChernWeil.chernWeilValue_traceSquare`: its values.
-/

open Module Finset

noncomputable section

namespace ChernWeil

/-- A signed sum of products of two skew functions of two vectors. -/
theorem altSum_mul_of_skew {α : Type*} {a b : α → α → ℝ} (ha : ∀ v w, a w v = -a v w)
    (hb : ∀ v w, b w v = -b v w) (v : Fin 4 → α) :
    Manifold.WedgeAlgebra.altSum (fun u : Fin 4 → α => a (u 0) (u 1) * b (u 2) (u 3)) v =
      4 * (a (v 0) (v 1) * b (v 2) (v 3) - a (v 0) (v 2) * b (v 1) (v 3) +
        a (v 0) (v 3) * b (v 1) (v 2) + a (v 1) (v 2) * b (v 0) (v 3) -
          a (v 1) (v 3) * b (v 0) (v 2) + a (v 2) (v 3) * b (v 0) (v 1)) := by
  have h2 : ∀ {n : ℕ} (p : Fin (n + 3)) (e : Equiv.Perm (Fin (n + 2))),
      Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ := fun p e =>
    Equiv.Perm.decomposeFin_symm_apply_succ e p 1
  have h3 : ∀ {n : ℕ} (p : Fin (n + 4)) (e : Equiv.Perm (Fin (n + 3))),
      Equiv.Perm.decomposeFin.symm (p, e) 3 = Equiv.swap 0 p (e 2).succ := fun p e =>
    Equiv.Perm.decomposeFin_symm_apply_succ e p 2
  rw [Manifold.WedgeAlgebra.altSum]
  simp [Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ, Finset.sum_product,
    Fin.sum_univ_succ, Equiv.swap_apply_def, h2, h3, ha (v 0) (v 1), ha (v 0) (v 2), ha (v 0) (v 3),
    ha (v 1) (v 2), ha (v 1) (v 3), ha (v 2) (v 3), hb (v 0) (v 1), hb (v 0) (v 2), hb (v 0) (v 3),
    hb (v 1) (v 2), hb (v 1) (v 3), hb (v 2) (v 3)]
  ring

variable {T A ι κ : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] [AddCommGroup A]
  [Module ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul ℝ A] [Fintype ι]
  [Fintype κ]

omit [Fintype ι] in
/-- An entry of the matrix of the two-form `K`, as an element of degree two. -/
theorem formValue_entry (e : Basis κ ℝ T) (s : Basis ι ℝ A) (K : T [⋀^Fin 2]→L[ℝ] (A →L[ℝ] A))
    (i j : ι) (v : Fin 2 → T) :
    formValue v (twoFormElement e fun v w => 2⁻¹ * s.repr (K ![v, w] (s i)) j :
      CliffordAlgebra.even 0) = s.repr (K ![v 0, v 1] (s i)) j := by
  refine (formValue_twoFormElement e (bilinearForm K ((2⁻¹ : ℝ) • entryMap s i j)) v).trans ?_
  have h : K ![v 1, v 0] = -K ![v 0, v 1] :=
    (congrArg K (funext fun i => by fin_cases i <;> rfl)).trans
      (K.toAlternatingMap.map_swap ![v 0, v 1] (by decide : (0 : Fin 2) ≠ 1))
  change 2⁻¹ * s.repr (K ![v 0, v 1] (s i)) j - 2⁻¹ * s.repr (K ![v 1, v 0] (s i)) j = _
  rw [h]
  simp only [neg_apply, map_neg, Finsupp.neg_apply]
  ring

/-- **The four-form of the trace of the square**: twice the sum over the three pairs of pairs. -/
theorem chernWeilValue_traceSquare (e : Basis κ ℝ T) (s : Basis ι ℝ A)
    (K : T [⋀^Fin 2]→L[ℝ] (A →L[ℝ] A)) (v : Fin 4 → T) :
    chernWeilValue (∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i)) e s K v =
      2 * ∑ i, ∑ j,
        (s.repr (K ![v 0, v 1] (s i)) j * s.repr (K ![v 2, v 3] (s j)) i -
          s.repr (K ![v 0, v 2] (s i)) j * s.repr (K ![v 1, v 3] (s j)) i +
            s.repr (K ![v 0, v 3] (s i)) j * s.repr (K ![v 1, v 2] (s j)) i) := by
  let W : ι → ι → CliffordAlgebra.even (0 : QuadraticForm ℝ (T →ₗ[ℝ] ℝ)) := fun i j =>
    twoFormElement e fun v w => 2⁻¹ * s.repr (K ![v, w] (s i)) j
  let k : ι → ι → T → T → ℝ := fun i j v w => s.repr (K ![v, w] (s i)) j
  have hk : ∀ i j v w, k i j w v = -k i j v w := fun i j v w => by
    have h : K ![w, v] = -K ![v, w] := (congrArg K (funext fun i => by fin_cases i <;> rfl)).trans
      (K.toAlternatingMap.map_swap ![v, w] (by decide : (0 : Fin 2) ≠ 1))
    simp only [k, h, neg_apply, map_neg, Finsupp.neg_apply]
  have h1 : ∀ i j, formValue v ((W i j : ExteriorAlgebra ℝ (T →ₗ[ℝ] ℝ)) *
      (W j i : ExteriorAlgebra ℝ (T →ₗ[ℝ] ℝ))) =
      k i j (v 0) (v 1) * k j i (v 2) (v 3) - k i j (v 0) (v 2) * k j i (v 1) (v 3) +
        k i j (v 0) (v 3) * k j i (v 1) (v 2) + k i j (v 1) (v 2) * k j i (v 0) (v 3) -
          k i j (v 1) (v 3) * k j i (v 0) (v 2) + k i j (v 2) (v 3) * k j i (v 0) (v 1) := by
    intro i j
    have hW : ∀ i j, (W i j : ExteriorAlgebra ℝ (T →ₗ[ℝ] ℝ)) ∈ ⋀[ℝ]^2 (T →ₗ[ℝ] ℝ) := fun i j =>
      coe_twoFormElement_mem e _
    have h := formValue_mul (hW i j) (hW j i) v
    have h2 := altSum_mul_of_skew (hk i j) (hk j i) v
    simp only [W, formValue_entry] at h
    refine mul_left_cancel₀ (four_ne_zero' ℝ) (Eq.trans ?_ h2)
    exact Eq.trans (congrArg (· * _) (by norm_num)) h
  have h2 : chernWeilValue (∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i)) e s K v =
      ∑ i, ∑ j, formValue v ((W i j : ExteriorAlgebra ℝ (T →ₗ[ℝ] ℝ)) *
        (W j i : ExteriorAlgebra ℝ (T →ₗ[ℝ] ℝ))) := by
    simp only [chernWeilValue, polynomialValue, map_sum, map_mul, MvPolynomial.aeval_X,
      AddSubmonoidClass.coe_finsetSum]
    rfl
  have h3 : ∀ a b c d : T, ∑ i, ∑ j, k i j a b * k j i c d = ∑ i, ∑ j, k i j c d * k j i a b :=
    fun a b c d => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h2]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h3 (v 1) (v 2), h3 (v 1) (v 3), h3 (v 2) (v 3)]
  ring

end ChernWeil
