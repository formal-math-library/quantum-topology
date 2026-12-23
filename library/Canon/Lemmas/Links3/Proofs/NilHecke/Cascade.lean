import Canon.Lemmas.QuantumGroup.Positivity.Word.Antisymmetrise
import Canon.Published3.NilHecke.PermutationOperator
import Canon.RingTheory.NilHecke.Schubert.Length
import Canon.RingTheory.NilHecke.Schubert.Top
import Canon.RingTheory.NilHecke.Schubert.Word

/-!
# The cascade of exchanges of neighbours

The cascade of the proofs acts on functions of a tuple by divided differences at neighbouring
places. Its value is that of the divided difference operator of the permutation that reverses the
first places, at any polynomial that interpolates the function.

## Main results

* `Published3.Links.Cascade.cascade_eq`
* `Published3.Links.Cascade.exists_interpolation`: there is such a polynomial for every function.
-/

open MvPolynomial MvPolynomial.Schubert QuantumGroup.PositivityRoute.Cascade

namespace Published3.Links.Cascade

variable {κ K : Type*} [Field K] (v : κ → K) {n : ℕ}

/-- The divided difference of functions at neighbouring places is that of polynomials. -/
theorem step_eval (i : Fin n) (p : MvPolynomial (Fin (n + 1)) K) {z : Fin (n + 1) → κ}
    (hz : Function.Injective (v ∘ z)) :
    step v i.castSucc i.succ (fun y => eval (v ∘ y) p) z = eval (v ∘ z) (divDiff K i p) := by
  have h := congrArg (eval (v ∘ z)) (mul_divDiff_eq_sub_rename K i p)
  rw [map_mul, map_sub, map_sub, eval_X, eval_X, eval_rename] at h
  exact div_eq_of_eq_mul (sub_ne_zero.2 (hz.ne (Fin.castSucc_lt_succ (i := i)).ne))
    (h.symm.trans (mul_comm _ _))

/-- A round of exchanges is a product of divided differences. -/
theorem roundOp_eval (m : ℕ) (hm : m < n + 1) (p : MvPolynomial (Fin (n + 1)) K)
    {z : Fin (n + 1) → κ} (hz : Function.Injective (v ∘ z)) :
    roundOp v m hm (fun y => eval (v ∘ y) p) z =
      eval (v ∘ z) (((downWord n m).reverse.map (divDiff K)).prod p) := by
  induction m generalizing p with
  | zero => simp [roundOp, downWord]
  | succ m ih =>
    rw [downWord_succ n m (by omega), List.reverse_cons, List.map_append, List.prod_append,
      Module.End.mul_apply, ← ih (by omega), roundOp, List.map_singleton, List.prod_singleton]
    exact roundOp_congr v _ (fun y hy => step_eval v ⟨m, by omega⟩ p hy) z hz

/-- The cascade is a product of divided differences. -/
theorem cascade_eval (m : ℕ) (hm : m + 1 ≤ n + 1) (p : MvPolynomial (Fin (n + 1)) K)
    {z : Fin (n + 1) → κ} (hz : Function.Injective (v ∘ z)) :
    cascade v (m + 1) hm (fun y => eval (v ∘ y) p) z =
      eval (v ∘ z) (((topWord n m).reverse.map (divDiff K)).prod p) := by
  induction m generalizing z with
  | zero => simp [cascade, roundOp, topWord]
  | succ m ih =>
    rw [topWord, List.reverse_append, List.map_append, List.prod_append, Module.End.mul_apply,
      ← roundOp_eval v (m + 1) hm _ hz, cascade]
    exact roundOp_congr v _ (fun y hy => ih (by omega) hy) z hz

/-- The permutation that reverses the first places has the reversed word as a reduced word. -/
theorem prod_reverse_topWord (R : Type*) [CommRing R] [IsDomain R] {m : ℕ} (hm : m ≤ n)
    {w : Equiv.Perm (Fin (n + 1))}
    (hw : ∀ i, (w i : ℕ) = if (i : ℕ) < m + 1 then m - i else i) :
    ((topWord n m).reverse.map (divDiff R)).prod = divDiffOfPerm R w := by
  let l := topWord n m
  have hl : (l.map (Equiv.Perm.coxeterGen n)).prod = w := Equiv.ext fun i => Fin.ext <| by
    rw [topWord_prod_apply n m hm, hw]
    exact if_congr Nat.lt_succ_iff.symm rfl rfl
  have hred : Equiv.Perm.coxeterLength n (l.map (Equiv.Perm.coxeterGen n)).prod = l.length := by
    by_contra h
    have h₁ := topWord_stairMono R n m hm
    rw [prod_eq_zero R n (hGenMul n) (hDesc2 n) (hDesc3 n) l h] at h₁
    exact zero_ne_one h₁
  have hinv : (l.reverse.map (Equiv.Perm.coxeterGen n)).prod = w⁻¹ := by
    rw [← hl, List.prod_inv_reverse, List.map_reverse, List.map_map]
    exact congrArg (fun f => (l.map f).reverse.prod) (funext fun i => (Equiv.swap_inv _ _).symm)
  have hw' : w⁻¹ = w := by
    refine inv_eq_of_mul_eq_one_left (Equiv.ext fun i => Fin.ext ?_)
    have h₁ := hw (w i)
    have h₂ := hw i
    rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    split_ifs at h₁ h₂ <;> omega
  rw [prod_eq_divDiffOfPerm R n (hGenMul n) (hDesc2 n) (hDesc3 n) l.reverse, hinv, hw']
  rw [hinv, coxeterLength_inv, ← hl, hred, List.length_reverse]

/-- Every function is interpolated by a polynomial at the rearrangements of a tuple with distinct
values. -/
theorem exists_interpolation {z : Fin (n + 1) → κ} (hz : Function.Injective (v ∘ z))
    (F : (Fin (n + 1) → κ) → K) : ∃ p : MvPolynomial (Fin (n + 1)) K,
      ∀ σ : Equiv.Perm (Fin (n + 1)), eval (v ∘ z ∘ σ) p = F (z ∘ σ) := by
  have hne : ∀ σ τ : Equiv.Perm (Fin (n + 1)), ∃ i, σ ≠ τ → v (z (σ i)) ≠ v (z (τ i)) :=
    fun σ τ => by
      by_contra! h
      exact (h 0).1 (Equiv.ext fun i => hz (h i).2)
  choose i hi using hne
  let L (σ : Equiv.Perm (Fin (n + 1))) : MvPolynomial (Fin (n + 1)) K :=
    ∏ τ ∈ Finset.univ.erase σ, (X (i σ τ) - C (v (z (τ (i σ τ)))))
  refine ⟨∑ σ : Equiv.Perm (Fin (n + 1)), C (F (z ∘ σ) / eval (v ∘ z ∘ σ) (L σ)) * L σ, fun σ => ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem σ (Finset.mem_univ σ), map_mul, eval_C, div_mul_cancel₀]
  · rw [map_prod, Finset.prod_ne_zero_iff]
    intro τ hτ
    simpa [sub_eq_zero] using hi σ τ (Finset.ne_of_mem_erase hτ).symm
  · intro τ _ hτ
    have h : eval (v ∘ z ∘ σ) (L τ) = 0 := (map_prod _ _ _).trans
      (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hτ.symm, Finset.mem_univ σ⟩) (by simp))
    rw [map_mul, h, mul_zero]

/-- **The cascade.** At a tuple with distinct values, the cascade on the first `m` places has the
value of the divided difference operator of the permutation that reverses these places, for any
polynomial that has the values of the function at the rearrangements of the tuple. -/
theorem cascade_eq {m : ℕ} (hm : m ≤ n + 1) {w : Equiv.Perm (Fin (n + 1))}
    (hw : ∀ i, (w i : ℕ) = if (i : ℕ) < m then m - 1 - i else i) {F : (Fin (n + 1) → κ) → K}
    {z : Fin (n + 1) → κ} (hz : Function.Injective (v ∘ z)) {p : MvPolynomial (Fin (n + 1)) K}
    (hp : ∀ σ : Equiv.Perm (Fin (n + 1)), eval (v ∘ z ∘ σ) p = F (z ∘ σ)) :
    cascade v m hm F z = eval (v ∘ z) (permutationDividedDifference K w p) := by
  have hF : cascade v m hm F z = cascade v m hm (fun y => eval (v ∘ y) p) z := by
    simp only [cascade_apply v m hm _ z hz, hp]
  rw [hF]
  cases m with
  | zero =>
    obtain rfl : w = 1 := Equiv.ext fun i => Fin.ext (by simpa using hw i)
    simp [cascade, permutationDividedDifference, divDiffOfPerm_one]
  | succ m =>
    rw [cascade_eval v m hm p hz, prod_reverse_topWord K (by omega) hw,
      permutationDividedDifference]

end Published3.Links.Cascade
