import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The chains of the dual blocks

Let `d` be the incidence numbers of the simplices of a triangulated closed manifold and `o` the
coefficients of its fundamental cycle. The dual block of a simplex is the chain of the flags of
simplices that start at it, each weighted by the product of its incidence numbers and the
coefficient of its last simplex. Its boundary, twisted on the face that loses the first simplex,
is the combination of the dual blocks of the cofacets; only `d ∘ d = 0` and `d o = 0` are used.

## Main definitions

* `Canon.flagBoundary`: the boundary of a flag, twisted on the face without the first simplex;
* `Canon.dualBlock`: the chain of the flags that start at a given simplex.

## Main results

* `Canon.dualBlock_apply`: its coefficient at a flag;
* `Canon.flagBoundary_dualBlock`: the boundary of a dual block.
-/

noncomputable section

open Finsupp

namespace Canon

variable {σ R : Type*} [CommRing R]

/-- The boundary of a sequence of simplices: the face without the first one has the weight
`w` of the first two, the others alternate in sign. -/
def flagBoundary (w : σ → σ → R) (k : ℕ) :
    ((Fin (k + 2) → σ) →₀ R) →ₗ[R] (Fin (k + 1) → σ) →₀ R :=
  linearCombination R fun f => single (Fin.tail f) (w (f 0) (f 1)) +
    ∑ j : Fin (k + 1), single (f ∘ j.succ.succAbove) ((-1 : R) ^ ((j : ℕ) + 1))

theorem flagBoundary_single (w : σ → σ → R) {k : ℕ} (f : Fin (k + 2) → σ) (c : R) :
    flagBoundary w k (single f c) = single (Fin.tail f) (c * w (f 0) (f 1)) +
      ∑ j : Fin (k + 1), single (f ∘ j.succ.succAbove) (c * (-1) ^ ((j : ℕ) + 1)) := by
  simp [flagBoundary, linearCombination_single, smul_add, Finset.smul_sum]

/-- Putting a simplex first, as a map of chains. -/
abbrev consChain (s : σ) (k : ℕ) :
    ((Fin (k + 1) → σ) →₀ R) →ₗ[R] (Fin (k + 2) → σ) →₀ R :=
  lmapDomain R R fun g : Fin (k + 1) → σ => (Fin.cons s g : Fin (k + 2) → σ)

/-- The faces with the first simplex kept are minus the faces of the rest put behind it. -/
theorem flagBoundary_consChain (w : σ → σ → R) (s : σ) {k : ℕ} (x : (Fin (k + 2) → σ) →₀ R) :
    flagBoundary w (k + 1) (consChain s (k + 1) x) =
      (linearCombination R fun g => single g (w s (g 0))) x -
        consChain s k (flagBoundary (fun _ _ => 1) k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single g c =>
    rw [consChain, lmapDomain_apply, mapDomain_single, flagBoundary_single,
      linearCombination_single,
      flagBoundary_single, map_add, map_sum, smul_single, smul_eq_mul, Fin.tail_cons,
      Fin.cons_zero, Fin.cons_one, sub_eq_add_neg, neg_add, ← Finset.sum_neg_distrib,
      Fin.sum_univ_succ]
    simp only [lmapDomain_apply, mapDomain_single, ← single_neg]
    congr 2
    · congr 1
      · funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]
      · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      · funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      · simp [pow_succ]

variable [Fintype σ] (d : σ → σ → R) (o : σ → R)

/-- The dual block of a simplex: the chain of the sequences of `k + 1` simplices that start at it,
with the product of their incidence numbers and the coefficient of the last simplex. -/
def dualBlock : ∀ k : ℕ, σ → (Fin (k + 1) → σ) →₀ R
  | 0, s => single ![s] (o s)
  | k + 1, s => ∑ u, d s u • consChain s k (dualBlock k u)

open scoped Classical in
/-- The coefficient of a dual block at a sequence of simplices. -/
theorem dualBlock_apply {k : ℕ} (s : σ) (f : Fin (k + 1) → σ) :
    dualBlock d o k s f = if f 0 = s then
      (∏ j : Fin k, d (f j.castSucc) (f j.succ)) * o (f (Fin.last k)) else 0 := by
  induction k generalizing s with
  | zero =>
    have h : (![s] = f) ↔ f 0 = s :=
      ⟨fun h => by simp [← h], fun h => funext fun i => by simp [Fin.fin_one_eq_zero i, h]⟩
    by_cases h0 : f 0 = s <;>
      simp [dualBlock, single_apply, h, h0, Fin.fin_one_eq_zero (Fin.last 0)]
  | succ k ih =>
    obtain ⟨a, g, rfl⟩ : ∃ a g, f = Fin.cons a g := ⟨_, _, (Fin.cons_self_tail f).symm⟩
    simp only [dualBlock, consChain, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      lmapDomain_apply, Fin.cons_zero]
    by_cases h : a = s
    · subst h
      have hinj : Function.Injective fun g : Fin (k + 1) → σ => (Fin.cons a g : Fin (k + 2) → σ) :=
        fun g g' h => by simpa using congrArg Fin.tail h
      simp only [if_true, mapDomain_apply hinj, ih]
      simp [Fin.prod_univ_succ, ← Fin.succ_last, mul_assoc]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [mapDomain_of_notMem_range _ _ (fun ⟨g', hg⟩ => h (by simpa using (congrFun hg 0).symm)),
        mul_zero]

/-- **The boundary of a dual block** is the combination of the dual blocks of the cofacets, with
the incidence numbers and the weights of the lost first face. -/
theorem flagBoundary_dualBlock (hd : ∀ s t, ∑ u, d s u * d u t = 0)
    (ho : ∀ s, ∑ t, d s t * o t = 0) (w : σ → σ → R) (k : ℕ) (s : σ) :
    flagBoundary w k (dualBlock d o (k + 1) s) = ∑ u, (d s u * w s u) • dualBlock d o k u := by
  induction k generalizing s w with
  | zero =>
    have h : ∀ u : σ,
        ((Fin.cons s ![u] : Fin 2 → σ) ∘ ((0 : Fin 1).succ).succAbove) = ![s] :=
      fun u => funext fun i => by simp [Fin.fin_one_eq_zero i]
    simp only [dualBlock, consChain, map_sum, lmapDomain_apply, mapDomain_single,
      flagBoundary_single, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Finset.sum_add_distrib,
      smul_single, smul_eq_mul, Fin.tail_cons, Fin.cons_zero, Fin.cons_one, h]
    rw [← single_finsetSum]
    simp [ho]
    exact Finset.sum_congr rfl fun u _ => congrArg _ (by ring)
  | succ k ih =>
    have hfirst : ∀ u, (linearCombination R fun g => single g (w s (g 0)))
        (dualBlock d o (k + 1) u) = w s u • dualBlock d o (k + 1) u := fun u => by
      classical
      ext g
      rw [linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
        Finset.sum_eq_single g]
      · by_cases hg : g 0 = u
        · simp [hg, mul_comm]
        · simp [dualBlock_apply, hg]
      · exact fun g' _ hne => by simp [hne]
      · exact fun hg => by simp [Finsupp.notMem_support_iff.1 hg]
    rw [dualBlock]
    simp only [map_sum, map_smul, flagBoundary_consChain, hfirst, ih, smul_sub,
      Finset.sum_sub_distrib, smul_smul, Finset.smul_sum, mul_one]
    rw [sub_eq_self, Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Finset.sum_smul, hd, zero_smul]

end Canon

end
