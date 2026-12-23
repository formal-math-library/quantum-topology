/-
The vine test on matrices given by rows, as the enumeration stores them.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Piece
import Canon.Lemmas.SmallIndexSubfactors.Vines.Finished

/-!
# Vine certificates on lists

A finished graph behind a chain is stored as the row `a` of edges to the end of the chain and the
matrix `M` of edges among the later vertices, given by rows. Its certificate is a list `y` of
elements of `ℤ√5`, a number `σ` and a bound `N`.

* `SmallIndexSubfactors.Vines.mem_of_isVine`: the chain length is among the listed ones.
-/

open Subfactor.Gap

namespace SmallIndexSubfactors.Vines

/-- The test of a certificate `y`, `σ`, `N`: `y (√5 - M) = σ a`, the relation has no solution
from `N` on, and those below `N` are all in `allowed`. -/
def isVine (a : List ℕ) (M : List (List ℕ)) (y : List (Zsqrtd ((5 : ℕ) : ℤ)))
    (σ : Zsqrtd ((5 : ℕ) : ℤ)) (N : ℕ) (allowed : List ℕ) : Bool :=
  vineCheck (fun i : Fin M.length => a.getD i 0) (fun i j => entry M i j)
      (fun i => y.getD i 0) σ N &&
    (chainZeros σ (∑ i : Fin M.length, y.getD i 0 * (a.getD i 0 : Zsqrtd ((5 : ℕ) : ℤ))) N).all
      fun k => allowed.contains k

variable {V : Type*} {G : WGraph V}

/-- **A certified vine at index five.** A weighted graded graph with eigenvalue `√5` made of a
chain of depths `0, …, n` and of the listed vertices has `n` among the allowed lengths. -/
theorem mem_of_isVine (h : G.IsGraded (√5)) {n : ℕ} {c : ℕ → V} (hc : G.IsChainOf (n + 1) c)
    {a : List ℕ} {M : List (List ℕ)} {y : List (Zsqrtd ((5 : ℕ) : ℤ))}
    {σ : Zsqrtd ((5 : ℕ) : ℤ)} {N : ℕ} {allowed : List ℕ}
    (hv : isVine a M y σ N allowed = true) (f : Fin M.length ↪ V)
    (hrange : ∀ v, n < G.depth v ↔ v ∈ Set.range f)
    (ha : ∀ i : Fin M.length, nearAdj G (c n) (f i) = a.getD i 0)
    (hM : ∀ i j : Fin M.length, nearAdj G (f i) (f j) = entry M i j) : n ∈ allowed := by
  obtain ⟨hcheck, hall⟩ := (Bool.and_eq_true _ _).mp hv
  have hn := length_mem_chainZeros h hc f hrange _ _ ha hM hcheck
  simpa using List.all_eq_true.1 hall n hn

end SmallIndexSubfactors.Vines
