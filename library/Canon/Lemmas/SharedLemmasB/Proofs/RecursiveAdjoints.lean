/-
Adjoints in all dimensions, level by level and by recursion.
-/
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Recursive

/-!
# Adjoints for the morphisms of all dimensions

`HigherCat.HasAdjoints` asks for adjoints of `j`-morphisms in the levels of an n-uple simplicial
space, `CobordismLurie.AdmitsAdjointsRec` goes down through the spaces of morphisms to a homotopy
2-category.  For complete n-fold Segal spaces the first is the second in every dimension.

## Main results

* `SharedLemmasB.RecursiveAdjoints.hasAdjoints_iff`: the two notions compared.
-/

universe u

open HigherCat CobordismLurie

namespace SharedLemmasB.RecursiveAdjoints

/-- Outside of the dimensions `1, …, n - 1` the recursion asks for nothing. -/
theorem admitsAdjointsRec_of_le : ∀ {n : ℕ} (k : ℕ) (X : NUpleSimplicialSpace.{u} n)
    (hX : IsNFoldSegal X), k = 0 ∨ n ≤ k → AdmitsAdjointsRec k X hX
  | 0, _, _, _, _ => trivial
  | 1, 0, _, _, _ => trivial
  | 1, 1, _, _, _ => trivial
  | _ + 2, 0, _, _, _ => trivial
  | _ + 2, 1, _, _, h => absurd h (by omega)
  | 1, k + 2, X, hX, _ => fun a b =>
      admitsAdjointsRec_of_le (k + 1) (X.homSpace a b) (hX.homSpace a b) (Or.inr (by omega))
  | _ + 2, k + 2, X, hX, h => fun a b =>
      admitsAdjointsRec_of_le (k + 1) (X.homSpace a b) (hX.homSpace a b) (Or.inr (by omega))

/-- **A complete n-fold Segal space has adjoints exactly when it admits them by recursion** in every
dimension. -/
theorem hasAdjoints_iff {n : ℕ} {X : NUpleSimplicialSpace.{u} n} (hX : IsCompleteNFoldSegal X)
    (h : IsNFoldSegal X) : HasAdjoints X ↔ ∀ k, AdmitsAdjointsRec k X h := by
  refine ⟨fun hA k => ?_, fun hR k hk hkn =>
    (admitsAdjointsRec_iff_admitsAdjoints hX h hk hkn).1 (hR k)⟩
  by_cases hk : 0 < k ∧ k < n
  · exact (admitsAdjointsRec_iff_admitsAdjoints hX h hk.1 hk.2).2 (hA k hk.1 hk.2)
  · exact admitsAdjointsRec_of_le k X h (by omega)

end SharedLemmasB.RecursiveAdjoints
