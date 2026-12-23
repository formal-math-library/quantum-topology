import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Inserting a monoidal index

An `E_{m+1}`-monoidal object restricts to an `E_m`-monoidal one along the functor which puts `[1]`
in the last of the monoidal indices.
-/

open CategoryTheory Opposite Simplicial

namespace Canon

variable {m n : ℕ}

namespace MultiSimplex

/-- Insert the index `[1]` after the first `m` indices. The underlying `E_m`-monoidal object of an
`E_{m+1}`-monoidal one is its restriction along this functor: the last monoidal direction is
forgotten. -/
def insertOne (m n : ℕ) : MultiSimplex (m + n) ⥤ MultiSimplex (m + 1 + n) :=
  Functor.pi' fun j ↦ Fin.addCases
    (fun i ↦ Fin.lastCases ((Functor.const _).obj ⦋1⦌)
      (fun i ↦ Pi.eval (fun _ : Fin (m + n) ↦ SimplexCategory) (Fin.castAdd n i)) i)
    (fun i ↦ Pi.eval (fun _ : Fin (m + n) ↦ SimplexCategory) (Fin.natAdd m i)) j

/-- The first `m` indices are unchanged by inserting `[1]`. -/
lemma insertOne_eval_castSucc (i : Fin m) :
    insertOne m n ⋙ Pi.eval _ (Fin.castAdd n i.castSucc) =
      Pi.eval (fun _ : Fin (m + n) ↦ SimplexCategory) (Fin.castAdd n i) := by
  rw [insertOne, Functor.pi'_eval, Fin.addCases_left, Fin.lastCases_castSucc]

/-- The inserted index is `[1]`. -/
lemma insertOne_eval_last :
    insertOne m n ⋙ Pi.eval _ (Fin.castAdd n (Fin.last m)) = (Functor.const _).obj ⦋1⦌ := by
  rw [insertOne, Functor.pi'_eval, Fin.addCases_left, Fin.lastCases_last]

/-- The last `n` indices are unchanged by inserting `[1]`. -/
lemma insertOne_eval_natAdd (i : Fin n) :
    insertOne m n ⋙ Pi.eval _ (Fin.natAdd (m + 1) i) =
      Pi.eval (fun _ : Fin (m + n) ↦ SimplexCategory) (Fin.natAdd m i) := by
  rw [insertOne, Functor.pi'_eval, Fin.addCases_right]

/-- Inserting an index does not change the last `n` indices. -/
def insertOneInnerProjIso (m n : ℕ) : insertOne m n ⋙ innerProj (m + 1) n ≅ innerProj m n :=
  NatIso.pi' fun i ↦ eqToIso (insertOne_eval_natAdd i)

/-- The first `m` lengths are unchanged by inserting `[1]`. -/
lemma len_insertOne_castSucc (v : MultiSimplex (m + n)) (i : Fin m) :
    ((outerProj (m + 1) n).obj ((insertOne m n).obj v) i.castSucc).len =
      ((outerProj m n).obj v i).len :=
  congrArg SimplexCategory.len (Functor.congr_obj (insertOne_eval_castSucc i) v)

/-- The inserted index has length `1`. -/
lemma len_insertOne_last (v : MultiSimplex (m + n)) :
    ((outerProj (m + 1) n).obj ((insertOne m n).obj v) (Fin.last m)).len = 1 :=
  congrArg SimplexCategory.len (Functor.congr_obj insertOne_eval_last v)

end MultiSimplex

end Canon
