import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.FiniteType.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The value of an associator on a braid closed by nested cups

A braid on `n` strands is closed by `n` nested cups and caps: the strands `q < n` on the left
return downwards and the strands on the right carry the braid, the position `0` outermost. With
the parenthesisation in which the cluster of the position `q` is
`(L q ((cluster of q + 1) (R q)))`, an associator gives each letter a series of chord diagrams on
the `2 n` strands, and a word the product of the series of its letters.

## Main definitions

* `Canon.FiniteType.CupTree.braidValue`: the series of a word.
* `Canon.FiniteType.CupTree.closureGluing`: the gluing of the strands by the cups and the caps.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {α : Type*} {N k n m : ℕ}

/-- A series on `k` strands placed on clusters of strands: the strands sent to `k` are bare. -/
def ChordSeries.onClusters (f : Fin N → Fin (k + 1)) : ChordSeries R k →ₐ[R] ChordSeries R N :=
  (ChordSeries.pullStrands f).comp (ChordSeries.extendStrands Fin.castSuccEmb)

namespace CupTree

/-- The returning strand of the position `q`. -/
def leftStrand (q : Fin n) : Fin (n + n) := Fin.castAdd n q

/-- The braided strand with the label `q`. -/
def rightStrand (q : Fin n) : Fin (n + n) := Fin.natAdd n q

/-- The strands of the inner `n` positions among those of `n + 1`. -/
def innerEmb (n : ℕ) : Fin (n + n) ↪ Fin ((n + 1) + (n + 1)) where
  toFun := Fin.addCases (fun q => leftStrand q.succ) fun q => rightStrand q.succ
  inj' a b h := by
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, leftStrand, rightStrand, Fin.ext_iff,
        Fin.val_castAdd, Fin.val_natAdd, Fin.val_succ] at h ⊢ <;> omega

/-- The inner position `q` of the left strands is the position `q.succ`. -/
theorem innerEmb_leftStrand (q : Fin n) : innerEmb n (leftStrand q) = leftStrand q.succ := by
  simp only [innerEmb, Function.Embedding.coeFn_mk, leftStrand, Fin.addCases_left]

/-- The inner position `q` of the right strands is the position `q.succ`. -/
theorem innerEmb_rightStrand (q : Fin n) : innerEmb n (rightStrand q) = rightStrand q.succ := by
  simp only [innerEmb, Function.Embedding.coeFn_mk, rightStrand, Fin.addCases_right]

/-- A permutation of the positions acting on the braided strands. -/
def rightPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + n)) :=
  finSumFinEquiv.permCongr ((Equiv.refl (Fin n)).sumCongr π)

/-- A renaming keeps the left strands. -/
theorem rightPerm_leftStrand (π : Equiv.Perm (Fin n)) (q : Fin n) :
    rightPerm π (leftStrand q) = leftStrand q := by
  simp [rightPerm, leftStrand]

/-- A renaming moves the right strands by the permutation. -/
theorem rightPerm_rightStrand (π : Equiv.Perm (Fin n)) (q : Fin n) :
    rightPerm π (rightStrand q) = rightStrand (π q) := by
  simp [rightPerm, rightStrand, -Fin.natAdd_eq_addNat]

/-- The trivial renaming. -/
theorem rightPerm_one : rightPerm (1 : Equiv.Perm (Fin n)) = 1 :=
  Equiv.ext fun s => by
    induction s using Fin.addCases with
    | left q => exact rightPerm_leftStrand 1 q
    | right q => exact rightPerm_rightStrand 1 q

/-- Renamings compose. -/
theorem rightPerm_mul (π π' : Equiv.Perm (Fin n)) :
    rightPerm (π * π') = rightPerm π * rightPerm π' :=
  Equiv.ext fun s => by
    induction s using Fin.addCases with
    | left q =>
      show rightPerm (π * π') (leftStrand q) = rightPerm π (rightPerm π' (leftStrand q))
      simp only [rightPerm_leftStrand]
    | right q =>
      show rightPerm (π * π') (rightStrand q) = rightPerm π (rightPerm π' (rightStrand q))
      simp only [rightPerm_rightStrand, Equiv.Perm.mul_apply]

/-- The map of the strands to clusters given on the two outer positions and on all inner
strands. -/
def blockMap (l₀ l₁ r₀ r₁ rest : α) : Fin ((m + 2) + (m + 2)) → α :=
  Fin.addCases (Fin.cases l₀ (Fin.cases l₁ fun _ => rest))
    (Fin.cases r₀ (Fin.cases r₁ fun _ => rest))

variable [Algebra ℚ R]

/-- The exchange of the two outer braided strands: two reassociations, half a chord with the
sign of the letter, and two reassociations back. -/
def outerValue (Φ : ChordSeries R 3) (b : Bool) : ChordSeries R ((m + 2) + (m + 2)) :=
  ChordSeries.onClusters (blockMap 3 2 1 0 1) Φ * ChordSeries.onClusters (blockMap 3 3 1 0 2) Φ *
    (if b then ChordSeries.expHalfChord (rightStrand 0) (rightStrand 1)
      else ChordSeries.expNegHalfChord (rightStrand 0) (rightStrand 1)) *
    ChordSeries.onClusters (blockMap 3 3 2 1 0) Φ * ChordSeries.onClusters (blockMap 3 0 2 1 1) Φ

/-- The series of a letter. -/
def letterValue (Φ : ChordSeries R 3) :
    ∀ {n : ℕ}, Fin (n - 1) → Bool → ChordSeries R (n + n)
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | _ + 2, i, b => Fin.cases (outerValue Φ b)
      (fun j => ChordSeries.extendStrands (innerEmb _) (letterValue Φ j b)) i

/-- The series of a word, the first letter at the bottom, the strands labelled by their positions
at the bottom. -/
def braidValue (Φ : ChordSeries R 3) : List (Fin (n - 1) × Bool) → ChordSeries R (n + n)
  | [] => 1
  | a :: l => ChordSeries.permuteStrands
      (rightPerm (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1))) (braidValue Φ l) *
        letterValue Φ a.1 a.2

/-- The gluing of the closure: from the position `x c` a circle runs down the returning strand,
through the cup and up the braided strand to the position that `π` gives, until it closes. -/
def closureGluing (π : Equiv.Perm (Fin n)) (x : Fin k → Fin n) (c : Fin k) :
    List (Fin (n + n) × Bool) :=
  (List.range (Function.minimalPeriod π (x c))).flatMap fun j =>
    [(leftStrand ((π ^ j) (x c)), false), (rightStrand ((π ^ j) (x c)), true)]

end CupTree

end Canon.FiniteType
