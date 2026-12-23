import Canon.Other.Proofs.FiniteType.DrinfeldKohno
import Canon.Other.Proofs.FiniteType.FreeSeries
import Mathlib.Tactic.NoncommRing

/-!
# Characters of horizontal chord algebras

The characters counting the chords that join two chosen strands, and the projection of the
algebra on three strands to the free algebra on two letters, with its coefficient functionals.
-/

namespace Canon.HorizontalChordAlgebra

variable {K : Type*} [CommRing K]

/-- The functional on horizontal diagrams counting the chord between strands `p` and `q`. -/
def countPair {m : ℕ} (p q : Fin m) : Fin m → Fin m → K := fun i j =>
  if i ≠ j ∧ ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) then 1 else 0

theorem isFamily_countPair {m : ℕ} (p q : Fin m) :
    IsInfinitesimalBraidFamily (countPair (K := K) p q) where
  symm i j := by simp [countPair, ne_comm, or_comm, and_comm]
  diag i := by simp [countPair]
  disjoint _ _ _ _ _ _ := Commute.all _ _
  fourTerm _ _ _ := Commute.all _ _

noncomputable section

/-- The images `a`, `b`, `-a - b` of the chords on three strands in the free algebra. -/
def freeFamily : Fin 3 → Fin 3 → FreeAlgebra K (Fin 2) :=
  let a := FreeAlgebra.ι K (0 : Fin 2)
  let b := FreeAlgebra.ι K (1 : Fin 2)
  ![![0, a, -a - b], ![a, 0, b], ![-a - b, b, 0]]

theorem isFamily_freeFamily : IsInfinitesimalBraidFamily (freeFamily (K := K)) where
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  diag i := by fin_cases i <;> rfl
  disjoint {i j k l} h1 h2 h3 h4 h5 h6 := by omega
  fourTerm {i j k} h1 h2 h3 := by
    rw [Commute, SemiconjBy]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [freeFamily] <;> noncomm_ring

/-- The projection killing the central element `t₁₂ + t₁₃ + t₂₃`. -/
def toFree : HorizontalChordAlgebra K 3 →ₐ[K] FreeAlgebra K (Fin 2) :=
  lift freeFamily isFamily_freeFamily

@[simp] theorem toFree_chord (i j : Fin 3) :
    toFree (chord i j : HorizontalChordAlgebra K 3) = freeFamily i j :=
  lift_chord _ _ i j

/-- The coefficient of a word in the free algebra. -/
def wordCoeff (w : List (Fin 2)) : FreeAlgebra K (Fin 2) →ₗ[K] K where
  toFun x := (FreeAlgebra.equivMonoidAlgebraFreeMonoid x).coeff (FreeMonoid.ofList w)
  map_add' x y := by simp
  map_smul' r x := by simp

theorem wordCoeff_mul (w : List (Fin 2)) (i j : Fin 2) :
    wordCoeff (K := K) w (FreeAlgebra.ι K i * FreeAlgebra.ι K j) = if w = [i, j] then 1 else 0 := by
  have h : (FreeSeries.wordProd [i, j] : FreeAlgebra K (Fin 2)) =
      FreeAlgebra.ι K i * FreeAlgebra.ι K j := by simp [FreeSeries.wordProd]
  simp only [wordCoeff, ← h, LinearMap.coe_mk, AddHom.coe_mk, FreeSeries.equiv_wordProd,
    MonoidAlgebra.coeff_single]
  rcases eq_or_ne w [i, j] with rfl | hw
  · simp
  · rw [if_neg hw, Finsupp.single_eq_of_ne fun e => hw (FreeMonoid.ofList.injective e)]

end

end Canon.HorizontalChordAlgebra
