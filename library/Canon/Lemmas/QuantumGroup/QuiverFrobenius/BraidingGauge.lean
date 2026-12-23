/-
Arrows conjugated by reflection matrices.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BraidingQuiver

/-!
# The relations of an arrow are kept under conjugation by matrices that it moves across

The matrices `φ` may solve the reflection equations of `R P` or those of its inverse.

* `QuantumGroup.QuiverFrobenius.Braiding.MovingMatrices.isEdgePair_gauge`, `isLoopPair_gauge`: an
  arrow keeps its relations.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius.Braiding.MovingMatrices

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {V : Type*}
  [DecidableEq V] {d : V → ℕ} {β : Braiding B d} {φ : β.MovingMatrices}
  (hβ : β = stdBraiding B q d ∨ β = (stdBraiding B q d).symm)

include hβ

theorem std_hom_mul_pair (v w : V) :
    (stdBraiding B q d).hom v w * φ.pair w v = φ.pair v w * (stdBraiding B q d).hom v w := by
  rcases hβ with rfl | rfl
  exacts [φ.hom_mul_pair v w, φ.inv_mul_pair v w]

theorem std_hom_mul_pairInv (v w : V) :
    (stdBraiding B q d).hom v w * φ.pairInv w v = φ.pairInv v w * (stdBraiding B q d).hom v w := by
  rcases hβ with rfl | rfl
  exacts [φ.hom_mul_pairInv v w, φ.inv_mul_pairInv v w]

theorem std_inv_mul_pairInv (v w : V) :
    (stdBraiding B q d).inv v w * φ.pairInv w v = φ.pairInv v w * (stdBraiding B q d).inv v w := by
  rcases hβ with rfl | rfl
  exacts [φ.inv_mul_pairInv v w, φ.hom_mul_pairInv v w]

variable {r c r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
  {P' : Matrix (Fin (d r')) (Fin (d c')) B}

theorem gauge_mul_std_hom (hP : φ.Moves P) (hP' : φ.Moves P') :
    legOne (φ.gauge P) (d r') * (stdBraiding B q d).hom c r' * legOne (φ.gauge P') (d c) =
      φ.pair r r' * (legOne P (d r') * (stdBraiding B q d).hom c r' * legOne P' (d c)) *
        φ.pairInv c' c := by
  rcases hβ with rfl | rfl
  · exact gauge_mul_hom hP hP'
  · exact gauge_mul_inv (fun h => by simp [Braiding.symm, stdBraiding_hom_ne q h,
      stdBraiding_inv_ne q h]) (stdBraiding_hom_eq_inv_add q) hP hP'

theorem gauge_mul_std_inv (hP : φ.Moves P) (hP' : φ.Moves P') :
    legOne (φ.gauge P) (d r') * (stdBraiding B q d).inv c r' * legOne (φ.gauge P') (d c) =
      φ.pair r r' * (legOne P (d r') * (stdBraiding B q d).inv c r' * legOne P' (d c)) *
        φ.pairInv c' c := by
  rcases hβ with rfl | rfl
  · exact gauge_mul_inv (fun h => by simp [stdBraiding_hom_ne q h, stdBraiding_inv_ne q h])
      (stdBraiding_inv_eq_hom_add q) hP hP'
  · exact gauge_mul_hom hP hP'

/-- An exchange of one matrix with itself is kept. -/
theorem exch_gauge (hP : φ.Moves P)
    (h : (stdBraiding B q d).hom r r *
        (legOne P (d r) * (stdBraiding B q d).hom c r * legOne P (d c)) =
      legOne P (d r) * (stdBraiding B q d).hom c r * legOne P (d c) *
        (stdBraiding B q d).hom c c) :
    (stdBraiding B q d).hom r r *
        (legOne (φ.gauge P) (d r) * (stdBraiding B q d).hom c r * legOne (φ.gauge P) (d c)) =
      legOne (φ.gauge P) (d r) * (stdBraiding B q d).hom c r * legOne (φ.gauge P) (d c) *
        (stdBraiding B q d).hom c c := by
  rw [gauge_mul_std_hom hβ hP hP]
  set Z := legOne P (d r) * (stdBraiding B q d).hom c r * legOne P (d c)
  calc (stdBraiding B q d).hom r r * (φ.pair r r * Z * φ.pairInv c c)
      = φ.pair r r * ((stdBraiding B q d).hom r r * Z) * φ.pairInv c c := by
        simp only [← Matrix.mul_assoc, std_hom_mul_pair hβ]
    _ = φ.pair r r * Z * ((stdBraiding B q d).hom c c * φ.pairInv c c) := by
        rw [h]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [std_hom_mul_pairInv hβ]
        simp only [Matrix.mul_assoc]

/-- **An edge pair keeps its relations under conjugation.** -/
theorem isEdgePair_gauge {s t : V} (hst : s ≠ t) {X : Matrix (Fin (d s)) (Fin (d t)) B}
    {D : Matrix (Fin (d t)) (Fin (d s)) B} (h : IsEdgePair q X D) (hX : φ.Moves X)
    (hD : φ.Moves D) : IsEdgePair q (φ.gauge X) (φ.gauge D) := by
  refine ⟨(exch_iff_braid hst _).2 (exch_gauge hβ hX ((exch_iff_braid hst _).1 h.xx)),
    (exch_iff_braid hst.symm _).2 (exch_gauge hβ hD ((exch_iff_braid hst.symm _).1 h.dd)),
    (dx_iff_braid hst _ _).2 ?_⟩
  rw [gauge_mul_std_inv hβ hD hX, gauge_mul_std_hom hβ hX hD, (dx_iff_braid hst _ _).1 h.dx,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, φ.pair_mul_pairInv]
  simp only [← Matrix.mul_assoc, std_hom_mul_pair hβ]
  simp only [Matrix.mul_assoc, std_hom_mul_pairInv hβ]

/-- **A loop pair keeps its relations under conjugation.** -/
theorem isLoopPair_gauge {v : V} {A D : Matrix (Fin (d v)) (Fin (d v)) B} (h : IsLoopPair q A D)
    (hA : φ.Moves A) (hD : φ.Moves D) : IsLoopPair q (φ.gauge A) (φ.gauge D) := by
  obtain ⟨h1, h2⟩ := (loop_iff_braid v A D).1 h
  refine (loop_iff_braid v _ _).2 ⟨?_, ?_⟩
  · rintro M (rfl | rfl)
    exacts [exch_gauge hβ hA (h1 A (Or.inl rfl)), exch_gauge hβ hD (h1 D (Or.inr rfl))]
  · rw [gauge_mul_std_hom hβ hD hA, gauge_mul_std_hom hβ hA hD]
    set Z := legOne D (d v) * (stdBraiding B q d).hom v v * legOne A (d v)
    set Z' := legOne A (d v) * (stdBraiding B q d).hom v v * legOne D (d v)
    calc (stdBraiding B q d).hom v v * (φ.pair v v * Z * φ.pairInv v v)
        = φ.pair v v * ((stdBraiding B q d).hom v v * Z) * φ.pairInv v v := by
          simp only [← Matrix.mul_assoc, std_hom_mul_pair hβ]
      _ = φ.pair v v * Z' * ((stdBraiding B q d).inv v v * φ.pairInv v v) := by
          rw [h2]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [std_inv_mul_pairInv hβ]
          simp only [Matrix.mul_assoc]

end QuantumGroup.QuiverFrobenius.Braiding.MovingMatrices

end
