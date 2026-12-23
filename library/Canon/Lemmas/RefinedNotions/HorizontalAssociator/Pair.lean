import Canon.Lemmas.RefinedNotions.HorizontalAssociator.Basic
import Canon.Lemmas.StrandChord.EvenAssociator

/-!
# The inverse of an associator of chord diagrams

The two orders in which products of chord diagrams are read give two forms of the equations of an
associator, and the inverse of a solution of the one is a solution of the other.

## Main results

* `RefinedNotions.isAssociatorPair_rMatrix_iff`: the pair of `Φ` and `exp(u / 2)` is an associator
  exactly when `Φ` is group-like and `Φ^{321}`, the inverse of `Φ`, satisfies the axioms of
  `StrandChord.IsAssociator`.
-/

open StrandChord StrandChord.CompletedChordAlgebra

namespace RefinedNotions

variable {K : Type*} [Field K] [CharZero K] {Φ Φ' : CompletedChordAlgebra K (Fin 3)}

/-- The rotation of the strands that moves the first strand to the last place carries the double of
`exp(u / 2)` along the second strand to its double along the first. -/
theorem permute_double_one_rMatrix :
    permute K (finRotate 3).symm (double K 1 (rMatrix K (0 : Fin 2) 1).val) =
      double K 0 (rMatrix K (0 : Fin 2) 1).val := by
  have hs : permute K (Equiv.swap 0 1) (rMatrix K (0 : Fin 2) 1).val =
      (rMatrix K (0 : Fin 2) 1).val := by
    rw [permute_rMatrix_val K _ (by decide)]
    exact congrArg Units.val (rMatrix_comm (R := K) (by decide))
  rw [← congrArg (double K 0) hs]
  unfold permute double
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull K f _) (by decide)

/-- With a further strand, `exp(u / 2)` becomes the exponential of half the chord between the two
other strands. -/
theorem pullU_insertNth_rMatrix (i : Fin 3) :
    pullU K (Fin.insertNth i none fun a => some a) (rMatrix K (0 : Fin 2) 1) =
      rMatrix K (i.succAbove 0) (i.succAbove 1) := by
  refine pullU_rMatrix_of_filter K _ (by decide) ?_ ?_ <;> revert i <;> decide

/-- If `Φ` is group-like and its inverse satisfies the axioms of `StrandChord.IsAssociator`, then
the pair of `Φ` and the exponential of half a chord is an associator. -/
theorem isAssociatorPair_of_mul_eq_one (hg : IsGroupLike Φ) (h : IsAssociator K Φ')
    (h1 : Φ * Φ' = 1) (h2 : Φ' * Φ = 1) :
    IsAssociatorPair Φ (rMatrix K (0 : Fin 2) 1).val := by
  have hm : ∀ {n : ℕ} (f : CompletedChordAlgebra K (Fin 3) →ₐ[K] CompletedChordAlgebra K (Fin n)),
      f Φ * f Φ' = 1 := fun f => by rw [← map_mul, h1, map_one]
  have hm' : ∀ {n : ℕ} (f : CompletedChordAlgebra K (Fin 3) →ₐ[K] CompletedChordAlgebra K (Fin n)),
      f Φ' * f Φ = 1 := fun f => by rw [← map_mul, h2, map_one]
  have hinv : Ring.inverse Φ = Φ' := Ring.inverse_unit ⟨Φ, Φ', h1, h2⟩
  have h12 : addStrand K 0 (rMatrix K (0 : Fin 2) 1).val = (rMatrix K (1 : Fin 3) 2).val :=
    congrArg Units.val (pullU_insertNth_rMatrix 0)
  have h02 : addStrand K 1 (rMatrix K (0 : Fin 2) 1).val = (rMatrix K (0 : Fin 3) 2).val :=
    congrArg Units.val (pullU_insertNth_rMatrix 1)
  have h12' : addStrand K 0 (rMatrix K (0 : Fin 2) 1)⁻¹.val = (rMatrix K (1 : Fin 3) 2)⁻¹.val :=
    congrArg (fun u : (CompletedChordAlgebra K (Fin 3))ˣ => u⁻¹.val) (pullU_insertNth_rMatrix 0)
  have h02' : addStrand K 1 (rMatrix K (0 : Fin 2) 1)⁻¹.val = (rMatrix K (0 : Fin 3) 2)⁻¹.val :=
    congrArg (fun u : (CompletedChordAlgebra K (Fin 3))ˣ => u⁻¹.val) (pullU_insertNth_rMatrix 1)
  refine ⟨hg, ⟨component_zero_rMatrix K 0 1, isComulSquare_rMatrix 0 1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine left_inv_eq_right_inv (a := double K 2 Φ' * double K 0 Φ') ?_ ?_
    · rw [← h.pentagon]
      calc addStrand K 3 Φ * double K 1 Φ * addStrand K 0 Φ *
            (addStrand K 0 Φ' * double K 1 Φ' * addStrand K 3 Φ') =
          addStrand K 3 Φ * (double K 1 Φ * (addStrand K 0 Φ * addStrand K 0 Φ') *
            double K 1 Φ') * addStrand K 3 Φ' := by simp only [mul_assoc]
        _ = 1 := by rw [hm, mul_one, hm, mul_one, hm]
    · calc double K 2 Φ' * double K 0 Φ' * (double K 0 Φ * double K 2 Φ) =
          double K 2 Φ' * (double K 0 Φ' * double K 0 Φ) * double K 2 Φ := by
            simp only [mul_assoc]
        _ = 1 := by rw [hm', mul_one, hm']
  · have e := congrArg (permute K (finRotate 3).symm) h.hexagon
    rw [map_mul, map_mul, map_mul, map_mul, permute_permute, permute_permute,
      permute_double_one_rMatrix, permute_rMatrix_val K _ (by decide),
      permute_rMatrix_val K _ (by decide), show (finRotate 3).symm * finRotate 3 = 1 by decide,
      show (finRotate 3).symm * Equiv.swap 0 1 = Equiv.swap 1 2 by decide, permute_one,
      show (finRotate 3).symm 0 = 2 by decide, show (finRotate 3).symm 2 = 1 by decide,
      show (finRotate 3).symm 1 = 0 by decide,
      rMatrix_comm (R := K) (show (2 : Fin 3) ≠ 1 by decide),
      rMatrix_comm (R := K) (show (2 : Fin 3) ≠ 0 by decide)] at e
    rw [h12, h02, hinv]
    calc double K 0 (rMatrix K (0 : Fin 2) 1).val =
        Φ * (Φ' * double K 0 (rMatrix K (0 : Fin 2) 1).val *
          permute K (finRotate 3).symm Φ') * permute K (finRotate 3).symm Φ := by
          rw [mul_assoc Φ', ← mul_assoc Φ, h1, one_mul, mul_assoc, hm', mul_one]
      _ = _ := by
          rw [e]
          simp only [mul_assoc]
  · have e := h.hexagon_double_zero K
    rw [show Ring.inverse (permute K (Equiv.swap 1 2) Φ') = permute K (Equiv.swap 1 2) Φ from
      Ring.inverse_unit ⟨_, _, hm' _, hm _⟩] at e
    rw [show Ring.inverse (rMatrix K (0 : Fin 2) 1).val = (rMatrix K (0 : Fin 2) 1)⁻¹.val from
      Ring.inverse_unit _, h12', h02', hinv]
    refine left_inv_eq_right_inv (a := double K 0 (rMatrix K (0 : Fin 2) 1).val) ?_ ?_
    · rw [← map_mul, Units.inv_mul, map_one]
    · rw [e]
      have hu : ∀ a b c r s : (CompletedChordAlgebra K (Fin 3))ˣ,
          a * r * b⁻¹ * s * c * (c⁻¹ * s⁻¹ * b * r⁻¹ * a⁻¹) = 1 := fun a b c r s => by group
      exact congrArg Units.val (hu ⟨_, _, hm' _, hm _⟩ ⟨_, _, hm' _, hm _⟩ ⟨Φ', Φ, h2, h1⟩
        (rMatrix K 0 2) (rMatrix K 1 2))
  · intro i
    have hd : delete K i Φ' = 1 := by
      fin_cases i
      exacts [h.delete_zero, h.delete_one, h.delete_two]
    have e := hm (delete K i)
    rwa [hd, mul_one] at e
  · have hs : Φ = permute K (Equiv.swap 0 2) Φ' := left_inv_eq_right_inv h1 h.mul_permute
    calc permute K (Equiv.swap 0 2) Φ * Φ =
        permute K (Equiv.swap 0 2) Φ * permute K (Equiv.swap 0 2) Φ' := congrArg _ hs
      _ = 1 := hm _

/-- If the pair of `Φ` and the exponential of half a chord is an associator, then the inverse of `Φ`
satisfies the axioms of `StrandChord.IsAssociator`. -/
theorem IsAssociatorPair.isAssociator_of_mul_eq_one
    (h : IsAssociatorPair Φ (rMatrix K (0 : Fin 2) 1).val) (h1 : Φ * Φ' = 1) (h2 : Φ' * Φ = 1) :
    IsAssociator K Φ' := by
  have hm : ∀ {n : ℕ} (f : CompletedChordAlgebra K (Fin 3) →ₐ[K] CompletedChordAlgebra K (Fin n)),
      f Φ * f Φ' = 1 := fun f => by rw [← map_mul, h1, map_one]
  have hm' : ∀ {n : ℕ} (f : CompletedChordAlgebra K (Fin 3) →ₐ[K] CompletedChordAlgebra K (Fin n)),
      f Φ' * f Φ = 1 := fun f => by rw [← map_mul, h2, map_one]
  have hinv : Ring.inverse Φ = Φ' := Ring.inverse_unit ⟨Φ, Φ', h1, h2⟩
  have h12 : addStrand K 0 (rMatrix K (0 : Fin 2) 1).val = (rMatrix K (1 : Fin 3) 2).val :=
    congrArg Units.val (pullU_insertNth_rMatrix 0)
  have h02 : addStrand K 1 (rMatrix K (0 : Fin 2) 1).val = (rMatrix K (0 : Fin 3) 2).val :=
    congrArg Units.val (pullU_insertNth_rMatrix 1)
  have hd : ∀ i, delete K i Φ' = 1 := fun i => by
    have e := hm (delete K i)
    rwa [h.delete_eq_one, one_mul] at e
  have hs : permute K (Equiv.swap 0 2) Φ = Φ' := left_inv_eq_right_inv h.permute_mul h1
  refine ⟨hd 0, hd 1, hd 2, ?_, ?_, ?_, ?_⟩
  · rw [← hs]
    exact (congrArg _ (congrArg _ hs)).trans (hm _)
  · rw [← hs]
    exact (congrArg (· * _) (congrArg _ hs)).trans (hm' _)
  · refine left_inv_eq_right_inv (a := double K 0 Φ * double K 2 Φ) ?_ ?_
    · rw [← h.pentagon]
      calc addStrand K 0 Φ' * double K 1 Φ' * addStrand K 3 Φ' *
            (addStrand K 3 Φ * double K 1 Φ * addStrand K 0 Φ) =
          addStrand K 0 Φ' * (double K 1 Φ' * (addStrand K 3 Φ' * addStrand K 3 Φ) *
            double K 1 Φ) * addStrand K 0 Φ := by simp only [mul_assoc]
        _ = 1 := by rw [hm', mul_one, hm', mul_one, hm']
    · calc double K 0 Φ * double K 2 Φ * (double K 2 Φ' * double K 0 Φ') =
          double K 0 Φ * (double K 2 Φ * double K 2 Φ') * double K 0 Φ' := by
            simp only [mul_assoc]
        _ = 1 := by rw [hm, mul_one, hm]
  · have e := h.hexagon
    rw [h12, h02, hinv, ← permute_double_one_rMatrix] at e
    have e' := congrArg (permute K (finRotate 3)) e
    rw [map_mul, map_mul, map_mul, map_mul, permute_permute, permute_permute, permute_permute,
      permute_rMatrix_val K _ (by decide), permute_rMatrix_val K _ (by decide),
      show finRotate 3 * (finRotate 3).symm = 1 by decide,
      show finRotate 3 * Equiv.swap 1 2 = Equiv.swap 0 1 by decide, permute_one, permute_one,
      show finRotate 3 0 = 1 by decide, show finRotate 3 2 = 0 by decide,
      show finRotate 3 1 = 2 by decide, rMatrix_comm (R := K) (show (2 : Fin 3) ≠ 0 by decide),
      rMatrix_comm (R := K) (show (1 : Fin 3) ≠ 0 by decide)] at e'
    rw [e']
    simp only [mul_assoc, h1, mul_one]
    rw [← mul_assoc, hm', one_mul]

/-- The pair of `Φ` and the exponential of half a chord is an associator exactly when `Φ` is
group-like and `Φ^{321}`, the inverse of `Φ`, satisfies the axioms of
`StrandChord.IsAssociator`. -/
theorem isAssociatorPair_rMatrix_iff :
    IsAssociatorPair Φ (rMatrix K (0 : Fin 2) 1).val ↔
      IsGroupLike Φ ∧ IsAssociator K (permute K (Equiv.swap 0 2) Φ) := by
  have hs : permute K (Equiv.swap 0 2) (permute K (Equiv.swap 0 2) Φ) = Φ := by
    rw [permute_permute, Equiv.swap_mul_self, permute_one]
  constructor
  · intro h
    have h1 := congrArg (permute K (Equiv.swap 0 2)) h.permute_mul
    rw [map_mul, hs, map_one] at h1
    exact ⟨h.isGroupLike, h.isAssociator_of_mul_eq_one h1 h.permute_mul⟩
  · rintro ⟨hg, h⟩
    have h1 := h.permute_mul
    have h2 := h.mul_permute
    rw [hs] at h1 h2
    exact isAssociatorPair_of_mul_eq_one hg h h1 h2

end RefinedNotions
