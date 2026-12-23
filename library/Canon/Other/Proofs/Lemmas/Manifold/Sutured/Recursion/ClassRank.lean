import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.Independence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ZeroDiscs

/-!
# The rank of the classes of a piece

The rank is attained. Classes without relations of a part of the piece off a sheet, extended to the
piece, have with the class of the sheet no relations, unless that is zero.

## Main results

* `Canon.Sutured.Piece.exists_classes_card_eq`
* `Canon.Sutured.Piece.lt_classRank_of_extensions`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {S : Set N}

/-- Classes without relations that vanish on a set are at most as many as its rank. -/
theorem le_classRank {n : ℕ} {g : Fin n → N → Circle}
    (hg : ∀ i, ContinuousOn (g i) P.side ∧ HasLiftOn (g i) S)
    (hind : ∀ m : Fin n → ℤ, HasLiftOn (fun x => ∏ i, g i x ^ m i) P.side → m = 0) :
    n ≤ P.classRank S := by
  obtain ⟨C, hC⟩ := exists_bound_independent P.isCompactSide P.isConnected
  exact le_csSup ⟨C, fun k ⟨f, hf, hfi⟩ => hC f (fun i => (hf i).1) hfi⟩ ⟨g, hg, hind⟩

/-- The rank is attained. -/
theorem exists_classes_card_eq (P : Piece N) (S : Set N) : ∃ g : Fin (P.classRank S) → N → Circle,
    (∀ i, ContinuousOn (g i) P.side ∧ HasLiftOn (g i) S) ∧
      ∀ m : Fin (P.classRank S) → ℤ, HasLiftOn (fun x => ∏ i, g i x ^ m i) P.side → m = 0 := by
  obtain ⟨C, hC⟩ := exists_bound_independent P.isCompactSide P.isConnected
  exact Nat.sSup_mem (s := {n | ∃ g : Fin n → N → Circle,
      (∀ i, ContinuousOn (g i) P.side ∧ HasLiftOn (g i) S) ∧
        ∀ m : Fin n → ℤ, HasLiftOn (fun x => ∏ i, g i x ^ m i) P.side → m = 0})
    ⟨0, fun i => i.elim0, fun i => i.elim0, fun m _ => funext fun i => i.elim0⟩
    ⟨C, fun k ⟨f, hf, hfi⟩ => hC f (fun i => (hf i).1) hfi⟩

/-- Classes without relations of a part of the piece off a sheet with a class that is not zero,
extended to classes that vanish where that class does, are fewer than the rank. -/
theorem lt_classRank_of_extensions (hφ : P.IsSheet φ) (hne : ¬ IsNullSheet P φ)
    (hS : HasLiftOn (sheetClass φ) S) {U : Set N} (hU : U ⊆ P.side \ P.sheet φ) {n : ℕ}
    {g G : Fin n → N → Circle} (hG : ∀ i, ContinuousOn (G i) P.side ∧ HasLiftOn (G i) S)
    (hGg : ∀ i, HasLiftOn (fun x => G i x * (g i x)⁻¹) U)
    (hind : ∀ m : Fin n → ℤ, HasLiftOn (fun x => ∏ i, g i x ^ m i) U → m = 0) :
    n < P.classRank S := by
  classical
  refine le_classRank (g := Fin.cons (sheetClass φ) G) (fun i => ?_) fun m hm => ?_
  · exact Fin.cases ⟨hφ.continuousOn_sheetClass, hS⟩ (fun i => by simpa using hG i) i
  -- off the sheet its class vanishes, so the others have the same relation there
  have hprod : ∀ x, ∏ i, (Fin.cons (sheetClass φ) G : Fin (n + 1) → N → Circle) i x ^ m i =
      sheetClass φ x ^ m 0 * ∏ i : Fin n, G i x ^ m i.succ := fun x => by
    rw [Fin.prod_univ_succ]
    simp
  have hsub : U ⊆ P.side := fun x hx => (hU hx).1
  have hrest : HasLiftOn (fun x => ∏ i : Fin n, g i x ^ m i.succ) U := by
    have hdiff : ∀ s : Finset (Fin n),
        HasLiftOn (fun x => ∏ i ∈ s, (G i x * (g i x)⁻¹) ^ m i.succ) U := fun s => by
      induction s using Finset.induction with
      | empty => exact ⟨fun _ => 0, continuousOn_const, fun x _ => by simp⟩
      | insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        exact ((hGg i).zpow _).mul ih
    refine ((((hm.mono hsub).mul ((hφ.hasLiftOn_sheetClass.mono hU).zpow (-m 0))).mul
      ((hdiff Finset.univ).zpow (-1)))).congr fun x _ => ?_
    simp only [hprod, mul_zpow, Finset.prod_mul_distrib, zpow_neg, inv_zpow', zpow_one, mul_inv_rev]
    simp [mul_comm, mul_left_comm]
  have h0 := hind _ hrest
  refine funext fun i => Fin.cases ?_ (fun j => congrFun h0 j) i
  by_contra hm0
  refine hne (hφ.isNullSheet_iff.2 (HasLiftOn.of_zpow hm0 hφ.continuousOn_sheetClass
    (hm.congr fun x _ => ?_)))
  simp only [hprod]
  rw [Finset.prod_eq_one fun j _ => by rw [show m j.succ = 0 from congrFun h0 j, zpow_zero],
    mul_one]

end Canon.Sutured.Piece

end
