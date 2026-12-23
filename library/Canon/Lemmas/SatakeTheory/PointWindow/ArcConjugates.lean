import Canon.Lemmas.SatakeTheory.PointWindow.LoopWindows

/-!
# Conjugates of arcs

Arcs that are one to high order remain arcs after conjugation by a loop.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra
open scoped LaurentSeries PowerSeries

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {R : Type u} [CommRing R] [Algebra k R] {g : LoopGroup k H R} {u : ArcGroup k H R}

theorem HasLevel.hasPoleOrder_conj (hg : HasLevel ρ N g)
    (hu : ∀ j a b, ∀ i < (2 * N : ℤ),
      ((ρ.matrix (ArcGroup.toLoopGroup k H R u) j - 1) a b).coeff i = 0) :
    HasPoleOrder ρ 0 (g⁻¹ * ArcGroup.toLoopGroup k H R u * g) := by
  intro j a b i hi
  have h : ρ.matrix (g⁻¹ * ArcGroup.toLoopGroup k H R u * g) j =
      ρ.matrix g⁻¹ j * (ρ.matrix (ArcGroup.toLoopGroup k H R u) j - 1) * ρ.matrix g j + 1 := by
    rw [matrix_mul, matrix_mul, mul_sub, sub_mul, mul_one, matrix_inv_mul, sub_add_cancel]
  have h₁ := coeff_matrix_mul_eq_zero (m := N) (m' := -N)
    (fun p q l hl => coeff_matrix_mul_eq_zero (m := -N) (m' := 2 * N) (hg.2 j) (hu j) p q
      (by omega)) (hg.1 j) a b (i := i) (by omega)
  have h₂ : ((1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) R⸨X⸩) a b).coeff i = 0 := by
    have hi' : i ≠ 0 := by omega
    rw [Matrix.one_apply, apply_ite (fun x : R⸨X⸩ => x.coeff i), HahnSeries.coeff_one, if_neg hi',
      HahnSeries.coeff_zero, ite_self]
  rw [h, Matrix.add_apply, HahnSeries.coeff_add, h₁, h₂, add_zero]

/-- **Arcs that are one to high order remain arcs** after conjugation by a loop. -/
theorem HasLevel.exists_toLoopGroup_eq_conj (hg : HasLevel ρ N g)
    (hu : ∀ a, ∀ n < 2 * N, PowerSeries.coeff n (u.val.ofConv a) =
      PowerSeries.coeff n ((1 : ArcGroup k H R).val.ofConv a)) :
    ∃ v, ArcGroup.toLoopGroup k H R v = g⁻¹ * ArcGroup.toLoopGroup k H R u * g := by
  have h (j a b) : ∀ i < (2 * N : ℤ),
      ((ρ.matrix (ArcGroup.toLoopGroup k H R u) j - 1) a b).coeff i = 0 := by
    intro i hi
    rw [← matrix_one ρ (R := R⸨X⸩) j, ← map_one (ArcGroup.toLoopGroup k H R), Matrix.sub_apply,
      HahnSeries.coeff_sub, sub_eq_zero]
    refine (PowerSeries.coeff_coe _ i).trans (Eq.trans ?_ (PowerSeries.coeff_coe _ i).symm)
    split_ifs with h0
    · rfl
    · exact hu _ _ (by omega)
  have h' (j a b) : ∀ i < (2 * N : ℤ),
      ((ρ.matrix (ArcGroup.toLoopGroup k H R u⁻¹) j - 1) a b).coeff i = 0 := by
    intro i hi
    have e : ρ.matrix (ArcGroup.toLoopGroup k H R u⁻¹) j - 1 =
        -(ρ.matrix (ArcGroup.toLoopGroup k H R u⁻¹) j *
          (ρ.matrix (ArcGroup.toLoopGroup k H R u) j - 1)) := by
      rw [mul_sub, map_inv, matrix_inv_mul, mul_one, neg_sub]
    have h₁ := coeff_matrix_mul_eq_zero (G := ρ.matrix (ArcGroup.toLoopGroup k H R u⁻¹) j) (m := 0)
      (m' := 2 * N) (fun p q l hl => (PowerSeries.coeff_coe _ l).trans (if_pos hl)) (h j) a b
      (i := i) (by omega)
    rw [e]
    exact neg_eq_zero.2 h₁
  refine HasLevel.exists_toLoopGroup_eq (ρ := ρ) ⟨hg.hasPoleOrder_conj h, ?_⟩
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, ← map_inv]
  exact hg.hasPoleOrder_conj h'

end SatakeTheory.OneLabel

end
