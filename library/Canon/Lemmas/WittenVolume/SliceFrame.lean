/-
A frame adapted to the complex of a surface group.
-/
import Canon.Lemmas.SymplecticVolume.CupMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Frames of the tangent space of tuples

When no vector is fixed by all the orthogonal matrices, the coboundaries, a complement of them
among the cocycles and a right inverse of the evaluation at the relator form a frame.

## Main statements

* `SymplecticVolume.exists_frame`: the frame.
-/

open Matrix Module

namespace SymplecticVolume

variable {g : ℕ} {ν κ : Type*} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  {a : Fin g × Fin 2 → Matrix ν ν ℝ}

/-- **The frame.** -/
theorem exists_frame (ha : ∀ x, a x * (a x)ᵀ = 1) (hrel : prefixProd a g = 1)
    (hd₀ : Function.Injective (coboundary₀ a).mulVec)
    (e : (ν ⊕ κ) ⊕ ν ≃ (Fin g × Fin 2) × ν) :
    ∃ (h : Matrix ((Fin g × Fin 2) × ν) κ ℝ) (s : Matrix ((Fin g × Fin 2) × ν) ν ℝ),
      coboundary₁ a * h = 0 ∧ coboundary₁ a * s = 1 ∧
        ((fromCols (fromCols (coboundary₀ a) h) s).submatrix id e.symm).det ≠ 0 := by
  set d₀ := coboundary₀ a with hd₀'
  set d₁ := coboundary₁ a with hd₁'
  set M := cupMatrix a with hM'
  obtain ⟨L, hL⟩ := Matrix.mulVec_injective_iff_isUnit.1
    (show Function.Injective (d₀ᵀ * d₀).mulVec by
      intro u v huv
      apply hd₀
      have h0 : (d₀ᵀ * d₀) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
      have h1 : (d₀ *ᵥ (u - v)) ⬝ᵥ (d₀ *ᵥ (u - v)) = 0 := by
        rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, h0, dotProduct_zero]
      have h2 := dotProduct_self_eq_zero.1 h1
      rwa [mulVec_sub, sub_eq_zero] at h2) |>.exists_left_inv
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.2 fun h => by
    have := abs_det_cupMatrix ha
    rw [← hM', h, abs_zero] at this
    exact zero_ne_one this
  set s := M⁻¹ * (L * d₀ᵀ)ᵀ with hs
  have hs₁ : d₁ * s = 1 := by
    rw [hd₁', ← transpose_coboundary₀_mul_cupMatrix ha, hs, Matrix.mul_assoc, ← hM', ← hd₀',
      ← Matrix.mul_assoc M, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mul, ← transpose_mul,
      Matrix.mul_assoc, hL, transpose_one]
  set K := LinearMap.ker d₁.mulVecLin with hK
  set I₀ := LinearMap.range d₀.mulVecLin with hI₀
  have hI₀K : I₀ ≤ K := by
    rintro _ ⟨v, rfl⟩
    rw [hK, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      coboundary₁_mul_coboundary₀ ha hrel, zero_mulVec]
  obtain ⟨H, hH⟩ := (Submodule.comap K.subtype I₀).exists_isCompl
  have hdim : finrank ℝ H = Fintype.card κ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hH
    have h2 : finrank ℝ (Submodule.comap K.subtype I₀) = Fintype.card ν := by
      rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hI₀K), hI₀,
        LinearMap.finrank_range_of_inj hd₀, finrank_fintype_fun_eq_card]
    have h3 := LinearMap.finrank_range_add_finrank_ker d₁.mulVecLin
    have h4 : LinearMap.range d₁.mulVecLin = ⊤ := LinearMap.range_eq_top.2 fun v =>
      ⟨s *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, hs₁, one_mulVec]⟩
    rw [h4, finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, ← hK] at h3
    have h5 := Fintype.card_congr e
    simp only [Fintype.card_sum] at h5
    omega
  have : Module.Free ℝ H := Module.Free.of_divisionRing ℝ H
  let b : Basis κ ℝ H := (Module.finBasisOfFinrankEq ℝ H hdim).reindex (Fintype.equivFin κ).symm
  set h : Matrix ((Fin g × Fin 2) × ν) κ ℝ :=
    Matrix.of fun p j => (((b j : H) : K) : (Fin g × Fin 2) × ν → ℝ) p with hh
  have hhu : ∀ u : κ → ℝ, h *ᵥ u = (((b.equivFun.symm u : H) : K) : (Fin g × Fin 2) × ν → ℝ) := by
    intro u
    funext p
    simp [hh, mulVec, dotProduct, Basis.equivFun_symm_apply, Finset.sum_apply, mul_comm]
  have hh₁ : d₁ * h = 0 := by
    refine ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, hhu, zero_mulVec]
    exact LinearMap.mem_ker.1 ((b.equivFun.symm (Pi.single j 1) : H) : K).2
  refine ⟨h, s, hh₁, hs₁, ?_⟩
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv0, hv⟩
  apply hv0
  set ξ : ν → ℝ := fun c => v (e (Sum.inl (Sum.inl c)))
  set u : κ → ℝ := fun c => v (e (Sum.inl (Sum.inr c)))
  set w : ν → ℝ := fun c => v (e (Sum.inr c))
  have hz : d₀ *ᵥ ξ + h *ᵥ u + s *ᵥ w = 0 := by
    funext p
    have hp := congrFun hv p
    simp only [mulVec, dotProduct, submatrix_apply, id_eq] at hp
    rw [← Equiv.sum_comp e] at hp
    simpa [Fintype.sum_sum_type, mulVec, dotProduct, ξ, u, w] using hp
  have hw : w = 0 := by
    have h' := congrArg (d₁ *ᵥ ·) hz
    simpa [mulVec_add, mulVec_mulVec, hd₁', hd₀', coboundary₁_mul_coboundary₀ ha hrel,
      show coboundary₁ a * h = 0 from hh₁, show coboundary₁ a * s = 1 from hs₁] using h'
  have hu : u = 0 := by
    rw [hw, mulVec_zero, add_zero, hhu] at hz
    have hmem : (b.equivFun.symm u : H).1 ∈ Submodule.comap K.subtype I₀ := by
      refine ⟨-ξ, ?_⟩
      rw [mulVecLin_apply, mulVec_neg]
      exact neg_eq_of_add_eq_zero_right hz
    have h0 : ((b.equivFun.symm u : H) : K) = 0 :=
      Submodule.disjoint_def.1 hH.disjoint _ hmem (b.equivFun.symm u).2
    exact b.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext h0)
  have hξ : ξ = 0 := hd₀ (by simpa [hw, hu, hd₀'] using hz)
  funext p
  obtain ⟨((c | c) | c), rfl⟩ := e.surjective p
  · exact congrFun hξ c
  · exact congrFun hu c
  · exact congrFun hw c

end SymplecticVolume
