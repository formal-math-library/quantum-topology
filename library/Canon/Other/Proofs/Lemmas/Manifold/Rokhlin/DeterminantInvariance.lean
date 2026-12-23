import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ParityGaussInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SplitPresentation

/-!
# The absolute determinant of a presentation

The first homology of a presented manifold is the cokernel of the linking matrix, so Kirby
equivalent framed links have linking matrices of one absolute determinant.

## Main results

* `Canon.SpatialFramedLink.IsKirbyEquivalent.natAbs_det_eq`
-/

noncomputable section

open Matrix Function

namespace Canon

/-- A square integer matrix with finite cokernel is non-singular. -/
theorem det_ne_zero_of_finite_matrixCokernel {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) [Finite (MatrixCokernel A)] : A.det ≠ 0 := by
  have hk : (Nat.card (MatrixCokernel A) : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hmem : ∀ j, ∃ w, A *ᵥ w = (Nat.card (MatrixCokernel A) : ℤ) • (Pi.single j 1 : n → ℤ) :=
    fun j => mem_range_mulVecLin.1 <| (Submodule.Quotient.mk_eq_zero _).1 <| by
      rw [natCast_zsmul, Submodule.Quotient.mk_smul]
      exact card_nsmul_eq_zero' (G := MatrixCokernel A)
  choose w hw using hmem
  have hprod : A * Matrix.of (fun i j => w j i) =
      Matrix.diagonal fun _ => (Nat.card (MatrixCokernel A) : ℤ) := by
    ext i j
    have := congrFun (hw j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, Pi.single_apply] using this
  intro h0
  have := congrArg Matrix.det hprod
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_diagonal, Finset.prod_const] at this
  exact pow_ne_zero _ hk this.symm

namespace SpatialFramedLink

variable {L L' : SpatialFramedLink}

/-- Kirby equivalent framed links have linking matrices of one absolute determinant. -/
theorem IsKirbyEquivalent.natAbs_det_eq (h : L.IsKirbyEquivalent L') :
    L.linkingMatrix.det.natAbs = L'.linkingMatrix.det.natAbs := by
  classical
  obtain ⟨M, hM⟩ := L.exists_isSurgeryPresentation
  have hL : M.IsPresentedBy L := ⟨M, hM, AreOrientedHomeomorphic.refl _⟩
  have := hL.connectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M.carrier)
  obtain ⟨φ, hφ, hker, -⟩ := hL.exists_linkingForm x₀
  obtain ⟨φ', hφ', hker', -⟩ := (hL.of_isKirbyEquivalent h).exists_linkingForm x₀
  have key : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
      (f : (Fin k → ℤ) →+ AbelianizedFundamentalGroup M.carrier x₀), Surjective f →
      (∀ x, f x = 0 ↔ ∃ u, A *ᵥ u = x) →
      Nonempty (MatrixCokernel A ≃ AbelianizedFundamentalGroup M.carrier x₀) := by
    intro k A f hf hk
    have hrange : LinearMap.range A.mulVecLin = LinearMap.ker f.toIntLinearMap := by
      ext y
      rw [mem_range_mulVecLin, LinearMap.mem_ker]
      exact (hk y).symm
    exact ⟨((Submodule.quotEquivOfEq _ _ hrange).trans
      (f.toIntLinearMap.quotKerEquivOfSurjective hf)).toEquiv⟩
  obtain ⟨e⟩ := key _ φ hφ hker
  obtain ⟨e'⟩ := key _ φ' hφ' hker'
  by_cases h0 : L.linkingMatrix.det = 0
  · by_cases h0' : L'.linkingMatrix.det = 0
    · rw [h0, h0']
    · have := finite_matrixCokernel h0'
      have := Finite.of_equiv _ (e'.trans e.symm)
      exact absurd h0 (det_ne_zero_of_finite_matrixCokernel L.linkingMatrix)
  · have := finite_matrixCokernel h0
    have := Finite.of_equiv _ (e.trans e'.symm)
    rw [← natCard_matrixCokernel h0,
      ← natCard_matrixCokernel (det_ne_zero_of_finite_matrixCokernel L'.linkingMatrix)]
    exact Nat.card_congr (e.trans e'.symm)

/-- Kirby equivalent framed links have linking matrices of determinants with one square. -/
theorem IsKirbyEquivalent.sq_det_eq (h : L.IsKirbyEquivalent L') :
    L.linkingMatrix.det ^ 2 = L'.linkingMatrix.det ^ 2 :=
  (sq_eq_sq_iff_abs_eq_abs _ _).2 (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, h.natAbs_det_eq])

end SpatialFramedLink

end Canon

end
