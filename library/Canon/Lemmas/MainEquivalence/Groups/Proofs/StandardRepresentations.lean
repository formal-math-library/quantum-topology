import Canon.Lemmas.AffineGroup.AdjointDeterminant
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RestrictedRepresentations
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.SimpleComodules
import Canon.MainEquivalence.GeneralLinear
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The standard representation of the general linear group

A representation with a matrix of coefficients that comes from the general linear group is the
restriction of the standard representation.

## Main result

* `SatakeTheory.MainEquivalence.exists_standardRepresentations`: vectors, the inverse of the
  determinant, and their duals.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory FDComod HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k C₀ B : Type u} [Field k] [CommRing C₀] [HopfAlgebra k C₀] [CommRing B] [HopfAlgebra k B]
  {n : ℕ} {u : Fin n → Fin n → C₀}

/-- The comodule of a matrix has this matrix of coefficients. -/
theorem coeff_ofMatrix {m : ℕ} {c : Fin m → Fin m → C₀} (hc : IsComatrix (k := k) c) (i j : Fin m) :
    coeff (ofMatrix c hc) (Pi.basisFun k (Fin m)) i j = c i j := by
  rw [coeff, Pi.basisFun_apply, ofMatrix_coact_single, map_sum, Finset.sum_eq_single i]
  · rw [← Pi.basisFun_apply, coordTensor_basis_tmul, if_pos rfl]
  · intro l _ hl
    rw [← Pi.basisFun_apply, coordTensor_basis_tmul, if_neg hl.symm]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- **Representations of the general linear group** for a matrix of coefficients: vectors, the
inverse of the determinant, and their duals. -/
theorem exists_standardRepresentations (hu : _root_.MainEquivalence.IsGeneralLinear (k := k) u)
    (φ : C₀ →ₐc[k] B) {W W' : FDComod.{u, u} k B} (b : Module.Basis (Fin n) k W)
    (hb : ∀ i j, coeff W b i j = φ (u i j)) (p : ExactPairing W W') :
    ∃ (V V' D D' : FDComod.{u, u} k C₀) (c : Module.Basis (Fin n) k V)
      (d : Module.Basis (Fin 1) k D) (_ : ExactPairing V' V) (_ : ExactPairing D' D),
      (∀ i j, coeff V c i j = u i j) ∧ coeff D d 0 0 = antipode k (Matrix.of u).det ∧
        Nonempty ((restrictRep φ).obj V ≅ W) ∧ Nonempty ((restrictRep φ).obj V' ≅ W') := by
  have ha := (isGroupLikeElem_det hu.isComatrix).antipode
  have hd : IsComatrix (k := k) fun _ _ : Fin 1 => antipode k (Matrix.of u).det := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [Fin.sum_univ_one]
      exact ha.comul_eq_tmul_self
    · rw [if_pos (Subsingleton.elim i j)]
      exact ha.counit_eq_one
  let V := ofMatrix u hu.isComatrix
  let D := ofMatrix _ hd
  obtain ⟨V'⟩ := nonempty_hasRightDual V
  obtain ⟨D'⟩ := nonempty_hasRightDual D
  obtain ⟨i⟩ : Nonempty ((restrictRep φ).obj V ≅ W) := by
    refine nonempty_iso_of_coactionMatrix (V := (restrictRep φ).obj V) (Pi.basisFun k (Fin n)) b
      (fun i j => φ (u i j)) (fun j => ?_) fun j => ?_
    · refine (congrArg (LinearMap.lTensor (Fin n → k) (φ : C₀ →ₐ[k] B).toLinearMap)
        ((congrArg _ (Pi.basisFun_apply k _ j)).trans (ofMatrix_coact_single u _ j))).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => congrArg
        (fun v : Fin n → k => TensorProduct.tmul k v (φ (u i j))) (Pi.basisFun_apply k _ i).symm
    · simp only [coact_basis, hb]
  have q : ExactPairing V'.rightDual V := BraidedCategory.exactPairing_swap V V'.rightDual
  have q' : ExactPairing D'.rightDual D := BraidedCategory.exactPairing_swap D D'.rightDual
  let r := Functor.Monoidal.mapExactPairing (restrictRep φ) V'.rightDual V
  let r' : ExactPairing ((restrictRep φ).obj V'.rightDual) W := exactPairingCongrRight i.symm
  exact ⟨V, V'.rightDual, D, D'.rightDual, Pi.basisFun k (Fin n), Pi.basisFun k (Fin 1), q, q',
    coeff_ofMatrix _, coeff_ofMatrix hd 0 0, ⟨i⟩,
    ⟨leftDualIso r' (BraidedCategory.exactPairing_swap W W')⟩⟩

end SatakeTheory.MainEquivalence
