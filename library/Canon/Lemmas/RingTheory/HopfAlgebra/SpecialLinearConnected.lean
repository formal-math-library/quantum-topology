import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup.Functions
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The special linear group is connected

The functions on `SL_n` form an integral domain: an invertible matrix becomes one of determinant one
if a row is divided by the determinant, so they embed into the functions on `GL_n`.

## Main results

* `HopfAlgebra.SpecialLinearFunctions.isDomain`
* `HopfAlgebra.SpecialLinearFunctions.connectedSpace`
-/

noncomputable section

universe u

open Matrix MvPolynomial

namespace HopfAlgebra.SpecialLinearFunctions

variable (k : Type u) [CommRing k] [IsDomain k] (n : ℕ)

/-- **The functions on the special linear group** form an integral domain. -/
theorem isDomain : IsDomain (SpecialLinearFunctions k (n + 1)) := by
  let D : MvPolynomial (Fin (n + 1) × Fin (n + 1)) k := (mvPolynomialX _ _ k).det
  let L := Localization.Away D
  have hD : D ≠ 0 := det_mvPolynomialX_ne_zero _ k
  have : IsDomain L := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hD)
  let u : L := IsLocalization.Away.invSelf D
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) L := (algebraMap _ L).mapMatrix (mvPolynomialX _ _ k)
  have hM : M.det = algebraMap _ L D := (RingHom.map_det _ _).symm
  let N := M.updateRow 0 (u • M 0)
  have hN : N.det = 1 := by
    rw [det_updateRow_smul, updateRow_eq_self, hM, mul_comm]
    exact IsLocalization.Away.mul_invSelf D
  have h₁ : mk k (n + 1) D = 1 := by
    rw [← det_generic k (n + 1), AlgHom.map_det]
    rfl
  let χ : L →ₐ[k] SpecialLinearFunctions k (n + 1) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers D) (f := mk k (n + 1)) (by
      rintro ⟨_, m, rfl⟩
      simp [h₁])
  have hχ (p) : χ (algebraMap _ L p) = mk k (n + 1) p := IsLocalization.lift_eq _ p
  have hu : χ u = 1 := by
    have h₂ := congrArg χ (IsLocalization.Away.mul_invSelf (S := L) D)
    rwa [map_mul, hχ, h₁, one_mul, map_one] at h₂
  have hχ' (i j : Fin (n + 1)) : χ (M i j) = entry k (n + 1) i j := hχ (X (i, j))
  have h₂ : χ.comp (lift N hN) = AlgHom.id k _ := algHom_ext fun i j => by
    refine (congrArg χ ((lift_entry N hN i j).trans (updateRow_apply (M := M)))).trans ?_
    obtain rfl | hi := eq_or_ne i 0
    · rw [if_pos rfl, ← hχ', AlgHom.id_apply]
      exact (map_mul χ u (M 0 j)).trans ((congrArg (· * _) hu).trans (one_mul _))
    · rw [if_neg hi, hχ', AlgHom.id_apply]
  have h₃ : Function.Injective (lift (k := k) N hN) :=
    Function.LeftInverse.injective (g := χ) fun a => AlgHom.congr_fun h₂ a
  exact h₃.isDomain (lift (k := k) N hN).toRingHom

/-- **The special linear group is connected.** -/
theorem connectedSpace : ConnectedSpace (PrimeSpectrum (SpecialLinearFunctions k (n + 1))) := by
  have := isDomain k n
  infer_instance

end HopfAlgebra.SpecialLinearFunctions

end
