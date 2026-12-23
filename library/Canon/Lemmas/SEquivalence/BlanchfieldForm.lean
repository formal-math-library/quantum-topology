/-
S-equivalent matrices have isometric Blanchfield forms.
-/
import Canon.LinearAlgebra.Matrix.SeifertForm
import Canon.Lemmas.SEquivalence.Module
import Canon.Lemmas.SEquivalence.Moves

/-!
# The Blanchfield form along S-equivalence

* `Matrix.neg_blanchfieldValue_eq`: the value as the class of `Matrix.seifertFormValue`.
* `Matrix.blanchfieldIsometric_of_sEquivalent`: admissible S-equivalent matrices have isometric
  forms.
-/

open LaurentPolynomial

namespace Matrix

theorem map_form_eq_seifertForm {k : ℕ} (U : Matrix (Fin k) (Fin k) ℤ) :
    (U.map C - (T 1 : ℤ[T;T⁻¹]) • U.transpose.map C).map
      (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) = seifertForm (FractionRing ℤ[T;T⁻¹]) U := by
  rw [seifertForm_eq, Matrix.map_sub _ (map_sub _), map_smul_of_mul (map_mul _)]

/-- The value with its sign changed is the class of the form with factor `1 - T`. -/
theorem neg_blanchfieldValue_eq {k : ℕ} (U : Matrix (Fin k) (Fin k) ℤ)
    (x y : Fin k → ℤ[T;T⁻¹]) :
    -U.blanchfieldValue x y =
      Submodule.Quotient.mk (seifertFormValue (FractionRing ℤ[T;T⁻¹]) U x y) := by
  rw [blanchfieldValue, map_form_eq_seifertForm, ← Submodule.Quotient.mk_neg, ← neg_mul, ← map_neg,
    neg_sub]
  rfl

theorem blanchfieldValue_eq_iff_sub_mem {k l : ℕ} (U : Matrix (Fin k) (Fin k) ℤ)
    (U' : Matrix (Fin l) (Fin l) ℤ) (x y : Fin k → ℤ[T;T⁻¹]) (x' y' : Fin l → ℤ[T;T⁻¹]) :
    U.blanchfieldValue x y = U'.blanchfieldValue x' y' ↔
      seifertFormValue (FractionRing ℤ[T;T⁻¹]) U x y -
          seifertFormValue (FractionRing ℤ[T;T⁻¹]) U' x' y' ∈
        (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).range := by
  rw [← neg_inj, neg_blanchfieldValue_eq, neg_blanchfieldValue_eq, Submodule.Quotient.eq]
  exact Iff.rfl

/-- **S-equivalent matrices have isometric forms**, when one of them has `det (V - Vᵀ) = ±1`. -/
theorem blanchfieldIsometric_of_sEquivalent {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    {W : Matrix (Fin m) (Fin m) ℤ} (hV : IsUnit (V - V.transpose).det) (h : IsSEquivalent V W) :
    V.BlanchfieldIsometric W := by
  classical
  have h' := IsSEquivalent.rel (isSEquivClosed_seifertIsometry (K := FractionRing ℤ[T;T⁻¹])) h
  have hW : IsUnit (W - W.transpose).det := by convert h'.1.1 (by convert hV)
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_of_hasSeifertIsometry (K := FractionRing ℤ[T;T⁻¹])
    (p := Submodule.mkQ (LinearMap.range (seifertRel V).mulVecLin))
    (q := Submodule.mkQ (LinearMap.range (seifertRel W).mulVecLin))
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _) (Submodule.mkQ_surjective _)
    (Submodule.ker_mkQ _) hW (by convert h'.2 (by convert hV))
  exact ⟨φ, fun x y x' y' hx hy =>
    ((blanchfieldValue_eq_iff_sub_mem V W x y x' y').2 (hφ x y x' y' hx hy)).symm⟩

end Matrix
