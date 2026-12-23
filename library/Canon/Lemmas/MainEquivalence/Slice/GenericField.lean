import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic
import Canon.Lemmas.MainEquivalence.Connected.FieldDerivation

/-!
# The field of functions of a constant family

Let `F` be the field of functions of a curve over an algebraically closed field `k`, with a
derivation. Over a larger field `K` of constants the curve has a field of functions, and the
derivation extends to it such that the elements of `K` are constants.

## Main result

* `MainEquivalence.exists_genericField`
-/

universe u

open LanglandsStatement.ProjectiveLine (baseDerivation)
open TensorProduct

namespace MainEquivalence

/-- **The field of functions over a larger field of constants**, with its derivation. -/
theorem exists_genericField {k F A : Type u} [Field k] [IsAlgClosed k] [CharZero k] (K : Type u)
    [Field K] [Algebra k K] [Field F] [Algebra k F] [CommRing A] [Algebra k A] {χ : A →ₐ[k] F}
    (hχ : ∀ z, ∃ a b, z = χ a / χ b) (D : Derivation k F F) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (i : K ⊗[k] F →ₐ[k] L) (D' : Derivation k L L),
      Function.Injective i ∧ (∀ s, D' (i s) = i (baseDerivation K D s)) ∧
        ∀ z, ∃ a b, z = i (Algebra.TensorProduct.map (AlgHom.id k K) χ a) /
          i (Algebra.TensorProduct.map (AlgHom.id k K) χ b) := by
  have := LanglandsSatake.isDomain_tensorProduct (k := k) K F
  let L := FractionRing (K ⊗[k] F)
  let i : K ⊗[k] F →ₐ[k] L := IsScalarTower.toAlgHom k _ L
  have hi : Function.Injective i := IsFractionRing.injective _ L
  set ψ := Algebra.TensorProduct.map (AlgHom.id k K) χ
  obtain ⟨D', hD'⟩ := exists_derivation_of_ker (f := i)
    (δ := i.toLinearMap ∘ₗ (baseDerivation K D).toLinearMap) (fun a b => by simp)
    fun a ha => by simp [(map_eq_zero_iff i hi).1 ha]
  have hψ (b : A) : ψ (1 ⊗ₜ b) = 1 ⊗ₜ χ b := by simp [ψ]
  -- common denominators
  have key (s : K ⊗[k] F) : ∃ (b : A) (a : K ⊗[k] A), χ b ≠ 0 ∧ ψ (1 ⊗ₜ b) * s = ψ a := by
    induction s with
    | zero => exact ⟨1, 0, by simp, by simp⟩
    | add s t hs ht =>
      obtain ⟨b, a, hb, ha⟩ := hs
      obtain ⟨b', a', hb', ha'⟩ := ht
      refine ⟨b * b', (1 ⊗ₜ b') * a + (1 ⊗ₜ b) * a', by simp [hb, hb'], ?_⟩
      have h : ((1 : K) ⊗ₜ[k] (b * b')) = (1 ⊗ₜ b) * (1 ⊗ₜ b') := by simp
      rw [map_add, map_mul, map_mul, ← ha, ← ha', h, map_mul]
      ring
    | tmul x z =>
      obtain ⟨a, b, rfl⟩ := hχ z
      by_cases hb : χ b = 0
      · exact ⟨1, 0, by simp, by simp [hb]⟩
      · exact ⟨b, x ⊗ₜ a, hb, by simp [ψ, mul_div_cancel₀ _ hb]⟩
  refine ⟨L, inferInstance, inferInstance, i, D', hi, hD', fun z => ?_⟩
  obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := K ⊗[k] F) z
  obtain ⟨b, a, hb, ha⟩ := key s
  obtain ⟨b', a', hb', ha'⟩ := key t
  have h0 {b : A} (hb : χ b ≠ 0) : i (ψ (1 ⊗ₜ b)) ≠ 0 := (map_ne_zero_iff i hi).2 fun h => hb <|
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
      ((hψ b).symm.trans (h.trans (by simp)))
  refine ⟨(1 ⊗ₜ b') * a, (1 ⊗ₜ b) * a', ?_⟩
  rw [map_mul ψ, map_mul ψ, ← ha, ← ha', map_mul i, map_mul i, map_mul i, map_mul i, ← mul_assoc,
    ← mul_assoc, mul_comm (i (ψ (1 ⊗ₜ b'))), mul_div_mul_left _ _ (mul_ne_zero (h0 hb) (h0 hb'))]
  rfl

end MainEquivalence
