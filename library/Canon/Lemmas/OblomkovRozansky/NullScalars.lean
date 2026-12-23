/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.CopyMap
import Canon.Lemmas.OblomkovRozansky.LeadingHomotopy
import Canon.MatrixFactorization.Equivariant.PotentialEq
import Canon.MatrixFactorization.Equivariant.Pullback
import Canon.MatrixFactorization.Equivariant.Tensor

/-!
# Functions with a homotopy

A function with a homotopy of the differential at the empty set keeps one under pullbacks and
tensor products, and an odd homotopy can be chosen for it.  When the strongly acting group is
trivial these functions are closed under sums and under products with regular functions.

## Main results

* `MatrixFactorization.EquivariantFactorization.IsNullScalar.exists_odd`: an odd homotopy.
* `MatrixFactorization.EquivariantFactorization.IsNullScalar.tensor_left`,
  `MatrixFactorization.EquivariantFactorization.IsNullScalar.tensor_right`: tensor products.
* `MatrixFactorization.EquivariantFactorization.IsNullScalar.copyPullback`: pullbacks.
-/

noncomputable section

open MatrixFactorization.BorelSpace
open scoped TensorProduct

namespace MatrixFactorization

variable {n ℓ ℓ' : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The carried form at the empty set is the form there. -/
theorem BorelSpace.CopyMap.pull_apply_empty {S' : BorelSpace G' R₀' n ℓ'} (φ : CopyMap S' S)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (d : Finset (Root n ℓ) → S.Point → W)
    (z : S'.Point) : φ.pull d ∅ z = d ∅ (φ.toFun z) := by
  rw [Forms.reindex_apply, Finset.sum_eq_single ∅]
  · simp [Forms.reindexCoeff, Forms.single_apply_self]
  · intro A _ hA
    rw [Forms.reindexCoeff_eq_zero _ (Or.inr fun h =>
      hA (Finset.card_eq_zero.1 (h.symm.trans Finset.card_empty))), zero_smul]
  · simp

namespace EquivariantFactorization

variable {F F' : S.Point → ℂ} {P : MixedFactorization S F}
  {Q : MixedFactorization S F'} {a b : S.Point → ℂ}

/-- A function with a homotopy has an odd one. -/
theorem IsNullScalar.exists_odd (h : P.IsNullScalar a) :
    ∃ L : S.Point → Module.End ℂ P.carrier,
      (∀ w, (fun z => L z w) ∈ regularMaps S.ring P.carrier) ∧
      (∀ (g : G) z w, L (((g, 1, 1) : EquivGroup G n ℓ) • z) (P.rep (g, 1, 1) w) =
        P.rep (g, 1, 1) (L z w)) ∧
      (∀ z w, P.sign (L z w) = -L z (P.sign w)) ∧
      ∀ z w, P.diff ∅ z (L z w) + L z (P.diff ∅ z w) = a z • w := by
  obtain ⟨L, hreg, hequiv, hsum⟩ := h
  have hσ : ∀ z w, P.diff ∅ z (P.sign w) = -P.sign (P.diff ∅ z w) := fun z w => by
    rw [P.sign_diff_empty, neg_neg]
  refine ⟨fun z => (2⁻¹ : ℂ) • (L z - P.sign ∘ₗ L z ∘ₗ P.sign), fun w => ?_, fun g z w => ?_,
    fun z w => ?_, fun z w => ?_⟩
  · exact Submodule.smul_mem _ _ (sub_mem (hreg w)
      (linearMap_comp_mem_regularMaps P.sign (hreg (P.sign w))))
  · simp [P.sign_rep, hequiv, map_sub]
  · simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub,
      P.sign_sign, ← smul_neg, neg_sub]
  · have h₁ : P.diff ∅ z (P.sign (L z (P.sign w))) + P.sign (L z (P.sign (P.diff ∅ z w))) =
        -(a z • w) := by
      rw [hσ, P.sign_diff_empty z w, map_neg, map_neg, ← neg_add, ← map_add, hsum, map_smul,
        P.sign_sign]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub]
    rw [← smul_add, sub_add_sub_comm, hsum, h₁, sub_neg_eq_add, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

theorem isNullScalar_zero : P.IsNullScalar 0 :=
  ⟨0, fun _ => by simp only [Pi.zero_apply, LinearMap.zero_apply]; exact Submodule.zero_mem _,
    fun _ _ _ => by simp, fun z w => by simp⟩

theorem IsNullScalar.add (ha : P.IsNullScalar a) (hb : P.IsNullScalar b) :
    P.IsNullScalar (a + b) := by
  obtain ⟨L, h₁, h₂, h₃⟩ := ha
  obtain ⟨L', h₁', h₂', h₃'⟩ := hb
  refine ⟨L + L', fun w => add_mem (h₁ w) (h₁' w), fun g z w => by simp [h₂, h₂'], fun z w => ?_⟩
  simp only [Pi.add_apply, LinearMap.add_apply, map_add, add_smul, ← h₃ z w, ← h₃' z w]
  abel

/-- A homotopy on the left factor gives one on a tensor product. -/
theorem IsNullScalar.tensor_left (h : P.IsNullScalar a) : (tensorObj P Q).IsNullScalar a := by
  obtain ⟨L, hreg, hequiv, hodd, hsum⟩ := h.exists_odd
  refine ⟨fun z => (L z).rTensor Q.carrier,
    fun w : P.carrier ⊗[ℂ] Q.carrier => ?_, fun g z (w : P.carrier ⊗[ℂ] Q.carrier) => ?_,
    fun z (w : P.carrier ⊗[ℂ] Q.carrier) => ?_⟩
  · show (fun z => (L z).rTensor Q.carrier w) ∈ regularMaps S.ring (P.carrier ⊗[ℂ] Q.carrier)
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul p q =>
      exact linearMap_comp_mem_regularMaps ((TensorProduct.mk ℂ P.carrier Q.carrier).flip q)
        (hreg p)
    | add p q hp hq => simpa [map_add, Pi.add_def] using add_mem hp hq
  · show (L _).rTensor Q.carrier (P.rep.tprod Q.rep (g, 1, 1) w) =
      P.rep.tprod Q.rep (g, 1, 1) ((L z).rTensor Q.carrier w)
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
        hequiv]
    | add p q hp hq => simp only [map_add, hp, hq]
  · show tensorDiff P Q ∅ z ((L z).rTensor Q.carrier w) +
      (L z).rTensor Q.carrier (tensorDiff P Q ∅ z w) = a z • w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      show P.diff ∅ z (L z p) ⊗ₜ[ℂ] q + (P.sign ^ 1) (L z p) ⊗ₜ[ℂ] Q.diff ∅ z q +
        (L z).rTensor Q.carrier (P.diff ∅ z p ⊗ₜ[ℂ] q + (P.sign ^ 1) p ⊗ₜ[ℂ] Q.diff ∅ z q) =
          a z • p ⊗ₜ[ℂ] q
      simp only [pow_one, map_add, LinearMap.rTensor_tmul]
      rw [hodd, TensorProduct.neg_tmul, TensorProduct.smul_tmul', ← hsum, TensorProduct.add_tmul]
      abel
    | add p q hp hq =>
      simp only [map_add, smul_add, ← hp, ← hq]
      abel

/-- A homotopy on the right factor gives one on a tensor product. -/
theorem IsNullScalar.tensor_right (h : Q.IsNullScalar a) : (tensorObj P Q).IsNullScalar a := by
  obtain ⟨L, hreg, hequiv, hsum⟩ := h
  refine ⟨fun z => TensorProduct.map P.sign (L z),
    fun w : P.carrier ⊗[ℂ] Q.carrier => ?_, fun g z (w : P.carrier ⊗[ℂ] Q.carrier) => ?_,
    fun z (w : P.carrier ⊗[ℂ] Q.carrier) => ?_⟩
  · show (fun z => TensorProduct.map P.sign (L z) w) ∈
      regularMaps S.ring (P.carrier ⊗[ℂ] Q.carrier)
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul p q =>
      exact linearMap_comp_mem_regularMaps (TensorProduct.mk ℂ P.carrier Q.carrier (P.sign p))
        (hreg q)
    | add p q hp hq => simpa [map_add, Pi.add_def] using add_mem hp hq
  · show TensorProduct.map P.sign (L _) (P.rep.tprod Q.rep (g, 1, 1) w) =
      P.rep.tprod Q.rep (g, 1, 1) (TensorProduct.map P.sign (L z) w)
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, hequiv, P.sign_rep]
    | add p q hp hq => simp only [map_add, hp, hq]
  · show tensorDiff P Q ∅ z (TensorProduct.map P.sign (L z) w) +
      TensorProduct.map P.sign (L z) (tensorDiff P Q ∅ z w) = a z • w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      show P.diff ∅ z (P.sign p) ⊗ₜ[ℂ] L z q + (P.sign ^ 1) (P.sign p) ⊗ₜ[ℂ] Q.diff ∅ z (L z q) +
        TensorProduct.map P.sign (L z)
          (P.diff ∅ z p ⊗ₜ[ℂ] q + (P.sign ^ 1) p ⊗ₜ[ℂ] Q.diff ∅ z q) = a z • p ⊗ₜ[ℂ] q
      simp only [pow_one, map_add, TensorProduct.map_tmul, P.sign_sign]
      rw [P.sign_diff_empty, TensorProduct.neg_tmul, ← TensorProduct.tmul_smul, ← hsum,
        TensorProduct.tmul_add]
      abel
    | add p q hp hq =>
      simp only [map_add, smul_add, ← hp, ← hq]
      abel

/-- The same data over an equal potential has the same homotopies. -/
theorem IsNullScalar.ofPotentialEqObj (h : ∀ z, F z = F' z) (ha : P.IsNullScalar a) :
    (EquivariantFactorization.ofPotentialEqObj h P).IsNullScalar a :=
  ha

/-- Homotopies pull back along a map of spaces. -/
theorem IsNullScalar.pullback {S' : BorelSpace G R₀ n ℓ'} (φ : BorelSpace.Morphism S' S)
    (h : P.IsNullScalar a) : (φ.pullbackObj P).IsNullScalar fun z => a (φ.toFun z) := by
  obtain ⟨L, hreg, hequiv, hsum⟩ := h
  refine ⟨fun z => L (φ.toFun z), fun w => comp_mem_regularMaps φ.toFun φ.regular (hreg w),
    fun g z w => ?_, fun z w => ?_⟩
  · show L (φ.toFun (((g, 1, 1) : EquivGroup G n ℓ') • z))
      (P.rep (restrictHom G n φ.copies (g, 1, 1)) w) =
        P.rep (restrictHom G n φ.copies (g, 1, 1)) (L (φ.toFun z) w)
    rw [φ.map_smul]
    exact hequiv g (φ.toFun z) w
  · have hd : φ.comap P.diff ∅ z = P.diff ∅ (φ.toFun z) := by
      have := congrFun (Forms.comap_apply_map (e := Root.mapCopy φ.copies) φ.toFun P.diff ∅) z
      rwa [Finset.map_empty] at this
    show φ.comap P.diff ∅ z (L (φ.toFun z) w) + L (φ.toFun z) (φ.comap P.diff ∅ z w) = _
    rw [hd]
    exact hsum (φ.toFun z) w

section Unit

variable {R₁ : Subalgebra ℂ (Unit → ℂ)} {T : BorelSpace Unit R₁ n ℓ'} {H : T.Point → ℂ}
  {M : MixedFactorization T H}

/-- When the strongly acting group is trivial, a homotopy has only to be regular. -/
theorem isNullScalar_of_trivial {e : T.Point → ℂ} (L : T.Point → Module.End ℂ M.carrier)
    (hreg : ∀ w, (fun z => L z w) ∈ regularMaps T.ring M.carrier)
    (hsum : ∀ z w, M.diff ∅ z (L z w) + L z (M.diff ∅ z w) = e z • w) : M.IsNullScalar e :=
  ⟨L, hreg, fun g z w => by
    rw [show ((g, 1, 1) : EquivGroup Unit n ℓ') = 1 from rfl, one_smul, map_one]
    rfl, hsum⟩

theorem IsNullScalar.mul {c e : T.Point → ℂ} (hc : c ∈ T.ring) (h : M.IsNullScalar e) :
    M.IsNullScalar (c * e) := by
  obtain ⟨L, hreg, -, hsum⟩ := h
  refine isNullScalar_of_trivial (fun z => c z • L z) (fun w => ?_) fun z w => ?_
  · exact smul_mem_regularMaps hc (hreg w)
  · simp only [LinearMap.smul_apply, map_smul, ← smul_add, hsum, smul_smul, Pi.mul_apply]

/-- Entries of a product with a matrix whose entries have homotopies. -/
theorem isNullScalar_mul_mul {m : ℕ} {A B C : T.Point → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, (fun z => A z i j) ∈ T.ring) (hC : ∀ i j, (fun z => C z i j) ∈ T.ring)
    (hB : ∀ i j, M.IsNullScalar fun z => B z i j) (i j : Fin m) :
    M.IsNullScalar fun z => (A z * B z * C z) i j := by
  have h : ∀ s : Finset (Fin m × Fin m),
      M.IsNullScalar fun z => ∑ p ∈ s, A z i p.1 * C z p.2 j * B z p.1 p.2 := fun s => by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact isNullScalar_zero
    | insert p s hp ih =>
      simp only [Finset.sum_insert hp]
      exact ((hB p.1 p.2).mul (mul_mem (hA i p.1) (hC p.2 j))).add ih
  refine (congrArg M.IsNullScalar (funext fun z => ?_)).mp (h Finset.univ)
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _

/-- Homotopies pull back along a map that may repeat or forget copies. -/
theorem IsNullScalar.copyPullback (φ : CopyMap T S)
    (hlift : ∀ w, ∃ f ∈ regularMaps S.ring P.carrier,
      (∀ (r : Root n ℓ') t, S.mapRep P.rep (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w)
    (h : P.IsNullScalar a) : (φ.pullbackObj P hlift).IsNullScalar fun z => a (φ.toFun z) := by
  obtain ⟨L, hreg, -, hsum⟩ := h
  refine isNullScalar_of_trivial (fun z => L (φ.toFun z))
    (fun w => comp_mem_regularMaps φ.toFun φ.regular (hreg w)) fun z w => ?_
  show φ.pull P.diff ∅ z (L (φ.toFun z) w) + L (φ.toFun z) (φ.pull P.diff ∅ z w) = _
  rw [φ.pull_apply_empty]
  exact hsum (φ.toFun z) w

end Unit

end EquivariantFactorization

end MatrixFactorization
