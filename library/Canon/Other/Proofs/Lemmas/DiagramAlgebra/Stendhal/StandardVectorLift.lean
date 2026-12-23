import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.RedSerre
import Canon.Other.Proofs.Lemmas.QuantumGroup.StandardVectorPairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorHighestWeightLift
import Canon.Other.Proofs.Lemmas.QuantumGroup.TwistedShapovalovNondegenerate

/-!
# From the tensor product to the Grothendieck group of `T^lam`

Appending strands makes `ℚ(q) ⊗ K₀(T^lam)` a module over `f`. By the universal property of a tensor
product with a further factor and the Serre relation across a red strand, there is a linear map
from `V_{λ₁} ⊗ ⋯ ⊗ V_{λ_ℓ}` that sends each standard vector to the class of its projective.

## Main statements

* `Canon.TensorProductAlgebra.exists_standardVectorLift`: the map exists.
-/

noncomputable section

namespace Canon.TensorProductAlgebra

open QuantumGroup NegativeHalf TensorProduct
open HighestWeightTensor (standardVector)

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin ℓ → I → ℕ)

attribute [local instance] KLR.laurentAlgebra

/-- `K₀(T^lam)` tensored with `ℚ(q)`. -/
abbrev ratK0 : Type _ := RatFunc ℚ ⊗[LaurentPolynomial ℤ] K0 P lam

/-- The coefficient of a term of a Serre relation, in `ℚ(q)`. -/
lemma algebraMap_serreCoeff (i : I) (n a : ℕ) :
    algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ)
        ((-1) ^ a * qBinom (KLR.qUnit (D.d i)) n a) =
      (-1) ^ a * qBinom (qVar ^ D.d i) n a := by
  rw [RingHom.algebraMap_toAlgebra, map_mul, map_pow, map_neg, map_one, map_qBinom,
    KLR.integralLaurentHom_qUnit]

/-- The classes of triples span rationally. -/
lemma span_tmul_classOfList :
    Submodule.span (RatFunc ℚ)
      (Set.range fun l => (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] classOfList P lam l) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | tmul r x =>
    obtain ⟨c, hc, hx⟩ := exists_smul_mem_span_classOfList P lam x
    set S := Submodule.span (RatFunc ℚ)
      (Set.range fun l => (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] classOfList P lam l)
    have h : plainSpan P lam ≤ (S.restrictScalars (LaurentPolynomial ℤ)).comap
        (TensorProduct.mk (LaurentPolynomial ℤ) (RatFunc ℚ) (K0 P lam) 1) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, rfl⟩
      exact Submodule.subset_span ⟨l, rfl⟩
    have h' : (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] (c • x) ∈ S := h hx
    rw [← TensorProduct.smul_tmul] at h'
    have hc' : integralLaurentHom c ≠ 0 := fun e =>
      hc (integralLaurentHom_injective (e.trans (map_zero _).symm))
    have e : r ⊗ₜ[LaurentPolynomial ℤ] x =
        (r * (integralLaurentHom c)⁻¹) • ((c • (1 : RatFunc ℚ)) ⊗ₜ[LaurentPolynomial ℤ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def, mul_one,
        RingHom.algebraMap_toAlgebra, mul_assoc, inv_mul_cancel₀ hc', mul_one]
    rw [e]
    exact S.smul_mem _ h'

/-- The quantum Serre relation among appended strands. -/
lemma sum_qBinom_classOfList_eq_zero {i j : I} (hij : i ≠ j) {d : ℕ} (hd : D.a i j = -d)
    (l : List (Option I)) :
    ∑ a ∈ Finset.range (d + 1 + 1),
      ((-1 : LaurentPolynomial ℤ) ^ a * qBinom (KLR.qUnit (D.d i)) (d + 1) a) •
        classOfList P lam
          (l ++ (List.replicate a i ++ j :: List.replicate (d + 1 - a) i).map some) = 0 := by
  classical
  let μ : I →₀ ℕ := Finsupp.single i (d + 1) + Finsupp.single j 1
  obtain ⟨s, hs⟩ := KLR.exists_serre_sequences (d + 1) i j
  have h0 := congrArg
    (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
      (fun μ => GradedProjective.K0 (KLR.degreePiece P μ)) _)
    (KLR.sum_qBinom_of_seqProj_eq_zero P hij hd s hs)
  have h1 := congrArg (appendClass P lam (classOfList P lam l)) h0
  simp only [map_zero, map_sum, map_smul] at h1
  refine (Finset.sum_congr rfl fun a ha => ?_).trans h1
  have ha' : a ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [← hs a ha', ← appendClass_classOfList, KLR.of_seqModule_plain]
  rfl

/-- Appending several strands of one colour. -/
lemma inductionClass_pow_classOfList (i : I) (l : List (Option I)) : ∀ n : ℕ,
    (inductionClass P lam i ^ n) (classOfList P lam l) =
      classOfList P lam (l ++ List.replicate n (some i))
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', Module.End.mul_apply, inductionClass_pow_classOfList i l n,
      inductionClass_classOfList, List.append_assoc, ← List.replicate_succ']

/-- The operators of appending satisfy the quantum Serre relations over `ℚ(q)`. -/
lemma quantumSerre_inductionClass {i j : I} (h : i ≠ j) :
    D.quantumSerre qVar (fun l => (inductionClass P lam l).baseChange (RatFunc ℚ)) i j = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, D.a i j = -d :=
    ⟨(-D.a i j).toNat, by have := D.a_nonpos h; omega⟩
  refine LinearMap.ext_on_range (span_tmul_classOfList P lam) fun l => ?_
  have h1 := congrArg (fun x => (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] x)
    (sum_qBinom_classOfList_eq_zero P lam h hd l)
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_zero] at h1
  rw [CartanDatum.quantumSerre, show (1 - D.a i j).toNat = d + 1 by omega,
    LinearMap.sum_apply, LinearMap.zero_apply, ← h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpow : ∀ (m : I) (n : ℕ) (x : K0 P lam),
      ((inductionClass P lam m).baseChange (RatFunc ℚ) ^ n)
          ((1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] x) =
        1 ⊗ₜ (inductionClass P lam m ^ n) x := fun m n x => by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.baseChange_tmul, pow_succ',
        Module.End.mul_apply]
  rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, hpow,
    inductionClass_pow_classOfList, LinearMap.baseChange_tmul, inductionClass_classOfList, hpow,
    inductionClass_pow_classOfList, tmul_smul,
    algebra_compatible_smul (RatFunc ℚ) ((-1 : LaurentPolynomial ℤ) ^ a * _)]
  rw [algebraMap_serreCoeff]
  simp [List.map_replicate]

/-- `f` acts on `ℚ(q) ⊗ K₀(T^lam)` by appending strands. -/
def ratAppend : NegativeHalf D →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (ratK0 P lam) :=
  NegativeHalf.lift _ fun _ _ h => quantumSerre_inductionClass P lam h

/-- A power of a generator of `f` appends that many strands to a class of a triple. -/
lemma ratAppend_theta_pow (i : I) (n : ℕ) (l : List (Option I)) :
    ratAppend P lam (theta i ^ n) (1 ⊗ₜ classOfList P lam l) =
      1 ⊗ₜ classOfList P lam (l ++ List.replicate n (some i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, ratAppend, lift_theta,
      LinearMap.baseChange_tmul, inductionClass_classOfList, List.append_assoc,
      ← List.replicate_succ']

/-- A lowering generator repeated on a standard vector. -/
lemma F_pow_smul_standardVector (i : I) (l : List (Option I)) : ∀ a : ℕ,
    (F i : QuantumGroup D.rootLattice qVar) ^ a • standardVector D lam l =
      standardVector D lam (l ++ List.replicate a (some i))
  | 0 => by simp
  | a + 1 => by
    rw [pow_succ', mul_smul, F_pow_smul_standardVector i l a,
      ← HighestWeightTensor.standardVector_append_some, List.append_assoc, ← List.replicate_succ']

variable {lam}

/-- Without red strands every triple with a strand is violated. -/
lemma classOfList_append_some_eq_zero (lam : Fin 0 → I → ℕ) (i : I) (l : List (Option I)) :
    classOfList P lam (l ++ [some i]) = 0 := by
  by_cases h : Stendhal.redCount (l ++ [some i]) = 0
  · rcases l with _ | ⟨s, l⟩
    · exact classOfList_cons_some P lam i []
    · rcases s with _ | j
      · simp [Stendhal.redCount] at h
      · exact classOfList_cons_some P lam j _
  · exact classOfList_of_redCount_ne P lam h

/-- There is a linear map that sends each standard vector to its class. -/
theorem exists_standardVectorLift (lam : Fin ℓ → I → ℕ) :
    ∃ ζ : HighestWeightTensor D lam →ₗ[RatFunc ℚ] ratK0 P lam,
      ∀ l : List (Option I), ζ (standardVector D lam l) = 1 ⊗ₜ classOfList P lam l := by
  induction ℓ with
  | zero =>
    refine ⟨LinearMap.toSpanSingleton (RatFunc ℚ) _ (1 ⊗ₜ classOfList P lam []) ∘ₗ
      (HighestWeightTensor.empty D lam).symm.toLinearMap, fun l => ?_⟩
    rcases List.eq_nil_or_concat l with rfl | ⟨l, s, rfl⟩
    · simp [HighestWeightTensor.standardVector_nil]
    · rw [List.concat_eq_append]
      rcases s with _ | i
      · rw [classOfList_of_redCount_ne P lam (l := l ++ [none])
          (by rw [Stendhal.redCount_append_none]; omega), tmul_zero]
        simp [HighestWeightTensor.standardVector, HighestWeightTensor.doubleStandardVector,
          HighestWeightTensor.standardVectorFromRight]
      · rw [classOfList_append_some_eq_zero, tmul_zero,
          HighestWeightTensor.standardVector_append_some]
        obtain ⟨c, hc⟩ := (HighestWeightTensor.empty D lam).surjective (standardVector D lam l)
        rw [← hc, HighestWeightTensor.smul_empty, counitHom_F, zero_mul, map_zero, map_zero]
  | succ m ih =>
    obtain ⟨ζ', hζ'⟩ := ih (Fin.init lam)
    let r : HighestWeightTensor D (Fin.init lam) →ₗ[RatFunc ℚ] ratK0 P lam :=
      (redClass P lam).baseChange (RatFunc ℚ) ∘ₗ ζ'
    have hr : ∀ l, r (standardVector D (Fin.init lam) l) =
        1 ⊗ₜ classOfList P lam (l ++ [none]) := fun l => by
      simp [r, hζ', redClass_classOfList]
    obtain ⟨ζ, hζ, hζF⟩ := HighestWeightTensor.exists_lift_snoc lam (ratAppend P lam) r
      fun i x => by
        let A : HighestWeightTensor D (Fin.init lam) →ₗ[RatFunc ℚ] ratK0 P lam :=
          ∑ a ∈ Finset.range (lam (Fin.last m) i + 1 + 1),
            ((-1) ^ a * qBinom (qVar ^ D.d i) (lam (Fin.last m) i + 1) a : RatFunc ℚ) •
              (ratAppend P lam (theta i ^ (lam (Fin.last m) i + 1 - a)) ∘ₗ r ∘ₗ
                HighestWeightTensor.action D (Fin.init lam)
                  ((F i : QuantumGroup D.rootLattice qVar) ^ a))
        suffices hA : A = 0 by
          have := LinearMap.congr_fun hA x
          simpa [A, LinearMap.sum_apply, HighestWeightTensor.smul_def, map_pow] using this
        refine LinearMap.ext_on_range
          (HighestWeightTensor.span_standardVector (Fin.init lam)) fun l => ?_
        have h1 := congrArg (fun z => (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] z)
          (sum_classOfList_red_eq_zero P lam l i)
        simp only [TensorProduct.tmul_sum, TensorProduct.tmul_zero] at h1
        rw [LinearMap.zero_apply, ← h1, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          ← HighestWeightTensor.smul_def, F_pow_smul_standardVector, hr, ratAppend_theta_pow,
          tmul_smul, algebra_compatible_smul (RatFunc ℚ) ((-1 : LaurentPolynomial ℤ) ^ a * _),
          algebraMap_serreCoeff]
        simp
    refine ⟨ζ, fun l => ?_⟩
    induction l using List.reverseRecOn with
    | nil =>
      rw [classOfList_of_redCount_ne P lam (by simp [Stendhal.redCount]), tmul_zero]
      simp [HighestWeightTensor.standardVector, HighestWeightTensor.doubleStandardVector,
          HighestWeightTensor.standardVectorFromRight]
    | append_singleton l s ih =>
      rcases s with _ | i
      · rw [HighestWeightTensor.standardVector_append_none, hζ, hr]
      · rw [HighestWeightTensor.standardVector_append_some, hζF, ih]
        simpa using ratAppend_theta_pow P lam i 1 l

end Canon.TensorProductAlgebra

end
