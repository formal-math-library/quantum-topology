import Canon.RepresentationTheory.QuantumGroup.HabiroLe.IntegralForm


noncomputable section

open QuantumGroup QuantumGroup.DrinfeldJimbo

namespace RootOfUnitySlTwo

def natGen : Generator (Fin 1) (Fin 1) → Matrix (Fin 2) (Fin 2) (RatFunc ℚ)
  | .E _ => Matrix.of ![![0, 1], ![0, 0]]
  | .F _ => Matrix.of ![![0, 0], ![1, 0]]
  | .K μ => Matrix.of ![![RatFunc.X ^ μ 0, 0], ![0, RatFunc.X ^ (-μ 0)]]

theorem X_sub_X_inv_ne_zero : (RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹ ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : (RatFunc.X : RatFunc ℚ) * RatFunc.X = 1 := by
    rw [sub_eq_zero] at h
    calc (RatFunc.X : RatFunc ℚ) * RatFunc.X = RatFunc.X * RatFunc.X⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ hX
  have h3 : (Polynomial.X * Polynomial.X : Polynomial ℚ) = 1 := by
    apply RatFunc.algebraMap_injective (K := ℚ)
    simpa [RatFunc.algebraMap_X] using h2
  have h4 := congrArg (fun p : Polynomial ℚ => p.coeff 0) h3
  simp at h4

def natRep :
    DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1 →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  RingQuot.liftAlgHom (RatFunc ℚ) ⟨FreeAlgebra.lift (RatFunc ℚ) natGen, by
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply]
      ext a b; fin_cases a <;> fin_cases b <;> simp [natGen]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [natGen, Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | rfl | (simp only [← zpow_neg, ← zpow_add₀ hX] <;> congr 1 <;> ring)
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [natGen, Matrix.mul_apply, Fin.sum_univ_two, ratParam, Units.val_zpow_eq_zpow_val,
          Matrix.vecMul, dotProduct]
      simp only [← zpow_neg, ← zpow_add₀ hX]
      congr 1
      ring
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [natGen, Matrix.mul_apply, Fin.sum_univ_two, ratParam, Units.val_zpow_eq_zpow_val,
          Matrix.vecMul, dotProduct]
      simp only [← zpow_neg, ← zpow_add₀ hX]
      congr 1
      ring
    | E_F i j =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, if_true]
      have hd : natGen (.K ((1 : Matrix (Fin 1) (Fin 1) ℤ) 0)) -
          natGen (.K (-(1 : Matrix (Fin 1) (Fin 1) ℤ) 0)) =
            ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹) •
            (natGen (.E 0) * natGen (.F 0) - natGen (.F 0) * natGen (.E 0)) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [natGen]
      have hc : (((ratParam ℚ ^ (!![(2 : ℤ)] 0 0 / 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((ratParam ℚ ^ (-(!![(2 : ℤ)] 0 0 / 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) =
            RatFunc.X - RatFunc.X⁻¹ := by
        simp [ratParam]
      rw [hd, hc, smul_smul, inv_mul_cancel₀ X_sub_X_inv_ne_zero, one_smul]
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

theorem natRep_gen (g : Generator (Fin 1) (Fin 1)) :
    natRep (RingQuot.mkAlgHom (RatFunc ℚ) (DrinfeldJimbo.Rel ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1)
      (FreeAlgebra.ι (RatFunc ℚ) g)) = natGen g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

def laurentToRatFunc : LaurentPolynomial ℤ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) (ratParam ℚ)

theorem laurentToRatFunc_T (n : ℤ) :
    laurentToRatFunc (LaurentPolynomial.T n) = (RatFunc.X : RatFunc ℚ) ^ n := by
  simp [laurentToRatFunc, LaurentPolynomial.eval₂_T, ratParam, Units.val_zpow_eq_zpow_val]

theorem laurentToRatFunc_injective : Function.Injective laurentToRatFunc := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨n, f', hf'⟩ := f.exists_T_pow
  have h0 : laurentToRatFunc (Polynomial.toLaurent f') = 0 := by rw [hf', map_mul, hf, zero_mul]
  have hcast : ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp Polynomial.C).comp
      (Int.castRingHom ℚ) = Int.castRingHom _ :=
    RingHom.ext_int _ _
  have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (f'.map (Int.castRingHom ℚ)) = 0 := by
    rw [← Polynomial.eval₂_C_X (p := f'.map (Int.castRingHom ℚ)), Polynomial.hom_eval₂,
      Polynomial.eval₂_map, hcast, RatFunc.algebraMap_X]
    rw [laurentToRatFunc, LaurentPolynomial.eval₂_toLaurent] at h0
    exact h0
  have h2 : f'.map (Int.castRingHom ℚ) = 0 :=
    RatFunc.algebraMap_injective ℚ (by rw [h1, map_zero])
  have h3 : f' = 0 :=
    Polynomial.map_injective _ Int.cast_injective (by rw [h2, Polynomial.map_zero])
  have h4 : f * LaurentPolynomial.T n = 0 := by rw [← hf', h3, map_zero]
  calc f = f * LaurentPolynomial.T n * LaurentPolynomial.T (-(n : ℤ)) := by
        rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
          mul_one]
    _ = 0 := by rw [h4, zero_mul]

def laurentMatrix :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) →+* Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  laurentToRatFunc.mapMatrix

theorem laurentMatrix_injective : Function.Injective laurentMatrix := fun _ _ h =>
  Matrix.ext fun i j => laurentToRatFunc_injective (congrFun (congrFun h i) j)

theorem natRep_v_mem :
    natRep (algebraMap (RatFunc ℚ) (DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1)
      (ratParam ℚ : RatFunc ℚ)) ∈ laurentMatrix.range := by
  refine ⟨Matrix.diagonal fun _ => LaurentPolynomial.T 1, ?_⟩
  show laurentMatrix _ = natRep _
  rw [AlgHom.commutes]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [laurentMatrix, laurentToRatFunc_T, ratParam, Matrix.algebraMap_matrix_apply]

theorem natRep_v_inv_mem :
    natRep (algebraMap (RatFunc ℚ) (DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1)
      (((ratParam ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ∈ laurentMatrix.range := by
  refine ⟨Matrix.diagonal fun _ => LaurentPolynomial.T (-1), ?_⟩
  show laurentMatrix _ = natRep _
  rw [AlgHom.commutes]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [laurentMatrix, laurentToRatFunc_T, ratParam, Matrix.algebraMap_matrix_apply]

theorem natRep_E_mem (i : Fin 1) :
    natRep (E i : DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1) ∈ laurentMatrix.range :=
  ⟨Matrix.of ![![0, 1], ![0, 0]], by
    rw [show (E i : DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1) = _ from rfl, natRep_gen]
    ext a b; fin_cases a <;> fin_cases b <;> simp [laurentMatrix, natGen]⟩

theorem natRep_F_mem (i : Fin 1) :
    natRep (F i : DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1) ∈ laurentMatrix.range :=
  ⟨Matrix.of ![![0, 0], ![1, 0]], by
    rw [show (F i : DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1) = _ from rfl, natRep_gen]
    ext a b; fin_cases a <;> fin_cases b <;> simp [laurentMatrix, natGen]⟩

theorem natRep_K_mem (μ : Fin 1 → ℤ) :
    natRep (K μ : DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1) ∈ laurentMatrix.range := by
  refine ⟨Matrix.of ![![LaurentPolynomial.T (μ 0), 0], ![0, LaurentPolynomial.T (-μ 0)]], ?_⟩
  rw [show (K μ : DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1) = _ from rfl, natRep_gen]
  ext a b; fin_cases a <;> fin_cases b <;> simp [laurentMatrix, natGen, laurentToRatFunc_T]

def laurentMatrixEquiv :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) ≃+* laurentMatrix.range :=
  RingEquiv.ofBijective laurentMatrix.rangeRestrict
    ⟨fun _ _ h => laurentMatrix_injective (congrArg Subtype.val h),
      laurentMatrix.rangeRestrict_surjective⟩

def intRep (S : Subring (DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1))
    (hS : ∀ x ∈ S, natRep x ∈ laurentMatrix.range) :
    S →+* Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  laurentMatrixEquiv.symm.toRingHom.comp
    ((natRep.toRingHom.comp S.subtype).codRestrict laurentMatrix.range fun x => hS x x.2)

theorem laurentMatrix_intRep (S : Subring (DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1))
    (hS : ∀ x ∈ S, natRep x ∈ laurentMatrix.range) (x : S) :
    laurentMatrix (intRep S hS x) = natRep (x : DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1) :=
  congrArg Subtype.val (laurentMatrixEquiv.apply_symm_apply _)

theorem intRep_eq (S : Subring (DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1))
    (hS : ∀ x ∈ S, natRep x ∈ laurentMatrix.range) {x : S}
    {M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)}
    (h : laurentMatrix M = natRep (x : DrinfeldJimbo ℚ !![(2 : ℤ)] !![(2 : ℤ)] 1)) :
    intRep S hS x = M :=
  laurentMatrix_injective ((laurentMatrix_intRep S hS x).trans h.symm)

end RootOfUnitySlTwo
