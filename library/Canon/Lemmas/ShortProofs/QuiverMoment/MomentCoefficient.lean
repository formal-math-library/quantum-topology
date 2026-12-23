/-
The matrices of `ℓ`-th powers of the moment matrices of one arrow.
-/
import Canon.Lemmas.ShortProofs.QuiverMoment.LoopCrossing
import Canon.Lemmas.ShortProofs.QuiverMoment.PlaneEvaluation
import Canon.Lemmas.ShortProofs.QuiverMoment.ReflectionProduct
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeFactorUnit
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInverse

/-!
# `C` of a scalar, of a commutator and of a moment factor

* `ShortProofs.QuiverMoment.map_reflectionCoeff_scalar`: `C` of the scalar `s` is `s ^ ℓ`.
* `ShortProofs.QuiverMoment.map_reflectionCoeff_commutator`: `C` of the commutator `D A⁻¹ D⁻¹ A`
  of a loop is the commutator of `C` of `D` and of `A`.
* `ShortProofs.QuiverMoment.map_reflectionCoeff_coFactor`: `C` of `1 + c D X` is
  `1 + c ^ ℓ D ^ (ℓ) X ^ (ℓ)`, the powers taken entry by entry.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker

namespace ShortProofs.QuiverMoment

open QuantumGroup QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- The universal property of `C` as an identity of rows. -/
theorem map_pow_row_mul (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {E : Type*} [Ring E] [Algebra k E] {z : Matrix (Fin 1) (Fin N) E} (hz : IsPlane q z)
    (G : ReflectionAlgebra q N →ₐ[k] E) {σ : Bool} {M : Matrix (Fin N) (Fin N) E}
    (hM : (reflGen q N).map G = M) (hc : IsCross q σ z M) :
    (z * M).map (· ^ ℓ) = z.map (· ^ ℓ) * (reflectionCoeff q N ℓ).map G := by
  subst hM
  refine Matrix.ext fun i j => ?_
  obtain rfl := Fin.eq_zero i
  rw [Matrix.map_apply, row_mul_pow hq hℓ hℓ1 hz G hc j, Matrix.mul_apply]
  rfl

/-- `C` of the scalar matrix `s` is the scalar matrix `s ^ ℓ`. -/
theorem map_reflectionCoeff_scalar (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (s : k) (f : ReflectionAlgebra q N →ₐ[k] B)
    (hf : (reflGen q N).map f = s • (1 : Matrix (Fin N) (Fin N) B)) :
    (reflectionCoeff q N ℓ).map f = s ^ ℓ • (1 : Matrix (Fin N) (Fin N) B) := by
  obtain ⟨G, hG, hGv⟩ := exists_model_hom f true
  set M := modelMat (q := q) true ((reflGen q N).map f) with hMdef
  have hM1 : M = s • 1 := by
    rw [hMdef, hf, modelMat, Matrix.map_smul _ _ (map_smul (opBase q N B) s), map_one_matrix,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.map_mul, planePsi_mul_inv,
      map_one_matrix]
  have e := map_pow_row_mul hq hℓ hℓ1 isPlane_modelGen G (σ := true) hG (isCross_model true _)
  rw [hM1, Matrix.mul_smul, Matrix.mul_one] at e
  refine (actsBy_map hGv (reflectionCoeff q N ℓ)).eq_of_row_eq (show ℓ ≠ 0 by omega)
    (W' := s ^ ℓ • 1) (fun i j x => ?_) ?_
  · rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, LinearMap.smul_apply,
        Module.End.one_apply, smul_mul_assoc, one_mul, tmul_smul]
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, LinearMap.zero_apply,
        zero_mul, tmul_zero]
  · rw [powerRow, ← e, Matrix.mul_smul, Matrix.mul_one]
    exact Matrix.ext fun a b => smul_pow s _ ℓ

/-- **`C` of the commutator of a loop.**  If `fA`, `fD`, `fX` send the generating matrix to the
matrices `A`, `D` of a loop and to `D A⁻¹ D⁻¹ A`, then `C` of `fX` is the commutator of those of
`fD` and `fA`. -/
theorem map_reflectionCoeff_commutator (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (fA fD fX : ReflectionAlgebra q N →ₐ[k] B)
    (h : IsLoopPair q ((reflGen q N).map fA) ((reflGen q N).map fD))
    (hX : (reflGen q N).map fX = (reflGen q N).map fD * (reflInv q N).map fA *
      (reflInv q N).map fD * (reflGen q N).map fA) :
    (reflectionCoeff q N ℓ).map fX =
      (reflectionCoeff q N ℓ).map fD * (reflectionCoeffInv q N ℓ).map fA *
        (reflectionCoeffInv q N ℓ).map fD * (reflectionCoeff q N ℓ).map fA := by
  obtain ⟨GA, hGA, hvA⟩ := exists_model_hom fA true
  obtain ⟨GD, hGD, hvD⟩ := exists_model_hom fD true
  obtain ⟨GX, hGX, hvX⟩ := exists_model_hom fX true
  obtain ⟨-, hg₁, hg₂⟩ := isReflection_reflGen (N := N) q
  set A := (reflGen q N).map fA
  set A' := (reflInv q N).map fA
  set D := (reflGen q N).map fD
  set D' := (reflInv q N).map fD
  have hA₁ : A * A' = 1 := by rw [← Matrix.map_mul, hg₁, map_one_matrix]
  have hA₂ : A' * A = 1 := by rw [← Matrix.map_mul, hg₂, map_one_matrix]
  have hD₁ : D * D' = 1 := by rw [← Matrix.map_mul, hg₁, map_one_matrix]
  have hD₂ : D' * D = 1 := by rw [← Matrix.map_mul, hg₂, map_one_matrix]
  set z := modelGen q N B
  set MA := modelMat (q := q) true A
  set MA' := modelMat (q := q) true A'
  set MD := modelMat (q := q) true D
  set MD' := modelMat (q := q) true D'
  have hT := (exch_planePsi (q := q) (N := N) true true (Or.inl rfl)).map (opPlane q N B)
  have hmap : IsLoopPair q (A.map (opBase q N B)) (D.map (opBase q N B)) := by
    refine ⟨?_, ?_, ?_⟩
    · exact QuiverFrobenius.IsReflection.map q h.aa _
    · exact QuiverFrobenius.IsReflection.map q h.dd _
    · simpa only [Matrix.map_mul, map_kronecker, map_one_matrix, map_rMat, map_rMat21] using
        congrArg (fun Z : Matrix (Fin N × Fin N) (Fin N × Fin N) B => Z.map (opBase q N B)) h.da
  have hP : IsLoopPair q MA MD :=
    hmap.gauge hT (commute_map_opBase_opPlane A _) (commute_map_opBase_opPlane D _)
  have cA : IsCross q true z MA := isCross_model true A
  have cD : IsCross q true z MD := isCross_model true D
  have a₁ : MA * MA' = 1 := modelMat_true_mul hA₁
  have a₂ : MA' * MA = 1 := modelMat_true_mul hA₂
  have d₁ : MD * MD' = 1 := modelMat_true_mul hD₁
  have d₂ : MD' * MD = 1 := modelMat_true_mul hD₂
  have pP : IsPlane q (z * MD) := isPlane_mul_of_cross_true isPlane_modelGen hP.dd cD
  have cAP : IsCross q false (z * MD) MA := loop_cross_left hP cA
  have pP' : IsPlane q (z * MD * MA') := isPlane_mul_inv pP hP.aa cAP a₁ a₂
  have cAP' : IsCross q false (z * MD * MA') MA := cross_false_mul_inv hP.aa cAP a₁ a₂
  have cDP' : IsCross q false (z * MD * MA') MD := loop_cross_right hP cD a₁ a₂
  have pY : IsPlane q (z * MD * MA' * MD') := isPlane_mul_inv pP' hP.dd cDP' d₁ d₂
  have cDY : IsCross q false (z * MD * MA' * MD') MD := cross_false_mul_inv hP.dd cDP' d₁ d₂
  have cAY : IsCross q true (z * MD * MA' * MD') MA := loop_cross_left' hP cAP' d₁ d₂
  have eP := map_pow_row_mul hq hℓ hℓ1 isPlane_modelGen GD hGD cD
  have eP' := map_pow_row_mul hq hℓ hℓ1 pP' GA hGA cAP'
  have eY := map_pow_row_mul hq hℓ hℓ1 pY GD hGD cDY
  have eU := map_pow_row_mul hq hℓ hℓ1 pY GA hGA cAY
  have eX := map_pow_row_mul hq hℓ hℓ1 isPlane_modelGen GX hGX (isCross_model true _)
  rw [hX, ← modelMat_mul_modelMat, ← modelMat_mul_modelMat, ← modelMat_mul_modelMat,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at eX
  rw [Matrix.mul_assoc (z * MD), a₂, Matrix.mul_one] at eP'
  rw [Matrix.mul_assoc (z * MD * MA'), d₂, Matrix.mul_one] at eY
  have hC : ∀ (G : ReflectionAlgebra q N →ₐ[k] Module.End k (PlaneAlgebra q N ⊗[k] B)),
      (reflectionCoeff q N ℓ).map G * (reflectionCoeffInv q N ℓ).map G = 1 := fun G => by
    rw [← Matrix.map_mul, reflectionCoeff_mul_inv hq hℓ hℓ1, map_one_matrix]
  have hP'row : (z * MD * MA').map (· ^ ℓ) =
      powerRow q N ℓ B * (reflectionCoeff q N ℓ).map GD * (reflectionCoeffInv q N ℓ).map GA := by
    rw [powerRow, ← eP, eP', Matrix.mul_assoc _ ((reflectionCoeff q N ℓ).map GA), hC, Matrix.mul_one]
  have hYrow : (z * MD * MA' * MD').map (· ^ ℓ) =
      powerRow q N ℓ B * (reflectionCoeff q N ℓ).map GD * (reflectionCoeffInv q N ℓ).map GA *
        (reflectionCoeffInv q N ℓ).map GD := by
    rw [← hP'row, eY, Matrix.mul_assoc _ ((reflectionCoeff q N ℓ).map GD), hC, Matrix.mul_one]
  rw [hYrow, eX] at eU
  simp only [Matrix.mul_assoc] at eU ⊢
  exact (actsBy_map hvX _).eq_of_row_eq (show ℓ ≠ 0 by omega)
    ((actsBy_map hvD _).mul ((actsBy_map hvA _).mul ((actsBy_map hvD _).mul (actsBy_map hvA _))))
    eU

/-- Reversing the indices of `1 + c P Q`. -/
theorem revMat_one_add_smul_mul {m : ℕ} (c : k) (P : Matrix (Fin N) (Fin m) B)
    (Q : Matrix (Fin m) (Fin N) B) :
    revMat (1 + c • (P * Q)) =
      1 + c • (P.submatrix Fin.rev Fin.rev * Q.submatrix Fin.rev Fin.rev) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.one_apply, Fin.rev_inj]
  congr 2
  exact (Equiv.sum_comp Fin.revPerm fun l => P i.rev l * Q l j.rev).symm

/-- **`C` of a moment factor at a target.**  If `g` sends the generating matrix to `1 + c D X` for
an edge pair `X`, `D`, then `C` of `g` is `1 + c ^ ℓ D ^ (ℓ) X ^ (ℓ)`. -/
theorem map_reflectionCoeff_coFactor (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {M : ℕ} {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D)
    (g : ReflectionAlgebra q M →ₐ[k] B)
    (hg : (reflGen q M).map g = 1 + ((q : k) - ↑q⁻¹) • (D * X)) :
    (reflectionCoeff q M ℓ).map g =
      1 + ((q : k) - ↑q⁻¹) ^ ℓ • (D.map (· ^ ℓ) * X.map (· ^ ℓ)) := by
  set c : k := (q : k) - ↑q⁻¹ with hc
  have hq' : IsPrimitiveRoot ((q⁻¹ : kˣ) : k) ℓ := by
    rw [Units.val_inv_eq_inv_val]
    exact hq.inv
  have hneg : ((q⁻¹ : kˣ) : k) - ↑q⁻¹⁻¹ = -c := by rw [inv_inv, hc, neg_sub]
  have e₀ : 1 + (((q⁻¹ : kˣ) : k) - ↑q⁻¹⁻¹) •
      (-D.submatrix Fin.rev Fin.rev * X.submatrix Fin.rev Fin.rev) =
        revMat ((reflGen q M).map g) := by
    rw [hg, hneg, Matrix.neg_mul, smul_neg, neg_smul, neg_neg, revMat_one_add_smul_mul]
  obtain ⟨-, hg₁, hg₂⟩ := isReflection_reflGen (N := M) q
  have hF : revMat ((reflGen q M).map g) * revMat ((reflInv q M).map g) = 1 := by
    rw [← revMat_mul, ← Matrix.map_mul, hg₁, map_one_matrix, revMat_one]
  have hF' : revMat ((reflInv q M).map g) * revMat ((reflGen q M).map g) = 1 := by
    rw [← revMat_mul, ← Matrix.map_mul, hg₂, map_one_matrix, revMat_one]
  have hm := momentPowers_mul_coeff hℓ hℓ1 hq' h.symm (F := revMat ((reflInv q M).map g))
    (e₀ ▸ hF) (e₀ ▸ hF')
  set φ := reflectionLift _ _ (h.symm.momentFactor_inv_reflection (e₀ ▸ hF) (e₀ ▸ hF'))
    (e₀ ▸ hF') (e₀ ▸ hF)
  have hφ : φ = g.comp (reflectionMirror M rfl) := by
    refine reflectionAlgHom_ext fun i j => ?_
    rw [reflectionLift_gen, AlgHom.comp_apply, reflectionMirror, reflectionLift_gen]
    rfl
  have hinv : (reflectionCoeff q⁻¹ M ℓ).map φ = revMat ((reflectionCoeffInv q M ℓ).map g) := by
    ext i j
    rw [hφ]
    simp only [reflectionCoeffInv, Matrix.map_apply, Matrix.submatrix_apply, Fin.rev_rev,
      AlgHom.comp_apply]
  have hpow : (-D.submatrix Fin.rev Fin.rev).map (· ^ ℓ) =
      -(D.map (· ^ ℓ)).submatrix Fin.rev Fin.rev := by
    ext a b
    simp [hℓ.neg_pow]
  rw [hinv, hpow, hneg, hℓ.neg_pow, Matrix.neg_mul, smul_neg, neg_smul, neg_neg] at hm
  simp only [← Matrix.submatrix_map, ← revMat_one_add_smul_mul, ← revMat_mul] at hm
  have hm' : (1 + c ^ ℓ • (D.map (· ^ ℓ) * X.map (· ^ ℓ))) *
      (reflectionCoeffInv q M ℓ).map g = 1 := Matrix.ext fun i j => by
    simpa [Matrix.submatrix_apply, Matrix.one_apply] using congrFun (congrFun hm i.rev) j.rev
  have hC : (reflectionCoeffInv q M ℓ).map g * (reflectionCoeff q M ℓ).map g = 1 := by
    rw [← Matrix.map_mul, reflectionCoeffInv_mul hq hℓ hℓ1, map_one_matrix]
  exact (left_inv_eq_right_inv hm' hC).symm

end ShortProofs.QuiverMoment

end
