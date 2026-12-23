/-
The quasi-R-matrix formula on the natural module of quantum `sl₃` and its dual.
-/
import Canon.QuantumGroup.LusztigRepQuasiR
import Canon.Lemmas.QuantumGroup.LusztigRep.Sl3DualVector
import Canon.Lemmas.QuantumGroup.WeightBraidingMap

/-!
# The quasi-R-matrix formula on the natural module of quantum `sl₃` and its dual

* `map_quasiRFormula`: algebra equivalences of the two factors commute with the product formula
  of the quasi-R-matrix.
* `LusztigRep.quasiR_eq_map_quasiRFormula`: the quasi-R-matrix of two objects given by data in
  two algebras.
* `WeightData.quasiRFormula_nat3_dual3`: on the natural module and its dual the formula is
  `1 - (v - v⁻¹) (E₁₀ ⊗ E₁₂ + E₂₁ ⊗ E₀₁ - v E₂₀ ⊗ E₀₂)` along both reduced words.
-/

open TensorProduct

namespace QuantumGroup

/-- Algebra equivalences of the two factors commute with the product formula of the
quasi-R-matrix. -/
theorem map_quasiRFormula {k B B' D D' I : Type*} [CommRing k] [Ring B] [Algebra k B] [Ring B']
    [Algebra k B'] [Ring D] [Algebra k D] [Ring D'] [Algebra k D'] (φ : B ≃ₐ[k] B')
    (ψ : D ≃ₐ[k] D') (v : I → kˣ) (e f : I → ℕ → B) (P : (I → ℤ) → B) (e' f' : I → ℕ → D)
    (P' : (I → ℤ) → D) (w : List I) :
    Algebra.TensorProduct.congr φ ψ (quasiRFormula v e f P e' f' P' w) =
      quasiRFormula v (fun i n => φ (e i n)) (fun i n => φ (f i n)) (fun μ => φ (P μ))
        (fun i n => ψ (e' i n)) (fun i n => ψ (f' i n)) (fun μ => ψ (P' μ)) w := by
  unfold quasiRFormula
  rw [map_list_prod, List.map_reverse, List.map_ofFn]
  congr 3
  funext r
  rw [Function.comp_apply, AddEquivClass.map_finsum]
  refine finsum_congr fun n => ?_
  rw [map_smul, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  congr 2
  · exact map_braidConj φ v e f P _ _
  · exact map_braidConj ψ v e' f' P' _ _

namespace WeightData

variable {R : Type*} [CommRing R]

/-- The product formula of the quasi-R-matrix on the natural module of quantum `sl₃` and its
dual, along either reduced word of the longest element.  Here the factors of the three roots do
not commute, and the scalars of the two root vectors of the middle root do not cancel: along
`0, 1, 0` they are `1` and `-v⁻¹`, which with the product `(v - v⁻¹)²` of the outer factors
gives `v (v - v⁻¹)`. -/
theorem quasiRFormula_nat3_dual3 (v : Rˣ) {w : List (Fin 2)}
    (hw : w = [0, 1, 0] ∨ w = [1, 0, 1]) :
    quasiRFormula (fun _ : Fin 2 => v) (nat3E R) (nat3F R) (nat3W R) (dual3E R) (dual3F R)
        (dual3W R) w =
      1 - ((v : R) - ((v⁻¹ : Rˣ) : R)) •
        (Matrix.single 1 0 1 ⊗ₜ[R] Matrix.single 1 2 1 +
          Matrix.single 2 1 1 ⊗ₜ[R] Matrix.single 0 1 1 -
          (v : R) • (Matrix.single 2 0 1 ⊗ₜ[R] Matrix.single 0 2 1)) := by
  have c0 : (-1 : R) ^ 0 * ((v ^ (-((0 : ℕ).choose 2 : ℤ)) : Rˣ) : R) *
      curlyQFactorial v 0 = 1 := by simp [curlyQFactorial]
  have c1 : (-1 : R) ^ 1 * ((v ^ (-((1 : ℕ).choose 2 : ℤ)) : Rˣ) : R) *
      curlyQFactorial v 1 = -((v : R) - ((v⁻¹ : Rˣ) : R)) := by simp [curlyQFactorial]
  have hnil : ∀ x, braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [] x = x := fun _ => rfl
  have f01 : nat3F R 0 1 = Matrix.single 1 0 1 := rfl
  have f11 : nat3F R 1 1 = Matrix.single 2 1 1 := rfl
  have g01 : dual3E R 0 1 = nat3E R 1 1 := rfl
  have g11 : dual3E R 1 1 = nat3E R 0 1 := rfl
  have e01 : nat3E R 0 1 = Matrix.single 0 1 1 := rfl
  have e11 : nat3E R 1 1 = Matrix.single 1 2 1 := rfl
  have r0 : (Fin.rev 0 : Fin 2) = 1 := rfl
  have r1 : (Fin.rev 1 : Fin 2) = 0 := rfl
  rw [quasiRFormula]
  rcases hw with rfl | rfl
  all_goals
    simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons,
      List.prod_nil, mul_one, Fin.val_zero, Fin.val_succ, List.take_zero, List.take_succ_cons,
      List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd,
      finsum_smul_braidConj_F_tmul_E_nat3_dual3, c0, c1, one_smul]
    simp only [braidConj_dual3, List.map_cons, List.map_nil, r0, r1, g01, g11, hnil,
      braidConj_nat3_zero_E, braidConj_nat3_one_E, braidConj_nat3_zero_F, braidConj_nat3_one_F,
      braidConj_nat3_zero_one_E, braidConj_nat3_one_zero_E, braidConj_nat3_zero_one_F,
      braidConj_nat3_one_zero_F]
    simp only [e01, e11, f01, f11, TensorProduct.tmul_neg, TensorProduct.neg_tmul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_add, add_mul, mul_one, one_mul,
      smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, smul_add, smul_neg,
      mul_neg, neg_mul, smul_sub]
    simp [-Matrix.smul_single]
    simp only [← TensorProduct.smul_tmul', smul_smul]
    match_scalars <;> ring

end WeightData

namespace LusztigRep

/-- The quasi-R-matrix of two objects whose divided powers and projections are the images of
data in two algebras is the image of the product formula of these data. -/
theorem quasiR_eq_map_quasiRFormula {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [CommRing k] {q : kˣ}
    (V W : LusztigRep G k q) {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : A ≃ₐ[k] Module.End k V.V) (ψ : B ≃ₐ[k] Module.End k W.V) {v : I → kˣ}
    {e f : I → ℕ → A} {P : (I → ℤ) → A} {e' f' : I → ℕ → B} {P' : (I → ℤ) → B}
    (hv : (fun i => q ^ G.cartan.d i) = v)
    (he : (fun i n => V.ρ (RestrictedUq.E G.latticeDatum k q i n)) = fun i n => φ (e i n))
    (hf : (fun i n => V.ρ (RestrictedUq.F G.latticeDatum k q i n)) = fun i n => φ (f i n))
    (hP : V.corootProj = fun μ => φ (P μ))
    (he' : (fun i n => W.ρ (RestrictedUq.E G.latticeDatum k q i n)) = fun i n => ψ (e' i n))
    (hf' : (fun i n => W.ρ (RestrictedUq.F G.latticeDatum k q i n)) = fun i n => ψ (f' i n))
    (hP' : W.corootProj = fun μ => ψ (P' μ)) {w : List I} (hw : G.cartan.IsLongestWord w) :
    quasiR V W w = Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V.V) (N := W.V)
      (Algebra.TensorProduct.congr φ ψ (quasiRFormula v e f P e' f' P' w)) := by
  rw [quasiR, if_pos hw, map_quasiRFormula, hv, he, hf, hP, he', hf', hP']

end LusztigRep

end QuantumGroup
