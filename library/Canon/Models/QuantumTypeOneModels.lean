import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.WeightCartan

noncomputable section

namespace TypeOneModel

open QuantumGroup QuantumGroup.DrinfeldJimbo Finsupp
open scoped Matrix

section Sign

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (D : _root_.CartanDatum ι)

/-- The sign line: `K_μ ↦ (-1)^{Σ_i μ_i}`, `E_i, F_i ↦ 0`, as a representation of `UqRoot k (Matrix.of D.pairing)`
on the line `k(v)`. The relation `[E_i, F_i] = (K_{α_i} - K_{-α_i})/(v_i - v_i⁻¹)` holds since
`(-1)^1 = (-1)^{-1}`; the Serre relations hold since every term has a factor `0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def signRep : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) (RatFunc k) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (fun g =>
    match g with
    | Generator.E _ => 0
    | Generator.F _ => 0
    | Generator.K μ => (((-1 : (RatFunc k)ˣ) ^ (∑ i, μ i) : (RatFunc k)ˣ) : RatFunc k) • 1), by
      intro a b h
      induction h with
      | K_zero => simp
      | K_add μ ν =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, Pi.add_apply, Finset.sum_add_distrib,
          zpow_add, Units.val_mul, smul_mul_smul, one_mul]
      | K_E μ i => simp
      | K_F μ i => simp
      | E_F i j =>
        simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, mul_zero, sub_zero]
        split_ifs
        · simp [Matrix.one_apply, Finset.sum_ite_eq]
        · exact (map_zero _).symm
      | serre_E i j hij =>
        simp [serre, map_sum, map_mul, map_pow, FreeAlgebra.lift_ι_apply]
      | serre_F i j hij =>
        simp [serre, map_sum, map_mul, map_pow, FreeAlgebra.lift_ι_apply]⟩

/-- `K_μ` acts on the sign line by `(-1)^{Σ μ}`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem signRep_K (μ : ι → ℤ) :
    signRep k D (K μ) = (((-1 : (RatFunc k)ˣ) ^ (∑ i, μ i) : (RatFunc k)ˣ) : RatFunc k) • 1 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

end Sign

section SlThree

/-- The form `(a, b) ↦ Σ_{i, j} a_i b_j A_{ij}` on `ℤ[Fin 2]` for `A = [[2, -1], [-1, 2]]`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def sl3Form : LinearMap.BilinForm ℤ (Fin 2 →₀ ℤ) :=
  linearCombination ℤ fun i => linearCombination ℤ fun j => !![(2 : ℤ), -1; -1, 2] i j

/-- The form on basis vectors.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem sl3Form_single (i j : Fin 2) (a b : ℤ) :
    sl3Form (single i a) (single j b) = a * b * !![(2 : ℤ), -1; -1, 2] i j := by
  simp only [sl3Form, linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The Cartan datum of `sl₃` on two vertices: `i · i = 2`, `0 · 1 = -1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def sl3 : _root_.CartanDatum (Fin 2) where
  finite := inferInstance
  form := sl3Form
  isSymm := by
    refine LinearMap.BilinForm.isSymm_def.2 fun x y => ?_
    have h : LinearMap.flip sl3Form = sl3Form := by
      refine lhom_ext fun i a => lhom_ext fun j b => ?_
      rw [LinearMap.flip_apply, sl3Form_single, sl3Form_single]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    simpa only [LinearMap.flip_apply] using LinearMap.congr_fun₂ h y x
  exists_form_single_self i := ⟨1, one_pos, by
    rw [sl3Form_single]
    fin_cases i <;> simp⟩
  exists_d i j h := ⟨1, by
    rw [sl3Form_single, sl3Form_single]
    fin_cases i <;> fin_cases j <;> simp at h ⊢⟩

/-- The Gram matrix of `sl₃` is `[[2, -1], [-1, 2]]`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem gram_sl3 : (Matrix.of sl3.pairing) = !![(2 : ℤ), -1; -1, 2] := by
  ext i j
  simp [_root_.CartanDatum.pairing, sl3, sl3Form_single]

variable (k : Type*) [Field k]

/-- `v - v⁻¹ ≠ 0` in `k(v)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem ratParam_sub_inv_ne_zero :
    ((ratParam k : (RatFunc k)ˣ) : RatFunc k) -
      ((ratParam k : (RatFunc k)ˣ) : RatFunc k)⁻¹ ≠ 0 := by
  intro h
  have h1 : ((ratParam k ^ (1 : ℤ) : (RatFunc k)ˣ) : RatFunc k) =
      ((ratParam k ^ (-1 : ℤ) : (RatFunc k)ˣ) : RatFunc k) := by
    simpa [zpow_neg, Units.val_inv_eq_inv_val] using sub_eq_zero.1 h
  have := WeightCartan.ratParam_zpow_inj h1
  omega

/-- The weights of the vector representation of `sl₃`: `wt 0 = (1, 0)`, `wt 1 = (-1, 1)`,
`wt 2 = (0, -1)`, so that `wt j - wt (j + 1)` is the column `α_j` of the Gram matrix.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def wt : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![-1, 1], ![0, -1]]

/-- The matrix of `K_β`: `diag(v^{β · wt j})`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def kMat3 (β : Fin 2 → ℤ) : Matrix (Fin 3) (Fin 3) (RatFunc k) :=
  Matrix.diagonal fun j => ((ratParam k ^ (β ⬝ᵥ wt j) : (RatFunc k)ˣ) : RatFunc k)

/-- The matrix of `E_i`: `e_{i, i+1}`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def eMat3 (i : Fin 2) : Matrix (Fin 3) (Fin 3) (RatFunc k) :=
  Matrix.single i.castSucc i.succ 1

/-- The matrix of `F_i`: `e_{i+1, i}`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def fMat3 (i : Fin 2) : Matrix (Fin 3) (Fin 3) (RatFunc k) :=
  Matrix.single i.succ i.castSucc 1

/-- The vector representation of `U_q(sl₃)` on `k(v)^3`, as matrices.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def vecMatRep : UqRoot k (Matrix.of sl3.pairing) →ₐ[RatFunc k] Matrix (Fin 3) (Fin 3) (RatFunc k) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (fun g =>
    match g with
    | Generator.E i => eMat3 k i
    | Generator.F i => fMat3 k i
    | Generator.K μ => kMat3 k μ), by
      intro a b h
      induction h with
      | K_zero => simp [kMat3]
      | K_add μ ν =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, kMat3, Matrix.diagonal_mul_diagonal,
          add_dotProduct, zpow_add, Units.val_mul]
      | K_E μ i =>
        have hv0 : ((ratParam k : (RatFunc k)ˣ) : RatFunc k) ≠ 0 := Units.ne_zero _
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        rw [gram_sl3]
        ext a b
        fin_cases i <;> fin_cases a <;> fin_cases b <;>
          simp [kMat3, eMat3, Matrix.mul_apply, Matrix.single, wt,
            Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
          (try simp only [← zpow_neg, ← zpow_add₀ hv0]) <;> (congr 1; ring)
      | K_F μ i =>
        have hv0 : ((ratParam k : (RatFunc k)ˣ) : RatFunc k) ≠ 0 := Units.ne_zero _
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        rw [gram_sl3]
        ext a b
        fin_cases i <;> fin_cases a <;> fin_cases b <;>
          simp [kMat3, fMat3, Matrix.mul_apply, Matrix.single, wt,
            Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
          (try simp only [← zpow_neg, ← zpow_add₀ hv0]) <;> (congr 1; ring)
      | E_F i j =>
        have hx := ratParam_sub_inv_ne_zero k
        simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply]
        rw [gram_sl3]
        ext a b
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
          simp [kMat3, eMat3, fMat3, Matrix.mul_apply, Matrix.single, wt,
            dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;>
          first
          | exact (inv_mul_cancel₀ hx).symm
          | rw [← neg_sub ((ratParam k : (RatFunc k)ˣ) : RatFunc k), mul_neg, inv_mul_cancel₀ hx]
      | serre_E i j hij =>
        simp only [serre, map_sum, map_smul, map_mul, map_pow, FreeAlgebra.lift_ι_apply,
          map_zero]
        rw [gram_sl3]
        fin_cases i <;> fin_cases j <;> simp at hij <;>
          simp [Finset.sum_range_succ, eMat3, pow_succ]
      | serre_F i j hij =>
        simp only [serre, map_sum, map_smul, map_mul, map_pow, FreeAlgebra.lift_ι_apply,
          map_zero]
        rw [gram_sl3]
        fin_cases i <;> fin_cases j <;> simp at hij <;>
          simp [Finset.sum_range_succ, fMat3, pow_succ]⟩

/-- `K_β` acts by `kMat3`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem vecMatRep_K (μ : Fin 2 → ℤ) : vecMatRep k (K μ) = kMat3 k μ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `E_i` acts by `eMat3`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem vecMatRep_E (i : Fin 2) : vecMatRep k (E i) = eMat3 k i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The vector representation of `U_q(sl₃)` on `k(v)^3`: `vecMatRep` read as endomorphisms.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
def vecRep : UqRoot k (Matrix.of sl3.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) (Fin 3 → RatFunc k) :=
  (Matrix.toLinAlgEquiv' (R := RatFunc k) (n := Fin 3)).toAlgHom.comp (vecMatRep k)

/-- `K_β e_j = v^{β · wt j} e_j`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem vecRep_K_single (μ : Fin 2 → ℤ) (j : Fin 3) :
    vecRep k (K μ) (Pi.single j 1) =
      ((ratParam k ^ (μ ⬝ᵥ wt j) : (RatFunc k)ˣ) : RatFunc k) • Pi.single j 1 := by
  funext l
  simp only [vecRep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    vecMatRep_K, kMat3, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
    smul_eq_mul]
  by_cases h : l = j
  · subst h
    simp
  · simp [h]

/-- `E_i` acts by the matrix `eMat3 i`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
-/
theorem vecRep_E_apply (i : Fin 2) (x : Fin 3 → RatFunc k) :
    vecRep k (E i) x = eMat3 k i *ᵥ x := by
  simp only [vecRep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    vecMatRep_E, Matrix.toLinAlgEquiv'_apply]

end SlThree

end TypeOneModel
