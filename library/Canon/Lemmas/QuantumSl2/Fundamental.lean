/-
Computations on the fundamental module of quantum `sl₂` and on its tensor square.
-/
import Canon.Lemmas.QuantumSl2.RMatrix

/-!
# The fundamental module of quantum `sl₂` and its tensor square

Explicit computations with the two-dimensional module `V`, with basis `v₀`, `v₁`:

* `QuantumSl2.WeightModuleB.end_stdModule`: the endomorphisms of `V` are the scalars.
* `QuantumSl2.WeightModuleB.qTrace_id_stdModule`: the quantum dimension of `V` is `q + q⁻¹`.
* `QuantumSl2.WeightModuleB.theta_stdModule`: the quasi-R-matrix on `V ⊗ V` is
  `1 + (q - q⁻¹) E ⊗ F`.
* `QuantumSl2.WeightModuleB.braidingMatrix_stdModule_apply`: the entries of the braiding of `V`
  with itself.
* `QuantumSl2.WeightModuleB.coev`, `QuantumSl2.WeightModuleB.ev`: the invariant vector
  `q v₀ ⊗ v₁ - v₁ ⊗ v₀` of `V ⊗ V` and the invariant form on `V ⊗ V`, as morphisms from and to
  the unit module; their composite is `q + q⁻¹`.
* `QuantumSl2.WeightModuleB.end_tensorSq`: the endomorphisms of `V ⊗ V` are spanned by the identity
  and `ev ≫ coev`.
* `QuantumSl2.WeightModuleB.isNegligible_id_sub_ev_comp_coev`: when `[3]_q = 0`, the projection of
  `V ⊗ V` onto its three-dimensional summand is negligible.
* `QuantumSl2.WeightModuleB.coev_comp_braiding`: the braiding of `V` with itself multiplies the
  invariant vector by `-s⁻³`.
* `QuantumSl2.WeightModuleB.nonempty_weylModule_one_iso`: the Weyl module of highest weight `1`
  is `V`.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

namespace WeightModuleB

/-- On the fundamental module `K` is the diagonal matrix with entries `q` and `q⁻¹`. -/
theorem stdModule_K (q : kˣ) :
    (stdModule q).K = !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)] := by
  have h : (stdModule q).K =
      Matrix.diagonal fun i : Fin 2 => ((q ^ ((![1, -1] : Fin 2 → ℤ) i) : kˣ) : k) := rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every endomorphism of the fundamental module is a scalar. -/
theorem end_stdModule {q : kˣ} (f : stdModule q ⟶ stdModule q) :
    ∃ c : k, f = c • 𝟙 (stdModule q) := by
  let M : Matrix (Fin 2) (Fin 2) k := f.1
  have hE : M * !![0, 1; 0, 0] = !![0, 1; 0, 0] * M := f.2.1
  have hw : ∀ i j : Fin 2, M i j ≠ 0 → (![1, -1] : Fin 2 → ℤ) i = (![1, -1] : Fin 2 → ℤ) j :=
    f.2.2.2
  have h01 : M 0 1 = 0 := by
    by_contra h
    exact absurd (hw 0 1 h) (by decide)
  have h10 : M 1 0 = 0 := by
    by_contra h
    exact absurd (hw 1 0 h) (by decide)
  have h := Matrix.ext_iff.mpr hE 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h
  refine ⟨M 0 0, hom_ext ?_⟩
  change M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) k)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h]

/-- The quantum dimension of the fundamental module is `q + q⁻¹`. -/
theorem qTrace_id_stdModule (q : kˣ) :
    qTrace (𝟙 (stdModule q)) = (q : k) + ((q⁻¹ : kˣ) : k) := by
  rw [qTrace, id_val, Matrix.one_mul, stdModule_K]
  exact Matrix.trace_fin_two_of _ _ _ _

/-- The quasi-R-matrix on the tensor square of the fundamental module is
`1 + (q - q⁻¹) E ⊗ F`. -/
theorem theta_stdModule (s : kˣ) :
    theta (stdModule (s ^ 2)) (stdModule (s ^ 2)) =
      1 + lam (s ^ 2) • ((stdModule (s ^ 2)).E ⊗ₖ (stdModule (s ^ 2)).F) := by
  have hc : Fintype.card (stdModule (s ^ 2)).ι = 2 := Fintype.card_fin 2
  rw [theta_def, hc, qExp_succ, qExp_one, pow_one]
  have h1 : qExpCoeff (s ^ 2) 1 = (1 : k) := by
    rw [qExpCoeff, QuantumGroup.qFactorial_one]
    simp
  rw [h1, one_smul]

/-- The entries of the braiding of the fundamental module `V` with itself: it multiplies
`v₀ ⊗ v₀` and `v₁ ⊗ v₁` by `s`, sends `v₀ ⊗ v₁` to `s⁻¹ v₁ ⊗ v₀`, and sends `v₁ ⊗ v₀` to
`s⁻¹ v₀ ⊗ v₁ + s⁻¹ (q - q⁻¹) v₁ ⊗ v₀`. -/
theorem braidingMatrix_stdModule_apply (s : kˣ) (i j a b : Fin 2) :
    braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) (i, j) (a, b) =
      if i = b ∧ j = a then (if i = j then (s : k) else ((s⁻¹ : kˣ) : k))
      else if i = 1 ∧ j = 0 ∧ a = 1 ∧ b = 0 then ((s⁻¹ : kˣ) : k) * lam (s ^ 2) else 0 := by
  have h : braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) (i, j) (a, b) =
      ((s ^ ((![1, -1] : Fin 2 → ℤ) j * (![1, -1] : Fin 2 → ℤ) i) : kˣ) : k) *
        ((if (j, i) = (a, b) then 1 else 0) +
          lam (s ^ 2) * ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) j a *
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) i b)) := by
    refine (braidingMatrix_apply (stdModule (s ^ 2)) (stdModule (s ^ 2)) j a i b).trans ?_
    rw [rMatrix_apply, theta_stdModule]
    rfl
  rw [h]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

/-- The entries of `E` on the tensor square of the fundamental module. -/
theorem tensorSq_E_apply (q : kˣ) (i j a b : Fin 2) :
    (stdModule q ⊗ stdModule q).E (i, j) (a, b) =
      (if i = 0 ∧ a = 1 ∧ j = b then (if j = 0 then (q : k) else ((q⁻¹ : kˣ) : k))
        else 0) + (if i = a ∧ j = 0 ∧ b = 1 then 1 else 0) := by
  have h : (stdModule q ⊗ stdModule q).E (i, j) (a, b) =
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) i a *
          (!![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)] : Matrix (Fin 2) (Fin 2) k) j b +
        (1 : Matrix (Fin 2) (Fin 2) k) i a * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) j b := by
    refine (tensorObj_E_apply (stdModule q) (stdModule q) i a j b).trans ?_
    rw [stdModule_K]
    rfl
  rw [h]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

/-- The entries of `F` on the tensor square of the fundamental module. -/
theorem tensorSq_F_apply (q : kˣ) (i j a b : Fin 2) :
    (stdModule q ⊗ stdModule q).F (i, j) (a, b) =
      (if i = 1 ∧ a = 0 ∧ j = b then 1 else 0) +
        (if i = a ∧ j = 1 ∧ b = 0 then
          (if i = 0 then ((q⁻¹ : kˣ) : k) else (q : k)) else 0) := by
  have hK : (stdModule q).Kinv =
      !![((q⁻¹ : kˣ) : k), 0; 0, (q : k)] := by
    have h : (stdModule q).Kinv =
        Matrix.diagonal fun i : Fin 2 => ((q ^ (-(![1, -1] : Fin 2 → ℤ) i) : kˣ) : k) := rfl
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h : (stdModule q ⊗ stdModule q).F (i, j) (a, b) =
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) i a * (1 : Matrix (Fin 2) (Fin 2) k) j b +
        (!![((q⁻¹ : kˣ) : k), 0; 0, (q : k)] : Matrix (Fin 2) (Fin 2) k) i a *
          (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) j b := by
    refine (tensorObj_F_apply (stdModule q) (stdModule q) i a j b).trans ?_
    rw [hK]
    rfl
  rw [h]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

/-- The matrix of the invariant vector `q v₀ ⊗ v₁ - v₁ ⊗ v₀` of the tensor square of the
fundamental module. -/
def coevMatrix (q : kˣ) : Matrix (Fin 2 × Fin 2) Unit k :=
  Matrix.of fun p _ => if p = (0, 1) then (q : k) else if p = (1, 0) then -1 else 0

/-- The matrix of the invariant form on the tensor square of the fundamental module:
`v₀ ⊗ v₁ ↦ 1`, `v₁ ⊗ v₀ ↦ -q⁻¹`. -/
def evMatrix (q : kˣ) : Matrix Unit (Fin 2 × Fin 2) k :=
  Matrix.of fun _ p => if p = (0, 1) then 1 else if p = (1, 0) then -((q⁻¹ : kˣ) : k) else 0

/-- The invariant vector of the tensor square of the fundamental module spans a morphism from
the unit module. -/
theorem coevMatrix_mem (q : kˣ) :
    coevMatrix q ∈ homSubmodule (𝟙_ (WeightModuleB q)) (stdModule q ⊗ stdModule q) := by
  let EE : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := (stdModule q ⊗ stdModule q).E
  let FF : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := (stdModule q ⊗ stdModule q).F
  have hEE : ∀ i j a b : Fin 2, EE (i, j) (a, b) = _ := tensorSq_E_apply q
  have hFF : ∀ i j a b : Fin 2, FF (i, j) (a, b) = _ := tensorSq_F_apply q
  have hE : EE * coevMatrix q = 0 := by
    ext ⟨i, j⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hEE,
      coevMatrix, Matrix.of_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hF : FF * coevMatrix q = 0 := by
    ext ⟨i, j⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hFF,
      coevMatrix, Matrix.of_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hw : ∀ i j : Fin 2, coevMatrix q (i, j) () ≠ 0 →
      (![1, -1] : Fin 2 → ℤ) i + (![1, -1] : Fin 2 → ℤ) j = 0 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [coevMatrix] at h ⊢
  exact ⟨(Matrix.mul_zero _).trans hE.symm, (Matrix.mul_zero _).trans hF.symm,
    fun ⟨i, j⟩ ⟨⟩ h => hw i j h⟩

/-- The invariant form on the tensor square of the fundamental module is a morphism to the unit
module. -/
theorem evMatrix_mem (q : kˣ) :
    evMatrix q ∈ homSubmodule (stdModule q ⊗ stdModule q) (𝟙_ (WeightModuleB q)) := by
  let EE : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := (stdModule q ⊗ stdModule q).E
  let FF : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := (stdModule q ⊗ stdModule q).F
  have hEE : ∀ i j a b : Fin 2, EE (i, j) (a, b) = _ := tensorSq_E_apply q
  have hFF : ∀ i j a b : Fin 2, FF (i, j) (a, b) = _ := tensorSq_F_apply q
  have hE : evMatrix q * EE = 0 := by
    ext ⟨⟩ ⟨a, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hEE,
      evMatrix, Matrix.of_apply, Matrix.zero_apply]
    fin_cases a <;> fin_cases b <;> simp
  have hF : evMatrix q * FF = 0 := by
    ext ⟨⟩ ⟨a, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hFF,
      evMatrix, Matrix.of_apply, Matrix.zero_apply]
    fin_cases a <;> fin_cases b <;> simp
  have hw : ∀ i j : Fin 2, evMatrix q () (i, j) ≠ 0 →
      (0 : ℤ) = (![1, -1] : Fin 2 → ℤ) i + (![1, -1] : Fin 2 → ℤ) j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [evMatrix] at h ⊢
  exact ⟨hE.trans (Matrix.zero_mul _).symm, hF.trans (Matrix.zero_mul _).symm,
    fun ⟨⟩ ⟨i, j⟩ h => hw i j h⟩

/-- The invariant vector `q v₀ ⊗ v₁ - v₁ ⊗ v₀` of the tensor square of the fundamental module,
as a morphism from the unit module. -/
def coev (q : kˣ) : 𝟙_ (WeightModuleB q) ⟶ stdModule q ⊗ stdModule q :=
  ⟨coevMatrix q, coevMatrix_mem q⟩

/-- The invariant form `v₀ ⊗ v₁ ↦ 1`, `v₁ ⊗ v₀ ↦ -q⁻¹` on the tensor square of the fundamental
module, as a morphism to the unit module. -/
def ev (q : kˣ) : stdModule q ⊗ stdModule q ⟶ 𝟙_ (WeightModuleB q) :=
  ⟨evMatrix q, evMatrix_mem q⟩

/-- The invariant form takes the value `q + q⁻¹` on the invariant vector. -/
theorem coev_comp_ev (q : kˣ) :
    coev q ≫ ev q = ((q : k) + ((q⁻¹ : kˣ) : k)) • 𝟙 (𝟙_ (WeightModuleB q)) := by
  apply hom_ext
  change evMatrix q * coevMatrix q =
    ((q : k) + ((q⁻¹ : kˣ) : k)) • (1 : Matrix Unit Unit k)
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, evMatrix, coevMatrix]

/-- The endomorphisms of the tensor square of the fundamental module are spanned by the identity
and the projection-like endomorphism through the unit module. -/
theorem end_tensorSq {q : kˣ} (f : stdModule q ⊗ stdModule q ⟶ stdModule q ⊗ stdModule q) :
    ∃ a b : k, f = a • 𝟙 (stdModule q ⊗ stdModule q) + b • (ev q ≫ coev q) := by
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := f.1
  let EE : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := (stdModule q ⊗ stdModule q).E
  let FF : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := (stdModule q ⊗ stdModule q).F
  have hEE : ∀ i j a b : Fin 2, EE (i, j) (a, b) = _ := tensorSq_E_apply q
  have hFF : ∀ i j a b : Fin 2, FF (i, j) (a, b) = _ := tensorSq_F_apply q
  have hE : M * EE = EE * M := f.2.1
  have hF : M * FF = FF * M := f.2.2.1
  have hw : ∀ i j a b : Fin 2, M (i, j) (a, b) ≠ 0 →
      (![1, -1] : Fin 2 → ℤ) i + (![1, -1] : Fin 2 → ℤ) j =
        (![1, -1] : Fin 2 → ℤ) a + (![1, -1] : Fin 2 → ℤ) b :=
    fun i j a b h => f.2.2.2 (i, j) (a, b) h
  have hz : ∀ i j a b : Fin 2, (![1, -1] : Fin 2 → ℤ) i + (![1, -1] : Fin 2 → ℤ) j ≠
      (![1, -1] : Fin 2 → ℤ) a + (![1, -1] : Fin 2 → ℤ) b → M (i, j) (a, b) = 0 := by
    intro i j a b h
    by_contra h0
    exact h (hw i j a b h0)
  have e1 := Matrix.ext_iff.mpr hE (0, 0) (0, 1)
  have e2 := Matrix.ext_iff.mpr hE (0, 1) (1, 1)
  have e3 := Matrix.ext_iff.mpr hE (1, 0) (1, 1)
  have e4 := Matrix.ext_iff.mpr hF (0, 1) (0, 0)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hEE, hFF] at e1 e2 e3 e4
  simp at e1 e2 e3 e4
  have hq : (q : k) ≠ 0 := q.ne_zero
  refine ⟨M (0, 0) (0, 0), -M (1, 0) (0, 1), hom_ext ?_⟩
  change M = M (0, 0) (0, 0) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k) +
    -M (1, 0) (0, 1) • (coevMatrix q * evMatrix q)
  have hx : (q : k) ≠ 0 := q.ne_zero
  have hδ : M (1, 1) (1, 1) = M (0, 0) (0, 0) :=
    mul_left_cancel₀ (inv_ne_zero hx) (e2.symm.trans e4)
  have h11 : M (0, 1) (0, 1) = M (0, 0) (0, 0) - (q : k) * M (1, 0) (0, 1) := by
    linear_combination -e1
  have h12 : M (0, 1) (1, 0) = M (1, 0) (0, 1) := by
    have h : M (0, 1) (1, 0) = (q : k)⁻¹ * ((q : k) * M (1, 0) (0, 1)) := by
      linear_combination e4 + (q : k)⁻¹ * e1
    rw [h, inv_mul_cancel_left₀ hx]
  have h22 : M (1, 0) (1, 0) = M (0, 0) (0, 0) - (q : k)⁻¹ * M (1, 0) (0, 1) := by
    linear_combination e3 + hδ
  have h0 : ∀ i j a b : Fin 2, (![1, -1] : Fin 2 → ℤ) i + (![1, -1] : Fin 2 → ℤ) j ≠
      (![1, -1] : Fin 2 → ℤ) a + (![1, -1] : Fin 2 → ℤ) b →
      (M (0, 0) (0, 0) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k) +
        -M (1, 0) (0, 1) • (coevMatrix q * evMatrix q)) (i, j) (a, b) = 0 := by
    intro i j a b h
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, coevMatrix, evMatrix] at h ⊢
  ext ⟨i, j⟩ ⟨a, b⟩
  by_cases h : (![1, -1] : Fin 2 → ℤ) i + (![1, -1] : Fin 2 → ℤ) j =
      (![1, -1] : Fin 2 → ℤ) a + (![1, -1] : Fin 2 → ℤ) b
  · fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, coevMatrix, evMatrix, hδ, h11, h12, h22] at h ⊢
    all_goals ring
  · rw [hz i j a b h, h0 i j a b h]

/-- The quantum dimension of the unit module is `1`. -/
theorem qTrace_id_unit (q : kˣ) : qTrace (𝟙 (𝟙_ (WeightModuleB q))) = 1 := by
  have hK : (𝟙_ (WeightModuleB q)).K = (1 : Matrix Unit Unit k) := by
    have h : (𝟙_ (WeightModuleB q)).K =
        Matrix.diagonal fun _ : Unit => ((q ^ (0 : ℤ) : kˣ) : k) := rfl
    rw [h]
    simp
  rw [qTrace, id_val, Matrix.one_mul, hK]
  exact (by simp : Matrix.trace (1 : Matrix Unit Unit k) = 1)

/-- The quantum dimension of the tensor square of the fundamental module is `(q + q⁻¹) ^ 2`. -/
theorem qTrace_id_tensorSq (q : kˣ) :
    qTrace (𝟙 (stdModule q ⊗ stdModule q)) =
      ((q : k) + ((q⁻¹ : kˣ) : k)) ^ 2 := by
  have h := qTrace_id_stdModule q
  rw [qTrace, id_val, Matrix.one_mul] at h
  rw [qTrace, id_val, Matrix.one_mul]
  refine (congrArg Matrix.trace (tensorObj_K (stdModule q) (stdModule q))).trans ?_
  rw [Matrix.trace_kronecker, h]
  ring

/-- The quantum trace of the endomorphism of `V ⊗ V` through the unit module is `q + q⁻¹`. -/
theorem qTrace_ev_comp_coev (q : kˣ) :
    qTrace (ev q ≫ coev q) = (q : k) + ((q⁻¹ : kˣ) : k) := by
  rw [qTrace_comp_comm, coev_comp_ev, qTrace_smul, qTrace_id_unit, mul_one]

/-- When `(q + q⁻¹) ^ 2 = 1`, that is, when the quantum integer `[3]_q` vanishes, the
endomorphism `1 - (q + q⁻¹) ev ≫ coev` of the tensor square of the fundamental module, the
projection onto the three-dimensional summand, is negligible. -/
theorem isNegligible_id_sub_ev_comp_coev (q : kˣ)
    (h : ((q : k) + ((q⁻¹ : kˣ) : k)) ^ 2 = 1) :
    IsNegligible (𝟙 (stdModule q ⊗ stdModule q) -
      ((q : k) + ((q⁻¹ : kˣ) : k)) • (ev q ≫ coev q)) := by
  intro g
  obtain ⟨a, b, rfl⟩ := end_tensorSq g
  set d : k := (q : k) + ((q⁻¹ : kˣ) : k) with hd
  have hP : (ev q ≫ coev q) ≫ ev q ≫ coev q = d • (ev q ≫ coev q) := by
    rw [Category.assoc, ← Category.assoc (coev q), coev_comp_ev, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp]
  have e : (𝟙 (stdModule q ⊗ stdModule q) - d • (ev q ≫ coev q)) ≫
      (a • 𝟙 (stdModule q ⊗ stdModule q) + b • (ev q ≫ coev q)) =
        a • 𝟙 (stdModule q ⊗ stdModule q) + (b - a * d - b * d ^ 2) • (ev q ≫ coev q) := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Linear.comp_smul, Linear.smul_comp,
      Category.id_comp, Category.comp_id, hP, smul_smul]
    module
  rw [e, qTrace_add, qTrace_smul, qTrace_smul, qTrace_id_tensorSq, qTrace_ev_comp_coev, ← hd, h]
  ring_nf
  linear_combination (-a) * h

/-- The braiding of the fundamental module with itself multiplies the invariant vector of the
tensor square by `-s⁻³`. -/
theorem coev_comp_braiding (s : kˣ) :
    coev (s ^ 2) ≫ (⟨braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)),
      braidingMatrix_mem (stdModule (s ^ 2)) (stdModule (s ^ 2)) isRestricted_stdModule
        isRestricted_stdModule⟩ :
        stdModule (s ^ 2) ⊗ stdModule (s ^ 2) ⟶ stdModule (s ^ 2) ⊗ stdModule (s ^ 2)) =
      (-((s⁻¹ : kˣ) : k) ^ 3) • coev (s ^ 2) := by
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
    braidingMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2))
  have hB : ∀ i j a b : Fin 2, B (i, j) (a, b) = _ := braidingMatrix_stdModule_apply s
  have key : B * coevMatrix (s ^ 2) = (-((s⁻¹ : kˣ) : k) ^ 3) • coevMatrix (s ^ 2) := by
    have hs : (s : k) ≠ 0 := s.ne_zero
    ext ⟨i, j⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hB, coevMatrix,
      Matrix.of_apply, Matrix.smul_apply, lam]
    fin_cases i <;> fin_cases j <;> simp
    · field_simp
    · field_simp
      ring
  exact hom_ext key

open QuantumGroup in
/-- The Weyl module of highest weight `1` is the fundamental module. -/
theorem nonempty_weylModule_one_iso (q : kˣ) : Nonempty (weylModule q 1 ≅ stdModule q) := by
  refine ⟨isoOfEquiv (Equiv.refl (Fin 2)) ?_ ?_ ?_⟩
  · intro (i : Fin 2)
    change (![1, -1] : Fin 2 → ℤ) i = ((1 : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ)
    fin_cases i <;> simp
  · change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k).submatrix id id =
      Matrix.of fun i j : Fin 2 => if (j : ℕ) = i + 1 then
        qInt q (((1 : ℕ) : ℤ) - (i : ℕ)) else 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · change (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k).submatrix id id =
      Matrix.of fun i j : Fin 2 => if (i : ℕ) = j + 1 then qInt q ((j : ℕ) + 1 : ℤ) else 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end WeightModuleB

end QuantumSl2
