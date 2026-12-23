import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.Complex
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section

open Matrix UniversalEnvelopingAlgebra MeasureTheory
open scoped TensorProduct SchwartzMap Quaternion

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complex.GLTwo

/-- Singletons of `ℂ^×` are measurable (for `∫ ∂(dirac t)`). -/
instance measurableSingletonClass_units : MeasurableSingletonClass ℂˣ :=
  ⟨fun u => ⟨{(u : ℂ)}, measurableSet_singleton _, by ext v; simp [Units.ext_iff]⟩⟩

/-- `Sym^r` of an operator acting by a scalar `c` acts by `c ^ r`. -/
theorem symmetricPower_of_eq_smul {G W : Type*} [Monoid G] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G W} {g : G} {c : ℂ} (h : ∀ v, ρ g v = c • v) (r : ℕ) :
    ρ.symmetricPower r g = c ^ r • 1 := by
  refine LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin r) W) fun m => ?_
  show SymmetricPower.mk ℂ (Fin r) W _ = c ^ r • SymmetricPower.mk ℂ (Fin r) W _
  simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.map_tprod, h,
    MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_smul]

/-- `Sym^0` is the trivial representation. -/
theorem symmetricPower_zero_apply {G W : Type*} [Monoid G] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (g : G) : ρ.symmetricPower 0 g = 1 := by
  refine LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin 0) W) fun m => ?_
  show SymmetricPower.mk ℂ (Fin 0) W _ = SymmetricPower.mk ℂ (Fin 0) W _
  simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.map_tprod]
  exact congrArg _ (congrArg _ (funext fun i => i.elim0))

/-- The unit `i ∈ ℍ[ℝ]^×`. -/
def quatI : ℍ[ℝ]ˣ := Units.mk0 ⟨0, 1, 0, 0⟩ fun h => by
  have := congrArg QuaternionAlgebra.imI h; simp at this

/-- `-1 ∈ SU(2)`. -/
def negOne : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 (by simp), by simp [det_neg]⟩⟩

/-- `diag(i, -i) ∈ SU(2)`. -/
def diagI : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], mem_specialUnitaryGroup_iff.2
    ⟨mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]),
     by simp [det_fin_two_of]⟩⟩

/-- The trivial (augmentation) character of `A₁`. -/
def augmentation : Real.GLTwo.EnvelopingAlgebra →ₐ[ℂ] ℂ := UniversalEnvelopingAlgebra.lift ℂ 0

/-- The standard representation of `A₁` on `ℂ²`. -/
def standard : Real.GLTwo.EnvelopingAlgebra →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ (LieHom.id)

/-- `A = A₁ ⊗ A₁ → M₂(ℂ)`: standard on the first factor, trivial on the second. -/
def evalFst : Real.GLTwo.EnvelopingAlgebra ⊗[ℂ] Real.GLTwo.EnvelopingAlgebra →ₐ[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ :=
  (Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp (Algebra.TensorProduct.map standard augmentation)

/-- `A = A₁ ⊗ A₁ → M₂(ℂ)`: trivial on the first factor, standard on the second. -/
def evalSnd : Real.GLTwo.EnvelopingAlgebra ⊗[ℂ] Real.GLTwo.EnvelopingAlgebra →ₐ[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ :=
  (Algebra.TensorProduct.lid ℂ _).toAlgHom.comp (Algebra.TensorProduct.map augmentation standard)

/-- `g ↦ det g` acting on `ℂ`. -/
def detRep : Representation ℂ (GL (Fin 2) ℂ) ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp GeneralLinearGroup.det)

/-- `GL(2, ℂ)` acting on `ℂ²`. -/
def glStdRep : Representation ℂ (GL (Fin 2) ℂ) (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp (Units.coeHom _)

theorem augmentation_casimir : augmentation Real.GLTwo.casimir = 0 := by
  simp [augmentation, Real.GLTwo.casimir]

/-- The Borel σ-algebra on `U(2)`. -/
instance measurableSpace_unitaryGroup : MeasurableSpace (unitaryGroup (Fin 2) ℂ) := borel _

instance borelSpace_unitaryGroup : BorelSpace (unitaryGroup (Fin 2) ℂ) := ⟨rfl⟩

/-- `t ↦ t⁻¹` is measurable on `ℂ^×`. -/
instance measurableInv_units : MeasurableInv ℂˣ :=
  ⟨fun _ ⟨t, ht, hs⟩ => ⟨Inv.inv ⁻¹' t, measurable_inv ht, by
    rw [← hs]; ext u; simp only [Set.mem_preimage, Units.val_inv_eq_inv_val]⟩⟩

/-- `exp(t · 1) = diag(e^t, e^t)` in `M₂(ℂ)`. -/
theorem exp_smul_one (t : ℝ) :
    NormedSpace.exp (t • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = diagonal fun _ => Complex.exp t := by
  have h : t • (1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun _ => (t : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h, Matrix.exp_diagonal]
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- A unitary matrix has determinant of norm `1`. -/
theorem norm_det_unitary (u : unitaryGroup (Fin 2) ℂ) :
    ‖(u : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := by
  have h := det_of_mem_unitary u.2
  exact CStarRing.norm_of_mem_unitary h

/-- `|·|² = z ↦ z z̄`, a quasi-character of `ℂ^×`. -/
def normSqChar : ℂˣ →* ℂˣ :=
  Units.map (Complex.ofRealHom.toMonoidHom.comp Complex.normSq.toMonoidHom)

/-- `g ↦ |det g|`. -/
def absDet (g : GL (Fin 2) ℂ) : ℂ := ((‖(GeneralLinearGroup.det g : ℂ)‖ : ℝ) : ℂ)

/-- `A₁ ⊗ A₁ → ℂ`, augmentation on both factors. -/
def augmentation₂ : Real.GLTwo.EnvelopingAlgebra ⊗[ℂ] Real.GLTwo.EnvelopingAlgebra →ₐ[ℂ] ℂ :=
  (Algebra.TensorProduct.lid ℂ ℂ).toAlgHom.comp
    (Algebra.TensorProduct.map augmentation augmentation)

/-- A smooth compactly supported `Φ ∈ 𝓢(ℂ × ℂ, ℂ)` with `Φ(1, 1) = 1`: Mathlib's `ContDiffBump`
on the finite-dimensional `ℂ × ℂ`, made Schwartz by `HasCompactSupport.toSchwartzMap`. -/
def bumpΦ : 𝓢(ℂ × ℂ, ℂ) :=
  let b : ContDiffBump ((1 : ℂ), (1 : ℂ)) := default
  HasCompactSupport.toSchwartzMap (f := fun x => ((b x : ℝ) : ℂ))
    (b.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

theorem bumpΦ_one : bumpΦ (1, 1) = 1 := by
  change (((default : ContDiffBump ((1 : ℂ), (1 : ℂ))) (1, 1) : ℝ) : ℂ) = 1
  rw [ContDiffBump.one_of_mem_closedBall _
      (Metric.mem_closedBall_self (ContDiffBump.rIn_pos _).le),
    Complex.ofReal_one]

/-- A nonzero functional on `Sym^0 ℂ²`: the `AddCon` lift of `⨂_{∅} ≅ ℂ`. -/
def symZeroFunctional : Sym[ℂ]^0 (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  let ℓ₀ : (⨂[ℂ] (_ : Fin 0), (Fin 2 → ℂ)) →ₗ[ℂ] ℂ :=
    (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap
  let ℓ : Sym[ℂ]^0 (Fin 2 → ℂ) →+ ℂ := AddCon.lift _ ℓ₀.toAddMonoidHom
    (AddCon.addConGen_le.2 fun x y h => by
      cases h with
      | perm e f =>
        simp only [AddCon.ker_rel, LinearMap.toAddMonoidHom_coe, ℓ₀, LinearEquiv.coe_coe,
          PiTensorProduct.isEmptyEquiv_apply_tprod])
  { ℓ with
    map_smul' := fun c v => AddCon.induction_on v fun x => by
      show ℓ₀ (c • x) = c • ℓ₀ x
      exact map_smul ℓ₀ c x }

theorem symZeroFunctional_tprod :
    symZeroFunctional (SymmetricPower.tprod ℂ (M := Fin 2 → ℂ) (ι := Fin 0) Fin.elim0) = 1 :=
  PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) _

/-- `Sym^0 ℂ² ≅ ℂ`: the functional is injective. -/
theorem symZeroFunctional_injective : Function.Injective symZeroFunctional := by
  refine (injective_iff_map_eq_zero _).2 fun v => AddCon.induction_on (C := fun v =>
    symZeroFunctional v = 0 → v = 0) v fun t ht => ?_
  have h0 : t = 0 := (PiTensorProduct.isEmptyEquiv (Fin 0)).injective (by rw [map_zero]; exact ht)
  rw [h0]
  rfl

/-- `1 + 2i + 3j + 4k ↦ [[1 + 2i, 3 + 4i], [-3 + 4i, 1 - 2i]]`. -/
theorem toComplexMatrix_oracle : Quaternion.toComplexMatrix ⟨1, 2, 3, 4⟩ =
    !![1 + 2 * Complex.I, 3 + 4 * Complex.I; -3 + 4 * Complex.I, 1 - 2 * Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Quaternion.toComplexMatrix]

/-- The main involution becomes `z ↦ zι = [[ā, -b], [b̄, a]]`, the adjugate. -/
theorem toComplexMatrix_star (q : ℍ[ℝ]) :
    Quaternion.toComplexMatrix (star q) = adjugate (Quaternion.toComplexMatrix q) := by
  show !![_, _; _, _] = adjugate !![_, _; _, _]
  rw [adjugate_fin_two_of]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

/-- The reduced norm `ν(z) = |a|² + |b|²` is the determinant. -/
theorem det_toComplexMatrix (q : ℍ[ℝ]) :
    (Quaternion.toComplexMatrix q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  show Matrix.det !![_, _; _, _] = _
  rw [det_fin_two_of, Quaternion.normSq_def']
  apply Complex.ext <;> simp [pow_two] <;> ring

/-- `ρ₁(i) e₁ = i e₁`. -/
theorem standardRep_quatI : Quaternion.standardRep quatI (Pi.single 0 1) = ![Complex.I, 0] := by
  show Matrix.toLinAlgEquiv' (Quaternion.toComplexMatrix ⟨0, 1, 0, 0⟩) (Pi.single 0 1) = _
  ext i; fin_cases i <;> apply Complex.ext <;>
    simp [Quaternion.toComplexMatrix, Matrix.toLinAlgEquiv'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `ρ₀` is the trivial representation. -/
theorem symmetricPowerRep_zero (q : ℍ[ℝ]ˣ) : Quaternion.symmetricPowerRep 0 q = 1 :=
  symmetricPower_zero_apply _ q

/-- `ρ_n(-1) = (-1)^n`. -/
theorem symmetricPowerRep_neg_one (n : ℕ) :
    Quaternion.symmetricPowerRep n (-1) = (-1 : ℂ) ^ n • 1 :=
  symmetricPower_of_eq_smul (fun v => by simp [Quaternion.standardRep]) n

theorem lie_zElt_xPlus : ⁅zElt, xPlus⁆ = (2 : ℂ) • xPlus := by
  rw [Ring.lie_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [zElt, xPlus]
  norm_num

theorem lie_zElt_xMinus : ⁅zElt, xMinus⁆ = (-2 : ℂ) • xMinus := by
  rw [Ring.lie_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [zElt, xMinus]
  norm_num

theorem lie_xPlus_xMinus : ⁅xPlus, xMinus⁆ = zElt := by
  rw [Ring.lie_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [zElt, xPlus, xMinus]

theorem uElt_mul_self : uElt * uElt = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [uElt, Matrix.mul_apply, Fin.sum_univ_two]

/-- `V₊` is an eigenvector of `ad U` with eigenvalue `2i`. -/
theorem lie_uElt_vPlus : ⁅uElt, vPlus⁆ = (2 * Complex.I) • vPlus := by
  rw [Ring.lie_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [uElt, vPlus] <;> ring_nf <;>
    linear_combination (-2 : ℂ) * Complex.I_sq

/-- `V₋` is an eigenvector of `ad U` with eigenvalue `-2i`. -/
theorem lie_uElt_vMinus : ⁅uElt, vMinus⁆ = (-2 * Complex.I) • vMinus := by
  rw [Ring.lie_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [uElt, vMinus] <;> ring_nf <;>
    linear_combination (-2 : ℂ) * Complex.I_sq

/-- The first factor of `X ∈ 𝔤` is `X`. -/
theorem evalFst_toEnveloping (X : Matrix (Fin 2) (Fin 2) ℂ) : evalFst (toEnveloping X) = X := by
  simp [evalFst, toEnveloping, standard, augmentation]

/-- The second factor of `V₊ ∈ 𝔤` is `V̄₊ = V₋` (not `V₊`: `X ↦ X ⊕ X̄`). -/
theorem evalSnd_toEnveloping_vPlus : evalSnd (toEnveloping vPlus) = vMinus := by
  simp [evalSnd, toEnveloping, augmentation, standard]
  ext i j; fin_cases i <;> fin_cases j <;> simp [vPlus, vMinus]

/-- `D₁` acts on `ρ₁ ⊗ 1` by the Casimir eigenvalue `3/2`, `D₂` by `0`. -/
theorem evalFst_casimir :
    evalFst (Algebra.TensorProduct.includeLeft (S := ℂ) Real.GLTwo.casimir) = (3 / 2 : ℂ) • 1 ∧
      evalSnd (Algebra.TensorProduct.includeLeft (S := ℂ) Real.GLTwo.casimir) = 0 := by
  refine ⟨?_, by simp [evalSnd, augmentation_casimir]⟩
  simp [evalFst, standard, augmentation, Real.GLTwo.casimir]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- `J₂ = 1 ⊗ J` acts on `1 ⊗ ρ₁` by `1`, `J₁` by `0`. -/
theorem evalSnd_j : evalSnd (Algebra.TensorProduct.includeRight (ι ℂ 1)) = 1 ∧
    evalSnd (Algebra.TensorProduct.includeLeft (S := ℂ) (ι ℂ 1)) = 0 := by
  constructor <;> simp [evalSnd, standard, augmentation]

theorem specialUnitaryToGL_diagI :
    ((specialUnitaryToGL diagI : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.I, 0; 0, -Complex.I] := rfl

/-- `ρ₁(diag(i, -i)) e₁ = i e₁`. -/
theorem specialUnitaryStdRep_diagI :
    specialUnitaryStdRep diagI (Pi.single 0 1) = ![Complex.I, 0] := by
  ext i; fin_cases i <;>
    simp [specialUnitaryStdRep, diagI, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- `ρ_n(-1) = (-1)^n`: the central character of the degree-`(n + 1)` representation. -/
theorem specialUnitaryRep_neg_one (n : ℕ) : specialUnitaryRep n negOne = (-1 : ℂ) ^ n • 1 :=
  symmetricPower_of_eq_smul (fun v => by simp [specialUnitaryStdRep, negOne]) n

/-- `ρ₀` of `SU(2)` is trivial. -/
theorem specialUnitaryRep_zero (u : specialUnitaryGroup (Fin 2) ℂ) : specialUnitaryRep 0 u = 1 :=
  symmetricPower_zero_apply _ u

theorem borelElt_eq_mkOfDetNeZero (a₁ a₂ : ℂˣ) (x : ℂ)
    (h : Matrix.det !![(a₁ : ℂ), x; 0, a₂] ≠ 0) :
    borelElt a₁ a₂ x = GeneralLinearGroup.mkOfDetNeZero !![(a₁ : ℂ), x; 0, a₂] h := rfl

theorem det_borelElt (a₁ a₂ : ℂˣ) (x : ℂ) :
    GeneralLinearGroup.det (borelElt a₁ a₂ x) = a₁ * a₂ := by
  ext; simp [borelElt, GeneralLinearGroup.mkOfDetNeZero, det_fin_two_of]

/-- `det = κ(id, id)`, one-dimensional (`m = n = 0`). -/
theorem isKappaRep_det : IsKappaRep (MonoidHom.id ℂˣ) (MonoidHom.id ℂˣ) detRep := by
  refine ⟨inferInstance, ?_, fun v φ => ?_, 1, one_ne_zero, fun z₁ z₂ x => ?_⟩
  · exact { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top
                (congrArg Subrepresentation.toSubmodule h : (⊥ : Submodule ℂ ℂ) = ⊤)⟩
            eq_bot_or_eq_top := fun σ => (Ideal.eq_bot_or_top σ.toSubmodule).imp
              (fun h => Subrepresentation.toSubmodule_injective h)
              (fun h => Subrepresentation.toSubmodule_injective h) }
  · have hc : Continuous fun g : GL (Fin 2) ℂ => ((GeneralLinearGroup.det g : ℂˣ) : ℂ) := by
      simp only [GeneralLinearGroup.val_det_apply]
      exact Units.continuous_val.matrix_det
    exact (LinearMap.continuous_of_finiteDimensional φ).comp (hc.mul continuous_const)
  · simp [detRep, det_borelElt]

/-- The standard representation is not `κ(1, id)` (its highest weight is `(id, 1)`). -/
theorem glStdRep_not_isKappaRep : ¬ IsKappaRep 1 (MonoidHom.id ℂˣ) glStdRep := by
  rintro ⟨-, -, -, v, hv, h⟩
  have h1 := congrFun (h (Units.mk0 2 two_ne_zero) 1 0) 0
  have h2 := congrFun (h 1 1 1) 0
  simp [glStdRep, borelElt, GeneralLinearGroup.mkOfDetNeZero, Matrix.toLinAlgEquiv'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
  refine hv (funext fun i => ?_)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]; linear_combination h1
  · simpa using h2

/-- `1 ∉ H₁`: `G_C` is not compact. -/
theorem const_one_not_mem_hOne : (fun _ : GL (Fin 2) ℂ => (1 : ℂ)) ∉ hOne := by
  rintro ⟨-, hc, -⟩
  have hu : IsCompact (Set.univ : Set (GL (Fin 2) ℂ)) := by
    simpa [HasCompactSupport, tsupport, Function.support_const] using hc
  obtain ⟨C, hC⟩ := hu.exists_bound_of_continuousOn
    ((Units.continuous_val.matrix_elem 0 0).continuousOn (s := Set.univ))
  have hC' := hC (borelElt (Units.mk0 ((|C| + 1 : ℝ) : ℂ) (by
    exact_mod_cast (by positivity : (|C| + 1 : ℝ) ≠ 0))) 1 0) trivial
  simp [borelElt, GeneralLinearGroup.mkOfDetNeZero] at hC'
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hC'
  linarith [le_abs_self C]

/-- Constants (matrix coefficients of the trivial representation) lie in `H₂`. -/
theorem span_const_one_le_hTwo :
    Submodule.span ℂ {fun _ : unitaryGroup (Fin 2) ℂ => (1 : ℂ)} ≤ hTwo :=
  Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span
    ⟨ℂ, inferInstance, inferInstance, 1, 1, LinearMap.id, inferInstance,
      fun w' φ' => by simpa using continuous_const, by ext; simp⟩))

/-- Every element of `H₂` is continuous. -/
theorem continuous_of_mem_hTwo {ξ : unitaryGroup (Fin 2) ℂ → ℂ} (hξ : ξ ∈ hTwo) :
    Continuous ξ := by
  induction hξ using Submodule.span_induction with
  | mem x hx => obtain ⟨W, _, _, σ, w, φ, _, hc, rfl⟩ := hx; exact hc w φ
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

theorem mem_heckeAlgebra_const :
    ((0 : GL (Fin 2) ℂ → ℂ), fun _ : unitaryGroup (Fin 2) ℂ => (1 : ℂ)) ∈ heckeAlgebra :=
  ⟨zero_mem _, span_const_one_le_hTwo (Submodule.subset_span rfl)⟩

/-- `(k · f)(g) = f(gk)`: for `f = g ↦ g₂₂`, `g = [[1, 1], [0, 1]]`, `k = diag(i, -i)`, `-i`. -/
theorem rightRegular_diagI :
    rightRegular diagI (fun g => (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) (borelElt 1 1 1) =
      -Complex.I := by
  simp [rightRegular, specialUnitaryToGL, diagI, borelElt, GeneralLinearGroup.mkOfDetNeZero,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- `1 ∉ B(1, 1)`: the modulus `|a₁/a₂|_ℂ^{1/2}` is not trivial. -/
theorem const_one_not_mem_principalSeries :
    (fun _ : GL (Fin 2) ℂ => (1 : ℂ)) ∉ principalSeries 1 1 := by
  rintro ⟨-, h, -⟩
  have := h (Units.mk0 2 two_ne_zero) 1 0 1
  norm_num at this

/-- The centre acts on `B(μ₁, μ₂)` by `μ₁μ₂`. -/
theorem principalSeries_center {μ₁ μ₂ : ℂˣ →* ℂˣ} {f : GL (Fin 2) ℂ → ℂ}
    (hf : f ∈ principalSeries μ₁ μ₂) (z : ℂˣ) (g : GL (Fin 2) ℂ) :
    f (borelElt z z 0 * g) = μ₁ z * μ₂ z * f g := by
  rw [hf.2.1]; simp

/-- On `B(μ₁, μ₂, ρ_n)`, `-1 ∈ SU(2)` acts by `(-1)^n`. -/
theorem kTypeSubspace_neg_one {μ₁ μ₂ : ℂˣ →* ℂˣ} {n : ℕ} {f : GL (Fin 2) ℂ → ℂ}
    (hf : f ∈ kTypeSubspace μ₁ μ₂ n) : rightRegular negOne f = (-1 : ℂ) ^ n • f := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 (Submodule.mem_inf.1 hf).2
  have hS (y : (specialUnitaryRep n).asModule) :
      MonoidAlgebra.of ℂ _ negOne • y = (-1 : ℂ) ^ n • y :=
    (specialUnitaryRep n).asModuleEquiv.injective (by
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
        specialUnitaryRep_neg_one, map_smul]
      rfl)
  have key : MonoidAlgebra.of ℂ _ negOne • x = (-1 : ℂ) ^ n • x := by
    rw [Submodule.restrictScalars_mem, isotypicComponent, sSup_eq_iSup'] at hx
    refine Submodule.iSup_induction _ (motive := fun x =>
      MonoidAlgebra.of ℂ _ negOne • x = (-1 : ℂ) ^ n • x) hx (fun m x hx => ?_) (by simp)
      (fun x y hx hy => by rw [smul_add, hx, hy, smul_add])
    obtain ⟨e⟩ := m.2
    have h := e.injective (show e (MonoidAlgebra.of ℂ _ negOne • ⟨x, hx⟩) =
        e ((-1 : ℂ) ^ n • ⟨x, hx⟩) by
      rw [map_smul, hS]; exact (e.toLinearMap.map_smul_of_tower _ _).symm)
    exact congrArg Subtype.val h
  show rightRegular negOne (rightRegular.asModuleEquiv x) = _
  rw [← rightRegular.asModuleEquiv.apply_symm_apply (rightRegular negOne _),
    Representation.asModuleEquiv_symm_map_rho, LinearEquiv.symm_apply_apply, key, map_smul]
  rfl

/-- `B(1, 1, ρ₁) = 0`: `-1` acts by `-1` on `ρ₁` but trivially on `B(1, 1)`. -/
theorem kTypeSubspace_one_one_one : kTypeSubspace 1 1 1 = ⊥ := by
  refine eq_bot_iff.2 fun f hf => funext fun g => ?_
  have h1 := (Submodule.mem_inf.1 hf).1.2.1 (-1) (-1) 0 g
  have h2 := congrFun (kTypeSubspace_neg_one hf) g
  have e : borelElt (-1) (-1) 0 * g = g * specialUnitaryToGL negOne := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [borelElt, GeneralLinearGroup.mkOfDetNeZero, specialUnitaryToGL, negOne,
        Matrix.mul_apply, Fin.sum_univ_two]
  change f (g * specialUnitaryToGL negOne) = _ at h2
  rw [e] at h1
  simp at h1 h2
  simp only [Pi.zero_apply]
  linear_combination (h1.symm.trans h2) / 2

/-- Against `d^×t = δ_{t₀}`, `θ(μ₁, μ₂, Φ) = Φ(t₀, t₀⁻¹) μ₁(t₀) μ₂(t₀)⁻¹`. -/
theorem pairing_dirac (t₀ : ℂˣ) (μ₁ μ₂ : ℂˣ →* ℂˣ) (Φ : 𝓢(ℂ × ℂ, ℂ)) :
    pairing (Measure.dirac t₀) μ₁ μ₂ Φ =
      Φ ((t₀ : ℂ), ((t₀⁻¹ : ℂˣ) : ℂ)) * μ₁ t₀ * ((μ₂ t₀)⁻¹ : ℂˣ) := by
  simp only [pairing, integral_dirac]

/-- `W_Φ(diag(a₁, a₂)) = μ₁(a₁a₂) |a₁a₂| θ(μ₁, μ₂, r(diag(a₁, a₂))Φ)`. -/
theorem whittakerFunction_borel (dt : Measure ℂˣ)
    (r : Representation ℂ (GL (Fin 2) ℂ) 𝓢(ℂ × ℂ, ℂ)) (μ₁ μ₂ : ℂˣ →* ℂˣ) (Φ : 𝓢(ℂ × ℂ, ℂ))
    (a₁ a₂ : ℂˣ) : whittakerFunction dt r μ₁ μ₂ Φ (borelElt a₁ a₂ 0) =
      μ₁ (a₁ * a₂) * (‖(a₁ * a₂ : ℂ)‖ : ℂ) * pairing dt μ₁ μ₂ (r (borelElt a₁ a₂ 0) Φ) := by
  simp only [whittakerFunction, det_borelElt, Units.val_mul]

/-- `W_Φ ∈ W(μ₁, μ₂, ψ)` for `SU(2)`-finite `Φ`. -/
theorem span_whittakerFunction_le (dt : Measure ℂˣ)
    (r : Representation ℂ (GL (Fin 2) ℂ) 𝓢(ℂ × ℂ, ℂ)) (μ₁ μ₂ : ℂˣ →* ℂˣ) (Φ : 𝓢(ℂ × ℂ, ℂ))
    (S : Submodule ℂ 𝓢(ℂ × ℂ, ℂ)) [FiniteDimensional ℂ S]
    (hS : ∀ k, r (specialUnitaryToGL k) Φ ∈ S) :
    Submodule.span ℂ {whittakerFunction dt r μ₁ μ₂ Φ} ≤ whittakerSpace dt r μ₁ μ₂ :=
  Submodule.span_le.2 (Set.singleton_subset_iff.2
    (Submodule.subset_span ⟨Φ, ⟨S, inferInstance, hS⟩, rfl⟩))

/-- `X ↦ X ⊕ X̄` preserves brackets: `𝔤` is a real Lie subalgebra of `A`. -/
theorem toEnveloping_lie (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    toEnveloping ⁅X, Y⁆ = ⁅toEnveloping X, toEnveloping Y⁆ := by
  have hc : ⁅X, Y⁆.map (starRingEnd ℂ) = ⁅X.map (starRingEnd ℂ), Y.map (starRingEnd ℂ)⁆ := by
    simp only [Ring.lie_def]
    exact ((starRingEnd ℂ).mapMatrix (m := Fin 2)).map_sub _ _ |>.trans (by
      rw [map_mul, map_mul]; rfl)
  show ι ℂ ⁅X, Y⁆ ⊗ₜ 1 + 1 ⊗ₜ ι ℂ (⁅X, Y⁆.map (starRingEnd ℂ)) = ⁅ι ℂ X ⊗ₜ 1 + 1 ⊗ₜ ι ℂ _,
    ι ℂ Y ⊗ₜ 1 + 1 ⊗ₜ ι ℂ _⁆
  rw [hc, LieHom.map_lie, LieHom.map_lie]
  simp only [Ring.lie_def, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- `du` is Mathlib's Haar measure normalised on `K₀ = U(2)`, of total mass `1`. -/
theorem unitaryHaar_univ : unitaryHaar Set.univ = 1 ∧ ∀ K₀ : TopologicalSpace.PositiveCompacts
    (unitaryGroup (Fin 2) ℂ), (K₀ : Set (unitaryGroup (Fin 2) ℂ)) = Set.univ →
      unitaryHaar = Measure.haarMeasure K₀ := by
  refine ⟨Measure.haarMeasure_self, fun K₀ hK => ?_⟩
  unfold unitaryHaar
  congr 1
  ext1; exact hK.symm

/-- `du` is finite. -/
instance : IsFiniteMeasure unitaryHaar := ⟨by rw [unitaryHaar_univ.1]; exact ENNReal.one_lt_top⟩

/-- `∫_{U(2)} c du = c`. -/
theorem integral_const_unitaryHaar (c : ℂ) : ∫ _ : unitaryGroup (Fin 2) ℂ, c ∂unitaryHaar = c := by
  simp [integral_const, Measure.real, unitaryHaar_univ.1]

/-- `ξ ∗ f = 2` for `ξ = 2`, `f = 1` (tests the weight `ξ` and `vol(U(2)) = 1`). -/
theorem unitaryConvLeft_const (g : GL (Fin 2) ℂ) :
    unitaryConvLeft (fun _ => 2) (fun _ => 1) g = 2 := by
  simp only [unitaryConvLeft, mul_one, integral_const_unitaryHaar]

/-- `f ∗ ξ = 2` for `f = 1`, `ξ = 2`. -/
theorem unitaryConvRight_const (g : GL (Fin 2) ℂ) :
    unitaryConvRight (fun _ => 1) (fun _ => 2) g = 2 := by
  simp only [unitaryConvRight, one_mul, integral_const_unitaryHaar]

section
variable [MeasurableSpace (GL (Fin 2) ℂ)]
/-- `du ∗ du = du`: the `ξ`-part of `heckeMul μ (0, 1) (0, 1)` is `1` (the normalisation of
`du`). -/
theorem heckeMul_zero_one (μ : Measure (GL (Fin 2) ℂ)) :
    (heckeMul μ (0, 1) (0, 1)).2 = 1 := by
  funext u
  simp only [heckeMul, heckeConvolution, mconvolution, Pi.one_apply, ContinuousLinearMap.mul_apply',
    mul_one, integral_const_unitaryHaar]
end

/-- `1 ∈ 𝔤` acts on `g ↦ |det g|` by `2` at `g = 1`: `|det(e^t)| = e^{2t}` (tests the sign of
`t`). -/
theorem rightLie_one_absDet : rightLie 1 absDet 1 = 2 := by
  have h (t : ℝ) : absDet (1 * (Matrix.isUnit_exp (t • (1 : Matrix (Fin 2) (Fin 2) ℂ))).unit) =
      ((Real.exp t * Real.exp t : ℝ) : ℂ) := by
    simp only [absDet, one_mul, GeneralLinearGroup.val_det_apply, IsUnit.unit_spec, exp_smul_one,
      det_fin_two, diagonal_apply_eq, diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide),
      diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero, norm_mul,
      Complex.norm_exp_ofReal]
  have hd : HasDerivAt (fun t : ℝ => ((Real.exp t * Real.exp t : ℝ) : ℂ)) 2 0 := by
    have := ((Real.hasDerivAt_exp 0).mul (Real.hasDerivAt_exp 0)).ofReal_comp
    simpa [Real.exp_zero] using this.congr_deriv (by norm_num)
  simp only [rightLie, h]
  exact hd.deriv

/-- `g ↦ |det g|` lies in `B(1, |·|²)`: `|a₁a₂| = |a₂|²·|a₁/a₂|`. -/
theorem absDet_mem_principalSeries : absDet ∈ principalSeries 1 normSqChar := by
  refine ⟨?_, fun a₁ a₂ x g => ?_, Submodule.span ℂ {absDet}, inferInstance, fun k => ?_⟩
  · have hc : Continuous fun g : GL (Fin 2) ℂ => ((GeneralLinearGroup.det g : ℂˣ) : ℂ) := by
      simp only [GeneralLinearGroup.val_det_apply]
      exact Units.continuous_val.matrix_det
    exact Complex.continuous_ofReal.comp (continuous_norm.comp hc)
  · have h2 : ‖(a₂ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 a₂.ne_zero
    simp only [absDet, map_mul, det_borelElt, Units.val_mul, norm_mul, MonoidHom.one_apply,
      Units.val_one, one_mul, normSqChar, Units.coe_map, MonoidHom.coe_comp, Function.comp_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Complex.ofRealHom_eq_coe,
      Units.val_div_eq_div_val, norm_div]
    push_cast
    field_simp
    erw [Complex.normSq_eq_norm_sq]
    push_cast
    ring
  · refine Submodule.subset_span (funext fun g => ?_)
    simp only [rightRegular, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.funLeft_apply, absDet,
      map_mul, Units.val_mul, norm_mul]
    have : ‖((GeneralLinearGroup.det (specialUnitaryToGL k) : ℂˣ) : ℂ)‖ = 1 := by
      rw [GeneralLinearGroup.val_det_apply]
      change ‖(k.1 : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1
      rw [(mem_specialUnitaryGroup_iff.1 k.2).2, norm_one]
    rw [this, mul_one]

/-- `|det(gk)| = |det g|` for `k ∈ SU(2)`. -/
theorem rightRegular_absDet (k : specialUnitaryGroup (Fin 2) ℂ) :
    rightRegular k absDet = absDet := by
  funext g
  simp only [rightRegular, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.funLeft_apply, absDet,
    map_mul, Units.val_mul, norm_mul]
  have : ‖((GeneralLinearGroup.det (specialUnitaryToGL k) : ℂˣ) : ℂ)‖ = 1 := by
    rw [GeneralLinearGroup.val_det_apply]
    change ‖(k.1 : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1
    rw [(mem_specialUnitaryGroup_iff.1 k.2).2, norm_one]
  rw [this, mul_one]

/-- `|det| ∈ B(1, |·|², ρ₀)`: `v ↦ ℓ(v)|det|` embeds `ρ₀` in the right-regular module, so `|det|`
lies in the `ρ₀`-isotypic component (a `⊥`-valued `kTypeSubspace` fails this). -/
theorem absDet_mem_kTypeSubspace : absDet ∈ kTypeSubspace 1 normSqChar 0 := by
  refine Submodule.mem_inf.2 ⟨absDet_mem_principalSeries, ?_⟩
  let T : (specialUnitaryRep 0).IntertwiningMap rightRegular :=
    { toLinearMap := symZeroFunctional.smulRight absDet
      isIntertwining' := fun k => by
        ext v
        simp only [LinearMap.comp_apply, specialUnitaryRep, symmetricPower_zero_apply,
          Module.End.one_apply, LinearMap.smulRight_apply, map_smul, rightRegular_absDet] }
  let F := Representation.IntertwiningMap.equivLinearMapAsModule (ρ := specialUnitaryRep 0)
    (σ := rightRegular) T
  have h1 : absDet 1 = 1 := by simp [absDet]
  have hF : Function.Injective F := fun v w h => symZeroFunctional_injective (by
    have := congrFun (show symZeroFunctional v • absDet = symZeroFunctional w • absDet from h) 1
    simpa [h1] using this)
  have hm : LinearMap.range F ≤
      isotypicComponent _ rightRegular.asModule (specialUnitaryRep 0).asModule :=
    le_sSup ⟨(LinearEquiv.ofInjective F hF).symm⟩
  refine Submodule.mem_map.2 ⟨F (SymmetricPower.tprod ℂ Fin.elim0), hm ⟨_, rfl⟩, ?_⟩
  show symZeroFunctional _ • absDet = absDet
  rw [symZeroFunctional_tprod, one_smul]

/-- The scalar action through the augmentation is not `ρ(1, |·|²)` of `A`: `1 ∈ 𝔤` must act on
`|det|` by `rightLie 1`, which is `2` at `1`. -/
theorem not_isPrincipalSeriesEnveloping_scalar :
    ¬ IsPrincipalSeriesEnveloping
      ((Algebra.ofId ℂ (Module.End ℂ (principalSeries 1 normSqChar))).comp augmentation₂) := by
  intro h
  have h1 := congrFun (h 1 ⟨absDet, absDet_mem_principalSeries⟩) 1
  rw [rightLie_one_absDet] at h1
  have h0 : augmentation₂ (toEnveloping 1) = 0 := by
    simp [augmentation₂, toEnveloping, augmentation]
  simp [h0] at h1

/-- `|det(gu)| = |det g|` for `u ∈ U(2)`. -/
theorem absDet_mul_unitary (g : GL (Fin 2) ℂ) (u : unitaryGroup (Fin 2) ℂ) :
    absDet (g * Unitary.toUnits u) = absDet g := by
  simp only [absDet, map_mul, Units.val_mul, norm_mul, GeneralLinearGroup.val_det_apply]
  rw [show ((Unitary.toUnits u : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = u from rfl,
    norm_det_unitary, mul_one]

/-- The zero action is not `ρ(1, |·|²)` of `H_C`: `du = (0, 1)` fixes `|det|`. -/
theorem not_isPrincipalSeriesHecke_zero [MeasurableSpace (GL (Fin 2) ℂ)]
    [BorelSpace (GL (Fin 2) ℂ)] {μ : Measure (GL (Fin 2) ℂ)} [μ.IsHaarMeasure] :
    ¬ IsPrincipalSeriesHecke (μ := μ)
      (0 : heckeAlgebra →ₗ[ℂ] Module.End ℂ (principalSeries 1 normSqChar)) := by
  intro h
  have h1 := h ⟨_, mem_heckeAlgebra_const⟩ ⟨absDet, absDet_mem_principalSeries⟩ 1
  simp only [mul_zero, Pi.zero_apply, integral_zero, zero_add, mul_one, absDet_mul_unitary,
    integral_const_unitaryHaar] at h1
  simp [absDet] at h1

/-- `U(2)` is compact. -/
instance compactSpace_unitaryGroup : CompactSpace (unitaryGroup (Fin 2) ℂ) := by
  have hc : IsClosed (unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
    (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have hb : IsCompact (Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1 :
      Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  exact isCompact_iff_compactSpace.1 (hb.of_isClosed_subset hc fun A hA i _ j _ =>
    mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary hA i j))

/-- The inclusion `U(2) → G_C` is continuous. -/
theorem continuous_toUnits :
    Continuous fun u : unitaryGroup (Fin 2) ℂ => (Unitary.toUnits u : GL (Fin 2) ℂ) :=
  Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩

/-- Every element of `H₁` is continuous. -/
theorem continuous_of_mem_hOne {f : GL (Fin 2) ℂ → ℂ} (hf : f ∈ hOne) : Continuous f := by
  obtain ⟨⟨F, hF, hf⟩, -⟩ := hf
  have hc : Continuous fun g : GL (Fin 2) ℂ =>
      ((g : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → Fin 2 → ℂ) := Units.continuous_val
  rw [show f = F ∘ fun g : GL (Fin 2) ℂ =>
    ((g : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → Fin 2 → ℂ) from funext hf]
  exact hF.continuousOn.comp_continuous hc fun g => (GeneralLinearGroup.det g).ne_zero

/-- `H₁` is stable under left translation by `U(2)`. -/
theorem hOne_translate {a : GL (Fin 2) ℂ → ℂ} (ha : a ∈ hOne) (u : unitaryGroup (Fin 2) ℂ) :
    (fun g => a (Unitary.toUnits u * g)) ∈ hOne := by
  obtain ⟨⟨F, hF, hf⟩, hc, W, hW₀, hW⟩ := ha
  refine ⟨⟨F ∘ fun A i j => (u.1 * Matrix.of A) i j,
    hF.comp (ContDiff.contDiffOn ?_) fun A (hA : Matrix.det _ ≠ 0) => ?_, fun g => hf _⟩,
    hc.comp_homeomorph (Homeomorph.mulLeft _), W, hW₀, fun u₁ u₂ => ?_⟩
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    fun_prop
  · change Matrix.det (u.1 * Matrix.of A) ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [norm_det_unitary]; exact one_ne_zero)) hA
  · simpa only [map_mul, mul_assoc] using hW (u * u₁) u₂

/-- The left translates of `ξ ∈ H₂` lie in a finite-dimensional subspace of `H₂`. -/
theorem hTwo_translate {ξ : unitaryGroup (Fin 2) ℂ → ℂ} (hξ : ξ ∈ hTwo) :
    ∃ W ≤ hTwo, FiniteDimensional ℂ W ∧ ∀ u, (fun v => ξ (u * v)) ∈ W := by
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨V, _, _, σ, w, φ, hV, hc, rfl⟩ := hx
    refine ⟨LinearMap.range (LinearMap.pi fun v => Module.Dual.eval ℂ V (σ v w)), ?_,
      inferInstance, fun u => ⟨φ.comp (σ u), ?_⟩⟩
    · rintro _ ⟨φ', rfl⟩
      exact Submodule.subset_span ⟨V, _, _, σ, w, φ', hV, hc, rfl⟩
    · ext v
      simp only [LinearMap.pi_apply, Module.Dual.eval_apply, LinearMap.comp_apply, map_mul,
        Module.End.mul_apply]
  | zero => exact ⟨⊥, bot_le, inferInstance, fun _ => zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨W, h, _, hW⟩ := hx
    obtain ⟨W', h', _, hW'⟩ := hy
    exact ⟨W ⊔ W', sup_le h h', inferInstance, fun u => Submodule.add_mem_sup (hW u) (hW' u)⟩
  | smul c x _ hx =>
    obtain ⟨W, h, h₀, hW⟩ := hx
    exact ⟨W, h, h₀, fun u => W.smul_mem c (hW u)⟩

section Action

variable [MeasurableSpace (GL (Fin 2) ℂ)] [BorelSpace (GL (Fin 2) ℂ)]
  (μ : Measure (GL (Fin 2) ℂ)) [μ.IsHaarMeasure] {μ₁ μ₂ : ℂˣ →* ℂˣ}

instance isHaarMeasure_unitaryHaar : unitaryHaar.IsHaarMeasure := by
  unfold unitaryHaar; infer_instance

theorem integrable_hOne {f a : GL (Fin 2) ℂ → ℂ} (hf : Continuous f) (ha : a ∈ hOne)
    (g : GL (Fin 2) ℂ) : Integrable (fun h => f (g * h) * a h) μ :=
  ((hf.comp (continuous_const.mul continuous_id)).mul
    (continuous_of_mem_hOne ha)).integrable_of_hasCompactSupport ha.2.1.mul_left

omit [MeasurableSpace (GL (Fin 2) ℂ)] [BorelSpace (GL (Fin 2) ℂ)] in
theorem integrable_hTwo {f : GL (Fin 2) ℂ → ℂ} {ξ : unitaryGroup (Fin 2) ℂ → ℂ}
    (hf : Continuous f) (hξ : ξ ∈ hTwo) (g : GL (Fin 2) ℂ) :
    Integrable (fun u => f (g * Unitary.toUnits u) * ξ u) unitaryHaar :=
  ((hf.comp (continuous_const.mul continuous_toUnits)).mul
    (continuous_of_mem_hTwo hξ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- `(f dg + ξ du, φ) ↦ (g ↦ ∫ φ(gh) f(h) dh + ∫ φ(gu) ξ(u) du)`, bilinear. -/
def heckeAction : heckeAlgebra →ₗ[ℂ] principalSeries μ₁ μ₂ →ₗ[ℂ] (GL (Fin 2) ℂ → ℂ) :=
  LinearMap.mk₂ ℂ (fun a f g => (∫ h, f.1 (g * h) * a.1.1 h ∂μ) +
      ∫ u, f.1 (g * Unitary.toUnits u) * a.1.2 u ∂unitaryHaar)
    (fun a b f => funext fun g => by
      change (∫ h, f.1 (g * h) * (a.1.1 h + b.1.1 h) ∂μ) +
        (∫ u, f.1 (g * Unitary.toUnits u) * (a.1.2 u + b.1.2 u) ∂unitaryHaar) = _ + _ + (_ + _)
      simp only [mul_add]
      rw [integral_add (integrable_hOne μ f.2.1 a.2.1 g) (integrable_hOne μ f.2.1 b.2.1 g),
        integral_add (integrable_hTwo f.2.1 a.2.2 g) (integrable_hTwo f.2.1 b.2.2 g)]
      ring)
    (fun c a f => funext fun g => by
      change (∫ h, f.1 (g * h) * (c * a.1.1 h) ∂μ) +
        (∫ u, f.1 (g * Unitary.toUnits u) * (c * a.1.2 u) ∂unitaryHaar) = c * (_ + _)
      simp only [mul_left_comm _ c]
      rw [integral_const_mul, integral_const_mul, mul_add])
    (fun a f f' => funext fun g => by
      change (∫ h, (f.1 (g * h) + f'.1 (g * h)) * a.1.1 h ∂μ) +
        (∫ u, (f.1 (g * Unitary.toUnits u) + f'.1 (g * Unitary.toUnits u)) * a.1.2 u ∂unitaryHaar) =
          _ + _ + (_ + _)
      simp only [add_mul]
      rw [integral_add (integrable_hOne μ f.2.1 a.2.1 g) (integrable_hOne μ f'.2.1 a.2.1 g),
        integral_add (integrable_hTwo f.2.1 a.2.2 g) (integrable_hTwo f'.2.1 a.2.2 g)]
      ring)
    (fun c a f => funext fun g => by
      change (∫ h, (c * f.1 (g * h)) * a.1.1 h ∂μ) +
        (∫ u, (c * f.1 (g * Unitary.toUnits u)) * a.1.2 u ∂unitaryHaar) = c * (_ + _)
      simp only [mul_assoc c]
      rw [integral_const_mul, integral_const_mul, mul_add])

/-- `B(μ₁, μ₂)` is stable under `H_C`. -/
theorem heckeAction_mem (a : heckeAlgebra) (f : principalSeries μ₁ μ₂) :
    heckeAction μ a f ∈ principalSeries μ₁ μ₂ := by
  obtain ⟨⟨a₁, a₂⟩, h₁, h₂⟩ := a
  refine ⟨?_, fun b₁ b₂ x g => ?_, ?_⟩
  · refine Continuous.add ?_ ?_
    · rw [← continuousOn_univ]
      refine continuousOn_integral_of_compact_support h₁.2.1.isCompact ?_ fun g h _ hh => ?_
      · exact ((f.2.1.comp continuous_mul).mul
          ((continuous_of_mem_hOne h₁).comp continuous_snd)).continuousOn
      · rw [image_eq_zero_of_notMem_tsupport hh, mul_zero]
    · rw [← continuousOn_univ]
      refine continuousOn_integral_of_compact_support isCompact_univ ?_
        fun g h _ hh => absurd (Set.mem_univ h) hh
      exact ((f.2.1.comp (continuous_fst.mul (continuous_toUnits.comp continuous_snd))).mul
        ((continuous_of_mem_hTwo h₂).comp continuous_snd)).continuousOn
  · change (∫ h, f.1 (_ * g * h) * a₁ h ∂μ) +
      (∫ u, f.1 (_ * g * Unitary.toUnits u) * a₂ u ∂unitaryHaar) = _ * (_ + _)
    simp only [mul_assoc (borelElt b₁ b₂ x), f.2.2.1 b₁ b₂ x]
    rw [mul_add, ← integral_const_mul, ← integral_const_mul]
    simp only [mul_assoc]
  · obtain ⟨W₁, _, hW₁'⟩ := h₁.2.2
    obtain ⟨W₂, hW₂, _, hW₂'⟩ := hTwo_translate h₂
    let P : Submodule ℂ heckeAlgebra := (W₁.prod W₂).comap heckeAlgebra.subtype
    have : FiniteDimensional ℂ (W₁.prod W₂) :=
      Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 ‹_›).prod (Module.Finite.iff_fg.1 ‹_›))
    have : FiniteDimensional ℂ P := Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_injective _
      heckeAlgebra.injective_subtype (Module.Finite.iff_fg.1
        (Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ _))))
    refine ⟨P.map ((heckeAction μ).flip f), inferInstance, fun k => ?_⟩
    let u : unitaryGroup (Fin 2) ℂ := ⟨k.1, (mem_specialUnitaryGroup_iff.1 k.2).1⟩
    refine ⟨⟨(fun h => a₁ (Unitary.toUnits u⁻¹ * h), fun v => a₂ (u⁻¹ * v)),
      hOne_translate h₁ u⁻¹, hW₂ (hW₂' u⁻¹)⟩, ⟨?_, hW₂' u⁻¹⟩, funext fun g => ?_⟩
    · change (fun h => a₁ (Unitary.toUnits u⁻¹ * h)) ∈ W₁
      simpa only [map_one, mul_one] using hW₁' u⁻¹ 1
    · change (∫ h, f.1 (g * h) * a₁ (Unitary.toUnits u⁻¹ * h) ∂μ) +
        (∫ v, f.1 (g * Unitary.toUnits v) * a₂ (u⁻¹ * v) ∂unitaryHaar) =
        (∫ h, f.1 (g * Unitary.toUnits u * h) * a₁ h ∂μ) +
          ∫ v, f.1 (g * Unitary.toUnits u * Unitary.toUnits v) * a₂ v ∂unitaryHaar
      rw [← integral_mul_left_eq_self _ (Unitary.toUnits u : GL (Fin 2) ℂ),
        ← integral_mul_left_eq_self _ u]
      simp only [mul_assoc, map_inv, map_mul, inv_mul_cancel_left]

/-- `ρ(μ₁, μ₂)` exists, and it is the only action with the property that defines it. -/
theorem existsUnique_isPrincipalSeriesHecke :
    ∃! ρ : heckeAlgebra →ₗ[ℂ] Module.End ℂ (principalSeries μ₁ μ₂),
      IsPrincipalSeriesHecke (μ := μ) ρ := by
  refine ⟨{ toFun := fun a => (heckeAction μ a).codRestrict _ (heckeAction_mem μ a)
            map_add' := fun a b => LinearMap.ext fun f => Subtype.ext (by
              simp only [map_add]; rfl)
            map_smul' := fun c a => LinearMap.ext fun f => Subtype.ext (by
              simp only [map_smul]; rfl) }, fun a f g => rfl, fun ρ hρ => ?_⟩
  exact LinearMap.ext fun a => LinearMap.ext fun f => Subtype.ext (funext fun g => hρ a f g)

end Action

/-- For `d^×t` inversion-invariant, `θ(μ₁, μ₂, Φ) = θ(μ₂, μ₁, Φ ∘ swap)`: `t ↦ t⁻¹` swaps the two
slots `(t, t⁻¹)` and `μ₁ ↔ μ₂⁻¹`. -/
theorem pairing_inv (dt : Measure ℂˣ) [dt.IsInvInvariant] (μ₁ μ₂ : ℂˣ →* ℂˣ) (Φ Ψ : 𝓢(ℂ × ℂ, ℂ))
    (hΨ : ∀ x y, Ψ (x, y) = Φ (y, x)) : pairing dt μ₁ μ₂ Φ = pairing dt μ₂ μ₁ Ψ := by
  rw [pairing, ← integral_inv_eq_self _ dt, pairing]
  congr 1; funext t
  rw [hΨ, inv_inv, map_inv, map_inv, inv_inv]
  push_cast
  ring

/-- Against the zero measure, `θ = 0`. -/
theorem pairing_zero (μ₁ μ₂ : ℂˣ →* ℂˣ) (Φ : 𝓢(ℂ × ℂ, ℂ)) : pairing 0 μ₁ μ₂ Φ = 0 :=
  integral_zero_measure _

/-- Against the zero measure, `W(μ₁, μ₂, ψ) = 0`. -/
theorem whittakerSpace_zero (r : Representation ℂ (GL (Fin 2) ℂ) 𝓢(ℂ × ℂ, ℂ)) (μ₁ μ₂ : ℂˣ →* ℂˣ) :
    whittakerSpace 0 r μ₁ μ₂ = ⊥ := by
  refine Submodule.span_eq_bot.2 fun W ⟨Φ, _, hW⟩ => hW ▸ funext fun g => ?_
  simp only [whittakerFunction, pairing_zero, mul_zero, Pi.zero_apply]

/-- `W(μ₁, μ₂, ψ) ≠ 0` for `r = 1`, `d^×t = δ_1`: `W_Φ(1) = Φ(1, 1)` for the bump `Φ = bumpΦ`
(a `⊥`-valued definition fails this). -/
theorem whittakerSpace_ne_bot (μ₁ μ₂ : ℂˣ →* ℂˣ) :
    whittakerSpace (Measure.dirac 1) 1 μ₁ μ₂ ≠ ⊥ := by
  intro h
  have hmem : whittakerFunction (Measure.dirac 1) 1 μ₁ μ₂ bumpΦ ∈
      whittakerSpace (Measure.dirac 1) 1 μ₁ μ₂ :=
    Submodule.subset_span ⟨bumpΦ, ⟨Submodule.span ℂ {bumpΦ}, inferInstance,
      fun _ => Submodule.subset_span rfl⟩, rfl⟩
  rw [h, Submodule.mem_bot] at hmem
  have h1 := congrFun hmem 1
  simp only [whittakerFunction, map_one, Units.val_one, norm_one, Complex.ofReal_one, mul_one,
    Module.End.one_apply, pairing_dirac, inv_one, bumpΦ_one, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- For `r = 1`, `d^×t = δ_1`: `W_Φ(diag(2, 1)) = μ₁(2)·2·Φ(1, 1)` (`|det g|_ℂ^{1/2} = |det g|`). -/
theorem whittakerFunction_diag_two (μ₁ μ₂ : ℂˣ →* ℂˣ) (Φ : 𝓢(ℂ × ℂ, ℂ)) :
    whittakerFunction (Measure.dirac 1) 1 μ₁ μ₂ Φ (borelElt (Units.mk0 2 two_ne_zero) 1 0) =
      μ₁ (Units.mk0 2 two_ne_zero) * 2 * Φ (1, 1) := by
  simp only [whittakerFunction, det_borelElt, mul_one, pairing_dirac, map_one, Units.val_one,
    inv_one, Units.val_mk0]
  norm_num

end Complex.GLTwo
