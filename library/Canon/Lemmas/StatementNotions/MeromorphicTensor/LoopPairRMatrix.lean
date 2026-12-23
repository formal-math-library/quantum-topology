/-
The commutative R-matrix of two modules over the quantum loop algebra exists.
-/
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopStep
import Canon.Lemmas.StatementNotions.MeromorphicTensor.QDifference

/-!
# The commutative R-matrix of two loop modules

Off the unit circle any two finite-dimensional modules of type `1` over the quantum loop algebra
have a commutative R-matrix: the formal R-matrix is the expansion at `0` of a meromorphic function.

## Main results

* `StatementNotions.MeromorphicTensor.exists_isCommutativeRMatrix`
-/

noncomputable section

open Filter Topology Finset
open scoped TensorProduct Matrix.Norms.Operator

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.QuantumAffine

/-- Linear maps on the members of a direct decomposition have a common extension. -/
theorem exists_linearMap_of_iSupIndep {ι V N : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup N] [Module ℂ N] {p : ι → Submodule ℂ V} (hind : iSupIndep p)
    (htop : ⨆ i, p i = ⊤) (f : ∀ i, p i →ₗ[ℂ] N) :
    ∃ D : V →ₗ[ℂ] N, ∀ i (v : p i), D v = f i v := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap p) h
  refine ⟨DirectSum.toModule ℂ ι N f ∘ₗ e.symm.toLinearMap, fun i v => ?_⟩
  have : e.symm v = DirectSum.lof ℂ ι (fun i => p i) i v :=
    (LinearEquiv.symm_apply_eq e).2 (DirectSum.coeLinearMap_lof p i v).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, this, DirectSum.toModule_lof]

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- Off the unit circle no `q_i` is a root of unity. -/
theorem not_isOfFinOrder_qPow (hq : ‖(q : ℂ)‖ ≠ 1) (i : I) : ¬IsOfFinOrder (qPow C q i) := by
  intro h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) h1
  simp only [qPow, Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one, ← pow_mul] at h2
  exact hq ((pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (Nat.mul_pos (C.d_pos i) hn).ne').1 h2)

/-- An operator on the tensor product of two modules with given scalars on the pairs of weight
spaces. -/
theorem exists_weightOperator (hq : ‖(q : ℂ)‖ ≠ 1) (hV : IsTypeOne C q V) (hW : IsTypeOne C q W)
    (s : (I → ℤ) → (I → ℤ) → ℂ) :
    ∃ Q : Module.End ℂ (V ⊗[ℂ] W), ∀ (μ ν : I → ℤ), ∀ v ∈ weightSpace C q V μ,
      ∀ w ∈ weightSpace C q W ν, Q (v ⊗ₜ w) = s μ ν • (v ⊗ₜ w) := by
  have hi := not_isOfFinOrder_qPow (C := C) hq
  have h := fun μ => exists_linearMap_of_iSupIndep (iSupIndep_weightSpace (V := W) hi) hW.2
    fun ν => s μ ν • (weightSpace C q W ν).subtype
  choose T hT using h
  obtain ⟨D, hD⟩ := exists_linearMap_of_iSupIndep (iSupIndep_weightSpace (V := V) hi) hV.2
    fun μ => ((TensorProduct.mk ℂ V W).compl₂ (T μ)).domRestrict (weightSpace C q V μ)
  refine ⟨TensorProduct.lift D, fun μ ν v hv w hw => ?_⟩
  have h1 := hD μ ⟨v, hv⟩
  have h2 := hT μ ν ⟨w, hw⟩
  simp only at h1 h2
  rw [TensorProduct.lift.tmul, h1]
  simp [h2]

variable [Fintype I] [DecidableEq I] {ħ : ℂ} {l : ℕ} {c : I → I → LaurentPolynomial ℤ}

/-- **Two finite-dimensional modules of type `1` have a commutative R-matrix.** -/
theorem exists_isCommutativeRMatrix [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hqħ : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (hq : ‖(q : ℂ)‖ ≠ 1)
    (hV : IsTypeOne C q V) (hW : IsTypeOne C q W) (hc : C.IsTCartanInverse l c) :
    ∃ R : ℂ → Module.End ℂ (V ⊗[ℂ] W), IsCommutativeRMatrix C q ħ l c R := by
  set b := Module.finBasis ℂ (V ⊗[ℂ] W)
  set θ := LinearMap.toMatrixAlgEquiv b
  set L := logRMatrixCoeff C q V W l c
  set κ : ℂ := (q : ℂ) ^ (2 * l) with hκdef
  have hκ0 : κ ≠ 0 := pow_ne_zero _ q.ne_zero
  have hκ : ‖κ‖ ≠ 1 := fun h => hq ((pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (Nat.mul_pos two_pos hc.1).ne').1 (by rwa [hκdef, norm_pow] at h))
  have hN : ∃ g : Polynomial ℂ, g ≠ 0 ∧ LinearRecurrence.IsGeneratingPoly g fun n =>
      expCoeff (fun m => (κ ^ m - 1) • θ (L m)) (n + 1) := by
    obtain ⟨g, hg, hgen⟩ := exists_isGeneratingPoly_expCoeff_step hV.1 hW.1 hq l c
    refine ⟨g, hg, GTL.isGeneratingPoly_iff.2 fun p => ?_⟩
    have h := congrArg θ.toLinearMap (GTL.isGeneratingPoly_iff.1 hgen p)
    rw [map_zero, GTL.map_evalSeq, logStepCoeff_eq hq hc.1] at h
    refine Eq.trans (congrArg (fun a => GTL.evalSeq a (p * g)) (funext fun n => ?_)) h
    exact ((map_expCoeff θ.toAlgHom _ _).trans (by simp [L, κ])).symm
  obtain ⟨F, hF, hF0⟩ := exists_meromorphic_expCoeff_of_commute
    (fun m n => (commute_logRMatrixCoeff hV.1 hW.1 m n).map θ) hκ0 hκ hN
  obtain ⟨Q, hQ⟩ := exists_weightOperator hq hV hW fun μ ν =>
    Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν)
  set R : ℂ → Module.End ℂ (V ⊗[ℂ] W) := fun ζ => θ.symm (F ζ) * Q
  have hmero : ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) t, MeromorphicOn (fun ζ => φ (R ζ t)) Set.univ := by
    intro φ t x _
    obtain ⟨n, hn⟩ := hF x
    set Λ := (φ ∘ₗ LinearMap.applyₗ (Q t)) ∘ₗ θ.symm.toLinearMap
    refine ⟨n, (((LinearMap.toContinuousLinearMap Λ).analyticAt _).comp hn).congr
      (.of_forall fun z => ?_)⟩
    change Λ ((z - x) ^ n • F z) = _
    rw [map_smul]
    rfl
  have hexp : ∀ (μ ν : I → ℤ), ∀ v ∈ weightSpace C q V μ, ∀ w ∈ weightSpace C q W ν,
      ∀ φ : Module.Dual ℂ (V ⊗[ℂ] W), ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum
        (fun n : ℕ => Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) *
          φ (expCoeff L n (v ⊗ₜ w)) * ζ ^ n) (φ (R ζ (v ⊗ₜ w))) := by
    intro μ ν v hv w hw φ
    set Λ := (φ ∘ₗ LinearMap.applyₗ (Q (v ⊗ₜ w))) ∘ₗ θ.symm.toLinearMap with hΛ
    filter_upwards [hF0] with ζ hζ
    refine (hζ.map Λ Λ.continuous_of_finiteDimensional).congr_fun fun n => ?_
    have h1 : θ.symm (expCoeff (fun m => θ (L m)) n) = expCoeff L n :=
      (map_expCoeff θ.symm.toAlgHom _ _).trans (by simp)
    rw [Function.comp_apply, map_smul, hΛ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, h1,
      LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, hQ μ ν v hv w hw, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  exact ⟨R, hqħ, hq, ⟨inferInstance, inferInstance⟩, ⟨hV, hW⟩, hc, hmero,
    eventually_eq_step_of_expansion hV hW hq hc.1 hmero hexp, fun μ ν v hv w hw φ => by
      simpa [formalRMatrixCoeff] using hexp μ ν v hv w hw φ⟩

end StatementNotions.MeromorphicTensor
