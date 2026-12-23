/-
Traces of intertwiners of a weight module of a quantum group through its singular weight vectors.
-/
import Canon.Lemmas.QuantumInvariant.WeightModuleSemisimple
import Canon.Lemmas.QuantumGroup.HighestWeight.EndomorphismTrace
import Canon.Lemmas.QHolonomic.SimpleLie.QuantumDim

/-!
# Traces of intertwiners through singular weight vectors

Let `ρ` be a matrix module of the quantum group of a Cartan datum of finite type that is the sum
of its weight spaces, at a parameter that is not a root of unity, and `Z` a matrix that commutes
with it.  Write `t μ` for the trace of `Z` on the singular vectors of weight `μ`
(`QuantumGroup.singularTrace`) and `χ_μ` for the Weyl character.  Then

* `QuantumGroup.trace_mul_eq_finsum_singularTrace`: if `H` multiplies the vectors of weight `ν`
  by `y ν`, then `tr (H Z) = ∑ μ, t μ * ∑ ν, χ_μ(ν) y ν`;
* `QuantumGroup.trace_K_mul_eq_finsum_singularTrace` and
  `QuantumGroup.trace_K_neg_twoRho_mul_eq_finsum`: for `H = K_γ` the inner sum is the value of
  the character at `v ^ (γ, ·)`, for `γ = -2ρ` the quantum dimension.
-/

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The singular vectors of weight `μ` of a matrix module, together with zero. -/
noncomputable def singularVectors (μ : I → ℤ) : Submodule K (ι → K) :=
  weightVectors C s ρ μ ⊓
    ⨅ i, LinearMap.ker (Matrix.toLin' (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)))

/-- The trace of a matrix on the singular vectors of weight `μ`, when it preserves them; `0`
otherwise. -/
noncomputable def singularTrace (μ : I → ℤ) (Z : Matrix ι ι K) : K :=
  traceOn (Matrix.toLin' Z) (singularVectors C s ρ μ)

variable {C s ρ}

/-- Membership in `singularVectors`. -/
theorem mem_singularVectors {μ : I → ℤ} {x : ι → K} :
    x ∈ singularVectors C s ρ μ ↔ IsWeightVector C s ρ μ x ∧ IsSingular C s ρ x := by
  rw [singularVectors, Submodule.mem_inf, Submodule.mem_iInf]
  exact and_congr Iff.rfl (forall_congr' fun i => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply])

/-- A matrix that commutes with the action preserves the singular vectors of each weight. -/
theorem mulVec_mem_singularVectors {Z : Matrix ι ι K} (hZ : ∀ u, Commute Z (ρ u)) {μ : I → ℤ}
    {x : ι → K} (hx : x ∈ singularVectors C s ρ μ) :
    Z.mulVec x ∈ singularVectors C s ρ μ := by
  obtain ⟨h1, h2⟩ := mem_singularVectors.1 hx
  refine mem_singularVectors.2 ⟨fun i => ?_, fun i => ?_⟩
  · rw [Matrix.mulVec_mulVec, ← (hZ _).eq, ← Matrix.mulVec_mulVec, h1 i, Matrix.mulVec_smul]
  · rw [Matrix.mulVec_mulVec, ← (hZ _).eq, ← Matrix.mulVec_mulVec, h2 i, Matrix.mulVec_zero]

/-- The trace on the singular vectors is the trace of the restriction, for a matrix that
commutes with the action. -/
theorem singularTrace_eq_trace_restrict {Z : Matrix ι ι K} {μ : I → ℤ}
    (h : ∀ x ∈ singularVectors C s ρ μ, Matrix.toLin' Z x ∈ singularVectors C s ρ μ) :
    singularTrace C s ρ μ Z = LinearMap.trace K _ ((Matrix.toLin' Z).restrict h) := by
  rw [singularTrace, traceOn, dif_pos h]

/-- A module has singular vectors other than zero only at dominant weights. -/
theorem singularVectors_eq_bot_of_not_isDominant
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {μ : I → ℤ} (hμ : ¬ C.IsDominant μ) : singularVectors C s ρ μ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  rw [Submodule.mem_bot]
  by_contra h0
  exact hμ fun i => nonneg_of_isWeightVector_of_isSingular hq hW h0
    (mem_singularVectors.1 hx).1 (mem_singularVectors.1 hx).2 i

omit [Fintype ι] [DecidableEq ι] in
/-- A trace on a zero subspace is zero. -/
theorem traceOn_bot (g : (ι → K) →ₗ[K] (ι → K)) :
    traceOn g (⊥ : Submodule K (ι → K)) = 0 := by
  rw [traceOn]
  split_ifs with h
  · rw [Subsingleton.elim (g.restrict h) 0, map_zero]
  · rfl

/-- The trace on a weight space, as the trace of the product with the weight projection. -/
theorem trace_weightProj_mul_eq_traceOn (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {Z : Matrix ι ι K} {ν : I → ℤ}
    (h : ∀ x ∈ weightVectors C s ρ ν, Matrix.toLin' Z x ∈ weightVectors C s ρ ν) :
    Matrix.trace (weightProj C s ρ ν * Z) =
      traceOn (Matrix.toLin' Z) (weightVectors C s ρ ν) := by
  let P : (ι → K) →ₗ[K] weightVectors C s ρ ν :=
    (Matrix.toLin' (weightProj C s ρ ν)).codRestrict _ fun x => by
      rw [Matrix.toLin'_apply]
      exact weightProj_mulVec_mem ν x
  have hP : (weightVectors C s ρ ν).subtype ∘ₗ P = Matrix.toLin' (weightProj C s ρ ν) :=
    LinearMap.ext fun _ => rfl
  rw [traceOn, dif_pos h, Matrix.trace_mul_comm, ← Matrix.trace_toLin'_eq, Matrix.toLin'_mul,
    ← hP, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  congr 1
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact (Matrix.toLin'_apply _ _).trans (weightProj_mulVec_of_mem hq hW (h x x.2))

/-- The trace of an intertwiner on each weight space through its traces on the singular vectors
of a finite set of dominant weights, outside of which there are no singular vectors. -/
theorem exists_trace_weightProj_mul (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    ∃ S : Finset (I → ℤ), (∀ μ ∈ S, C.IsDominant μ) ∧
      (∀ μ, μ ∉ S → singularVectors C s ρ μ = ⊥) ∧
      ∀ Z : Matrix ι ι K, (∀ u, Commute Z (ρ u)) → ∀ ν,
        Matrix.trace (weightProj C s ρ ν * Z) =
          ∑ μ ∈ S, singularTrace C s ρ μ Z * ((C.weylCharacter μ).coeff ν : K) := by
  classical
  have hfd : FiniteDimensional K (RepModule (columnRep ρ)) :=
    inferInstanceAs (FiniteDimensional K (ι → K))
  have hss := isSemisimpleModule_repModule_columnRep ρ h2 hC hq
  obtain ⟨S, hS, hSbot, htr⟩ := exists_trace_weightSpace_eq_sum hC hq
    (isTypeOne_repModule_columnRep (ρ := ρ) hW)
  have hwt : ∀ ν, (weightSpace (s ^ C.index) (RootDatum.rootLattice C)
      (RepModule (columnRep ρ)) (C.weight ν)).comap (RepModule.of (columnRep ρ)).toLinearMap =
      weightVectors C s ρ ν := fun ν => Submodule.ext fun x => of_mem_weightSpace_iff
  have hhw : ∀ ν, (highestSpace (s ^ C.index) (RootDatum.rootLattice C)
      (RepModule (columnRep ρ)) (C.weight ν)).comap (RepModule.of (columnRep ρ)).toLinearMap =
      singularVectors C s ρ ν := by
    intro ν
    refine Submodule.ext fun x => ?_
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, mem_highestSpace,
      of_mem_weightSpace_iff, mem_singularVectors]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    rw [RepModule.smul_of, columnRep_apply, map_eq_zero_iff _
      (RepModule.of (columnRep ρ)).injective]
  refine ⟨S, hS, fun μ hμ => ?_, fun Z hZ ν => ?_⟩
  · by_cases hd : C.IsDominant μ
    · rw [← hhw, hSbot μ hd hμ, Submodule.comap_bot, LinearEquiv.ker]
    · exact singularVectors_eq_bot_of_not_isDominant hq hW hd
  · let g : RepModule (columnRep ρ) →ₗ[Uq K (s ^ C.index) (RootDatum.rootLattice C)]
        RepModule (columnRep ρ) :=
      { toFun := fun v => RepModule.of (columnRep ρ)
          (Matrix.toLin' Z ((RepModule.of (columnRep ρ)).symm v))
        map_add' := fun a b => by simp only [map_add]
        map_smul' := fun u v => by
          obtain ⟨x, rfl⟩ := (RepModule.of (columnRep ρ)).surjective v
          simp only [RepModule.smul_of, RingHom.id_apply, LinearEquiv.symm_apply_apply,
            columnRep_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, (hZ u).eq] }
    have htrace : ∀ T : Submodule K (RepModule (columnRep ρ)),
        (∀ v ∈ T, g.restrictScalars K v ∈ T) →
        traceOn (g.restrictScalars K) T =
          traceOn (Matrix.toLin' Z) (T.comap (RepModule.of (columnRep ρ)).toLinearMap) := by
      intro T hT
      have hT' : ∀ x ∈ T.comap (RepModule.of (columnRep ρ)).toLinearMap, Matrix.toLin' Z x ∈
          T.comap (RepModule.of (columnRep ρ)).toLinearMap := fun x hx => hT _ hx
      rw [traceOn, traceOn, dif_pos hT', dif_pos hT,
        ← LinearMap.trace_conj' ((g.restrictScalars K).restrict hT)
          ((RepModule.of (columnRep ρ)).ofSubmodule' T).symm]
      rfl
    have hgwt : ∀ c, ∀ v ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
        (RepModule (columnRep ρ)) c, g v ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
          (RepModule (columnRep ρ)) c := fun c v hv => map_mem_weightSpace g hv
    have hghw : ∀ c, ∀ v ∈ highestSpace (s ^ C.index) (RootDatum.rootLattice C)
        (RepModule (columnRep ρ)) c, g v ∈ highestSpace (s ^ C.index) (RootDatum.rootLattice C)
          (RepModule (columnRep ρ)) c := fun c v hv =>
      mem_highestSpace.2 ⟨hgwt c v (mem_highestSpace.1 hv).1, fun i => by
        rw [← map_smul, (mem_highestSpace.1 hv).2 i, map_zero]⟩
    have h := htr g (C.weight ν)
    rw [htrace _ (hgwt _), hwt] at h
    rw [trace_weightProj_mul_eq_traceOn hq hW fun x hx => ?_, h]
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [htrace _ (hghw _), hhw, hC.coeff_weylCharacter hq (hS μ hμ), Int.cast_natCast]
      rfl
    · rw [← hwt] at hx ⊢
      exact hgwt _ _ hx

/-- If `H` multiplies the vectors of weight `ν` by `y ν` and `Z` commutes with the action, the
trace of `H Z` is the sum over `μ` of the trace of `Z` on the singular vectors of weight `μ`
times the value of the character of `μ` at `y`. -/
theorem trace_mul_eq_finsum_singularTrace (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {Z : Matrix ι ι K} (hZ : ∀ u, Commute Z (ρ u)) {H : Matrix ι ι K} {y : (I → ℤ) → K}
    (hH : ∀ ν, ∀ x ∈ weightVectors C s ρ ν, H.mulVec x = y ν • x) :
    Matrix.trace (H * Z) =
      ∑ᶠ μ, singularTrace C s ρ μ Z * (C.weylCharacter μ).coeff.sum fun ν a => (a : K) * y ν := by
  classical
  obtain ⟨S, -, hS, h⟩ := exists_trace_weightProj_mul h2 hC hq hW
  have hfin := finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW
  let T : Finset (I → ℤ) := hfin.toFinset ∪ S.biUnion fun μ => (C.weylCharacter μ).coeff.support
  have hone : (1 : Matrix ι ι K) = ∑ ν ∈ T, weightProj C s ρ ν := by
    rw [← finsum_weightProj hq hW]
    refine finsum_eq_sum_of_support_subset _ fun ν hν => ?_
    exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hν)
  have hHP : ∀ ν, H * weightProj C s ρ ν = y ν • weightProj C s ρ ν := fun ν =>
    matrix_ext_of_mulVec fun x => by
      rw [← Matrix.mulVec_mulVec, hH ν _ (weightProj_mulVec_mem ν x), Matrix.smul_mulVec]
  calc Matrix.trace (H * Z) = ∑ ν ∈ T, y ν * Matrix.trace (weightProj C s ρ ν * Z) := by
        conv_lhs => rw [← mul_one H, hone, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
        exact Finset.sum_congr rfl fun ν _ => by
          rw [hHP, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = ∑ μ ∈ S, singularTrace C s ρ μ Z *
          ∑ ν ∈ T, ((C.weylCharacter μ).coeff ν : K) * y ν := by
        simp only [h Z hZ, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    _ = _ := by
        rw [finsum_eq_sum_of_support_subset _ (s := S)]
        · refine Finset.sum_congr rfl fun μ hμ => ?_
          congr 1
          refine (Finsupp.sum_of_support_subset _ (fun ν hν => ?_) (fun ν (a : ℤ) => (a : K) * y ν)
            fun ν _ => by simp).symm
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨μ, hμ, hν⟩)
        · intro μ hμ
          by_contra hμS
          exact hμ (by simp only; rw [singularTrace, hS μ hμS, traceOn_bot, zero_mul])

/-- The trace of `K_γ Z`, for `Z` commuting with the action: the sum over `μ` of the trace of
`Z` on the singular vectors of weight `μ` times the value of the character at `v ^ (γ, ·)`. -/
theorem trace_K_mul_eq_finsum_singularTrace (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {Z : Matrix ι ι K} (hZ : ∀ u, Commute Z (ρ u)) (γ : I →₀ ℤ) :
    Matrix.trace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) * Z) =
      ∑ᶠ μ, singularTrace C s ρ μ Z * expEval s (C.scaledPairing γ) (C.weylCharacter μ) := by
  rw [trace_mul_eq_finsum_singularTrace h2 hC hq hW hZ
    (H := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ))
    (y := fun ν => (((s ^ C.index) ^ C.form γ ν : Kˣ) : K))
    fun ν x hx => K_mulVec_of_mem_weightVectors hx γ]
  refine finsum_congr fun μ => ?_
  congr 1
  rw [expEval, AddMonoidAlgebra.lift_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [zsmul_eq_mul, ← zpow_mul]
  rfl

/-- The quantum trace of an intertwiner is the sum over `μ` of its trace on the singular vectors
of weight `μ` times the quantum dimension of the simple module of highest weight `μ`. -/
theorem trace_K_neg_twoRho_mul_eq_finsum (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hs : ¬ IsOfFinOrder s) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {Z : Matrix ι ι K} (hZ : ∀ u, Commute Z (ρ u)) :
    Matrix.trace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) * Z) =
      ∑ᶠ μ, singularTrace C s ρ μ Z * weylQuantumDim C s μ := by
  rw [trace_K_mul_eq_finsum_singularTrace h2 hC
    (QuantumInvariant.pow_index_pow_ne_one C s hC hs) hW hZ]
  refine finsum_congr fun μ => ?_
  rw [weylQuantumDim, ← hC.weylAlternant_rho_mul_weylCharacter μ, map_mul,
    inv_mul_cancel_left₀ (expEval_weylAlternant_rho_ne_zero C s hC hs)]

end QuantumGroup
