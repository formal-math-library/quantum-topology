import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Kirillov
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

open MeasureTheory ValuativeRel Matrix

namespace IsNonarchimedeanLocalField.GLTwo.Sanity

section Field

variable (F : Type*) [Field F]

/-- `(a x; 0 1) ∈ B_F`.
Catalogue: nt-def-borel-subgroup-of-gl-2. -/
theorem mirabolicMk_mem (a : Fˣ) (x : F) : mirabolicMk F a x ∈ mirabolic F := by
  show Pi.single 1 1 ᵥ* ((mirabolicMk F a x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
    Pi.single 1 1
  ext i; fin_cases i <;> simp [mirabolicMk, vecMul, dotProduct, Fin.sum_univ_two]

/-- The scalar `diag(2, 2)` of `GL(2, ℚ)` is not in `B_ℚ` (so `B_F` is not the Borel subgroup).
Catalogue: nt-def-borel-subgroup-of-gl-2. -/
theorem scalar_two_not_mem_mirabolic :
    GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℚ) two_ne_zero) ∉ mirabolic ℚ := by
  intro h
  have h1 := congrFun h 1
  simp [vecMul, dotProduct, Fin.sum_univ_two] at h1

/-- The Weyl element is not in `B_F`.
Catalogue: nt-def-borel-subgroup-of-gl-2. -/
theorem weylElement_not_mem_mirabolic : weylElement F ∉ mirabolic F := by
  intro h
  have h1 := congrFun h 1
  simp [weylElement, vecMul, dotProduct, Fin.sum_univ_two] at h1

/-- `ξ_ψ((a x; 0 1))φ(α) = ψ(αx) φ(αa)`.
Catalogue: nt-con-the-representation-of-the-borel-subgroup-bf-on-x-valued-func. -/
theorem kirillovRep_mirabolicMk (ψ : AddChar F ℂ) {X : Type*} [AddCommGroup X] [Module ℂ X]
    (a : Fˣ) (x : F) (φ : Fˣ → X) (α : Fˣ) :
    kirillovRep F ψ X ⟨mirabolicMk F a x, mirabolicMk_mem F a x⟩ φ α =
      ψ ((α : F) * x) • φ (α * a) := by
  have hd : GeneralLinearGroup.det (mirabolicMk F a x) = a :=
    Units.ext (by simp [mirabolicMk, Matrix.det_fin_two_of])
  show ψ ((α : F) * ((mirabolicMk F a x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) •
      φ (α * GeneralLinearGroup.det (mirabolicMk F a x)) = _
  rw [hd]
  simp [mirabolicMk]

/-- For `ψ ≠ 1`, `ξ_ψ` is not trivial on the unipotent elements `(1 x; 0 1)`.
Catalogue: nt-con-the-representation-of-the-borel-subgroup-bf-on-x-valued-func. -/
theorem kirillovRep_ne_one (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    ∃ x : F, kirillovRep F ψ ℂ ⟨mirabolicMk F 1 x, mirabolicMk_mem F 1 x⟩ ≠ 1 := by
  obtain ⟨y, hy⟩ : ∃ y, ψ y ≠ 1 := by
    by_contra h
    exact hψ (DFunLike.ext _ _ fun y => by
      rw [AddChar.one_apply]
      exact not_not.mp fun hy => h ⟨y, hy⟩)
  refine ⟨y, fun h => hy ?_⟩
  have := congrFun (LinearMap.congr_fun h (fun _ => (1 : ℂ))) 1
  rw [kirillovRep_mirabolicMk] at this
  simpa using this

/-- `w² = -1`.
Catalogue: nt-not-weyl-element-of-gl-2. -/
theorem weylElement_mul_self :
    weylElement F * weylElement F = GeneralLinearGroup.scalar (Fin 2) (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylElement, Matrix.mul_apply, Fin.sum_univ_two]

/-- `det w = 1`.
Catalogue: nt-not-weyl-element-of-gl-2. -/
theorem det_weylElement : GeneralLinearGroup.det (weylElement F) = 1 :=
  Units.ext (by simp [weylElement, Matrix.det_fin_two_of])

/-- `w e₁ = -e₂` (so `w = (0 1; -1 0)`, not its inverse `-w`).
Catalogue: nt-not-weyl-element-of-gl-2. -/
theorem weylElement_mulVec_single :
    ((weylElement F : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ Pi.single 0 1 =
      -Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [weylElement, mulVec, dotProduct, Fin.sum_univ_two]

variable [TopologicalSpace F] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The central quasi-character of `g ↦ χ(det g)` (on any `V`) is `χ²`.
Catalogue: nt-def-central-character-2. -/
theorem isCentralQuasiCharacter_twist_trivial (χ : Fˣ →* ℂˣ)
    (hχ : Continuous fun a : Fˣ => (χ a : ℂ)) :
    IsCentralQuasiCharacter F (twist χ (Representation.trivial ℂ (GL (Fin 2) F) V)) (χ ^ 2) := by
  refine ⟨(hχ.pow 2).congr fun a => by simp [pow_two], fun a => ?_⟩
  refine LinearMap.ext fun v => ?_
  simp [twist_apply, pow_two]

/-- `ω₀` of `g ↦ χ(det g)` on a nonzero space is `χ²` (the chosen character is the right one).
Catalogue: nt-def-central-character-2. -/
theorem centralQuasiCharacter_twist_trivial [Nontrivial V] (χ : Fˣ →* ℂˣ)
    (hχ : Continuous fun a : Fˣ => (χ a : ℂ)) :
    centralQuasiCharacter F (twist χ (Representation.trivial ℂ (GL (Fin 2) F) V)) = χ ^ 2 := by
  have hex : ∃ ω, IsCentralQuasiCharacter F
      (twist χ (Representation.trivial ℂ (GL (Fin 2) F) V)) ω :=
    ⟨_, isCentralQuasiCharacter_twist_trivial F χ hχ⟩
  rw [centralQuasiCharacter, dif_pos hex]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine MonoidHom.ext fun a => Units.ext ?_
  have h := LinearMap.congr_fun ((hex.choose_spec.2 a).symm.trans
    ((isCentralQuasiCharacter_twist_trivial F χ hχ).2 a)) v
  simp only [LinearMap.smul_apply, Module.End.one_apply] at h
  have h' : ((hex.choose a : ℂ) - ((χ ^ 2) a : ℂ)) • v = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hv)

/-- Bridge to `Representation.IsCentralCharacter` (the character `ω'` of the centre `Z_G`): if `ω'`
composed with the scalar embedding `F^× → Z(GL(2, F))`, `a ↦ diag(a, a)`, is `ω`, then `ω` is a
central quasi-character of `π` iff `ω'` is a central character of `π`.
Catalogue: nt-def-central-character-2. -/
theorem isCentralQuasiCharacter_iff_isCentralCharacter (π : Representation ℂ (GL (Fin 2) F) V)
    (ω : Fˣ →* ℂˣ) (ω' : Subgroup.center (GL (Fin 2) F) →* ℂˣ)
    (hω : ∀ a : Fˣ, ω' ⟨GeneralLinearGroup.scalar (Fin 2) a, by
      rw [GeneralLinearGroup.center_eq_range_scalar]; exact ⟨a, rfl⟩⟩ = ω a) :
    IsCentralQuasiCharacter F π ω ↔ Representation.IsCentralCharacter π ω' := by
  have hsc : ∀ z : Subgroup.center (GL (Fin 2) F),
      ∃ a : Fˣ, GeneralLinearGroup.scalar (Fin 2) a = z := fun z => by
    have h : (z : GL (Fin 2) F) ∈ (GeneralLinearGroup.scalar (Fin 2)).range := by
      rw [← GeneralLinearGroup.center_eq_range_scalar]; exact z.2
    exact h
  let g : Subgroup.center (GL (Fin 2) F) → Fˣ := fun z => (hsc z).choose
  have hg : ∀ z, GeneralLinearGroup.scalar (Fin 2) (g z) = z := fun z => (hsc z).choose_spec
  have hω' : ∀ z, ω' z = ω (g z) := fun z => by
    rw [← hω]
    exact congrArg ω' (Subtype.ext (hg z).symm)
  have hscal : Continuous fun a : Fˣ => GeneralLinearGroup.scalar (Fin 2) a := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Function.comp_apply, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply]
      split_ifs
      · exact Units.continuous_val
      · exact continuous_const
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [← map_inv, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply]
      split_ifs
      · exact Units.continuous_coe_inv
      · exact continuous_const
  have hgc : Continuous g := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · have : (fun z => ((g z : Fˣ) : F)) = fun z : Subgroup.center (GL (Fin 2) F) =>
          ((z : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 := by
        funext z
        rw [← hg z]
        simp [GeneralLinearGroup.coe_scalar]
      simp only [Function.comp_def]
      rw [this]
      exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 0
    · have : (fun z => (((g z)⁻¹ : Fˣ) : F)) = fun z : Subgroup.center (GL (Fin 2) F) =>
          (((z : GL (Fin 2) F)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 := by
        funext z
        rw [← hg z, ← map_inv, GeneralLinearGroup.coe_scalar]
        simp
      rw [this]
      exact (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_elem 0 0
  constructor
  · rintro ⟨hc, hπ⟩
    refine ⟨?_, fun z => ?_⟩
    · simp only [hω']
      exact hc.comp hgc
    · rw [hω', ← hπ, hg]
  · rintro ⟨hc, hπ⟩
    refine ⟨?_, fun a => ?_⟩
    · simp only [← hω]
      exact hc.comp (hscal.subtype_mk _)
    · rw [← hω]
      exact hπ ⟨_, _⟩

end Field

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {X : Type*} [AddCommGroup X] [Module ℂ X]

omit [IsNonarchimedeanLocalField F] in
/-- A finite-dimensional representation has no Kirillov model.
Catalogue: nt-def-kirillov-model. -/
theorem isEmpty_kirillovModel_of_finiteDimensional [FiniteDimensional ℂ V] (ψ : AddChar F ℂ)
    (ρ : Representation ℂ (GL (Fin 2) F) V) : IsEmpty (KirillovModel F ψ ρ) :=
  ⟨fun M => M.not_finiteDimensional inferInstance⟩

omit [IsNonarchimedeanLocalField F] in
/-- The space of a Kirillov model is stable under `ξ_ψ(b)`, `b ∈ B_F`.
Catalogue: nt-def-kirillov-model. -/
theorem KirillovModel.kirillovRep_mem {ψ : AddChar F ℂ} {ρ : Representation ℂ (GL (Fin 2) F) V}
    (M : KirillovModel F ψ ρ) (b : mirabolic F) (φ : M.space) :
    kirillovRep F ψ ℂ b φ ∈ M.space := by
  rw [← M.rep_mirabolic b φ]
  exact (M.rep b φ).2

omit [IsNonarchimedeanLocalField F] in
/-- The space of a Kirillov model is not zero.
Catalogue: nt-def-kirillov-model. -/
theorem KirillovModel.space_ne_bot {ψ : AddChar F ℂ} {ρ : Representation ℂ (GL (Fin 2) F) V}
    (M : KirillovModel F ψ ρ) : M.space ≠ ⊥ := by
  intro h
  apply M.not_finiteDimensional
  have : FiniteDimensional ℂ M.space := by rw [h]; infer_instance
  exact M.equiv.toLinearEquiv.symm.finiteDimensional

omit [IsNonarchimedeanLocalField F] in
/-- On an infinite-dimensional `V` the trivial representation has no Kirillov model: it is
reducible (every line is invariant).
Catalogue: nt-def-kirillov-model. -/
theorem isEmpty_kirillovModel_trivial (hV : ¬ FiniteDimensional ℂ V) (ψ : AddChar F ℂ) :
    IsEmpty (KirillovModel F ψ (Representation.trivial ℂ (GL (Fin 2) F) V)) := by
  refine ⟨fun M => hV ?_⟩
  have hirr := M.isIrreducibleAdmissible.2
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton V := ⟨fun a b => (h a).trans (h b).symm⟩
    exact hV inferInstance
  let S : Subrepresentation (Representation.trivial ℂ (GL (Fin 2) F) V) :=
    ⟨ℂ ∙ v, fun g w hw => by simpa using hw⟩
  rcases hirr.eq_bot_or_eq_top S with h | h
  · have hvS : v ∈ S.toSubmodule := Submodule.mem_span_singleton_self v
    rw [congrArg Subrepresentation.toSubmodule h] at hvS
    exact absurd ((Submodule.mem_bot ℂ).mp hvS) hv
  · have htop : (ℂ ∙ v) = ⊤ := congrArg Subrepresentation.toSubmodule h
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ V) := htop ▸ inferInstance
    exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `U_F → F^×` is the inclusion `𝒪_F ⊆ F` on units.
Catalogue: nt-def-the-indicator-function-on-f-attached-to-a-character-of-the-u. -/
theorem unitsEmbedding_val (ε : 𝒪[F]ˣ) : ((unitsEmbedding F ε : Fˣ) : F) = ((ε : 𝒪[F]) : F) :=
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `φ_μ(ε) = μ(ε)` on `U_F`.
Catalogue: nt-def-the-indicator-function-on-f-attached-to-a-character-of-the-u. -/
theorem unitIndicator_unitsEmbedding (μ : 𝒪[F]ˣ →* ℂˣ) (ε : 𝒪[F]ˣ) :
    unitIndicator F μ (unitsEmbedding F ε) = μ ε :=
  (Units.map_injective (f := (𝒪[F]).subtype.toMonoidHom) Subtype.val_injective).extend_apply _ _ ε

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `φ_μ` vanishes off `U_F`.
Catalogue: nt-def-the-indicator-function-on-f-attached-to-a-character-of-the-u. -/
theorem unitIndicator_of_not_mem (μ : 𝒪[F]ˣ →* ℂˣ) (α : Fˣ)
    (hα : α ∉ Set.range (unitsEmbedding F)) : unitIndicator F μ α = 0 :=
  Function.extend_apply' _ _ _ hα

section Units

variable [T1Space F] [MeasurableSpace 𝒪[F]ˣ] [BorelSpace 𝒪[F]ˣ]

/-- `dε` is a Haar measure of total mass `1`.
Catalogue: nt-con-mellin-transform-local-formal. -/
theorem unitsHaar_spec : (unitsHaar F).IsHaarMeasure ∧ unitsHaar F Set.univ = 1 := by
  have hex : ∃ m : Measure 𝒪[F]ˣ, m.IsHaarMeasure ∧ m Set.univ = 1 :=
    ⟨Measure.haarMeasure ⊤, inferInstance, by
      simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts 𝒪[F]ˣ))⟩
  rw [unitsHaar, dif_pos hex]
  exact hex.choose_spec

omit [IsNonarchimedeanLocalField F] [T1Space F] in
/-- `∫_{U_F} 1_S(ε) u dε = vol(S) u`.
Catalogue: nt-con-mellin-transform-local-formal. -/
theorem unitsIntegral_indicator (S : Set 𝒪[F]ˣ) (u : X) :
    unitsIntegral F (S.indicator fun _ => u) = ((unitsHaar F S).toReal : ℂ) • u := by
  rw [unitsIntegral, finsum_eq_single _ u]
  · by_cases hu : u = 0
    · simp [hu]
    have hpre : (S.indicator fun _ => u) ⁻¹' {u} = S := by
      ext ε
      by_cases hε : ε ∈ S <;> simp [hε, Ne.symm hu]
    rw [hpre]
  · intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have : (S.indicator fun _ => u) ⁻¹' {x} = ∅ := by
      ext ε
      by_cases hε : ε ∈ S <;> simp [hε, Ne.symm hx, Ne.symm hx0]
    simp [this]

/-- `∫_{U_F} u dε = u`.
Catalogue: nt-con-mellin-transform-local-formal. -/
theorem unitsIntegral_const (u : X) : unitsIntegral F (fun _ => u) = u := by
  have h := unitsIntegral_indicator F Set.univ u
  rw [Set.indicator_univ, (unitsHaar_spec F).2] at h
  simpa using h

/-- For `φ = φ_{ν⁻¹} u`, `φ̂_0(ν) = u`.
Catalogue: nt-con-mellin-transform-local-formal. -/
theorem formalMellin_unitIndicator_inv (ϖ : Fˣ) (ν : 𝒪[F]ˣ →* ℂˣ) (u : X) :
    formalMellin F ϖ (fun α => unitIndicator F ν⁻¹ α • u) ν 0 = u := by
  have hf : (fun ε : 𝒪[F]ˣ => (ν ε : ℂ) •
      (unitIndicator F ν⁻¹ (unitsEmbedding F ε * ϖ ^ (0 : ℤ)) • u)) = fun _ => u := by
    funext ε
    rw [zpow_zero, mul_one, unitIndicator_unitsEmbedding, smul_smul]
    simp
  rw [formalMellin, hf, unitsIntegral_const]

omit [IsNonarchimedeanLocalField F] [T1Space F] in
/-- `φ̂_n(ν)` is `φ̂_0(ν)` of `α ↦ φ(αϖ^n)` (exponent convention `φ(εϖ^n)`).
Catalogue: nt-con-mellin-transform-local-formal. -/
theorem formalMellin_eq_zero_shift (ϖ : Fˣ) (φ : Fˣ → X) (ν : 𝒪[F]ˣ →* ℂˣ) (n : ℤ) :
    formalMellin F ϖ φ ν n = formalMellin F ϖ (fun α => φ (α * ϖ ^ n)) ν 0 := by
  simp only [formalMellin, zpow_zero, mul_one]

/-- `η(1, 0) = vol(U_F) = 1`.
Catalogue: nt-def-gauss-sum. -/
theorem gaussSum_one_zero (ψ : AddChar F ℂ) : gaussSum F ψ 1 0 = 1 := by
  have : IsProbabilityMeasure (unitsHaar F) := ⟨(unitsHaar_spec F).2⟩
  simp [gaussSum]

/-- `η(μ, 0) = 0` for `μ ≠ 1`.
Catalogue: nt-def-gauss-sum. -/
theorem gaussSum_zero_of_ne_one (ψ : AddChar F ℂ) (μ : 𝒪[F]ˣ →* ℂˣ) (hμ : μ ≠ 1) :
    gaussSum F ψ μ 0 = 0 := by
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀, μ ε₀ ≠ 1 := by
    by_contra h
    exact hμ (MonoidHom.ext fun ε => by
      rw [MonoidHom.one_apply]
      exact not_not.mp fun hε => h ⟨ε, hε⟩)
  have := (unitsHaar_spec F).1
  have hI : gaussSum F ψ μ 0 = ∫ ε, (μ ε : ℂ) ∂unitsHaar F := by simp [gaussSum]
  have key := integral_mul_left_eq_self (μ := unitsHaar F) (fun ε => (μ ε : ℂ)) ε₀
  simp only [map_mul, Units.val_mul] at key
  rw [integral_const_mul] at key
  have h1 : (μ ε₀ : ℂ) ≠ 1 := fun h => hε₀ (Units.ext h)
  have h2 : ((μ ε₀ : ℂ) - 1) * ∫ ε, (μ ε : ℂ) ∂unitsHaar F = 0 := by
    rw [sub_mul, key, one_mul, sub_self]
  rw [hI]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1)

/-- `η(μ, δx) = μ(δ)⁻¹ η(μ, x)` for `δ ∈ U_F`.
Catalogue: nt-def-gauss-sum. -/
theorem gaussSum_units_mul (ψ : AddChar F ℂ) (μ : 𝒪[F]ˣ →* ℂˣ) (δ : 𝒪[F]ˣ) (x : F) :
    gaussSum F ψ μ (((δ : 𝒪[F]) : F) * x) = (((μ δ)⁻¹ : ℂˣ) : ℂ) * gaussSum F ψ μ x := by
  have := (unitsHaar_spec F).1
  have hδ : (((δ⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * ((δ : 𝒪[F]) : F) = 1 := by
    simp only [← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one]
  rw [gaussSum, gaussSum, ← integral_mul_left_eq_self _ δ⁻¹, ← integral_const_mul]
  congr 1
  funext ε
  have harg : ((((δ⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * (ε : 𝒪[F]) : 𝒪[F]) : F) * (((δ : 𝒪[F]) : F) * x) =
      ((ε : 𝒪[F]) : F) * x := by
    rw [MulMemClass.coe_mul]
    linear_combination (((ε : 𝒪[F]) : F) * x) * hδ
  simp only [Units.val_mul, harg, map_mul, map_inv]
  ring

/-- For `π = χ ∘ det` on all functions `F^× → ℂ` and `ν = χ⁻¹|U_F`, `C_0(ν)u = u`.
Catalogue: nt-con-the-operators-cn-and-the-formal-series-c-t-intertwining-w-wi. -/
theorem weylMellinOperator_twist_trivial (χ : Fˣ →* ℂˣ) (hχ : Continuous fun a : Fˣ => (χ a : ℂ))
    (ϖ : Fˣ) (u : ℂ) :
    weylMellinOperator F ϖ
      (twist χ (Representation.trivial ℂ (GL (Fin 2) F) (⊤ : Submodule ℂ (Fˣ → ℂ))))
      (χ⁻¹.comp (unitsEmbedding F)) 0 u = u := by
  have : Nontrivial (⊤ : Submodule ℂ (Fˣ → ℂ)) :=
    ⟨⟨0, ⟨fun _ => 1, Submodule.mem_top⟩, fun h => by
      have := congrFun (congrArg Subtype.val h) 1
      simp at this⟩⟩
  have hc := centralQuasiCharacter_twist_trivial F (V := (⊤ : Submodule ℂ (Fˣ → ℂ))) χ hχ
  have hνν : χ⁻¹.comp (unitsEmbedding F) * (χ ^ 2).comp (unitsEmbedding F) =
      (χ⁻¹.comp (unitsEmbedding F))⁻¹ :=
    MonoidHom.ext fun ε => by simp [pow_two]
  simp only [weylMellinOperator, hc, hνν, Submodule.mem_top, ↓reduceDIte, twist_apply,
    det_weylElement, map_one, Units.val_one, one_smul,
    Representation.trivial_apply, Submodule.coe_mk]
  exact formalMellin_unitIndicator_inv F ϖ _ u

/-- `C_n(ν)0 = 0` for every `π` (linearity of `u ↦ C_n(ν)u`, easiest instance).
Catalogue: nt-con-the-operators-cn-and-the-formal-series-c-t-intertwining-w-wi. -/
theorem weylMellinOperator_zero (ϖ : Fˣ) {W : Submodule ℂ (Fˣ → X)}
    (π : Representation ℂ (GL (Fin 2) F) W) (ν : 𝒪[F]ˣ →* ℂˣ) (n : ℤ) :
    weylMellinOperator F ϖ π ν n 0 = 0 := by
  simp only [weylMellinOperator]
  split_ifs with h
  · have h0 : (⟨_, h⟩ : W) = 0 := Subtype.ext (funext fun _ => smul_zero _)
    rw [h0, map_zero, formalMellin]
    simpa using unitsIntegral_const F (0 : X)
  · rfl

end Units

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

omit [IsNonarchimedeanLocalField F] in
/-- `(φχ')^(χ) = φ̂(χ'χ)`.
Catalogue: nt-not-mellin-transform-over-a-local-field. -/
theorem mellin_mul_character (φ : Fˣ → ℂ) (χ χ' : Fˣ →* ℂˣ) :
    mellin F (fun a => φ a * χ' a) χ = mellin F φ (χ' * χ) := by
  simp only [mellin, MonoidHom.mul_apply, Units.val_mul, mul_assoc]

omit [IsNonarchimedeanLocalField F] in
/-- `(φ(b ·))^(χ) = χ(b)⁻¹ φ̂(χ)` (invariance of `d^×a`; multiplication measurable on `F^×`).
Catalogue: nt-not-mellin-transform-over-a-local-field. -/
theorem mellin_comp_mul_left [MeasurableMul Fˣ] (φ : Fˣ → ℂ) (χ : Fˣ →* ℂˣ) (b : Fˣ) :
    mellin F (fun a => φ (b * a)) χ = (((χ b)⁻¹ : ℂˣ) : ℂ) * mellin F φ χ := by
  by_cases h : ∃ m : Measure Fˣ, m.IsHaarMeasure ∧ m (Set.range (unitsEmbedding F)) = 1
  · have : (multiplicativeHaar F).IsHaarMeasure := by
      rw [multiplicativeHaar, dif_pos h]; exact h.choose_spec.1
    rw [mellin, mellin, ← integral_mul_left_eq_self _ b⁻¹, ← integral_const_mul]
    congr 1
    funext a
    simp only [mul_inv_cancel_left, map_mul, map_inv, Units.val_mul]
    ring
  · simp [mellin, multiplicativeHaar, dif_neg h]

omit [MeasurableSpace Fˣ] [BorelSpace Fˣ] in
/-- `U_F` is open in `F^×` (`𝒪_F` is open in `F`).
Catalogue: nt-not-mellin-transform-over-a-local-field. -/
theorem isOpen_range_unitsEmbedding : IsOpen (Set.range (unitsEmbedding F)) := by
  have hO : IsOpen ((𝒪[F] : Subring F) : Set F) := Valuation.isOpen_integer
  have : Set.range (unitsEmbedding F) =
      (fun a : Fˣ => (a : F)) ⁻¹' 𝒪[F] ∩ (fun a : Fˣ => ((a⁻¹ : Fˣ) : F)) ⁻¹' 𝒪[F] := by
    ext a
    constructor
    · rintro ⟨ε, rfl⟩
      exact ⟨(ε : 𝒪[F]).2, ((ε⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨⟨a, h1⟩, ⟨(a⁻¹ : Fˣ), h2⟩, Subtype.ext a.mul_inv, Subtype.ext a.inv_mul⟩, ?_⟩
      exact Units.ext rfl
  rw [this]
  exact (hO.preimage Units.continuous_val).inter (hO.preimage Units.continuous_coe_inv)

variable [T1Space F]

/-- `d^×a` is a Haar measure with `vol(U_F) = 1` (one exists: Mathlib's `haarMeasure` normalised
on the compact open `U_F`).
Catalogue: nt-not-mellin-transform-over-a-local-field. -/
theorem multiplicativeHaar_spec : (multiplicativeHaar F).IsHaarMeasure ∧
    multiplicativeHaar F (Set.range (unitsEmbedding F)) = 1 := by
  have hK : IsCompact (Set.range (unitsEmbedding F)) :=
    isCompact_range (Units.continuous_iff.mpr ⟨continuous_subtype_val.comp Units.continuous_val,
      continuous_subtype_val.comp Units.continuous_coe_inv⟩)
  let K₀ : TopologicalSpace.PositiveCompacts Fˣ :=
    ⟨⟨_, hK⟩, by
      rw [(isOpen_range_unitsEmbedding F).interior_eq]
      exact ⟨1, 1, map_one _⟩⟩
  have hex : ∃ m : Measure Fˣ, m.IsHaarMeasure ∧ m (Set.range (unitsEmbedding F)) = 1 :=
    ⟨Measure.haarMeasure K₀, inferInstance, Measure.haarMeasure_self (K₀ := K₀)⟩
  rw [multiplicativeHaar, dif_pos hex]
  exact hex.choose_spec

/-- `φ̂_1(1) = vol(U_F) = 1` for `φ_1 = 1_{U_F}`.
Catalogue: nt-not-mellin-transform-over-a-local-field. -/
theorem mellin_unitIndicator_one : mellin F (unitIndicator F 1) 1 = 1 := by
  have hφ : (fun a => unitIndicator F 1 a * ((1 : Fˣ →* ℂˣ) a : ℂ)) =
      (Set.range (unitsEmbedding F)).indicator fun _ => (1 : ℂ) := by
    funext a
    by_cases ha : a ∈ Set.range (unitsEmbedding F)
    · obtain ⟨ε, rfl⟩ := ha
      rw [Set.indicator_of_mem (Set.mem_range_self ε), unitIndicator_unitsEmbedding]
      simp
    · rw [Set.indicator_of_notMem ha, unitIndicator_of_not_mem F 1 a ha, zero_mul]
  rw [mellin, hφ, integral_indicator (isOpen_range_unitsEmbedding F).measurableSet,
    setIntegral_const, Measure.real, (multiplicativeHaar_spec F).2]
  simp

end IsNonarchimedeanLocalField.GLTwo.Sanity
