import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.AddChar
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section

open MeasureTheory ValuativeRel Matrix

namespace IsNonarchimedeanLocalField.GLTwo

section Field

variable (F : Type*) [Field F]

/-- The matrix `(a x; 0 1)` of `B_F`, `a ∈ F^×`, `x ∈ F`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 17).
Catalogue: nt-def-borel-subgroup-of-gl-2. -/
def mirabolicMk (a : Fˣ) (x : F) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : F), x; 0, 1] (by
    simp only [det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, Units.ne_zero,
      not_false_eq_true])

/-- `B_F = {(a x; 0 1) : a ∈ F^×, x ∈ F}`: the `g ∈ GL(2, F)` with bottom row `(0, 1)`, i.e.
`e₂ g = e₂` (the mirabolic subgroup; Jacquet–Langlands call it `B_F`).
See more: jacquet-langlands-gl2, §2, unnumbered (p. 17).
Catalogue: nt-def-borel-subgroup-of-gl-2. -/
def mirabolic : Subgroup (GL (Fin 2) F) where
  carrier := {g | Pi.single 1 1 ᵥ* (g : Matrix (Fin 2) (Fin 2) F) = Pi.single 1 1}
  one_mem' := vecMul_one _
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, ← vecMul_vecMul] at *
    rw [hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hg]
    rw [vecMul_vecMul, Units.mul_inv, vecMul_one]

/-- `ξ_ψ` on functions `φ : F^× → X`: `(ξ_ψ(b)φ)(α) = ψ(αx) φ(αa)` for `b = (a x; 0 1)`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 17).
Catalogue: nt-con-the-representation-of-the-borel-subgroup-bf-on-x-valued-func. -/
def kirillovRep (ψ : AddChar F ℂ) (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Representation ℂ (mirabolic F) (Fˣ → X) where
  toFun b :=
    { toFun := fun φ α => ψ ((α : F) * ((b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) •
        φ (α * GeneralLinearGroup.det (b : GL (Fin 2) F))
      map_add' := fun φ φ' => funext fun α => smul_add _ _ _
      map_smul' := fun c φ => funext fun α => smul_comm _ c _ }
  map_one' := LinearMap.ext fun φ => funext fun α => by
    simp only [OneMemClass.coe_one, Fin.isValue, Units.val_one, ne_eq, zero_ne_one,
      not_false_eq_true, one_apply_ne, mul_zero, AddChar.map_zero_eq_one, map_one, mul_one,
      one_smul, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
  map_mul' b b' := by
    have key : ∀ g ∈ mirabolic F, (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
        (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := fun g hg =>
      ⟨by simpa [vecMul, dotProduct, Fin.sum_univ_two] using congrFun hg 0,
        by simpa [vecMul, dotProduct, Fin.sum_univ_two] using congrFun hg 1⟩
    obtain ⟨h₁, h₂⟩ := key _ b.2
    obtain ⟨-, h₂'⟩ := key _ b'.2
    refine LinearMap.ext fun φ => funext fun α => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, smul_smul,
      ← AddChar.map_add_eq_mul, map_mul, mul_assoc, Subgroup.coe_mul, Units.val_mul]
    congr 2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, h₁, h₂, h₂']
    ring

/-- The Weyl element `w = (0 1; -1 0)` of `GL(2, F)`. Its matrix `!![0, 1; -1, 0]` is the same as
that of `Matrix.GeneralLinearGroup.weylElement` in
`Canon.NumberTheory.Automorphic.EisensteinSeries.GLTwo` (there over any `CommRing`, as an explicit
matrix with its inverse; here over any field, via `GeneralLinearGroup.mkOfDetNeZero`).
See more: jacquet-langlands-gl2, §2, unnumbered (p. 20).
Catalogue: nt-not-weyl-element-of-gl-2. -/
def weylElement : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; -1, 0] (by
    simp only [det_fin_two_of, mul_zero, mul_neg, mul_one, sub_neg_eq_add, zero_add, ne_eq,
      one_ne_zero, not_false_eq_true])

variable [TopologicalSpace F] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `ω₀` is the central quasi-character of `π`: continuous, with `π(diag(a, a)) = ω₀(a) · id`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 20).
Catalogue: nt-def-central-character-2. -/
def IsCentralQuasiCharacter (π : Representation ℂ (GL (Fin 2) F) V) (ω : Fˣ →* ℂˣ) : Prop :=
  Continuous (fun a : Fˣ => (ω a : ℂ)) ∧
    ∀ a : Fˣ, π (GeneralLinearGroup.scalar (Fin 2) a) = (ω a : ℂ) • 1

open Classical in
/-- The central quasi-character `ω₀` of `π` (a chosen one; `1` if there is none).
See more: jacquet-langlands-gl2, §2, unnumbered (p. 20).
Catalogue: nt-def-central-character-2. -/
def centralQuasiCharacter (π : Representation ℂ (GL (Fin 2) F) V) : Fˣ →* ℂˣ :=
  if h : ∃ ω, IsCentralQuasiCharacter F π ω then h.choose else 1

end Field

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- A Kirillov model of `ρ` (irreducible admissible, infinite-dimensional): a space of functions
`F^× → ℂ` with a representation `π` equivalent to `ρ` such that `π(b) = ξ_ψ(b)` on `B_F`.
See more: jacquet-langlands-gl2, p. 30, prose, naming the representation of Theorem 2.13.
Catalogue: nt-def-kirillov-model. -/
structure KirillovModel (ψ : AddChar F ℂ) (ρ : Representation ℂ (GL (Fin 2) F) V) where
  /-- The space `V` of functions on `F^×`. -/
  space : Submodule ℂ (Fˣ → ℂ)
  /-- The representation `π` on it. -/
  rep : Representation ℂ (GL (Fin 2) F) space
  /-- `π` lies in the class of `ρ`. -/
  equiv : ρ.Equiv rep
  /-- `ρ` is irreducible and admissible. -/
  isIrreducibleAdmissible : IsIrreducibleAdmissible F ρ
  /-- `ρ` is infinite-dimensional. -/
  not_finiteDimensional : ¬ FiniteDimensional ℂ V
  /-- `π(b) = ξ_ψ(b)` for `b ∈ B_F`. -/
  rep_mirabolic (b : mirabolic F) (φ : space) :
    (rep (b : GL (Fin 2) F) φ : Fˣ → ℂ) = kirillovRep F ψ ℂ b φ

/-- `U_F = 𝒪_F^× ↪ F^×`.
See more: jacquet-langlands-gl2, p. 60, prose.
Catalogue: nt-def-the-indicator-function-on-f-attached-to-a-character-of-the-u. -/
def unitsEmbedding : 𝒪[F]ˣ →* Fˣ := Units.map (𝒪[F]).subtype.toMonoidHom

/-- `φ_μ`: `μ` on `U_F`, `0` off `U_F`.
See more: jacquet-langlands-gl2, p. 60, prose.
Catalogue: nt-def-the-indicator-function-on-f-attached-to-a-character-of-the-u. -/
def unitIndicator (μ : 𝒪[F]ˣ →* ℂˣ) : Fˣ → ℂ :=
  Function.extend (unitsEmbedding F) (fun ε => (μ ε : ℂ)) 0

section Units

variable [MeasurableSpace 𝒪[F]ˣ]

open Classical in
/-- The Haar measure `dε` on `U_F` of total mass `1` (chosen; `0` if none).
See more: jacquet-langlands-gl2, §2, unnumbered (p. 22).
Catalogue: nt-con-mellin-transform-local-formal. -/
def unitsHaar [BorelSpace 𝒪[F]ˣ] : Measure 𝒪[F]ˣ :=
  if h : ∃ m : Measure 𝒪[F]ˣ, m.IsHaarMeasure ∧ m Set.univ = 1 then h.choose else 0

variable [BorelSpace 𝒪[F]ˣ]

/-- `∫_{U_F} f(ε) dε` for `f` of finite range: the finsum `Σ_x vol(f⁻¹{x}) x` (`0` when
infinitely many fibres `f⁻¹{x}` with `x ≠ 0` have nonzero measure).
See more: jacquet-langlands-gl2, §2, unnumbered (p. 22).
Catalogue: nt-con-mellin-transform-local-formal. -/
def unitsIntegral (f : 𝒪[F]ˣ → X) : X :=
  ∑ᶠ x : X, ((unitsHaar F (f ⁻¹' {x})).toReal : ℂ) • x

/-- The formal Mellin transform `φ̂(ν, t) = Σ_n t^n φ̂_n(ν)`, as its coefficient family
`n ↦ φ̂_n(ν) = ∫_{U_F} φ(εϖ^n) ν(ε) dε`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 22).
Catalogue: nt-con-mellin-transform-local-formal. -/
def formalMellin (ϖ : Fˣ) (φ : Fˣ → X) (ν : 𝒪[F]ˣ →* ℂˣ) (n : ℤ) : X :=
  unitsIntegral F fun ε => (ν ε : ℂ) • φ (unitsEmbedding F ε * ϖ ^ n)

/-- The Gauss sum `η(μ, x) = ∫_{U_F} μ(ε) ψ(εx) dε`.
See more: jacquet-langlands-gl2, §2, unnumbered (p. 23).
Catalogue: nt-def-gauss-sum. -/
def gaussSum (ψ : AddChar F ℂ) (μ : 𝒪[F]ˣ →* ℂˣ) (x : F) : ℂ :=
  ∫ ε, (μ ε : ℂ) * ψ (((ε : 𝒪[F]) : F) * x) ∂unitsHaar F

open Classical in
/-- `C(ν, t) = Σ_n t^n C_n(ν)` as `n ↦ C_n(ν)`: `C_n(ν)u = φ̂'_n(ν)`, `φ' = π(w)φ`, `φ` supported
on `U_F` with `φ(ε) = ν(ε)ν₀(ε)u`, `ν₀ = ω₀|U_F` (`0` if `φ ∉ V`).
See more: jacquet-langlands-gl2, §2, unnumbered (construction within the proof of
Proposition 2.10(iii)).
Catalogue: nt-con-the-operators-cn-and-the-formal-series-c-t-intertwining-w-wi. -/
def weylMellinOperator (ϖ : Fˣ) {W : Submodule ℂ (Fˣ → X)}
    (π : Representation ℂ (GL (Fin 2) F) W) (ν : 𝒪[F]ˣ →* ℂˣ) (n : ℤ) (u : X) : X :=
  let φ : Fˣ → X := fun α =>
    unitIndicator F (ν * (centralQuasiCharacter F π).comp (unitsEmbedding F)) α • u
  if h : φ ∈ W then formalMellin F ϖ (π (weylElement F) ⟨φ, h⟩ : Fˣ → X) ν n else 0

end Units

variable [MeasurableSpace Fˣ]

open Classical in
/-- A Haar measure `d^×a` on `F^×` with `vol(U_F) = 1` (chosen; `0` if none).
See more: jacquet-langlands-gl2, p.39, prose.
Catalogue: nt-not-mellin-transform-over-a-local-field. -/
def multiplicativeHaar [BorelSpace Fˣ] : Measure Fˣ :=
  if h : ∃ m : Measure Fˣ, m.IsHaarMeasure ∧ m (Set.range (unitsEmbedding F)) = 1
  then h.choose else 0

variable [BorelSpace Fˣ]

/-- The Mellin transform `φ̂(χ) = ∫_{F^×} φ(a) χ(a) d^×a` (`0` where it diverges).
See more: jacquet-langlands-gl2, p.39, prose.
Catalogue: nt-not-mellin-transform-over-a-local-field. -/
def mellin (φ : Fˣ → ℂ) (χ : Fˣ →* ℂˣ) : ℂ := ∫ a, φ a * χ a ∂multiplicativeHaar F

end IsNonarchimedeanLocalField.GLTwo
