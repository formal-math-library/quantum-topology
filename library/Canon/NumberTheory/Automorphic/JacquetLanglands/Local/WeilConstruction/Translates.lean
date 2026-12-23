import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilConstruction

noncomputable section

namespace WeilRep

section Extend

variable {F K : Type*} [Field F] [Ring K] (ν : K →* F)

/-- A function `φ` on `F_+ = ν(K^×)` extended by zero to `F^×`: `φ(α)` for `α ∈ F_+`, `0`
otherwise (`Function.extend` along the inclusion `F_+ ↪ F^×`).
See more: 4.6.
Catalogue: nt-con-the-space-v-of-functions-on-f-carrying-generated-by-translat. -/
def extendByZero (φ : (Units.map ν).range → ℂ) : Fˣ → ℂ :=
  Function.extend Subtype.val φ 0

/-- On `F_+` the extension by zero of `φ` is `φ`.
See more: 4.6.
Catalogue: nt-con-the-space-v-of-functions-on-f-carrying-generated-by-translat. -/
@[simp]
theorem extendByZero_coe (φ : (Units.map ν).range → ℂ) (a : (Units.map ν).range) :
    extendByZero ν φ a = φ a :=
  Subtype.val_injective.extend_apply φ _ a

end Extend

section Span

variable {F K : Type*} [Field F] [Ring K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace K] (ν : K →* F)

/-- `V`: the `ℂ`-span of the translates `α ↦ φ̃(αa)`, `a ∈ F^×`, of the functions `φ̃` on `F^×`
obtained from the functions `φ` of `V_+ = normKirillovSpace ν ω` by extension by zero outside
`F_+ = ν(K^×)`.
See more: 4.6.
Catalogue: nt-con-the-space-v-of-functions-on-f-carrying-generated-by-translat. -/
def translatesSpace (ω : Kˣ →* ℂˣ) : Submodule ℂ (Fˣ → ℂ) :=
  Submodule.span ℂ
    {φ | ∃ ψ ∈ normKirillovSpace ν ω, ∃ a : Fˣ, φ = fun α => extendByZero ν ψ (α * a)}

end Span

end WeilRep
