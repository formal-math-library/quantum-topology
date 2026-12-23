import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Whittaker
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilRepresentation
import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.HeckeAlgebra
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

noncomputable section

open MeasureTheory ValuativeRel Matrix
open scoped SchwartzMap

namespace IsNonarchimedeanLocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- `α_F^s`: the quasi-character `a ↦ |a|^s` of `F^×`, `|·|` normalised; `α_F = α_F^1`.
See more: jacquet-langlands-gl2, p. 47, prose, formula (3.1.4).
Catalogue: nt-def-the-function-f-attached-to-a-schwartz-bruhat-function-via-th. -/
def absCharacter (s : ℂ) : Fˣ →* ℂˣ where
  toFun a := Units.mk0 (((normalizedAbsValue F (a : F) : ℝ) : ℂ) ^ s) <|
    Complex.cpow_ne_zero_iff.mpr <| Or.inl <| by
      rw [Complex.ofReal_ne_zero, NNReal.coe_ne_zero, Valuation.ne_zero_iff]
      exact a.ne_zero
  map_one' := Units.ext <| by simp
  map_mul' a b := Units.ext <| by
    simp only [Units.val_mul, map_mul, NNReal.coe_mul, Complex.ofReal_mul, Units.val_mk0]
    exact Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) s

namespace GLTwo

section Integrals

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

/-- Tate's integral `z(ω, Φ) = ∫_{F^×} Φ(0, t) ω(t) d^×t` for `Φ` on `F²` and `ω` a quasi-character.
See more: jacquet-langlands-gl2, p. 47, prose.
Catalogue: nt-def-tate-local-zeta-integral-3. -/
def tateIntegral (ω : Fˣ →* ℂˣ) (Φ : F × F → ℂ) : ℂ :=
  mellin F (fun t => Φ (0, (t : F))) ω

/-- `θ(μ₁, μ₂; Φ) = ∫_{F^×} μ₁(t) μ₂⁻¹(t) Φ(t, t⁻¹) d^×t` for `Φ` on `F²`.
See more: jacquet-langlands-gl2, p. 47, prose.
Catalogue: nt-def-the-integral-1-2. -/
def thetaIntegral (μ₁ μ₂ : Fˣ →* ℂˣ) (Φ : F × F → ℂ) : ℂ :=
  mellin F (fun t => Φ ((t : F), ((t⁻¹ : Fˣ) : F))) (μ₁ * μ₂⁻¹)

/-- `f_Φ(g) = μ₁(det g) |det g|^{1/2} z(α_F μ₁ μ₂⁻¹, ρ(g)Φ)`, `ρ(g)Φ(x) = Φ(xg)` (row vectors).
See more: jacquet-langlands-gl2, p. 47, prose, formula (3.1.4).
Catalogue: nt-def-the-function-f-attached-to-a-schwartz-bruhat-function-via-th. -/
def zetaSection (μ₁ μ₂ : Fˣ →* ℂˣ) (Φ : F × F → ℂ) (g : GL (Fin 2) F) : ℂ :=
  (((μ₁ * absCharacter F (1 / 2)) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) *
    tateIntegral F (absCharacter F 1 * μ₁ * μ₂⁻¹)
      (fun x => Φ (x.1 * g.val 0 0 + x.2 * g.val 1 0, x.1 * g.val 0 1 + x.2 * g.val 1 1))

end Integrals

local notation "𝒮" => compactlySupportedLocallyConstant (F × F) ℂ

/-- `r_{μ₁,μ₂}(g) = μ₁(det g) |det g|^{1/2} r(g)` on `S(F²)`, `r` the representation of `GL(2, F)`
of Proposition 1.6 (with `[r(g)Φ]~ = ρ(g)Φ̃`, `Φ̃` the partial Fourier transform
`WeilRep.partialFourier`).
See more: jacquet-langlands-gl2, p. 47, prose, formulas (3.1.1)-(3.1.2).
Catalogue: nt-def-partial-fourier-transform. -/
def twistedWeil (μ₁ : Fˣ →* ℂˣ) (r : Representation ℂ (GL (Fin 2) F) 𝒮) :
    Representation ℂ (GL (Fin 2) F) 𝒮 :=
  twist (μ₁ * absCharacter F (1 / 2)) r

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

/-- `W_Φ(g) = θ(μ₁, μ₂; r_{μ₁,μ₂}(g)Φ)` for `Φ ∈ S(F²)`.
See more: jacquet-langlands-gl2, p. 47, prose, formula (3.1.3).
Catalogue: nt-def-whittaker-model-of-a-principal-series-representation-of-gl-2. -/
def principalWhittaker (μ₁ μ₂ : Fˣ →* ℂˣ) (r : Representation ℂ (GL (Fin 2) F) 𝒮) (Φ : 𝒮)
    (g : GL (Fin 2) F) : ℂ :=
  thetaIntegral F μ₁ μ₂ (twistedWeil F μ₁ r g Φ)

/-- `W(μ₁, μ₂; ψ)`: the space spanned by the `W_Φ`, `Φ ∈ S(F²)` (`ψ` enters through `r`).
See more: jacquet-langlands-gl2, p. 47, prose, formula (3.1.3).
Catalogue: nt-def-whittaker-model-of-a-principal-series-representation-of-gl-2. -/
def principalWhittakerSpace (μ₁ μ₂ : Fˣ →* ℂˣ) (r : Representation ℂ (GL (Fin 2) F) 𝒮) :
    Submodule ℂ (GL (Fin 2) F → ℂ) :=
  Submodule.span ℂ (Set.range (principalWhittaker F μ₁ μ₂ r))

end GLTwo

end IsNonarchimedeanLocalField

namespace LinearMap.BilinForm

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- `L` is a lagrangian for `B`: a maximal totally isotropic submodule (`L ≤ L^⊥`, and no totally
isotropic submodule strictly contains `L`).
See more: clay-harmonic-analysis-trace-formula, p.315, prose.
See more: milne-intro-shimura-varieties, p. 68, prose.
Catalogue: nt-def-lagrangian-subspace. -/
def IsMaximalIsotropic (B : LinearMap.BilinForm K V) (L : Submodule K V) : Prop :=
  Maximal (fun W : Submodule K V => W ≤ B.orthogonal W) L

end LinearMap.BilinForm

namespace Real.GLTwo

/-- `θ(μ₁, μ₂, Φ) = ∫_{ℝ^×} μ₁(t) μ₂⁻¹(t) Φ(t, t⁻¹) d^×t`, `d^×t = dt/|t|`, for `Φ` on `ℝ²`.
See more: jacquet-langlands-gl2, p. 91, prose, within the proof of Theorem 5.13.
Catalogue: nt-def-w-1-2-the-space-of-functions-w-for-o-2-r-finite-real-place. -/
def thetaIntegral (μ₁ μ₂ : ℝˣ →* ℂˣ) (Φ : ℝ × ℝ → ℂ) : ℂ :=
  ∫ t : ℝ, if ht : t = 0 then 0 else
    (((μ₁ * μ₂⁻¹) (Units.mk0 t ht) : ℂˣ) : ℂ) * Φ (t, t⁻¹) * ((|t|⁻¹ : ℝ) : ℂ)

/-- `W_Φ(g) = μ₁(det g) |det g|^{1/2} θ(μ₁, μ₂, r(g)Φ) = θ(μ₁, μ₂, r_{μ₁,μ₂}(g)Φ)` for
`Φ ∈ S(ℝ²)`, where the parameter `r` is the UNTWISTED representation of `GL(2, ℝ)` on `S(ℝ²)`
(Proposition 1.6's `r` at the real place) and `r_{μ₁,μ₂}(g) = μ₁(det g) |det g|^{1/2} r(g)`.
See more: jacquet-langlands-gl2, p. 91, prose, within the proof of Theorem 5.13.
Catalogue: nt-def-w-1-2-the-space-of-functions-w-for-o-2-r-finite-real-place. -/
def principalWhittaker (μ₁ μ₂ : ℝˣ →* ℂˣ) (r : Representation ℂ (GL (Fin 2) ℝ) 𝓢(ℝ × ℝ, ℂ))
    (Φ : 𝓢(ℝ × ℝ, ℂ)) (g : GL (Fin 2) ℝ) : ℂ :=
  ((μ₁ (GeneralLinearGroup.det g) : ℂˣ) : ℂ) * ((√|(GeneralLinearGroup.det g : ℝ)| : ℝ) : ℂ) *
    thetaIntegral μ₁ μ₂ (r g Φ)

/-- `W(μ₁, μ₂; ψ)` at the real place: the span of the `W_Φ` with `Φ` `O(2, ℝ)`-finite.
See more: jacquet-langlands-gl2, p. 91, prose, within the proof of Theorem 5.13.
Catalogue: nt-def-w-1-2-the-space-of-functions-w-for-o-2-r-finite-real-place. -/
def principalWhittakerSpace (μ₁ μ₂ : ℝˣ →* ℂˣ)
    (r : Representation ℂ (GL (Fin 2) ℝ) 𝓢(ℝ × ℝ, ℂ)) : Submodule ℂ (GL (Fin 2) ℝ → ℂ) :=
  Submodule.span ℂ {W | ∃ Φ : 𝓢(ℝ × ℝ, ℂ),
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : orthogonal => r k Φ)) ∧
      W = principalWhittaker μ₁ μ₂ r Φ}

end Real.GLTwo
