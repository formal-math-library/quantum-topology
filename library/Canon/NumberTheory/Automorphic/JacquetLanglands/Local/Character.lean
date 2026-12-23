import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.PrincipalSeries
import Canon.NumberTheory.Automorphic.JacquetLanglands.CartanSubgroup
import Canon.NumberTheory.Automorphic.JacquetLanglands.Quaternion
import Mathlib.RingTheory.Norm.Defs

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace IsNonarchimedeanLocalField.GLTwo.HeckeRep

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (π : HeckeRep F V)

/-- `Tr π(f)`: the trace of the finite-rank operator `π(f)`, computed on its range `π(f)V` (`0`
when the range is infinite dimensional).
See more: jacquet-langlands-gl2, p. 121, prose, introducing §7.
Catalogue: nt-def-character-of-a-representation-harish-chandra-character. -/
def trace (f : heckeAlgebra F) : ℂ :=
  LinearMap.trace ℂ (LinearMap.range (π.act f))
    ((π.act f).rangeRestrict ∘ₗ (LinearMap.range (π.act f)).subtype)

/-- `χ` is a character of `π`: for every `f ∈ H_F`, `f χ` is `dg`-integrable (local integrability
of `χ`) and `Tr π(f) = ∫_{G_F} f(g) χ(g) dg`.
See more: jacquet-langlands-gl2, p. 121, prose, introducing §7.
Catalogue: nt-def-character-of-a-representation-harish-chandra-character. -/
def IsCharacter (χ : GL (Fin 2) F → ℂ) : Prop :=
  ∀ f : heckeAlgebra F, Integrable (fun g => (f : GL (Fin 2) F → ℂ) g * χ g) (haar F) ∧
    π.trace f = ∫ g, (f : GL (Fin 2) F → ℂ) g * χ g ∂haar F

open Classical in
/-- The character `χ_π` of `π`: a chosen locally integrable `χ` with `Tr π(f) = ∫ f(g) χ(g) dg`
for all `f ∈ H_F` (`0` if there is none; it exists for irreducible admissible `π`).
See more: jacquet-langlands-gl2, p. 121, prose, introducing §7.
Catalogue: nt-def-character-of-a-representation-harish-chandra-character. -/
def character : GL (Fin 2) F → ℂ :=
  if h : ∃ χ, π.IsCharacter χ then h.choose else 0

end IsNonarchimedeanLocalField.GLTwo.HeckeRep

namespace AutomorphicForm

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type*} [CommRing E] [Algebra F E] [MeasurableSpace E]

/-- The invariant measure `µ_B(x) = |ν(x)|_F⁻¹ µ_E(x)` on `B_F = E^×`, `ν = N_{E/F}` and `µ_E` an
additively invariant measure on the algebra `E` of `B_F`.
See more: jacquet-langlands-gl2, p. 122, prose.
Catalogue: nt-con-the-invariant-measure-b-on-a-cartan-subgroup-bf. -/
def cartanMeasure (μE : Measure E) : Measure Eˣ :=
  (μE.comap Units.val).withDensity fun x =>
    ((IsNonarchimedeanLocalField.normalizedAbsValue F (Algebra.norm F (x : E)) : ℝ≥0∞))⁻¹

end AutomorphicForm

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {B : Subgroup G}

/-- `ω_B` on `B\G` is the quotient of `ω` on `G` by `µ_B` on `B`:
`∫_G f(g) ω(g) = ∫_{B\G} (∫_B f(bg) µ_B(b)) ω_B(g)` for every continuous compactly supported `f`.
See more: jacquet-langlands-gl2, p. 122, prose.
Catalogue: nt-con-quotient-fubini-measure-on-a-homogeneous-space. -/
def IsQuotientMeasure (ω : Measure G) (μB : Measure B)
    (ωB : Measure (Quotient (QuotientGroup.rightRel B))) : Prop :=
  ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
    ∫ g, f g ∂ω = ∫ q, ∫ b, f ((b : G) * Quotient.out q) ∂μB ∂ωB

open Classical in
/-- The quotient measure `ω_B` of `ω` by `µ_B` on `B\G` (a chosen one; `0` if none).
See more: jacquet-langlands-gl2, p. 122, prose.
Catalogue: nt-con-quotient-fubini-measure-on-a-homogeneous-space. -/
def quotientMeasure (ω : Measure G) (μB : Measure B) :
    Measure (Quotient (QuotientGroup.rightRel B)) :=
  if h : ∃ ωB, IsQuotientMeasure ω μB ωB then h.choose else 0

end MeasureTheory.Measure

namespace WeilRep

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {K : Type*} [Ring K] [TopologicalSpace K] (ν : K →* F) [MeasurableSpace Kˣ] (dh : Measure Kˣ)
  {U : Type*} [AddCommGroup U] [Module ℂ U] (Ω : Representation ℂ Kˣ U)

/-- `Z(α_F^s ⊗ Ω, Φ; u, ũ) = ∫_{K^×} |ν(h)|_F^s Φ(h) ⟨Ω(h)u, ũ⟩ d^×h` for `Φ ∈ S(K)`, `u ∈ U`,
`ũ ∈ Ũ`.
See more: jacquet-langlands-gl2, §4, unnumbered (preceding Theorem 4.3).
Catalogue: nt-con-the-matrix-coefficient-zeta-integrals-z-f-s-u-and-z-f-s-u. -/
def matrixCoeffZeta (s : ℂ) (Φ : compactlySupportedLocallyConstant K ℂ) (u : U)
    (ũ : Module.Dual ℂ U) : ℂ :=
  ∫ h, ((IsNonarchimedeanLocalField.normalizedAbsValue F (ν h) : ℝ) : ℂ) ^ s *
    (Φ : K → ℂ) h * ũ (Ω h u) ∂dh

/-- `Z(α_F^s ⊗ Ω̃, Φ; ũ, u) = ∫_{K^×} |ν(h)|_F^s Φ(h) ⟨u, Ω̃(h)ũ⟩ d^×h`, `Ω̃` the contragredient.
See more: jacquet-langlands-gl2, §4, unnumbered (preceding Theorem 4.3).
Catalogue: nt-con-the-matrix-coefficient-zeta-integrals-z-f-s-u-and-z-f-s-u. -/
def matrixCoeffZetaDual (s : ℂ) (Φ : compactlySupportedLocallyConstant K ℂ)
    (ũ : Module.Dual ℂ U) (u : U) : ℂ :=
  ∫ h, ((IsNonarchimedeanLocalField.normalizedAbsValue F (ν h) : ℝ) : ℂ) ^ s *
    (Φ : K → ℂ) h * Ω.dual h ũ u ∂dh

end WeilRep
