import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilRepresentation
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Character
import Canon.NumberTheory.Automorphic.JacquetLanglands.Quaternion
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix

noncomputable section

open MeasureTheory Module
open scoped NNReal ENNReal

namespace Algebra

variable (F K : Type*) [Field F] [Ring K] [Algebra F K]

/-- `K` is one of the four algebras of Jacquet–Langlands §1 over `F`: (i) the split algebra
`F ⊕ F`; (ii) a separable quadratic extension field of `F`; (iii) a quaternion division algebra
(a central division algebra of dimension 4) over `F`; (iv) the matrix algebra `M(2, F)`. `F` is
identified with `algebraMap F K` (in case (i), the diagonal).
See more: jacquet-langlands-gl2, §1, unnumbered (p. 1).
Catalogue: nt-def-the-algebra-k-over-a-local-field-f. -/
inductive IsQuadraticOrQuaternion : Prop
  /-- (i) `K ≅ F ⊕ F`. -/
  | split (e : K ≃ₐ[F] F × F)
  /-- (ii) `K` is a separable quadratic extension field of `F`. -/
  | field (isField : IsField K) (finrank_eq : finrank F K = 2)
      (isSeparable : Algebra.IsSeparable F K)
  /-- (iii) `K` is a division algebra with centre `F` and `[K : F] = 4`. -/
  | division (isUnit : ∀ x : K, x ≠ 0 → IsUnit x) (center_eq : Subalgebra.center F K = ⊥)
      (finrank_eq : finrank F K = 4)
  /-- (iv) `K ≅ M(2, F)`. -/
  | matrix (e : K ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)

/-- The involution `x ↦ x^ι` of `K` with the reduced trace `τ(x) = x + x^ι` and the reduced norm
`ν(x) = x x^ι = x^ι x`, both in `F`: `ι` is `F`-linear with `1^ι = 1` (so `x^ι = x` on `F`),
`(xy)^ι = y^ι x^ι` and `x^ιι = x`. For `F ⊕ F`, `(a, b)^ι = (b, a)`; for a quadratic extension,
the non-trivial automorphism (trace and norm); for a quaternion algebra, its involution (reduced
trace and norm); for `M(2, F)`, the adjugate (trace and determinant).
See more: jacquet-langlands-gl2, §1, unnumbered (p. 1).
Catalogue: nt-def-reduced-trace-and-reduced-norm. -/
structure StandardInvolution where
  /-- The involution `ι`. -/
  conj : K →ₗ[F] K
  /-- The reduced trace `τ`. -/
  trace : K →ₗ[F] F
  /-- The reduced norm `ν`. -/
  norm : K →* F
  /-- `1^ι = 1`. -/
  conj_one : conj 1 = 1
  /-- `(xy)^ι = y^ι x^ι`. -/
  conj_mul : ∀ x y, conj (x * y) = conj y * conj x
  /-- `x^ιι = x`. -/
  conj_conj : ∀ x, conj (conj x) = x
  /-- `x + x^ι = τ(x)`. -/
  add_conj : ∀ x, x + conj x = algebraMap F K (trace x)
  /-- `x x^ι = ν(x)`. -/
  mul_conj : ∀ x, x * conj x = algebraMap F K (norm x)
  /-- `x^ι x = ν(x)`. -/
  conj_mul_self : ∀ x, conj x * x = algebraMap F K (norm x)

end Algebra

namespace WeilRep

variable {F K : Type*} [Field F] [Ring K] [Algebra F K] [TopologicalSpace K] [MeasurableSpace K]

/-- The Fourier transform `Φ'(x) = ∫_K Φ(y) ψ_K(xy) dy` of `Φ : K → ℂ` for the measure `dy`,
`ψ_K = ψ ∘ τ` (`traceChar`); on `S(K)` it is the source's transform.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 1).
Catalogue: nt-def-self-dual-haar-measure. -/
def fourierTransform (ψ : AddChar F Circle) (τ : K →ₗ[F] F) (μ : Measure K) (Φ : K → ℂ)
    (x : K) : ℂ :=
  ∫ y, Φ y * (traceChar ψ τ (x * y) : ℂ) ∂μ

open Classical in
/-- The Haar measure `dx` on `K` self-dual for `ψ_K = ψ ∘ τ`, `Φ(0) = ∫_K Φ'(x) dx` (a chosen
one; `0` if there is none; it exists and is unique for non-trivial `ψ` and non-degenerate `τ`).
See more: jacquet-langlands-gl2, §1, unnumbered (p. 1).
Catalogue: nt-def-self-dual-haar-measure. -/
def selfDualMeasure (ψ : AddChar F Circle) (τ : K →ₗ[F] F) : Measure K :=
  if h : ∃ μ : Measure K, μ.IsSelfDualFor ψ τ then h.choose else 0

end WeilRep

namespace AutomorphicForm

variable (F : Type*) [Field F] [TopologicalSpace F]

section Matrix

variable [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)]

/-- `dx` on `M = M(2, F)`: the additive Haar measure self-dual for `ψ_M(x) = ψ(τ(x))`, `τ` the
trace.
See more: jacquet-langlands-gl2, p. 122, prose.
Catalogue: nt-con-the-self-dual-measure-dx-on-m2-f-and-the-tamagawa-measure-on. -/
def matrixMeasure (ψ : AddChar F Circle) : Measure (Matrix (Fin 2) (Fin 2) F) :=
  WeilRep.selfDualMeasure ψ (Matrix.traceLinearMap (Fin 2) F F)

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- The Tamagawa measure `|ω(x)| = |det x|_F⁻² dx` on `G_F = GL(2, F)`, `ω = (det x)⁻² µ`.
See more: jacquet-langlands-gl2, p. 122, prose.
Catalogue: nt-con-the-self-dual-measure-dx-on-m2-f-and-the-tamagawa-measure-on. -/
def gl2TamagawaMeasure (ψ : AddChar F Circle) : Measure (GL (Fin 2) F) :=
  ((matrixMeasure F ψ).comap Units.val).withDensity fun g =>
    ((IsNonarchimedeanLocalField.normalizedAbsValue F (g : Matrix (Fin 2) (Fin 2) F).det
      : ℝ≥0∞) ^ 2)⁻¹

end Matrix

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]

/-- The measure `|x|_F⁻¹ dx` of the form `x⁻¹ dx` on `F^×`, `dx` self-dual for `ψ`.
See more: jacquet-langlands-gl2, p. 122, prose.
Catalogue: nt-con-the-measure-z-on-the-centre-and-the-quotient-measures-b-0-0. -/
def multiplicativeMeasure (ψ : AddChar F Circle) : Measure Fˣ :=
  ((WeilRep.selfDualMeasure ψ (LinearMap.id : F →ₗ[F] F)).comap Units.val).withDensity fun x =>
    (IsNonarchimedeanLocalField.normalizedAbsValue F (x : F) : ℝ≥0∞)⁻¹

variable (A : Type*) [Ring A] [Algebra F A] [MeasurableSpace A]

/-- `µ_Z`: the measure `|x|_F⁻¹ dx` carried from `F^×` to `Z_F = F^× ⊆ A^×` (the centre of `G_F`
for `A = M(2, F)`; the scalars in `B_F = E^×` for `A = E`).
See more: jacquet-langlands-gl2, p. 122, prose.
Catalogue: nt-con-the-measure-z-on-the-centre-and-the-quotient-measures-b-0-0. -/
def centerMeasure (ψ : AddChar F Circle) :
    Measure (Units.map (algebraMap F A).toMonoidHom).range :=
  (multiplicativeMeasure F ψ).map (Units.map (algebraMap F A).toMonoidHom).rangeRestrict

/-- `µ_B^0` on `Z_F\B_F`, `B_F = E^×`: the quotient of `µ_B` (`cartanMeasure F μE`) by `µ_Z`,
`∫_{B_F} f µ_B = ∫_{Z_F\B_F} (∫_{Z_F} f(zb) µ_Z(z)) µ_B^0(b)`.
See more: jacquet-langlands-gl2, p. 122, prose.
Catalogue: nt-con-the-measure-z-on-the-centre-and-the-quotient-measures-b-0-0. -/
def cartanCenterQuotientMeasure (ψ : AddChar F Circle) {E : Type*} [CommRing E] [Algebra F E]
    [TopologicalSpace E] [MeasurableSpace E] (μE : Measure E) :
    Measure (Quotient (QuotientGroup.rightRel (Units.map (algebraMap F E).toMonoidHom).range)) :=
  (cartanMeasure F μE).quotientMeasure (centerMeasure F E ψ)

/-- `ω^0` on `Z_F\G_F`: the quotient of the Tamagawa measure `ω` by `µ_Z`,
`∫_{G_F} f ω = ∫_{Z_F\G_F} (∫_{Z_F} f(zg) µ_Z(z)) ω^0(g)`.
See more: jacquet-langlands-gl2, p. 122, prose.
Catalogue: nt-con-the-measure-z-on-the-centre-and-the-quotient-measures-b-0-0. -/
def gl2CenterQuotientMeasure [MeasurableSpace (Matrix (Fin 2) (Fin 2) F)]
    (ψ : AddChar F Circle) : Measure (Quotient (QuotientGroup.rightRel
      (Units.map (algebraMap F (Matrix (Fin 2) (Fin 2) F)).toMonoidHom).range)) :=
  (gl2TamagawaMeasure F ψ).quotientMeasure (centerMeasure F (Matrix (Fin 2) (Fin 2) F) ψ)

end AutomorphicForm
