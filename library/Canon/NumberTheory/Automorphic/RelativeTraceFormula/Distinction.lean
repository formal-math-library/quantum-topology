import Canon.AlgebraicGeometry.Variety.AdelicPoints
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
open scoped RestrictedProduct

noncomputable section

namespace Matrix.GeneralLinearGroup.AlgebraicSubgroup

variable {n : ℕ} (G : AlgebraicSubgroup n)

/-- The integral points `G(ℤ_v) = G(ℚ_v) ∩ GL_n(ℤ_v)` at a finite prime `v` of `ℚ`: the
`g ∈ G(ℚ_v)` such that every entry of `g` and of `g⁻¹` lies in `ℤ_v`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 296.
See more: Milne, *Introduction to Shimura varieties*, p. 43, prose.
Catalogue: nt-con-finite-adelic-points-g-a-f-of-an-algebraic-group-over-q. -/
def integralPoints (v : HeightOneSpectrum ℤ) : Subgroup (G.points (v.adicCompletion ℚ)) where
  carrier := {g | ∀ i j, g.1.val i j ∈ v.adicCompletionIntegers ℚ ∧
    g.1.inv i j ∈ v.adicCompletionIntegers ℚ}
  one_mem' i j := by
    have h :
        (1 : Matrix (Fin n) (Fin n) (v.adicCompletion ℚ)) i j ∈ v.adicCompletionIntegers ℚ := by
      rw [Matrix.one_apply]
      split_ifs
      · exact OneMemClass.one_mem _
      · exact zero_mem _
    exact ⟨h, h⟩
  mul_mem' {g h} hg hh i j := by
    constructor
    · show (g.1.val * h.1.val) i j ∈ _
      rw [Matrix.mul_apply]
      exact sum_mem fun k _ => MulMemClass.mul_mem (hg i k).1 (hh k j).1
    · show (h.1.inv * g.1.inv) i j ∈ _
      rw [Matrix.mul_apply]
      exact sum_mem fun k _ => MulMemClass.mul_mem (hh i k).2 (hg k j).2
  inv_mem' {g} hg i j := ⟨(hg i j).2, (hg i j).1⟩

/-- The finite adèlic points `G(𝔸_f)` of an algebraic group `G ↪ GL_n` over `ℚ`: the
restricted product, over the finite primes `v`, of the groups `G(ℚ_v)` with respect to the
subgroups `G(ℤ_v)`, with its group structure and restricted-product topology.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 296.
See more: Milne, *Introduction to Shimura varieties*, p. 43, prose.
Catalogue: nt-con-finite-adelic-points-g-a-f-of-an-algebraic-group-over-q. -/
abbrev FiniteAdelicPoints : Type :=
  Πʳ v : HeightOneSpectrum ℤ, [G.points (v.adicCompletion ℚ), G.integralPoints v]

end Matrix.GeneralLinearGroup.AlgebraicSubgroup

namespace Algebra

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The embedding `E^× ↪ GL_2(F)` of a quadratic extension `E/F` as the `F`-points of an elliptic
maximal torus: `γ` acts on `E ≅ F²` (by the `F`-basis `b`) by multiplication, so `γ` has
eigenvalues `γ, γ̄` and determinant the norm `γγ̄`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §5.9,
unnumbered, p. 416.
Catalogue: nt-con-embedding-of-a-quadratic-extension-as-an-elliptic-maximal-to. -/
def ellipticTorusEmbedding (b : Module.Basis (Fin 2) F E) : Eˣ →* GL (Fin 2) F :=
  Units.map (Algebra.leftMulMatrix b).toMonoidHom

end Algebra

namespace MonoidHom

variable {M : Type*} [Monoid M]

/-- The quasi-character `a ↦ |a|^s = ν(a)^s ∈ ℂ^×` attached to a homomorphism `ν` into `ℝ_{>0}`
(for the idèles, `ν` the content `|·|`), with the principal branch `x^s = exp(s log x)`.
See more: Getz–Hahn, *An introduction to automorphic representations*, §14.2, unnumbered, p. 76.
Catalogue: nt-con-the-quasi-character-s0-on-h-gln-gln-gl2n. -/
def absPowCharacter (ν : M →* {x : ℝ // 0 < x}) (s : ℂ) : M →* ℂˣ where
  toFun a := Units.mk0 (((ν a : ℝ) : ℂ) ^ s) <|
    Complex.cpow_ne_zero_iff.mpr <| Or.inl <| Complex.ofReal_ne_zero.mpr (ν a).2.ne'
  map_one' := Units.ext <| by
    simp only [map_one, Positive.val_one, Complex.ofReal_one, Complex.one_cpow, Units.mk0_one,
      Units.val_one]
  map_mul' a b := Units.ext <| by
    simp only [map_mul, Positive.val_mul, Complex.ofReal_mul, Units.val_mul, Units.val_mk0]
    exact Complex.mul_cpow_ofReal_nonneg (ν a).2.le (ν b).2.le s

end MonoidHom

namespace Matrix.GeneralLinearGroup

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The Friedberg–Jacquet quasi-character `χ_{s₀}` of `H(A) = GL_n(A) × GL_n(A) ⊆ GL_{2n}(A)`:
`(q₁, q₂) ↦ |det q₁ / det q₂|^{s₀ - 1/2} χ(det q₁ / det q₂) η(det q₂)`, for quasi-characters
`χ, η` of `A^×` and the absolute value `|·| = ν` (for `A = 𝔸_F`, the content).
See more: Getz–Hahn, *An introduction to automorphic representations*, §14.2, unnumbered, p. 76.
Catalogue: nt-con-the-quasi-character-s0-on-h-gln-gln-gl2n. -/
def friedbergJacquetCharacter (ν : Aˣ →* {x : ℝ // 0 < x}) (χ η : Aˣ →* ℂˣ) (s₀ : ℂ) :
    GL (Fin n) A × GL (Fin n) A →* ℂˣ :=
  (ν.absPowCharacter (s₀ - 1 / 2) * χ).comp
      (det.comp (MonoidHom.fst _ _) / det.comp (MonoidHom.snd _ _)) *
    η.comp (det.comp (MonoidHom.snd _ _))

end Matrix.GeneralLinearGroup

namespace MeasureTheory

variable {C : Type*} [Group C] [MeasurableSpace C]

/-- The zeta-type integral `λ(s) = ∫_{F^×\I} |a|^s η(a) F₁(|a|) d^×a` attached to a quasi-character
`η` of the idèle class group `C = F^×\I`, its absolute value `|·| = ν`, a function `F₁` of `|a|` and
a measure `μ = d^×a` (the Bochner integral: `0` where the integral does not converge).
See more: Jacquet–Langlands, *Automorphic forms on GL(2)*, §14, unnumbered, p. 245, prose.
Catalogue: nt-con-the-zeta-type-integral-s-attached-to-a-quasi-character. -/
def zetaTypeIntegral (ν : C →* {x : ℝ // 0 < x}) (η : C →* ℂˣ) (F₁ : ℝ → ℂ) (μ : Measure C)
    (s : ℂ) : ℂ :=
  ∫ a, ((ν.absPowCharacter s * η) a : ℂ) * F₁ (ν a) ∂μ

end MeasureTheory

end
