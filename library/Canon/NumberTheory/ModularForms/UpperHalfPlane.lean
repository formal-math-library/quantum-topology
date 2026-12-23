import Canon.Analysis.SpecialFunctions.Elliptic.Torus
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.Cusps


open Matrix Filter Asymptotics OnePoint
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace UpperHalfPlane

instance pslAction : MulAction PSL(2, ℝ) ℍ :=
  MulAction.compHom ℍ ProjectiveSpecialLinearGroup.toPGL

@[simp]
theorem psl_mk_smul (γ : SL(2, ℝ)) (z : ℍ) :
    (QuotientGroup.mk γ : PSL(2, ℝ)) • z = γ • z :=
  pglMk_smul _ z

def periodPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re,
      mul_one, sub_zero, Complex.zero_re]
      at him hre
    have hs : s = 0 := by
      rcases mul_eq_zero.mp him with hs | hs
      · exact hs
      · exact absurd hs τ.im_ne_zero
    subst hs
    simpa using hre

end UpperHalfPlane

namespace UpperHalfPlane

structure IsMeromorphicModularFunction (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) : Prop where
  meromorphicOn : MeromorphicOn (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  smul_eq : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = f z
  expGrowth_at_cusps : ∀ c : OnePoint ℝ, IsCusp c Γ → ∀ g : GL (Fin 2) ℝ, g • ∞ = c →
    ∃ C : ℝ, (fun z : ℍ => f (g • z)) =O[atImInfty] fun z : ℍ => Real.exp (C * z.im)

end UpperHalfPlane
