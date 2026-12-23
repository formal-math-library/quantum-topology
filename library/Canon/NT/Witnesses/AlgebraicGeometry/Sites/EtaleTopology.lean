import Canon.AlgebraicGeometry.Sites.EtaleTopology
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph

open Complex Manifold Set
open scoped ContDiff Real

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Sites.EtaleTopology

/-- The branch of the inverse of `exp` near `z`: `exp` on the strip `|Im (u - z)| < π`, inverted by
`w ↦ log (w / exp z) + z`. -/
def expChart (z : ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  ((Homeomorph.addRight (-z)).toOpenPartialHomeomorph.trans expOpenPartialHomeomorph).trans
    (Homeomorph.mulLeft₀ (exp z) (exp_ne_zero z)).toOpenPartialHomeomorph

theorem mem_expChart_source (z : ℂ) : z ∈ (expChart z).source := by
  simp [expChart, expOpenPartialHomeomorph, Real.pi_pos]

theorem expChart_apply (z u : ℂ) : expChart z u = exp u := by
  simp [expChart, expOpenPartialHomeomorph, ← exp_add]

/-- The branch `expChart z` as a holomorphic partial diffeomorphism. -/
def expPartialDiffeomorph (z : ℂ) : PartialDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ℂ ℂ ω where
  toPartialEquiv := (expChart z).toPartialEquiv
  open_source := (expChart z).open_source
  open_target := (expChart z).open_target
  contMDiffOn_toFun := by
    rw [contMDiffOn_iff_contDiffOn]
    have : (expChart z).toPartialEquiv.toFun = exp := funext (expChart_apply z)
    rw [this]
    exact contDiff_exp.contDiffOn
  contMDiffOn_invFun := by
    rw [contMDiffOn_iff_contDiffOn]
    intro w hw
    simp only [expChart, expOpenPartialHomeomorph] at hw ⊢
    simp at hw ⊢
    have hs : ContDiff ℂ ω ⇑(Homeomorph.addRight (-z)).symm := by
      have : ⇑(Homeomorph.addRight (-z)).symm = fun x ↦ x + z :=
        funext fun x ↦ (Homeomorph.addRight (-z)).symm_apply_eq.2 (by simp)
      rw [this]
      exact contDiff_id.add contDiff_const
    exact ((hs.contDiffAt.comp _ (contDiffAt_log hw)).comp _
      (contDiff_const.mul contDiff_id).contDiffAt).contDiffWithinAt

/-- The exponential `exp : ℂ → ℂ` is a local biholomorphism. -/
theorem isLocalDiffeomorph_exp : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω exp := fun z ↦
  ⟨expPartialDiffeomorph z, mem_expChart_source z, fun u _ ↦ (expChart_apply z u).symm⟩

/-- `exp : ℂ → ℂ` is not injective: `exp 0 = exp (2πi)`. -/
theorem not_injective_exp : ¬ Function.Injective exp := fun h ↦ by
  have := h (exp_two_pi_mul_I.trans exp_zero.symm)
  simp [Real.pi_ne_zero, I_ne_zero] at this

/-- The object `exp : ℂ → ℂ` of the complex-étale site `ℂ_ecx` of the complex line: the
universal covering of `ℂˣ`, étale over `ℂ` but not an open submanifold of it. -/
protected def exp : ComplexEtaleOver 𝓘(ℂ, ℂ) ℂ where
  carrier := ℂ
  proj := Complex.exp
  isLocalDiffeomorph_proj := isLocalDiffeomorph_exp

/-- The structure map of the object `exp` is not injective. -/
theorem not_injective_exp_proj : ¬ Function.Injective EtaleTopology.exp.proj :=
  not_injective_exp

/-- Translation by `2πi` as a biholomorphism of `ℂ`. -/
def deckDiffeomorph : Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ℂ ℂ ω where
  toEquiv := Equiv.addRight (2 * π * I)
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.add contDiff_const
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.sub contDiff_const

/-- The deck transformation `z ↦ z + 2πi` of `exp`, a morphism `exp ⟶ exp` of
`ℂ_ecx` other than the identity. -/
def deckHom : ComplexEtaleOver.Hom EtaleTopology.exp EtaleTopology.exp where
  toFun := (deckDiffeomorph : ℂ → ℂ)
  isLocalDiffeomorph := deckDiffeomorph.isLocalDiffeomorph
  proj_comp := funext fun (z : ℂ) ↦ show exp (z + 2 * π * I) = exp z by
    rw [exp_add, exp_two_pi_mul_I, mul_one]

/-- The deck transformation is not the identity. -/
theorem deckHom_ne_id : deckHom.toFun ≠ id := fun h ↦ by
  have : (0 : ℂ) + 2 * π * I = 0 := congrFun h (show EtaleTopology.exp.carrier from (0 : ℂ))
  simp [Real.pi_ne_zero, I_ne_zero] at this

end NT.Witnesses.AlgebraicGeometry.Sites.EtaleTopology
