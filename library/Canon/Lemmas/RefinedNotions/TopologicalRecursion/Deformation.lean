/-
Families of spectral curves.
-/
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.SpecialGeometry

/-!
# Families of spectral curves

## Main definitions

* `RefinedNotions.TopologicalRecursion.IsDeformation`: a family of spectral curves whose form `v du`
  changes by the integral of the Bergman kernel over a chain.
* `RefinedNotions.TopologicalRecursion.movedBergman`: the Bergman kernel at fixed values of `u`.

## Main result

* `RefinedNotions.TopologicalRecursion.IsDeformation.hasDerivAt`: its derivative.
-/

noncomputable section

open EynardOrantin TopologicalRecursion
open scoped Topology Manifold

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g d : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}

/-- The functions `x' t` and `ℓ' t` form a family of spectral curves that starts with the curve of
`S`.  At the ramification points the velocities of `u = (log x) / d` and `v = log ℓ` give the form
`v̇ du - u̇ dv`, and this is the integral of the Bergman kernel over the chain of the paths `γ k`.

See more: borot-eynard-all-order-asymptotics p.22
Convention: the page asks for the form at all points; those where `du` vanishes are enough. -/
structure IsDeformation (S : SpectralCurve x ℓ A B d) (x' ℓ' : ℂ → X → ℂ) {n : ℕ}
    (γ : Fin n → ℝ → X) : Prop where
  /-- The family starts with the first function of the curve. -/
  x_zero : x' 0 = x
  /-- It starts with the second function too. -/
  ℓ_zero : ℓ' 0 = ℓ
  /-- The first function depends holomorphically on `t`. -/
  isFamily : IsFamily x'
  /-- Away from the ramification points there are flows with fixed values of `u`. -/
  exists_isFlow : ∀ r ∉ S.ramification, ∃ φ, IsFlow x' r φ
  /-- At a ramification point `m` is holomorphic and not zero, and `dv` does not vanish. -/
  regular : ∀ a ∈ S.ramification, AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) a).symm)
    (extChartAt 𝓘(ℂ) a a) ∧ x a ≠ 0 ∧ S.dv a ≠ 0
  /-- The paths are smooth. -/
  contMDiff : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ k)
  /-- They miss the ramification points. -/
  notMem : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ k t ∉ S.ramification
  /-- The form is the integral of the Bergman kernel. -/
  form_eq : ∀ a ∈ S.ramification, logDeriv (fun t => ℓ' t a) 0 * S.du a -
    logDeriv (fun t => x' t a) 0 / d * S.dv a = ∑ k, integralAlong (S.bergman a) (γ k)

/-- The Bergman kernel at the points that start at `p` and `q` and move along `φ` and `ψ`, in the
charts there. -/
def movedBergman (S : SpectralCurve x ℓ A B d) (p q : X) (φ ψ : ℂ × ℂ → ℂ) (t : ℂ) : ℂ :=
  chartCoeff (fun r => chartCoeff (S.bergman r) q (ψ (t, extChartAt 𝓘(ℂ) q q))) p
    (φ (t, extChartAt 𝓘(ℂ) p p)) * deriv (fun z => φ (t, z)) (extChartAt 𝓘(ℂ) p p) *
      deriv (fun z => ψ (t, z)) (extChartAt 𝓘(ℂ) q q)

variable {S : SpectralCurve x ℓ A B d} {x' ℓ' : ℂ → X → ℂ} {n : ℕ} {γ : Fin n → ℝ → X} {p q : X}
  {φ ψ : ℂ × ℂ → ℂ}

/-- At fixed values of `u` the derivative of the Bergman kernel in a family of spectral curves is
minus the integral of `ω^0_3` over the chain. -/
theorem IsDeformation.hasDerivAt (hS : IsDeformation S x' ℓ' γ) (hpq : p ≠ q)
    (hp : p ∉ S.ramification) (hq : q ∉ S.ramification) (hφ : IsFlow x' p φ) (hψ : IsFlow x' q ψ) :
    HasDerivAt (movedBergman S p q φ ψ)
      (-∑ k, integralAlong (fun r => S.form 0 3 ![r, p, q]) (γ k)) 0 := by
  obtain ⟨rfl, rfl, h1, h2, h3, h4, h5, h6⟩ := hS
  exact hasDerivAt_bergman S (fun a ha => (h3 a ha).2.2) (fun a ha => ⟨(h3 a ha).1, (h3 a ha).2.1⟩)
    h1 h2 h4 h5 h6 hpq hp hq hφ hψ

end RefinedNotions.TopologicalRecursion

end
