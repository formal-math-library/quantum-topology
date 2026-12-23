import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Topology.VectorBundle.Constructions


open Bundle Filter Set TopologicalSpace
open scoped Manifold

noncomputable section

namespace RiemannSurface

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]

structure KFoldDifferential (k : ℤ) where
  localCoeff : atlas ℂ X → ℂ → ℂ
  meromorphicOn : ∀ e : atlas ℂ X,
    MeromorphicOn (localCoeff e) (e : OpenPartialHomeomorph X ℂ).target
  pullback_eq : ∀ e e' : atlas ℂ X,
    localCoeff e' =ᶠ[codiscreteWithin (e'.1.symm.trans e.1).source]
      fun z => localCoeff e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z ^ k

variable {X}

def KFoldDifferential.order {k : ℤ} (ω : KFoldDifferential X k) (P : X) : WithTop ℤ :=
  meromorphicOrderAt (ω.localCoeff ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩) (chartAt ℂ P P)

end RiemannSurface

namespace Bundle.Pullback

variable {G H X F : Type*} {E : X → Type*} [Monoid G] [MulAction G H]

abbrev mulActionOfInvariant (p : H → X) (hp : ∀ (γ : G) (h : H), p (γ • h) = p h) :
    MulAction G (TotalSpace F (p *ᵖ E)) where
  smul γ v := ⟨γ • v.proj, cast (congrArg E (hp γ v.proj).symm) v.snd⟩
  one_smul v := TotalSpace.ext (one_smul G v.proj) (cast_heq _ _)
  mul_smul γ γ' v := TotalSpace.ext (mul_smul γ γ' v.proj)
    ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)

end Bundle.Pullback

structure AutomorphyFactor (G M : Type*) [Group G] [MulAction G M] [TopologicalSpace M]
    [ChartedSpace ℂ M] where
  toFun : G → M → ℂˣ
  mdifferentiable : ∀ γ : G, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ => (toFun γ τ : ℂ)
  cocycle : ∀ (γ γ' : G) (τ : M), toFun (γ' * γ) τ = toFun γ' (γ • τ) * toFun γ τ

def canonicalAutomorphyFactor {G M : Type*} [SMul G M] [TopologicalSpace M] [ChartedSpace ℂ M]
    (γ : G) (τ : M) : ℂ :=
  mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun z : M => γ • z) τ (1 : ℂ)

namespace AutomorphyFactor

variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [ChartedSpace ℂ M]

def ker (j : AutomorphyFactor G M) : Subgroup G where
  carrier := {γ | ∀ τ, j.toFun γ τ = 1}
  one_mem' τ := by
    have h := j.cocycle 1 1 τ
    simp only [mul_one, one_smul, left_eq_mul] at h
    exact h
  mul_mem' {a b} ha hb τ := by
    have ha' : ∀ τ, j.toFun a τ = 1 := ha
    have hb' : ∀ τ, j.toFun b τ = 1 := hb
    simp only [j.cocycle, ha', hb', mul_one]
  inv_mem' {γ} hγ τ := by
    have hγ' : ∀ τ, j.toFun γ τ = 1 := hγ
    have h1 : ∀ τ, j.toFun 1 τ = 1 := fun τ => by
      have h := j.cocycle 1 1 τ
      simp only [mul_one, one_smul, left_eq_mul] at h
      exact h
    have h := (j.cocycle γ⁻¹ γ τ).symm
    simp only [hγ', one_mul, mul_inv_cancel, h1] at h
    exact h

end AutomorphyFactor
