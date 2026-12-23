import Canon.NumberTheory.ModularForms.Hecke.GammaOne
import Canon.AlgebraicGeometry.AbelianVariety.Hodge
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

open UpperHalfPlane ExtendedUpperHalfPlane MeasureTheory
open scoped MatrixGroups Real

noncomputable section

namespace UpperHalfPlane

/-- The differential `ω_f = 2πi f(τ) dτ` of a function `f` on `ℍ`, as a `ℂ`-linear 1-form on `ℂ`:
`v ↦ 2πi f(z) v` at `z ∈ ℍ`; `f` is extended off `ℍ` by `ofComplex`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-period-lattice. -/
def differentialForm (f : ℍ → ℂ) (z : ℂ) : ℂ →L[ℂ] ℂ :=
  (2 * π * Complex.I * f (ofComplex z)) • ContinuousLinearMap.id ℂ ℂ

end UpperHalfPlane

namespace CuspForm

variable (Γ : Subgroup SL(2, ℤ))

/-- The functional `f ↦ ∫_{τ₁}^{τ₂} ω_f` on `S₂(Γ)`, integrating along the segment `[τ₁, τ₂] ⊆ ℍ`:
an element of `V = S₂(Γ)^∨`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-period-lattice. -/
def segmentPeriod (τ₁ τ₂ : ℍ) : Module.Dual ℂ (CuspForm Γ 2) where
  toFun f := ∫ᶜ z in Path.segment (τ₁ : ℂ) τ₂, differentialForm f z
  map_add' f g := by
    have hi : ∀ h : CuspForm Γ 2,
        CurveIntegrable (differentialForm h) (Path.segment (τ₁ : ℂ) τ₂) := fun h =>
      ContinuousOn.curveIntegrable_of_contDiffOn (s := {z : ℂ | 0 < z.im})
        ((continuousOn_const.mul
          (UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo h)).continuousOn).smul
            continuousOn_const)
        ((AffineMap.contDiff_lineMap _ _).contDiffOn.congr (Path.eqOn_extend_segment _ _))
        fun t => (convex_halfSpace_im_gt 0).segment_subset τ₁.im_pos τ₂.im_pos
          (Path.range_segment (τ₁ : ℂ) τ₂ ▸ Set.mem_range_self t)
    rw [← curveIntegral_add (hi f) (hi g)]
    congr 1
    ext z : 1
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [differentialForm, Pi.add_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← curveIntegral_smul]
    congr 1
    ext z : 1
    simp only [differentialForm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    ring

/-- `φ(f)` for the segment period `φ = ∫_{τ₁}^{τ₂}` is the curve integral of `ω_f`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-period-lattice. -/
@[simp] theorem segmentPeriod_apply (τ₁ τ₂ : ℍ) (f : CuspForm Γ 2) :
    segmentPeriod Γ τ₁ τ₂ f = ∫ᶜ z in Path.segment (τ₁ : ℂ) τ₂, differentialForm f z := rfl

/-- The period map `Γ → V`, `γ ↦ φ_γ`, `φ_γ(f) = ∫_{τ₀}^{γτ₀} ω_f` (along the segment): the period
of the class in `H₁(X_Γ, ℤ)` of the image of a path from `τ₀` to `γτ₀`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-period-lattice. -/
def periodMap (τ₀ : ℍ) (γ : Γ) : Module.Dual ℂ (CuspForm Γ 2) :=
  segmentPeriod Γ τ₀ ((γ : SL(2, ℤ)) • τ₀)

/-- The period lattice `Λ ⊆ V`: the image of `H₁(X_Γ, ℤ)` under `c ↦ (f ↦ ∫_c ω_f)`, i.e. the
`ℤ`-span of the periods `∫_{τ₀}^{γτ₀} ω_f`, `γ ∈ Γ`, `τ₀ ∈ ℍ`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-period-lattice. -/
def homologyPeriodLattice : Submodule ℤ (Module.Dual ℂ (CuspForm Γ 2)) :=
  Submodule.span ℤ (Set.range fun p : ℍ × Γ => periodMap Γ p.1 p.2)

/-- The integral `∫_{τ₀}^{α} ω_f` from `τ₀ ∈ ℍ` to a cusp `α ∈ ℙ¹(ℚ)`: along the vertical ray
`τ₀ + it`, `t > 0`, for `α = ∞`; along the segment `[τ₀, r]` for `α = r ∈ ℚ`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-abel-jacobi-map. -/
def cuspIntegral (f : ℍ → ℂ) (τ₀ : ℍ) (α : OnePoint ℚ) : ℂ :=
  α.elim (∫ t in Set.Ioi (0 : ℝ), differentialForm f (τ₀ + t * Complex.I) Complex.I)
    fun r => ∫ᶜ z in Path.segment (τ₀ : ℂ) (r : ℂ), differentialForm f z

open Classical in
/-- See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-abel-jacobi-map. -/
def cuspPeriod (τ₀ : ℍ) (α : OnePoint ℚ) : Module.Dual ℂ (CuspForm Γ 2) :=
  if h : IsLinearMap ℂ fun f : CuspForm Γ 2 => cuspIntegral f τ₀ α then IsLinearMap.mk' _ h
  else 0

end CuspForm

namespace ModularCurve

open CuspForm

variable (Γ : Subgroup SL(2, ℤ))

/-- The complex torus `V/Λ = S₂(Γ)^∨ / H₁(X_Γ, ℤ)`: the complex points `J_Γ(ℂ)` of the Jacobian.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 28, prose.
Catalogue: nt-con-jacobian-variety-of-a-modular-curve. -/
abbrev JacobianTorus : Type :=
  Module.Dual ℂ (CuspForm Γ 2) ⧸ (homologyPeriodLattice Γ).toAddSubgroup

/-- The Abel–Jacobi integral `x ↦ (f ↦ ∫_{τ₀}^{x} ω_f)` on `ℍ ∪ ℙ¹(ℚ)`, with values in `V`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-abel-jacobi-map. -/
def abelJacobiLift (τ₀ : ℍ) : ExtendedUpperHalfPlane → Module.Dual ℂ (CuspForm Γ 2) :=
  Sum.elim (segmentPeriod Γ τ₀) (cuspPeriod Γ τ₀)

/-- The Abel–Jacobi map `Φ_AJ : X_Γ(ℂ) → V/Λ`, `Φ_AJ(P)(f) = ∫_{τ₀}^{P} ω_f` modulo `Λ`, for the
base point `τ₀ ∈ ℍ`; the path ends at the representative `Quotient.out P ∈ ℍ ∪ ℙ¹(ℚ)` of `P`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-abel-jacobi-map. -/
def abelJacobi (τ₀ : ℍ) (P : CompactCurve Γ) : JacobianTorus Γ :=
  QuotientAddGroup.mk (abelJacobiLift Γ τ₀ (Quotient.out P))

/-- The group `Div⁰(X_Γ)` of divisors `Σ n_P P` of degree `Σ n_P = 0` on `X_Γ`, inside
`Div(X_Γ) = CompactCurve Γ →₀ ℤ`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-abel-jacobi-map. -/
def degreeZeroDivisors : AddSubgroup (CompactCurve Γ →₀ ℤ) :=
  (Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ).ker

/-- The Abel–Jacobi map on divisors, `Φ_AJ(Σ n_P P) = Σ n_P Φ_AJ(P)`, `Div(X_Γ) → V/Λ`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-abel-jacobi-map. -/
def abelJacobiDivisor (τ₀ : ℍ) : (CompactCurve Γ →₀ ℤ) →+ JacobianTorus Γ :=
  Finsupp.liftAddHom fun P => zmultiplesHom _ (abelJacobi Γ τ₀ P)

/-- The Jacobian variety `J_Γ` of `X_Γ` over `ℂ`: a complex abelian variety `A` with a
`ℂ`-isomorphism `Tgt₀(A) ≅ V = S₂(Γ)^∨` carrying `H₁(A, ℤ)` onto `Λ`, so that `A(ℂ) ≅ V/Λ`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 28, prose.
Catalogue: nt-con-jacobian-variety-of-a-modular-curve. -/
structure Jacobian where
  /-- The abelian variety `A`. -/
  variety : ComplexAbelianVariety.{0}
  /-- The isomorphism of its tangent space at `0` with `S₂(Γ)^∨`. -/
  tangentEquiv : variety.obj.V ≃ₗ[ℂ] Module.Dual ℂ (CuspForm Γ 2)
  /-- It carries the lattice `H₁(A, ℤ)` onto the period lattice `Λ`. -/
  mem_periodLattice_iff : ∀ v, tangentEquiv v ∈ homologyPeriodLattice Γ ↔ v ∈ variety.obj.L

/-- The Jacobian `J₀(N)` of `X₀(N)`: `J_Γ` for `Γ = Γ₀(N)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 28, prose.
Catalogue: nt-con-jacobian-variety-of-a-modular-curve. -/
abbrev J0 (N : ℕ) : Type 1 := Jacobian (CongruenceSubgroup.Gamma0 N)

/-- The Jacobian `J₁(N)` of `X₁(N)`: `J_Γ` for `Γ = Γ₁(N)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 28, prose.
Catalogue: nt-con-jacobian-variety-of-a-modular-curve. -/
abbrev J1 (N : ℕ) : Type 1 := Jacobian (CongruenceSubgroup.Gamma1 N)

end ModularCurve
