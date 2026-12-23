import Canon.NumberTheory.Automorphic.TraceFormula.Setup

noncomputable section

open MeasureTheory

namespace MulEquiv

variable {Γ A B : Type*} [Group Γ] [Group A] [Group B] [MulDistribMulAction Γ A]
  [MulDistribMulAction Γ B]

/-- The cocycle `α(σ) = ψ ∘ σ(ψ)⁻¹ ∈ Aut(G*)` of an isomorphism `ψ : G → G*` over `F̄`, on the
groups `A = G(F̄)` and `B = G*(F̄)` with their actions of `Γ = Gal(F̄/F)`: the Galois conjugate is
`σ(ψ) = σ ∘ ψ ∘ σ⁻¹`, so `α(σ)(y) = ψ(σ • ψ⁻¹(σ⁻¹ • y))`. `ψ` is an inner twist when every `α(σ)`
is inner, i.e. in `Int(G*)`; then `σ ↦ α(σ)` is a `1`-cocycle, with class in `H¹(F, Int(G*))`.
See more: arthur-intro-trace-formula, §3, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §3, unnumbered.
Catalogue: nt-con-inner-form. -/
def innerTwistCocycle (ψ : A ≃* B) (σ : Γ) : MulAut B :=
  ψ.symm.trans ((MulDistribMulAction.toMulAut Γ A σ).trans ψ) *
    (MulDistribMulAction.toMulAut Γ B σ)⁻¹

end MulEquiv

namespace MeasureTheory.QuotientHaarData

variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  {S : Subgroup H}

/-- The orbital integral `f_G(γ) = ∫_{G_γ(𝔸)\G(𝔸)} f(x⁻¹ γ x) dx` over the right cosets `S\H` of a
subgroup `S` centralising `γ` (the source's connected centraliser `G_γ(𝔸)` in `H = G(𝔸)`), for the
quotient measure `μ.quot`. The integrand `Sx ↦ f(x⁻¹ γ x)` is well defined because `S` centralises
`γ`. The value is `0` when the integrand is not integrable.
See more: arthur-intro-trace-formula, §16, p. 91, unnumbered (reformulation of formula (11.9)).
Catalogue: nt-con-orbital-integral. -/
def centralizerOrbitalIntegral (μ : QuotientHaarData H S) (γ : H)
    (hS : S ≤ Subgroup.centralizer {γ}) (f : H → ℂ) : ℂ :=
  ∫ q, Quotient.lift (s := QuotientGroup.rightRel S) (fun x => f (x⁻¹ * γ * x)) (fun x y h => by
    have hc : γ * (y * x⁻¹) = y * x⁻¹ * γ :=
      Subgroup.mem_centralizer_iff.mp (hS (QuotientGroup.rightRel_apply.mp h)) γ rfl
    congr 1
    calc x⁻¹ * γ * x = y⁻¹ * (y * x⁻¹ * γ) * x := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = y⁻¹ * γ * y := by
        rw [← hc]; simp only [mul_assoc, inv_mul_cancel, mul_one]) q ∂μ.quot

/-- The volume `a_G(γ) = vol(Γ_γ\H_γ)` (in §16, `vol(G_γ(F)\G_γ(𝔸)¹)`): the total mass of the
quotient measure `μ.quot` on the right cosets `S\H`, for `H = H_γ` and `S = Γ_γ`; `∞` if infinite.
See more: arthur-intro-trace-formula, §16, p. 91, unnumbered (reformulation of formula (11.9)).
See more: arthur-intro-trace-formula, §3, unnumbered (leading into equation (3.1)).
See more: clay-harmonic-analysis-trace-formula, §3, unnumbered (leading into equation (3.1)).
Catalogue: nt-con-orbital-integral, nt-not-orbital-integral. -/
def covolume (μ : QuotientHaarData H S) : ENNReal :=
  μ.quot Set.univ

end MeasureTheory.QuotientHaarData

namespace Representation

variable {H V W : Type*} [Group H] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℂ W]

/-- The multiplicity `a_G(π) = a_Γ^H(π) = dim Hom_H(π, ρ)` of `π` in `ρ`, for the source's
`ρ = R_Γ` on `L²(Γ\H)` (`TraceFormula.quotientRegularRep`): the dimension, a cardinal, of the space
of continuous linear `T : V → W` with `T ∘ π(h) = ρ(h) ∘ T` for every `h ∈ H`.
See more: arthur-intro-trace-formula, §3, unnumbered (leading into equation (3.1)).
See more: clay-harmonic-analysis-trace-formula, §3, unnumbered (leading into equation (3.1)).
Catalogue: nt-not-orbital-integral. -/
def continuousMultiplicity (π : Representation ℂ H V) (ρ : Representation ℂ H W) : Cardinal :=
  Module.rank ℂ ({ carrier := {T : V →L[ℂ] W | ∀ h v, T (π h v) = ρ h (T v)}
                   zero_mem' := fun _ _ => by simp only [zero_apply, map_zero]
                   add_mem' := fun {S T} hS hT h v => by
                     simp only [add_apply, hS h v, hT h v, map_add]
                   smul_mem' := fun c T hT h v => by
                     simp only [smul_apply, hT h v, map_smul] } :
                   Submodule ℂ (V →L[ℂ] W))

end Representation

namespace TraceFormula

/-- `f*` matches `f` (Jacquet–Langlands): for every class `γ* ∈ reg`, `f*_{G*}(γ*) = f_G(γ)`
whenever `γ*` is the image `star γ` of `γ`, and `f*_{G*}(γ*) = 0` if `γ* ∉ ell`. Here `fG = f_G`,
`fG' = f*_{G*}` are the orbital integrals (or the characters) of `f`, `f*` on the classes
`C = Γ(G)`, `C' = Γ(G*)` (or on `Π(G)`, `Π(G*)`). At `v ∈ V`, (3.2): `reg = Γ_reg(G*_v)`,
`ell = Γ_ell(G*_v)`; at `v ∉ V`, (3.1′): `reg = ell = univ`, for classes and for
representations; globally, (3.3): `reg = univ`, `ell = range star`.
See more: arthur-intro-trace-formula, equation (3.2).
See more: clay-harmonic-analysis-trace-formula, equations (3.1')-(3.2), p. 19.
See more: arthur-intro-trace-formula, equation (3.3).
See more: clay-harmonic-analysis-trace-formula, equation (3.3), p. 19.
Catalogue: nt-con-jacquet-langlands-local-matching-function-f-v,
nt-con-global-bijection-of-conjugacy-classes-and-the-matching-funct. -/
def IsMatchingFunction {C C' : Type*} (star : C → C') (ell reg : Set C') (fG : C → ℂ)
    (fG' : C' → ℂ) : Prop :=
  ∀ γ' ∈ reg, (∀ γ, star γ = γ' → fG' γ' = fG γ) ∧ (γ' ∉ ell → fG' γ' = 0)

/-- The global function `f* = ∏_v f*_v`: `x ↦ ∏_v f*_v(x_v)` on `∏_v G*(ℚ_v)`, a finite product
when almost all factors are `1` (as on `G*(𝔸)` when `f*_v = 1_{K_v}` for almost all `v`), and `1`
by the `∏ᶠ` convention otherwise.
See more: arthur-intro-trace-formula, equation (3.3).
See more: clay-harmonic-analysis-trace-formula, equation (3.3), p. 19.
Catalogue: nt-con-global-bijection-of-conjugacy-classes-and-the-matching-funct. -/
def productFunction {ι : Type*} {G : ι → Type*} (f : ∀ v, G v → ℂ) (x : ∀ v, G v) : ℂ :=
  ∏ᶠ v, f v (x v)

end TraceFormula
