import Canon.NumberTheory.Automorphic.TraceFormula.InnerFormComparison
import Canon.RepresentationTheory.Endoscopy.BaseChange
import Mathlib.Algebra.BigOperators.Expect

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LGroup

variable {Ghat Γ Γv : Type*} [Group Ghat] [Group Γ] [Group Γv] (ρ : Γ →* MulAut Ghat)

/-- The embedding `ᴸG_v = Ĝ ⋊ Γ_v → ᴸG = Ĝ ⋊ Γ`, `(g, w) ↦ (g, e(w))`, of L-groups induced by an
embedding `e : Γ_v → Γ` of the local Galois (or Weil) group; it is the identity on `Ĝ`.
See more: arthur-intro-trace-formula, §26, unnumbered.
Catalogue: nt-con-conjugacy-class-of-embeddings-of-a-local-l-group-into-the-gl. -/
def localEmbedding (e : Γv →* Γ) : Ghat ⋊[ρ.comp e] Γv →* Ghat ⋊[ρ] Γ :=
  SemidirectProduct.map (MonoidHom.id Ghat) e fun _ => MonoidHom.ext fun _ => rfl

/-- The conjugacy class of embeddings `ᴸG_v → ᴸG` induced by the `Γ`-conjugacy class of `e`: the
maps `Int(γ) ∘ ι_e`, `γ ∈ Γ` (`ι_{γeγ⁻¹}` once the local L-groups are identified).
See more: arthur-intro-trace-formula, §26, unnumbered.
Catalogue: nt-con-conjugacy-class-of-embeddings-of-a-local-l-group-into-the-gl. -/
def localEmbeddingClass (e : Γv →* Γ) : Set (Ghat ⋊[ρ.comp e] Γv →* Ghat ⋊[ρ] Γ) :=
  Set.range fun γ : Γ =>
    (MulAut.conj (SemidirectProduct.inr γ)).toMonoidHom.comp (localEmbedding ρ e)

/-- Borel's dual group of `G = R_{E/F}(G'_E)`: the functions `g : Γ_F → Ĝ'` with `g(στ) = σg(τ)`
for `σ ∈ Γ_E` (`ΓE`) and `τ ∈ Γ_F`, under pointwise multiplication.
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, pp. 183-184.
Catalogue: nt-con-restriction-of-scalars-l-homomorphism-for-base-change. -/
def inducedDual (ΓE : Subgroup Γ) : Subgroup (Γ → Ghat) where
  carrier := {g | ∀ σ ∈ ΓE, ∀ τ, g (σ * τ) = ρ σ (g τ)}
  mul_mem' {g h} hg hh σ hσ τ := by simp only [Pi.mul_apply, hg σ hσ τ, hh σ hσ τ, map_mul]
  one_mem' σ _ τ := by simp only [Pi.one_apply, map_one]
  inv_mem' {g} hg σ hσ τ := by simp only [Pi.inv_apply, hg σ hσ τ, map_inv]

/-- The L-action of `Γ_F` on Borel's dual group `Ĝ`: `(τ₁g)(τ) = g(ττ₁)`.
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, pp. 183-184.
Catalogue: nt-con-restriction-of-scalars-l-homomorphism-for-base-change. -/
def inducedAction (ΓE : Subgroup Γ) : Γ →* MulAut (inducedDual ρ ΓE) where
  toFun τ₁ :=
    { toFun := fun g => ⟨fun τ => g.1 (τ * τ₁), fun σ hσ τ => by
        simpa only [mul_assoc] using g.2 σ hσ (τ * τ₁)⟩
      invFun := fun g => ⟨fun τ => g.1 (τ * τ₁⁻¹), fun σ hσ τ => by
        simpa only [mul_assoc] using g.2 σ hσ (τ * τ₁⁻¹)⟩
      left_inv := fun g => Subtype.ext <| funext fun τ => by
        simp only [inv_mul_cancel_right]
      right_inv := fun g => Subtype.ext <| funext fun τ => by
        simp only [mul_inv_cancel_right]
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun g => Subtype.ext <| funext fun τ =>
    show g.1 (τ * 1) = g.1 τ by rw [mul_one]
  map_mul' τ₁ τ₂ := MulEquiv.ext fun g => Subtype.ext <| funext fun τ =>
    show g.1 (τ * (τ₁ * τ₂)) = g.1 (τ * τ₁ * τ₂) by rw [mul_assoc]

/-- The base change L-homomorphism `ᴸG' → ᴸG`, `G = R_{E/F}(G'_E)`: `(g', w) ↦ (g, w)` with
`g(τ) = τg'` (`ρ(τ) g'`), `τ ∈ Γ_F`.
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, pp. 183-184.
Catalogue: nt-con-restriction-of-scalars-l-homomorphism-for-base-change. -/
def baseChangeHom (ΓE : Subgroup Γ) : Ghat ⋊[ρ] Γ →* inducedDual ρ ΓE ⋊[inducedAction ρ ΓE] Γ :=
  SemidirectProduct.map
    { toFun := fun g => ⟨fun τ => ρ τ g, fun σ _ τ =>
        show ρ (σ * τ) g = ρ σ (ρ τ g) by rw [map_mul, MulAut.mul_apply]⟩
      map_one' := Subtype.ext <| funext fun τ => show ρ τ 1 = 1 from map_one _
      map_mul' := fun g h => Subtype.ext <| funext fun τ =>
        show ρ τ (g * h) = _ from map_mul _ g h }
    (MonoidHom.id Γ) fun w => MonoidHom.ext fun g => Subtype.ext <| funext fun τ => by
      set_option linter.unusedSimpArgs false in
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk,
        MonoidHom.coe_coe, Function.comp_apply, inducedAction, MonoidHom.id_apply, MulEquiv.coe_mk,
        Equiv.coe_fn_mk, map_mul, map_inv, MulAut.mul_apply, MulAut.inv_apply,
        MulEquiv.symm_apply_apply]

end LGroup

namespace MeasureTheory

variable {G E : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The twisted orbital integral `∫_{G_{θγ}\G} f(x⁻¹γθ(x)) dx` for an automorphism `θ` of `G`,
`G_{θγ} = {x | x⁻¹γθ(x) = γ}` (`Int(γ) ∘ θ = id`), `dx = μ` on the right cosets `G_{θγ}\G`.
See more: arthur-intro-trace-formula, §26, unnumbered.
Catalogue: nt-con-twisted-orbital-integral. -/
def twistedOrbitalIntegral (θ : MulAut G) (γ : G)
    (μ : Measure (Quotient (QuotientGroup.rightRel
      (MonoidHom.eqLocus (MulAut.conj γ * θ).toMonoidHom (MonoidHom.id G))))) (f : G → E) : E :=
  ∫ x, Quotient.lift (fun x => f (x⁻¹ * γ * θ x)) (fun a b hab => by
    have hs : γ * θ (b * a⁻¹) * γ⁻¹ = b * a⁻¹ := QuotientGroup.rightRel_apply.mp hab
    have h1 : θ (b * a⁻¹) = γ⁻¹ * (b * a⁻¹) * γ :=
      calc θ (b * a⁻¹) = γ⁻¹ * (γ * θ (b * a⁻¹) * γ⁻¹) * γ := by group
        _ = _ := by rw [hs]
    have h2 : θ b = θ (b * a⁻¹) * θ a := by rw [← map_mul, inv_mul_cancel_right]
    show f (a⁻¹ * γ * θ a) = f (b⁻¹ * γ * θ b)
    rw [h2, h1]
    congr 1
    group) x ∂μ

end MeasureTheory

namespace TraceFormula

/-- The spectral side `Σ_{π^θ = π} m(π) tr(π(f) ∘ θ)` of the twisted trace formula (`θP π = π^θ`,
`m` the multiplicities, `twTr π f = tr(π(f) ∘ θ)`), summed over the `θ`-stable `π`.
See more: arthur-intro-trace-formula, §26, unnumbered.
Catalogue: nt-con-twisted-trace-formula. -/
def twistedSpectralSide {P H : Type*} (θP : P → P) (m : P → ℕ) (twTr : P → H → ℂ) (f : H) : ℂ :=
  ∑' π : Function.fixedPoints θP, (m π : ℂ) * twTr π f

/-- The geometric side `Σ_{γ ∈ R} vol(γ) ∫_{G_{θγ}\G} f(x⁻¹γθ(x)) dx` of the twisted trace formula
(compact quotient), over representatives `R` of the `θ`-twisted classes of `G(F)` in `G = G(𝔸)`,
`vol γ = vol(G_{θγ}(F)\G_{θγ}(𝔸))`.
See more: arthur-intro-trace-formula, §26, unnumbered.
Catalogue: nt-con-twisted-trace-formula. -/
def twistedGeometricSide {G : Type*} [Group G] [MeasurableSpace G] (θ : MulAut G) (R : Set G)
    (vol : G → ℝ) (μ : ∀ γ : G, Measure (Quotient (QuotientGroup.rightRel
      (MonoidHom.eqLocus (MulAut.conj γ * θ).toMonoidHom (MonoidHom.id G))))) (f : G → ℂ) : ℂ :=
  ∑' γ : R, (vol γ : ℂ) * twistedOrbitalIntegral θ γ (μ γ) f

/-- `I^E_M(π, f)` for base change: the average `|Ξ|⁻¹ Σ_ξ Î_{M'}(τ ⊗ ξ, f')` over the characters
`ξ ∈ Ξ` from `η` (`ξ • τ = τ ⊗ ξ`, `I' = Î_{M'}`, `fPrime f = f'`), `π` the base change of `τ`.
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered.
Catalogue: nt-con-endoscopic-terms-for-base-change. -/
def endoscopicSpectralTerm (Ξ : Type*) {P' H H' : Type*} [Group Ξ] [Fintype Ξ] [MulAction Ξ P']
    (I' : P' → H' → ℂ) (fPrime : H → H') (τ : P') (f : H) : ℂ :=
  𝔼 ξ : Ξ, I' (ξ • τ) (fPrime f)

/-- `a^{M,E}(π)` for base change: the average `|Ξ|⁻¹ Σ_ξ a^{M'}(τ ⊗ ξ)` (`a' = a^{M'}`).
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered.
Catalogue: nt-con-endoscopic-terms-for-base-change. -/
def endoscopicSpectralCoefficient (Ξ : Type*) {P' : Type*} [Group Ξ] [Fintype Ξ] [MulAction Ξ P']
    (a' : P' → ℂ) (τ : P') : ℂ :=
  𝔼 ξ : Ξ, a' (ξ • τ)

end TraceFormula

namespace ConjClasses

variable {G Gbar Gs Gsbar : Type*} [Group G] [Group Gbar] [Group Gs] [Group Gsbar]

/-- `Δ_reg(G(k))`: the stable classes of strongly regular elements (`reg`) of `G(k)`, i.e. the
`G(k̄)`-conjugacy classes of `ι(γ)`, `γ ∈ G(k)_reg`, `ι : G(k) → G(k̄)`.
See more: arthur-intro-trace-formula, §27, p. 193, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered.
Catalogue: nt-con-the-canonical-injection-of-stable-conjugacy-classes-from-g-k. -/
def stableReg (ι : G →* Gbar) (reg : Set G) : Set (ConjClasses Gbar) :=
  Set.image (fun γ => ConjClasses.mk (ι γ)) reg

/-- `δ ↦ δ*`, `Δ_reg(G(k)) → Δ_reg(G*(k))` for an inner twist `ψ : G → G*` (`ψ : G(k̄) ≃ G*(k̄)`):
the `G*(k̄)`-class of `ψ(δ)`, which lies in `Δ_reg(G*(k))` by Steinberg's theorem (`hψ`).
See more: arthur-intro-trace-formula, §27, p. 193, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered.
Catalogue: nt-con-the-canonical-injection-of-stable-conjugacy-classes-from-g-k. -/
def innerTwistTransfer (ι : G →* Gbar) (reg : Set G) (ιs : Gs →* Gsbar) (regS : Set Gs)
    (ψ : Gbar ≃* Gsbar)
    (hψ : Set.MapsTo (ConjClasses.map ψ.toMonoidHom) (stableReg ι reg) (stableReg ιs regS))
    (δ : stableReg ι reg) : stableReg ιs regS :=
  ⟨ConjClasses.map ψ.toMonoidHom δ, hψ δ.2⟩

end ConjClasses
