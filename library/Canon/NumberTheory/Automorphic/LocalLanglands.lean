import Canon.NumberTheory.Automorphic.LGroup.Pinning
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible
import Canon.NumberTheory.Automorphic.AdmissibleRepresentation.Global
import Canon.NumberTheory.LocalField.Unramified
import Mathlib.Analysis.Fourier.FourierTransform

noncomputable section
open MeasureTheory ValuativeRel
open scoped TensorProduct Classical

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

namespace Representation
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V]

/-- `det(1 - q^{-s} ρ(Fr) | V^I)⁻¹` for `ρ` a representation of `W`, `I ≤ W` (inertia), `Fr ∈ W`
(Frobenius); `1` if `ρ(Fr)` does not preserve `V^I` (never, when `Fr` normalises `I`).
See more: getz-hahn, §10.8, eq. (10.8.1), p. 51.
Catalogue: nt-def-local-langlands-l-function. -/
def inertiaLFactor (ρ : Representation ℂ W V) (I : Subgroup W) (Fr : W) (q : ℕ) (s : ℂ) : ℂ :=
  if h : ∀ v ∈ invariants (ρ.comp I.subtype), ρ Fr v ∈ invariants (ρ.comp I.subtype) then
    (LinearMap.det (1 - ((q : ℂ) ^ (-s)) • (ρ Fr).restrict h))⁻¹
  else 1
end Representation
namespace IsNonarchimedeanLocalField
/-- `I_K × U ⊆ W'_K = W_K × SL₂(ℂ)`: inertia `I_K ∩ W_K` (fixing `K^un`) times `U = {(1 x; 0 1)}`.
See more: getz-hahn, §10.8, eq. (10.8.1), p. 51.
Catalogue: nt-def-local-langlands-l-function. -/
def weilDeligneInertia : Subgroup (WeilDeligneGroup K Ks) :=
  ((IntermediateField.maxUnramified 𝒪[K] K Ks).fixingSubgroup.comap (weilGroup K Ks).subtype).prod
    (Subgroup.closure
      {g | (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0})

/-- `Fr = (Frob, diag(q^{-1/2}, q^{1/2})) ∈ W'_K`, `Frob ∈ W_K` chosen acting on `K^un` as the
arithmetic `Frob_K` (`1` if none): `diag(|Frob|^{1/2}, |Frob|^{-1/2})` gives the WD Frobenius.
See more: getz-hahn, §10.8, eq. (10.8.1), p. 51.
Catalogue: nt-def-local-langlands-l-function. -/
def weilDeligneFrobenius : WeilDeligneGroup K Ks :=
  (if h : ∃ w : weilGroup K Ks, ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
      (w : Ks ≃ₐ[K] Ks) x = (frobeniusMaxUnramified K Ks x : Ks) then h.choose else 1,
    ⟨!![((Real.sqrt (Nat.card 𝓀[K]) : ℝ) : ℂ)⁻¹, 0; 0, ((Real.sqrt (Nat.card 𝓀[K]) : ℝ) : ℂ)], by
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2
        (Real.sqrt_pos.2 (by exact_mod_cast Nat.card_pos)).ne')⟩)

/-- `L(s, r∘φ) = det(1 - q^{-s} (r∘φ)(Fr) | V^{I_K × U})⁻¹`, `φ : W'_K → ^L G`, `q = |𝓀[K]|`.
See more: getz-hahn, §10.8, eq. (10.8.1), p. 51.
Catalogue: nt-def-local-langlands-l-function. -/
def localLFunction {L V : Type*} [Group L] [AddCommGroup V] [Module ℂ V]
    (r : Representation ℂ L V) (φ : WeilDeligneGroup K Ks →* L) (s : ℂ) : ℂ :=
  Representation.inertiaLFactor (r.comp φ) (weilDeligneInertia K Ks) (weilDeligneFrobenius K Ks)
    (Nat.card 𝓀[K]) s

/-- Tate's `L(s, χ)`, `χ : K^× → ℂ^×`: `inertiaLFactor` with inertia `𝒪_K^×`, Frobenius a chosen
uniformiser `ϖ` (`ϖ ↦ Frob_K`): `(1 - χ(ϖ)q^{-s})⁻¹` for unramified `χ`, else `1`.
See more: getz-hahn, §10.8, eq. (10.8.2), p. 51.
Catalogue: nt-def-local-epsilon-factor. -/
def quasiCharacterLFactor (χ : Kˣ →* ℂˣ) (s : ℂ) : ℂ :=
  Representation.inertiaLFactor
    ((Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ).toRingHom.toMonoidHom.comp
      ((Units.coeHom ℂ).comp χ))
    ((normalizedAbsValue K).toMonoidWithZeroHom.toMonoidHom.comp (Units.coeHom K)).ker
    (if h : ∃ ϖ : Kˣ, normalizedAbsValue K ϖ = (Nat.card 𝓀[K] : NNReal)⁻¹ then h.choose else 1)
    (Nat.card 𝓀[K]) s

/-- `x ↦ f(x)χ(x)|x|^{s-1}`: `Z(f, χ|·|^s) = ∫_{K^×} f χ |·|^s d^×x` against `dx = |x| d^×x`.
See more: getz-hahn, §10.8, eq. (10.8.2), p. 51.
Catalogue: nt-def-local-epsilon-factor. -/
def tateIntegrand (χ : Kˣ →* ℂˣ) (s : ℂ) (f : K → ℂ) (x : K) : ℂ :=
  if h : x = 0 then 0 else f x * χ (Units.mk0 x h) * ((normalizedAbsValue K x : ℝ) : ℂ) ^ (s - 1)

variable [MeasurableSpace K]

/-- `E` is entire and, where both zeta integrals converge (`f ∈ S(K)`, `f̂(y) = ∫ f(x)ψ(xy)dx`),
`Z(f̂, χ⁻¹|·|^{1-s}) / L(1-s, χ⁻¹) = E(s) · Z(f, χ|·|^s) / L(s, χ)`. `μ`, `ψ`, `χ` are
unrestricted: the source's setting is `μ` Haar, `ψ` nontrivial continuous, `χ` continuous; off it
the predicate may hold for many `E` (for `μ = 0`, for every entire `E`).
See more: getz-hahn, §10.8, eq. (10.8.2), p. 51.
Catalogue: nt-def-local-epsilon-factor. -/
def IsLocalEpsilonFactor (μ : Measure K) (ψ : AddChar K Circle) (χ : Kˣ →* ℂˣ) (E : ℂ → ℂ) : Prop :=
  Differentiable ℂ E ∧ ∀ (s : ℂ), ∀ f ∈ compactlySupportedLocallyConstant K ℂ,
    Integrable (tateIntegrand K χ s f) μ →
    Integrable (tateIntegrand K χ⁻¹ (1 - s) fun y => Fourier.fourierIntegral ψ μ f (-y)) μ →
    (∫ x, tateIntegrand K χ⁻¹ (1 - s) (fun y => Fourier.fourierIntegral ψ μ f (-y)) x ∂μ) /
        quasiCharacterLFactor K χ⁻¹ (1 - s) =
      E s * ((∫ x, tateIntegrand K χ s f x ∂μ) / quasiCharacterLFactor K χ s)

/-- `ε(s, χ, ψ, dx)`, `χ` a quasi-character of `K^×`, `dx = μ`: a chosen `IsLocalEpsilonFactor`
function, `0` if none. It is unique for `μ` Haar, `ψ` nontrivial continuous and `χ` continuous
(Tate; identity theorem); otherwise (e.g. `μ = 0`) it is an unspecified choice.
See more: getz-hahn, §10.8, eq. (10.8.2), p. 51.
Catalogue: nt-def-local-epsilon-factor. -/
def localEpsilonFactor (μ : Measure K) (ψ : AddChar K Circle) (χ : Kˣ →* ℂˣ) (s : ℂ) : ℂ :=
  if h : ∃ E, IsLocalEpsilonFactor K μ ψ χ E then h.choose s else 0

end IsNonarchimedeanLocalField
/-- The tensor product representation `(g, h) ↦ g ⊗ h` of `GL_m(ℂ) × GL_n(ℂ)` on `ℂ^m ⊗ ℂ^n`.
See more: getz-hahn, §10.8, unnumbered, p. 52.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 187.
See more: arthur-intro-trace-formula, §26, unnumbered, p. 187.
Catalogue: nt-def-rankin-selberg-l-function-2. -/
def Matrix.GeneralLinearGroup.tensorProductRep (m n : ℕ) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) :=
  Representation.tprod
    (((Units.coeHom _).comp Matrix.GeneralLinearGroup.toLin.toMonoidHom).comp (MonoidHom.fst _ _))
    (((Units.coeHom _).comp Matrix.GeneralLinearGroup.toLin.toMonoidHom).comp (MonoidHom.snd _ _))
