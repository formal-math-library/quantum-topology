import Canon.NumberTheory.Automorphic.TraceFormula.Invariant
import Canon.RepresentationTheory.Endoscopy.SpectralTransfer

noncomputable section

namespace Endoscopy

variable {W : Type*} [Group W] {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
  {ρG : W →* MulAut Ghat}

/-- `Z(H)^Γ` for `H ≤ Ĝ`, `Γ` acting by conjugation through an L-subgroup `ℳ ≤ ᴸG`: the `z ∈ H`
commuting with `H` and with `ℳ` (for `ℳ = ℳ'`, the groups `Z(Ĝ)^Γ`, `Z(M̂)^Γ` of `E_{M'}(G)`).
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 224).
See more: arthur-intro-trace-formula, §29, p. 224, prose.
Catalogue: nt-con-the-family-em-g-of-global-endoscopic-data-for-g-induced-from. -/
def fixedCenter (ℳ : Subgroup (Ghat ⋊[ρG] W)) (H : Subgroup Ghat) : Subgroup Ghat :=
  H ⊓ Subgroup.centralizer (H : Set Ghat) ⊓
    (Subgroup.centralizer (ℳ : Set (Ghat ⋊[ρG] W))).comap SemidirectProduct.inl

/-- `Ĝ_{s} = Cent(s, Ĝ)°`, the connected centralizer of `s` in `Ĝ`: the dual group `Ĝ'` of the
member of `E_{M'}(G)` attached to `s' = s`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 224).
See more: arthur-intro-trace-formula, §29, p. 224, prose.
Catalogue: nt-con-the-family-em-g-of-global-endoscopic-data-for-g-induced-from. -/
def connectedCentralizer (s : Ghat) : Subgroup Ghat :=
  (fun K : Subgroup Ghat => (Subgroup.connectedComponentOfOne K).map K.subtype)
    (Subgroup.centralizer {s})

/-- `E_{M'}(G)`: the endoscopic data `(G', 𝒢' = ℳ'Ĝ', s', ξ' = id)` for `G` with `s' ∈ s_M Z(M̂)^Γ`
and `Ĝ' = Cent(s', Ĝ)°`, taken up to translation of `s'` by `Z(Ĝ)^Γ`: classes in `Ĝ ⧸ Z(Ĝ)^Γ`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 224).
See more: arthur-intro-trace-formula, §29, p. 224, prose.
Catalogue: nt-con-the-family-em-g-of-global-endoscopic-data-for-g-induced-from. -/
def inducedEndoscopicData (ℳ : Subgroup (Ghat ⋊[ρG] W)) (Mhat : Subgroup Ghat) (sM : Ghat) :
    Set (Ghat ⧸ fixedCenter ℳ ⊤) :=
  QuotientGroup.mk '' {s | sM⁻¹ * s ∈ fixedCenter ℳ Mhat}

/-- `E^0_{M'}(G)`: `E_{M'}(G) − {G*}` if `G` is quasisplit (`qs`), `E_{M'}(G)` otherwise; `G*` is
the class of a central `s'` (`Ĝ' = Ĝ`), at most one class of `E_{M'}(G)`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 224).
See more: arthur-intro-trace-formula, §29, p. 224, prose.
Catalogue: nt-con-the-family-em-g-of-global-endoscopic-data-for-g-induced-from. -/
def inducedEndoscopicDataZero (qs : Prop) [Decidable qs] (ℳ : Subgroup (Ghat ⋊[ρG] W))
    (Mhat : Subgroup Ghat) (sM : Ghat) : Set (Ghat ⧸ fixedCenter ℳ ⊤) :=
  if qs then inducedEndoscopicData ℳ Mhat sM \ QuotientGroup.mk '' (Subgroup.center Ghat : Set Ghat)
  else inducedEndoscopicData ℳ Mhat sM

/-- `ι_{M'}(G, G') = |Z(M̂')^Γ / Z(M̂)^Γ| |Z(Ĝ')^Γ / Z(Ĝ)^Γ|⁻¹` at the class of `s'`
(`M̂' = ℳ' ∩ Ĝ`, `Ĝ' = Cent(s', Ĝ)°`, unchanged when `s'` moves by `Z(Ĝ)^Γ`); an infinite quotient
has order `0`, so `ι = 0` unless `G'` is elliptic.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 224).
See more: arthur-intro-trace-formula, §29, p. 224, unnumbered display.
Catalogue: nt-con-the-coefficient-m-g-g. -/
def endoscopicCoefficient (ℳ : Subgroup (Ghat ⋊[ρG] W)) (Mhat : Subgroup Ghat) :
    Ghat ⧸ fixedCenter ℳ ⊤ → ℚ := fun c =>
  ((fixedCenter ℳ Mhat).relIndex (fixedCenter ℳ (ℳ.comap SemidirectProduct.inl)) : ℚ) /
    Quotient.lift
      (fun s => ((fixedCenter ℳ ⊤).relIndex (fixedCenter ℳ (connectedCentralizer s)) : ℚ))
      (fun a b hab => by
        obtain ⟨z, hz, rfl⟩ : ∃ z, (∀ g, g * z = z * g) ∧ b = a * z := ⟨a⁻¹ * b, fun g =>
          Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp
            (QuotientGroup.leftRel_apply.mp hab)).1).2 g (Subgroup.mem_top g), by group⟩
        have hc : connectedCentralizer (a * z) = connectedCentralizer a := by
          have h : Subgroup.centralizer {a * z} = Subgroup.centralizer {a} := by
            ext g
            rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
              mul_assoc a z g, ← hz g, ← mul_assoc, ← mul_assoc, mul_left_inj]
          unfold connectedCentralizer
          rw [h]
        exact congrArg (fun K => ((fixedCenter ℳ ⊤).relIndex (fixedCenter ℳ K) : ℚ)) hc.symm) c

namespace LanglandsShelstadDatum

variable [TopologicalSpace W] {ι : Type*} {D : ι → Subgroup W}

/-- `G'` is unramified outside `V`: for every place `v ∉ V` its inertia group `I v ≤ D v` acts
trivially on `Ĝ'` (the quasi-split `G'` splits over an extension unramified outside `V`).
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 224).
See more: arthur-intro-trace-formula, §29, p. 224, prose.
Catalogue: nt-con-the-set-eell-g-v-of-elliptic-endoscopic-data-unramified-outs. -/
def IsUnramifiedOutside (I : ι → Subgroup W) (V : Set ι) (E : LanglandsShelstadDatum ρG D) :
    Prop :=
  ∀ v ∉ V, ∀ w ∈ I v, E.ρH w = 1

end LanglandsShelstadDatum

variable (ρG) in
/-- `E_ell(G, V)`: the classes in `E_ell(G)` of elliptic data unramified outside `V`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 224).
See more: arthur-intro-trace-formula, §29, p. 224, prose.
Catalogue: nt-con-the-set-eell-g-v-of-elliptic-endoscopic-data-unramified-outs. -/
def ellipticEndoscopicDataUnramified [TopologicalSpace W] {ι : Type*} (D : ι → Subgroup W)
    (I : ι → Subgroup W) (V : Set ι) : Set (EllipticEndoscopicData ρG D) :=
  {c | ∃ E : {E : LanglandsShelstadDatum ρG D // E.IsElliptic}, Quot.mk _ E = c ∧
    E.1.IsUnramifiedOutside I V}

end Endoscopy

namespace TraceFormula

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- (29.11) `I_M(δ, f) = Σ_{γ ∈ Γ(M_V^Z, ζ_V)} Δ_M(δ, γ) I_M(γ, f)`, for `IM γ = I_M(γ, ·)` on
`H = H(G, V, ζ)` and `Δ δ = Δ_M(δ, ·)`, `δ ∈ D^E(M_V^Z, ζ_V)`.
See more: clay-harmonic-analysis-trace-formula, (29.11).
See more: arthur-intro-trace-formula, §29, p. 224, equation (29.11).
Catalogue: nt-con-the-linear-form-im-f-for-a-levi-subgroup. -/
def transferLinearForm {D Γ : Type*} (Δ : D → Γ →₀ ℂ) (IM : Γ → Module.Dual ℂ H) (δ : D) :
    Module.Dual ℂ H :=
  (Δ δ).sum fun γ c => c • IM γ

/-- (29.12), (29.14) `I^E_M(δ', ·)`: `Σ_{G' ∈ E_{M'}(G)} ι_{M'}(G, G') Ŝ^{G̃'}_{M̃'}(δ', ·)` if `G`
is not quasisplit, `I_M(δ, ·)` if it is (`qs`); `E = E_{M'}(G)`, `ι = ι_{M'}(G, ·)`, `S G'` the
inductively given form, `IMδ = I_M(δ, ·)`.
See more: clay-harmonic-analysis-trace-formula, (29.12), (29.14).
See more: arthur-intro-trace-formula, §29, pp. 224-225, equations (29.12)-(29.14).
Catalogue: nt-con-inductive-definition-of-the-endoscopic-linear-form-im-e-f-an. -/
def endoscopicLinearForm {𝔈 : Type*} (qs : Prop) [Decidable qs] (E : Set 𝔈) (ι : 𝔈 → ℚ)
    (S : 𝔈 → Module.Dual ℂ H) (IMδ : Module.Dual ℂ H) : Module.Dual ℂ H :=
  if qs then IMδ else ∑ᶠ G' ∈ E, (ι G' : ℂ) • S G'

/-- (29.13) `S^G_M(M', δ', ·) = I_M(δ, ·) − Σ_{G' ∈ E^0_{M'}(G)} ι_{M'}(G, G') Ŝ^{G̃'}_{M̃'}(δ', ·)`
for `G` quasisplit, `E0 = E^0_{M'}(G)`.
See more: clay-harmonic-analysis-trace-formula, (29.13).
Catalogue: nt-def-the-linear-form-s-g-m-m-f-quasisplit-case. -/
def stableLinearForm {𝔈 : Type*} (E0 : Set 𝔈) (ι : 𝔈 → ℚ) (S : 𝔈 → Module.Dual ℂ H)
    (IMδ : Module.Dual ℂ H) : Module.Dual ℂ H :=
  IMδ - ∑ᶠ G' ∈ E0, (ι G' : ℂ) • S G'

variable {W : Type*} [Group W] {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
  {ρG : W →* MulAut Ghat}

/-- (29.16) `S^G_M(δ, ·) = S^G_M(M*, δ*, ·)`, `G` quasisplit: (29.13) at `M' = M*` (`s_M = 1`,
`ℳ' = ᴸM ≤ ᴸG`), summed over `E^0_{M*}(G) = E_{M*}(G) − {G*}`; `S G'` the forms at `δ*`.
See more: clay-harmonic-analysis-trace-formula, (29.16).
See more: arthur-intro-trace-formula, §29, p. 225, equation (29.16) and surrounding prose.
Catalogue: nt-con-the-base-case-of-the-induction-stability-of-sm-g-f-and-vanis. -/
def stableLinearFormQuasisplit (LM : Subgroup (Ghat ⋊[ρG] W)) (Mhat : Subgroup Ghat)
    (S : Ghat ⧸ Endoscopy.fixedCenter LM ⊤ → Module.Dual ℂ H) (IMδ : Module.Dual ℂ H) :
    Module.Dual ℂ H :=
  stableLinearForm (Endoscopy.inducedEndoscopicDataZero True LM Mhat 1)
    (Endoscopy.endoscopicCoefficient LM Mhat) S IMδ

/-- `r^{G_v}_{M'_v}(κ') = Σ_{k ∈ Γ_{G-reg}(M_v)} Δ_{M_v}(κ', k) r^{G_v}_{M_v}(k)`, for
`r k = r^{G_v}_{M_v}(k)` (`MeasureTheory.QuotientHaarData.unramifiedWeightedOrbitalIntegral`).
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 226).
Catalogue: nt-def-the-endoscopic-transfer-r-g-v-m-v-v-of-the-weighted-orbital. -/
def weightedOrbitalTransfer {K' K : Type*} (Δ : K' → K →₀ ℂ) (r : K → ℂ) (κ : K') : ℂ :=
  (Δ κ).sum fun k c => c * r k

end TraceFormula
