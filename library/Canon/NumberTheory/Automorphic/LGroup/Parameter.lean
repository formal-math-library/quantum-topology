import Canon.RepresentationTheory.Endoscopy.SpectralTransfer
import Canon.NumberTheory.Automorphic.TraceFormula.RootDatum
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Algebra.ContinuousMonoidHom

noncomputable section

open scoped MatrixGroups

namespace Endoscopy

variable {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
  {L : Type*} [Group L] [TopologicalSpace L] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The twist `φ_c(u) = c(u) φ(u)` of `φ : L → ᴸG` by a homomorphism `c : L → Z(Ĝ)^Γ` into the
`W`-invariant centre of `Ĝ`; a homomorphism since `Z(Ĝ)^Γ` is central in `ᴸG = Ĝ ⋊ W`.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 213.
Catalogue: nt-con-langlands-parameter-general-via-levi-twist. -/
def twist (c : L →* invariantCenter ρG) (φ : L →* Ghat ⋊[ρG] W) : L →* Ghat ⋊[ρG] W where
  toFun x := .inl (c x : Ghat) * φ x
  map_one' := by simp only [map_one, OneMemClass.coe_one, mul_one]
  map_mul' x y := by
    have hc : ∀ (z : invariantCenter ρG) (g : Ghat ⋊[ρG] W),
        g * .inl (z : Ghat) = .inl (z : Ghat) * g := fun z g => by
      have hw : ρG g.right (z : Ghat) = z := by
        have h := Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 z.2).2 g.right
        exact h
      refine SemidirectProduct.ext ?_ ?_
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, map_one, MulAut.one_apply, hw]
        exact Subgroup.mem_center_iff.1 (Subgroup.mem_inf.1 z.2).1 g.left
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, one_mul]
    simp only [map_mul, Subgroup.coe_mul, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, hc (c y) (φ x)]

/-- `u ↦ |u|^λ = E(log|u| · λ) ∈ Z(Ĝ)^Γ`, for `λ ∈ 𝔞^*` (here `V`), `log|·| : L → ℝ` and the
exponential `E : 𝔞^* → Z(Ĝ)^Γ`, `E(λ + μ) = E(λ) E(μ)`.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 213.
Catalogue: nt-con-langlands-parameter-general-via-levi-twist. -/
def absPow (logAbs : L →* Multiplicative ℝ) (E : Multiplicative V →* invariantCenter ρG)
    (ν : V) : L →* invariantCenter ρG :=
  E.comp ((AddMonoidHom.toMultiplicative (LinearMap.toSpanSingleton ℝ V ν).toAddMonoidHom).comp
    logAbs)

variable {m : ℕ} {Mhat : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)} {ρM : W →* MulAut Mhat}

/-- The twisted parameter `φ_{M,λ}(u) = φ_M(u) |u|^λ`, pushed into `ᴸG` along `j : ᴸM → ᴸG`, for
`φ_M : L → ᴸM`, `λ ∈ 𝔞_M^*`, `|u|^λ = E(log|u| · λ) ∈ Z(M̂)^Γ`.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 213.
Catalogue: nt-con-langlands-parameter-general-via-levi-twist. -/
def leviTwist (j : LHomomorphism ρG ρM) (logAbs : L →* Multiplicative ℝ)
    (E : Multiplicative V →* invariantCenter ρM) (φM : L →* Mhat ⋊[ρM] W) (ν : V) :
    L →* Ghat ⋊[ρG] W :=
  j.toHom.comp (twist (absPow logAbs E ν) φM)

variable (ρG) in
/-- The parameters `φ ∈ Φ(G)` that are the image of a twist `φ_{M,λ}`: `φ_M ∈ Φ_temp(M)` and `λ`
in the chamber `(𝔞_M^*)^+_P` (`b.positiveChamber Θ`, `Θ = Δ₀^P`).
See more: arthur-intro-trace-formula, §28, unnumbered, p. 213.
Catalogue: nt-con-langlands-parameter-general-via-levi-twist. -/
def leviTwistParameters (pr : L →* W) (irr : Set (Subgroup (Ghat ⋊[ρG] W)))
    (irrM : Set (Subgroup (Mhat ⋊[ρM] W))) (j : LHomomorphism ρG ρM)
    (logAbs : L →* Multiplicative ℝ) {I N : Type*} [AddCommGroup N] [Module ℝ N]
    {P : RootPairing I ℝ V N} (b : P.Base) (Θ : Set b.support)
    (E : Multiplicative V →* invariantCenter ρM) : Set (LanglandsParameters ρG pr irr) :=
  {Φ | ∃ φ, Quot.mk _ φ = Φ ∧ ∃ φM : {φ // IsLanglandsParameter ρM pr irrM φ},
    Quot.mk _ φM ∈ temperedParameters ρM pr irrM ∧
      ∃ ν ∈ b.positiveChamber Θ, φ.1 = leviTwist j logAbs E φM.1 ν}

variable (ρG) in
/-- `Φ̃_temp(G) ⊆ Ψ̃(G)`: the local parameters `ψ : L × SL(2, ℂ) → ᴸG` whose `SL(2, ℂ)`
components `ν_i` are all trivial (`ψ(1, s) = 1`), with `ψ|_L` a tempered Langlands parameter.
See more: arthur-intro-trace-formula, §30, Theorem 30.1(c), p. 246, unnumbered.
Catalogue: nt-def-tempered-langlands-parameter. -/
def temperedArthurParameters (pr : L →* W) (irr : Set (Subgroup (Ghat ⋊[ρG] W))) :
    Set (L × SL(2, ℂ) →* Ghat ⋊[ρG] W) :=
  {ψ | IsLanglandsParameter ρG pr irr (ψ.comp (MonoidHom.inl L SL(2, ℂ))) ∧
    IsCompact (closure (Set.range fun x => (ψ (x, 1)).left)) ∧ ∀ s : SL(2, ℂ), ψ (1, s) = 1}

variable {r : ℕ} {Zhat : Subgroup (Matrix.GeneralLinearGroup (Fin r) ℂ)} {ρZ : W →* MulAut Zhat}
  {Zk : Type*} [Group Zk] [TopologicalSpace Zk] {pr : L →* W} {irr : Set (Subgroup (Ghat ⋊[ρG] W))}

/-- The central quasicharacter `ζ` of `φ ∈ Φ(G)`: the quasicharacter of `Z(k)` attached by the
abelian correspondence `llc` (constant on `Ẑ`-conjugacy classes) to `p ∘ φ : L → ᴸZ`, for the
canonical `p : ᴸG → ᴸZ` of the central torus `Z`.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 211.
Catalogue: nt-con-central-character-of-a-langlands-parameter. -/
def centralCharacter (p : LHomomorphism ρZ ρG)
    (llc : (L →* Zhat ⋊[ρZ] W) → ContinuousMonoidHom Zk ℂˣ)
    (hllc : ∀ φ ψ : L →* Zhat ⋊[ρZ] W,
      (∃ z : Zhat, ∀ x, ψ x = .inl z * φ x * .inl z⁻¹) → llc φ = llc ψ) :
    LanglandsParameters ρG pr irr → ContinuousMonoidHom Zk ℂˣ :=
  Quot.lift (fun φ => llc (p.toHom.comp φ.1)) fun φ ψ ⟨g, hg⟩ =>
    hllc _ _ ⟨(p.toHom (.inl g)).left, fun x => by
      obtain ⟨z, hz⟩ : ∃ z, p.toHom (.inl g) = .inl z :=
        ⟨_, SemidirectProduct.ext rfl (by rw [p.right_toHom]; rfl)⟩
      rw [hz, SemidirectProduct.left_inl]
      simp only [MonoidHom.comp_apply, hg x, map_mul, map_inv, hz]⟩

variable (ρG pr irr) in
/-- `Φ(G, ζ)`: the parameters with central quasicharacter `ζ`; `Φ(G) = ⊔_ζ Φ(G, ζ)`.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 211.
Catalogue: nt-con-central-character-of-a-langlands-parameter. -/
def parametersWithCentralCharacter (p : LHomomorphism ρZ ρG)
    (llc : (L →* Zhat ⋊[ρZ] W) → ContinuousMonoidHom Zk ℂˣ)
    (hllc : ∀ φ ψ : L →* Zhat ⋊[ρZ] W,
      (∃ z : Zhat, ∀ x, ψ x = .inl z * φ x * .inl z⁻¹) → llc φ = llc ψ)
    (ζ : ContinuousMonoidHom Zk ℂˣ) : Set (LanglandsParameters ρG pr irr) :=
  centralCharacter p llc hllc ⁻¹' {ζ}

end Endoscopy
