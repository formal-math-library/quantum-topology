import Canon.NumberTheory.Automorphic.TraceFormula.WeightedInvariant

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TraceFormula

/-- `J_t(f) = Σ_{χ ∈ 𝔛 : ‖Im ν_χ‖ = t} J_χ(f)`: `J χ = J_χ(f)`, `ν χ ∈ 𝔥_ℂ^*` a representative of
`ν_χ`, `‖Im ν_χ‖` measured as in `imaginaryNormLevel` (modulo `a`); a finite sum.
See more: arthur-intro-trace-formula, §21, p. 138, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 138.
Catalogue: nt-con-the-linear-form-j-t-f-and-the-decomposition-j-f-t-j-t-f. -/
def infinitesimalNormComponent {𝔥 X : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℝ 𝔥]
    [CompleteSpace 𝔥] (a : Submodule ℝ 𝔥) [a.HasOrthogonalProjection] (ν : X → 𝔥 →L[ℝ] ℂ)
    (J : X → ℂ) (t : NNReal) : ℂ :=
  ∑ᶠ χ ∈ AutomorphicRepresentation.imaginaryNormLevel a ν t, J χ

open Classical in
/-- The stabilised coefficient `a^M(γ)` on `Γ(M)_S = msEquivalenceClasses ι ss C`: `a^M(S,γ)`
(`aS γ`) if `Int(M(𝔸^S))γ_s` meets `K_M^S` (`K`, inside `M(𝔸^S)` via `ιS`), and `0` otherwise.
See more: arthur-intro-trace-formula, equations (22.1)-(22.2), §22, p. 139.
Catalogue: nt-con-the-set-m-s-of-m-s-equivalence-classes-and-the-stabilized-co. -/
def stabilizedCoefficient {MF MS MA : Type*} [Group MF] [Group MS] [Group MA] (ι : MF →* MS)
    (ss : MF → MF) (C : MF → Subgroup MS) (ιS : MF →* MA) (K : Subgroup MA)
    (aS : msEquivalenceClasses ι ss C → ℂ) (γ : msEquivalenceClasses ι ss C) : ℂ :=
  if ∃ γ₀ : MF, Quot.mk _ γ₀ = γ ∧ ∃ m : MA, m⁻¹ * ιS (ss γ₀) * m ∈ K then aS γ else 0

/-- `a` is the family `a^G_disc` of discrete coefficients: for all `t ≥ 0` and `f ∈ H(G)` (`Hk`),
`I_{t,disc}(f) = Σ_{π ∈ Π_{t,unit}(G(𝔸)¹)} a(π) f_G(π)` (`Idisc t`, `Pt t`, `fG π = f_G(π)`), only
finitely many terms being nonzero.
See more: arthur-intro-trace-formula, equation (22.5), §22, p. 140.
See more: clay-harmonic-analysis-trace-formula, §22, eq. (22.5).
Catalogue: nt-con-discrete-spectrum-coefficients-a-g-disc-and-irreducible-char. -/
def IsDiscreteCoefficient {Pg Hk : Type*} (Pt : NNReal → Set Pg) (fG : Pg → Hk → ℂ)
    (Idisc : NNReal → Hk → ℂ) (a : Pg → ℂ) : Prop :=
  ∀ t f, (Pt t ∩ Function.support fun π => a π * fG π f).Finite ∧
    Idisc t f = ∑ᶠ π ∈ Pt t, a π * fG π f

/-- `Π_{t,disc}(G)`: the irreducible constituents (`cons M`) of the induced `σ_λ^G`, `M ∈ 𝓛`,
`σ ∈ Π_{t,unit}(M(𝔸)¹)` (`Pt M t`), `λ ∈ i𝔞_M^*/i𝔞_G^*` (`σ_λ = tw M σ λ`), with
(i) `a^M_disc(σ) ≠ 0` (`aDisc M`, an `IsDiscreteCoefficient` family) and (ii) `sσ_λ = σ_λ` for some
`s ∈ W^G(𝔞_M)_reg` (`reg M`).
See more: arthur-intro-trace-formula, §22, p. 140, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §22, p.140, unnumbered (defining Π_{t,disc}(G)).
Catalogue: nt-def-the-discrete-set-t-disc-g. -/
def discreteSpectrumSupport {Lv Pg : Type*} {P Λ T W : Lv → Type*} [∀ M, Group (W M)]
    [∀ M, MulAction (W M) (T M)] (Pt : ∀ M, NNReal → Set (P M)) (aDisc : ∀ M, P M → ℂ)
    (tw : ∀ M, P M → Λ M → T M) (reg : ∀ M, Set (W M)) (cons : ∀ M, T M → Set Pg) (t : NNReal) :
    Set Pg :=
  {π | ∃ M, ∃ σ ∈ Pt M t, ∃ l : Λ M, aDisc M σ ≠ 0 ∧
    (∃ s ∈ reg M, s • tw M σ l = tw M σ l) ∧ π ∈ cons M (tw M σ l)}

/-- `f_w` is cuspidal: for every Levi `M ≠ G` (`G₀`) the function `π ↦ f_{w,M}(π) = f_{w,G}(π^G)`
on `Π_temp(M(F_w))` (`ind M : π ↦ π^G`, `Θ Π f = tr Π(f)`, `characterDescent`) vanishes.
See more: arthur-intro-trace-formula, p. 156-157, prose.
See more: clay-harmonic-analysis-trace-formula, §23, unnumbered (prose, pp. 156-157).
Catalogue: nt-def-cuspidal-test-function. -/
def IsCuspidalLocal {ℒ PG Gw : Type*} {PL : ℒ → Type*} (G₀ : ℒ) (ind : ∀ M, PL M → PG)
    (Θ : PG → (Gw → ℂ) → ℂ) (fw : Gw → ℂ) : Prop :=
  ∀ M, M ≠ G₀ → characterDescent (ind M) (fun r => Θ r fw) = 0

/-- `f` is cuspidal at `w`: on `G(𝔸)¹` it is a finite sum `Σ_i f_{w,i} ⊗ f^w_i`
(`x ↦ f_{w,i}((p x).1) f^w_i((p x).2)`, `f_{w,i} ∈ H(G(F_w))`, `f^w_i ∈ H(G(𝔸^w))`) with every
`f_{w,i}` cuspidal (`IsCuspidalLocal`).
See more: arthur-intro-trace-formula, p. 156-157, prose.
See more: clay-harmonic-analysis-trace-formula, §23, unnumbered (prose, pp. 156-157).
Catalogue: nt-def-cuspidal-test-function. -/
def IsCuspidalAt {ℒ PG Gw Go GA : Type*} {PL : ℒ → Type*} (G₀ : ℒ) (ind : ∀ M, PL M → PG)
    (Θ : PG → (Gw → ℂ) → ℂ) (Hw : Submodule ℂ (Gw → ℂ)) (Ho : Submodule ℂ (Go → ℂ))
    (p : GA → Gw × Go) (f : GA → ℂ) : Prop :=
  ∃ (n : ℕ) (fw : Fin n → Hw) (fo : Fin n → Ho), (∀ i, IsCuspidalLocal G₀ ind Θ (fw i : Gw → ℂ)) ∧
    ∀ x, f x = ∑ i, (fw i : Gw → ℂ) (p x).1 * (fo i : Go → ℂ) (p x).2

end TraceFormula

namespace Representation

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `π ∈ Π_{temp,2}(G(ℝ))`, the discrete series: `π` (`ρ` on the Hilbert space `V`) is unitary,
strongly continuous and topologically irreducible, and square integrable modulo the centre `Z`:
each `g ↦ |⟨π(g)u, v⟩|` descends to `G/Z` and lies in `L²(G/Z, μ)`.
See more: arthur-intro-trace-formula, p. 158, prose.
See more: clay-harmonic-analysis-trace-formula, §24, unnumbered (prose, p. 158).
Catalogue: nt-def-discrete-series-representation. -/
def IsDiscreteSeries [CompleteSpace V] (ρ : G →* (V →L[ℂ] V)) (Z : Subgroup G)
    (μ : Measure (G ⧸ Z)) : Prop :=
  (∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) ∧ (∀ v, Continuous fun g => ρ g v) ∧ Nontrivial V ∧
    (∀ W : Submodule ℂ V, IsClosed (W : Set V) → (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∀ u v : V, ∃ φ : G ⧸ Z → ℝ, (∀ g : G, φ g = ‖⟪ρ g u, v⟫_ℂ‖) ∧ MemLp φ 2 μ

end Representation
