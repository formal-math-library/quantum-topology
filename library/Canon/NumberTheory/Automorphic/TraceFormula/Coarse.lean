import Canon.NumberTheory.Automorphic.TraceFormula.GMFamily
import Canon.NumberTheory.Automorphic.TraceFormula.Eisenstein
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section

open MeasureTheory IsDedekindDomain NumberField

namespace NumberField.AdeleRing

/-- `𝔸^S = {t ∈ 𝔸 : t_v = 0, v ∈ S}`, `S` a finite set of places containing the archimedean
ones (recorded by its finite places): the ideal of adeles with zero archimedean component and
zero component at every finite place of `S`, the ring-theoretic complement of `F_S` in `𝔸_F`.
See more: clay-harmonic-analysis-trace-formula, §2, unnumbered.
See more: arthur-intro-trace-formula, §2, unnumbered.
Catalogue: nt-not-g-q-s-a-s-and-the-subgroup-g-q-s-k-s. -/
def awayFrom (F : Type*) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Ideal 𝔸[F] where
  carrier := {t | t.1 = 0 ∧ ∀ v ∈ S, t.2 v = 0}
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨by change a.1 + b.1 = 0; rw [ha.1, hb.1, add_zero],
    fun v hv => by change a.2 v + b.2 v = 0; rw [ha.2 v hv, hb.2 v hv, add_zero]⟩
  smul_mem' := fun c t ht => ⟨by change c.1 * t.1 = 0; rw [ht.1, mul_zero],
    fun v hv => by change c.2 v * t.2 v = 0; rw [ht.2 v hv, mul_zero]⟩

/-- Membership in `𝔸^S`: zero archimedean component and zero component at each `v ∈ S`.
See more: clay-harmonic-analysis-trace-formula, §2, unnumbered.
See more: arthur-intro-trace-formula, §2, unnumbered.
Catalogue: nt-not-g-q-s-a-s-and-the-subgroup-g-q-s-k-s. -/
@[simp] theorem mem_awayFrom {F : Type*} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {t : 𝔸[F]} :
    t ∈ awayFrom F S ↔ t.1 = 0 ∧ ∀ v ∈ S, t.2 v = 0 :=
  Iff.rfl

end NumberField.AdeleRing

/-- `G(ℚ_S)K^S`: for `G(𝔸) = G(ℚ_S) × G(𝔸^S)` (`G × H`) and `K^S ≤ G(𝔸^S)` (`K`, open compact in
the source), the subgroup `G(ℚ_S) × K^S` (open in `G(𝔸)` when `K` is open).
See more: clay-harmonic-analysis-trace-formula, §2, unnumbered.
See more: arthur-intro-trace-formula, §2, unnumbered.
Catalogue: nt-not-g-q-s-a-s-and-the-subgroup-g-q-s-k-s. -/
def Subgroup.prodAwayFrom {G H : Type*} [Group G] [Group H] (K : Subgroup H) : Subgroup (G × H) :=
  Subgroup.prod ⊤ K

namespace TraceFormula

variable {X : Type*}

/-- `Λ_1 h`: `Λ` acting on the first variable of `h`, `(Λ_1 h)(x, y) = (Λ h(·, y))(x)`.
See more: clay-harmonic-analysis-trace-formula, §14, p. 74, prose.
Catalogue: nt-not-notation-1-h-and-2-h-for-an-operator-acting-on-one-variable. -/
def actFst (Λ : Module.End ℂ (X → ℂ)) (h : X → X → ℂ) : X → X → ℂ :=
  fun x y => Λ (fun x' => h x' y) x

/-- `Λ_2 h`: `Λ` acting on the second variable of `h`, `(Λ_2 h)(x, y) = (Λ h(x, ·))(y)`.
See more: clay-harmonic-analysis-trace-formula, §14, p. 74, prose.
Catalogue: nt-not-notation-1-h-and-2-h-for-an-operator-acting-on-one-variable. -/
def actSnd (Λ : Module.End ℂ (X → ℂ)) (h : X → X → ℂ) : X → X → ℂ :=
  fun x y => Λ (fun y' => h x y') y

/-- `K_{P₁,P₂,χ}(x,y) = Σ_{P₁ ⊆ P ⊆ P₂} (-1)^{dim(A_P/A_G)} K_{P,χ}(x,y)`, standard parabolics
`P = P_Θ` indexed by `Θ ⊆ Δ₀` (`Θ₁ ⊆ Θ ⊆ Θ₂`, `dim(A_P/A_G) = |Δ₀ \ Θ|`), `K Θ = K_{P_Θ,χ}`.
See more: clay-harmonic-analysis-trace-formula, p. 77, prose, following equation (14.3).
See more: arthur-intro-trace-formula, equations (14.3)-(14.4), p. 77.
Catalogue: nt-con-the-component-alternating-sum-kernel-kp1-p2-and-the-resultin. -/
def relativeKernel {ι : Type*} [DecidableEq ι] (Δ₀ Θ₁ Θ₂ : Finset ι) (K : Finset ι → X → X → ℂ)
    (x y : X) : ℂ :=
  ∑ Θ ∈ Finset.Icc Θ₁ Θ₂, (-1) ^ (Δ₀ \ Θ).card * K Θ x y

/-- `J^{M_Q}_o(h) = Σ_{o_Q} J^{M_Q}_{o_Q}(h)`, `o_Q` over the fibre of `o` under `φ : O^{M_Q} → O`
(finite: `hφ`), `J o_Q = J^{M_Q}_{o_Q}` on test functions `h ∈ D = C_c^∞(M_Q(𝔸))`.
See more: clay-harmonic-analysis-trace-formula, p. 56, prose, preceding (10.6).
Catalogue: nt-con-the-distribution-jomq-h-on-mq-a. -/
def leviClassDistribution {O O' D : Type*} (φ : O' → O) (hφ : ∀ o, (φ ⁻¹' {o}).Finite)
    (J : O' → D → ℂ) (o : O) (h : D) : ℂ :=
  ∑ o' ∈ (hφ o).toFinset, J o' h

/-- The coarse geometric expansion `Σ_{o ∈ O} J^T_o(f)`, `J^T_o(f) = ∫_{G(ℚ)\G(𝔸)¹} k^T_o(x) dx`
(`μ`, `k o = k^T_o(·, f)`), the expansion of `J^T(f)` through rational conjugacy classes.
See more: clay-harmonic-analysis-trace-formula, §6, unnumbered (prose, following [CLL]).
See more: arthur-intro-trace-formula, §6, p. 31, prose (following [CLL]).
Catalogue: nt-def-coarse-geometric-and-coarse-spectral-expansions. -/
def coarseGeometricExpansion {Y O : Type*} [MeasurableSpace Y] (μ : Measure Y) (k : O → Y → ℂ) :
    ℂ :=
  ∑' o, ∫ x, k o x ∂μ

/-- The coarse spectral expansion `Σ_{χ ∈ X} J^T_χ(f)`, `J^T_χ(f) = ∫_{G(ℚ)\G(𝔸)¹} k^T_χ(x) dx`
(`μ`, `k χ = k^T_χ(·, f)`), the expansion of `J^T(f)` through automorphic representations.
See more: clay-harmonic-analysis-trace-formula, §6, unnumbered (prose, following [CLL]).
See more: arthur-intro-trace-formula, §6, p. 31, prose (following [CLL]).
Catalogue: nt-def-coarse-geometric-and-coarse-spectral-expansions. -/
def coarseSpectralExpansion {Y Ξ : Type*} [MeasurableSpace Y] (μ : Measure Y) (k : Ξ → Y → ℂ) :
    ℂ :=
  ∑' χ, ∫ x, k χ x ∂μ

end TraceFormula

namespace AutomorphicRepresentation

section Discrete

variable {G : Type*} [Group G] [MeasurableSpace G] (H : Subgroup G)
  (μ : Measure (Quotient (QuotientGroup.rightRel H)))

/-- `W ≤ L²(H\G)` is an irreducible subrepresentation of the right regular representation: closed,
nonzero, stable (`f ∘ (·g)` a.e. equals an element of `W`), and with no closed stable subspace
other than `0` and `W`.
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
See more: arthur-intro-trace-formula, §7, p. 31-32, prose.
Catalogue: nt-def-discrete-spectrum-of-the-regular-representation. -/
def IsIrreducibleSubspace (W : Submodule ℂ (Lp ℂ 2 μ)) : Prop :=
  IsClosed (W : Set (Lp ℂ 2 μ)) ∧ W ≠ ⊥ ∧
    (∀ g : G, ∀ f ∈ W, ∃ f' ∈ W, ⇑f' =ᵐ[μ] ⇑f ∘ quotientTranslate H g) ∧
    ∀ W' ≤ W, IsClosed (W' : Set (Lp ℂ 2 μ)) →
      (∀ g : G, ∀ f ∈ W', ∃ f' ∈ W', ⇑f' =ᵐ[μ] ⇑f ∘ quotientTranslate H g) → W' = ⊥ ∨ W' = W

/-- `L²_disc(H\G)`, the space of `R_{G,disc}` (`H = G(ℚ)A_G(ℝ)⁰`) or `R^1_{G,disc}` (`H = G(ℚ)` in
`G(𝔸)¹`): the closure of the sum of the irreducible subrepresentations of `L²(H\G)`.
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
See more: arthur-intro-trace-formula, §7, p. 31-32, prose.
Catalogue: nt-def-discrete-spectrum-of-the-regular-representation. -/
def discreteSpectrum : Submodule ℂ (Lp ℂ 2 μ) :=
  (⨆ (W : Submodule ℂ (Lp ℂ 2 μ)) (_ : IsIrreducibleSubspace H μ W), W).topologicalClosure

end Discrete

/-- A spectral class `χ` (pairs `(M, σ)`, `σ ∈ R M`) is cuspidal: it is defined by a pair `(G, σ)`
(`g` the index of `G` itself), so lies in the image of `X^{M_Q} → X` for no `Q ⊊ G`.
See more: clay-harmonic-analysis-trace-formula, §14, unnumbered, p. 80.
Catalogue: nt-def-cuspidal-associate-class. -/
def IsCuspidalClass {ι : Type*} {R : ι → Type*} (g : ι) (χ : Set (Σ i, R i)) : Prop :=
  ∃ σ : R g, (⟨g, σ⟩ : Σ i, R i) ∈ χ

variable {ι V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

/-- `Hom(π, L)`: the linear `T : V → M` with values in `L` and `T ∘ π i = ρ i ∘ T` for all `i`.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered, p. 87.
Catalogue: nt-def-cuspidal-multiplicity-m-cusp. -/
def intertwiningSubmodule (π : ι → Module.End ℂ V) (ρ : ι → Module.End ℂ M) (L : Submodule ℂ M) :
    Submodule ℂ (V →ₗ[ℂ] M) where
  carrier := {T | (∀ v, T v ∈ L) ∧ ∀ i v, T (π i v) = ρ i (T v)}
  zero_mem' := ⟨fun _ => L.zero_mem, fun _ _ => by simp only [LinearMap.zero_apply, map_zero]⟩
  add_mem' := fun {S T} hS hT => ⟨fun v => L.add_mem (hS.1 v) (hT.1 v), fun i v => by
    simp only [LinearMap.add_apply, hS.2 i v, hT.2 i v, map_add]⟩
  smul_mem' := fun c T hT => ⟨fun v => L.smul_mem c (hT.1 v), fun i v => by
    simp only [LinearMap.smul_apply, hT.2 i v, map_smul]⟩

/-- `m_cusp(π)`: the multiplicity `dim Hom(π, R_{M_P,cusp})` of `π` (`V`) in the cuspidal part
`L` of the regular representation `ρ` of `M_P(𝔸)`.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered, p. 87.
Catalogue: nt-def-cuspidal-multiplicity-m-cusp. -/
def cuspidalMultiplicity (π : ι → Module.End ℂ V) (ρ : ι → Module.End ℂ M) (L : Submodule ℂ M) :
    Cardinal :=
  Module.rank ℂ (intertwiningSubmodule π ρ L)

/-- Membership in `Hom(π, L)`.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered, p. 87.
Catalogue: nt-def-cuspidal-multiplicity-m-cusp. -/
@[simp] theorem mem_intertwiningSubmodule {π : ι → Module.End ℂ V} {ρ : ι → Module.End ℂ M}
    {L : Submodule ℂ M} {T : V →ₗ[ℂ] M} :
    T ∈ intertwiningSubmodule π ρ L ↔ (∀ v, T v ∈ L) ∧ ∀ i v, T (π i v) = ρ i (T v) :=
  Iff.rfl

end AutomorphicRepresentation
