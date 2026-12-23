import Canon.NumberTheory.Automorphic.TraceFormula.Coarse
import Canon.NumberTheory.Automorphic.TraceFormula.GeometricExpansion

universe u

open CategoryTheory MeasureTheory IsDedekindDomain NumberField Pointwise

noncomputable section

namespace NumberField.AdeleRing

/-- `F_S = ∏_{v ∈ S} F_v` (`S` with the archimedean places): the quotient `𝔸_F ⧸ 𝔸^S`.
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 110.
See more: arthur-intro-trace-formula, §19, p. 110, prose.
Catalogue: nt-def-g-s-equivalence-of-unipotent-elements-and-the-finite-set-u-g. -/
abbrev SComponent (F : Type u) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Type u :=
  𝔸[F] ⧸ awayFrom F S

end NumberField.AdeleRing

namespace AlgebraicGeometry.AffineGroupScheme

open NumberField.AdeleRing AlgebraicGroup

variable {F : Type u} [Field F] [NumberField F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u})
  (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- `(H,S)`-conjugacy on `G(F)`: `b = y⁻¹ a y` in `G(F_S)`, `y ∈ H` (`H = ⊤`: `(G,S)`-equivalence).
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 110.
See more: arthur-intro-trace-formula, §19, p. 110, prose.
Catalogue: nt-def-g-s-equivalence-of-unipotent-elements-and-the-finite-set-u-g. -/
def sConjSetoid (H : Subgroup (G.obj (.of F (SComponent F S)))) : Setoid (G.obj (.of F F)) where
  r a b := ∃ y ∈ H, (G.map (CommAlgCat.ofHom (Algebra.ofId F _))).hom b =
    y⁻¹ * (G.map (CommAlgCat.ofHom (Algebra.ofId F _))).hom a * y
  iseqv := ⟨fun _ => ⟨1, H.one_mem, by group⟩,
    fun ⟨y, hy, h⟩ => ⟨y⁻¹, H.inv_mem hy, by rw [h]; group⟩,
    fun ⟨y, hy, h⟩ ⟨z, hz, h'⟩ => ⟨y * z, H.mul_mem hy hz, by rw [h', h]; group⟩⟩

/-- `(U_H(F))_{H,S}`: unipotent points of `HF = H(F)` modulo `(H,S)`-conjugacy, `HS = H(F_S)`;
`(U_G(F))_{G,S}` is `HF = HS = ⊤`, finite by a theorem.
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 110.
See more: arthur-intro-trace-formula, §19, p. 110, prose.
Catalogue: nt-def-g-s-equivalence-of-unipotent-elements-and-the-finite-set-u-g. -/
def UnipotentSClasses (HF : Subgroup (G.obj (.of F F)))
    (HS : Subgroup (G.obj (.of F (SComponent F S)))) : Type u :=
  Quotient (Setoid.comap (Subtype.val : {γ // γ ∈ HF ∧ IsUnipotentPoint G γ} → G.obj (.of F F))
    (sConjSetoid G S HS))

open AutomorphicForm in
/-- `J_unip(f) = J_{o_unip}(f)`, where `o_unip = U_G(F)` is the class of the unipotent elements: the
value at `T₀` of the polynomial in `T` that equals `J^T_{o_unip}(f) = ∫ k^T_{o_unip}(x, f) dx` for
all sufficiently regular `T`. Here `i` embeds `G(F)` in `X = G(𝔸)`, and `e` is the polynomial.
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 110.
See more: arthur-intro-trace-formula, §19, p. 110, prose.
Catalogue: nt-not-the-distribution-j-unip-f. -/
def unipotentDistribution {ι M N X : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} {b : P.Base} [Group X] [MeasurableSpace X]
    (i : G.obj (.of F F) →* X) {H₀ : X → N} {Pℚ Mℚ Nu : Set b.support → Subgroup X} {f : X → ℂ}
    {dn : ∀ Θ, Measure (Nu Θ)} {dx : Measure X} {hK hH}
    (e : RegularPolynomialExtension b (classTruncatedDistribution b H₀ Pℚ Mℚ Nu
      (i '' {γ | IsUnipotentPoint G γ}) f dn dx hK hH)) (T₀ : N) : ℂ :=
  e.value T₀

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `ι^G(σ) = G_{σ,+}(F)/G_σ(F)`, the centraliser of `σ` modulo its identity component, as a group:
the quotient of `G_{σ,+}(F)` by the normal closure of `G_σ(F)` in it (Mathlib's
`Subgroup.normalClosure_normal` gives the `Group`); that normal closure is `G_σ(F)` itself by the
normality theorem (`G_σ(F)` is normal in `G_{σ,+}(F)`).
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 113.
See more: arthur-intro-trace-formula, §19, p. 113, unnumbered.
Catalogue: nt-def-g-s-equivalence-for-a-general-element-via-its-jordan-decompo. -/
abbrev IotaGroup (σ : G.obj (.of F F)) : Type u :=
  ↥(centralizerPlus G σ (.of F F)) ⧸
    Subgroup.normalClosure
      (((connectedCentralizer G σ (.of F F)).subgroupOf (centralizerPlus G σ (.of F F))) :
        Set ↥(centralizerPlus G σ (.of F F)))

/-- Descent (19.8): `|ι^G(σ)|⁻¹ ∫_Y Σ_R |W₀^{M_R}||W₀^{G_σ}|⁻¹ J^{M_R}_unip(Φ_{R,y,T₁}) dμ(y)`.
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered display (19.8).
Catalogue: nt-con-geometric-descent-formula-expressing-jo-f-via-unipotent-dist. -/
def descentExpansion (σ : G.obj (.of F F)) {Y ℛ : Type*} [MeasurableSpace Y] [Fintype ℛ]
    {D : ℛ → Type*} (μ : Measure Y) (wM : ℛ → ℕ) (wG : ℕ) (J : ∀ R, D R → ℂ)
    (Φ : ∀ R, Y → D R) : ℂ :=
  (∫ y, ∑ R, ((wM R : ℂ) / wG) * J R (Φ R y) ∂μ) / Nat.card (IotaGroup G σ)

end AlgebraicGeometry.AffineGroupScheme

namespace TraceFormula

section

variable {Ginf GS GSc : Type*} [Group GS] [Group GSc]

/-- `G(F_S)¹ = G(F_S) ∩ G(𝔸)¹` in `G(F_S) = G(F_∞) × G(F_{S,fin})`: the `p` with `(p, 1) ∈ A₁`.
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 109-110.
See more: arthur-intro-trace-formula, §19, pp. 109-110, prose.
Catalogue: nt-not-the-space-c-c-g-f-s-1-and-its-embedding-in-c-c-g-a-1. -/
def sNormOne (A₁ : Set (Ginf × (GS × GSc))) : Set (Ginf × GS) :=
  {p | (p.1, (p.2, 1)) ∈ A₁}

open Classical in
/-- `f ↦ fχ_S`, functions on `G(F_S)¹` to functions on `G(𝔸)¹` (`A₁`): `(fχ_S)(x_S, k) = f(x_S)`
for `k ∈ K^S` (`K`), `0` otherwise; `hA` says `K^S ⊆ G(𝔸)¹`, so `x_S ∈ G(F_S)¹`.
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 109-110.
See more: arthur-intro-trace-formula, §19, pp. 109-110, prose.
Catalogue: nt-not-the-space-c-c-g-f-s-1-and-its-embedding-in-c-c-g-a-1. -/
def sIndicatorExtension (A₁ : Set (Ginf × (GS × GSc))) (K : Subgroup GSc)
    (hA : ∀ x y z, z ∈ K → (x, (y, z)) ∈ A₁ → (x, y) ∈ sNormOne A₁) :
    (sNormOne A₁ → ℂ) →ₗ[ℂ] (A₁ → ℂ) where
  toFun f p := if h : p.1.2.2 ∈ K then f ⟨(p.1.1, p.1.2.1), hA _ _ _ h p.2⟩ else 0
  map_add' f g := by
    funext p
    by_cases h : p.1.2.2 ∈ K
    · simp only [Pi.add_apply, dif_pos h]
    · simp only [Pi.add_apply, dif_neg h, add_zero]
  map_smul' c f := by
    funext p
    by_cases h : p.1.2.2 ∈ K
    · simp only [Pi.smul_apply, RingHom.id_apply, dif_pos h]
    · simp only [Pi.smul_apply, RingHom.id_apply, dif_neg h, smul_zero]

end

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*} [TopologicalSpace Ginf] [ChartedSpace H Ginf]
  {GS GSc : Type*} [Group GS] [TopologicalSpace GS] [Group GSc] [TopologicalSpace GSc]

/-- `C_c^∞(G(F_S)¹)`, identified with its image under `f ↦ fχ_S`.
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 109-110.
See more: arthur-intro-trace-formula, §19, pp. 109-110, prose.
Catalogue: nt-not-the-space-c-c-g-f-s-1-and-its-embedding-in-c-c-g-a-1. -/
def sTestFunctions (A₁ : Set (Ginf × (GS × GSc))) (K : Subgroup GSc)
    (hA : ∀ x y z, z ∈ K → (x, (y, z)) ∈ A₁ → (x, y) ∈ sNormOne A₁) : Submodule ℂ (A₁ → ℂ) :=
  (normOneSmoothCompactSupport 𝓜 Ginf GS (sNormOne A₁)).map (sIndicatorExtension A₁ K hA)

/-- `C_Δ^∞(G(𝔸)¹)`: the `f ∈ C_c^∞(G(𝔸)¹)` (`A₁`) supported in `Δ` (vanishing off `Δ`).
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 115.
See more: arthur-intro-trace-formula, §19, p. 115, unnumbered.
Catalogue: nt-not-compactly-supported-subspaces-c-g-a-1-and-c-n-g-a-1. -/
def supportedIn {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] (A₁ : Set (Ginf × Gfin))
    (Δ : Set A₁) : Submodule ℂ (A₁ → ℂ) :=
  normOneSmoothCompactSupport 𝓜 Ginf Gfin A₁ ⊓
    LinearMap.ker (LinearMap.funLeft ℂ ℂ ((↑) : ↥Δᶜ → A₁))

/-- `C_N^∞(G(𝔸)¹) = C_{Δ_N}^∞(G(𝔸)¹)`, `Δ_N = {x : log ‖x‖ ≤ N}` for the height `ht = ‖·‖`.
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 115.
See more: arthur-intro-trace-formula, §19, p. 115, unnumbered.
Catalogue: nt-not-compactly-supported-subspaces-c-g-a-1-and-c-n-g-a-1. -/
def heightSupported {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] (A₁ : Set (Ginf × Gfin))
    (ht : Ginf × Gfin → ℝ) (N : ℝ) : Submodule ℂ (A₁ → ℂ) :=
  supportedIn 𝓜 A₁ {x | Real.log (ht x) ≤ N}

/-- `S_Δ⁰`: the intersection of the `S` with `Δ = Δ_S K^S`, `Δ_S ⊆ G(F_S)` (`GS S`, `KS S` in `X`).
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 115.
See more: arthur-intro-trace-formula, §19, p. 115, unnumbered.
Catalogue: nt-not-compactly-supported-subspaces-c-g-a-1-and-c-n-g-a-1. -/
def minimalAdaptedSet {X ι : Type*} [Group X] (GS KS : Finset ι → Subgroup X) (Δ : Set X) :
    Set ι :=
  ⋂ (S : Finset ι) (_ : ∃ D ⊆ (GS S : Set X), Δ = D * (KS S : Set X)), (S : Set ι)

/-- `C_Δ^∞(G(F_S)¹) = C_Δ^∞(G(𝔸)¹) ∩ C_c^∞(G(F_S)¹)`.
See more: clay-harmonic-analysis-trace-formula, §19, unnumbered, p. 115.
See more: arthur-intro-trace-formula, §19, p. 115, unnumbered.
Catalogue: nt-not-compactly-supported-subspaces-c-g-a-1-and-c-n-g-a-1. -/
def sSupportedIn (A₁ : Set (Ginf × (GS × GSc))) (K : Subgroup GSc)
    (hA : ∀ x y z, z ∈ K → (x, (y, z)) ∈ A₁ → (x, y) ∈ sNormOne A₁) (Δ : Set A₁) :
    Submodule ℂ (A₁ → ℂ) :=
  supportedIn 𝓜 A₁ Δ ⊓ sTestFunctions 𝓜 A₁ K hA

end TraceFormula
