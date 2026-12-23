import Canon.NumberTheory.Automorphic.ArthurClassification.Parameter
import Canon.NumberTheory.Automorphic.ArthurClassification.SmoothFunction
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Topology.ContinuousMap.Algebra

noncomputable section

open Matrix Matrix.GeneralLinearGroup
open scoped NNReal

universe u

open ComplementaryLemmas

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- `rad ρ`, for `ρ` on a topological vector space: the meet of the maximal proper closed
subrepresentations (`V` if there are none). For discrete `V` every subrepresentation is closed, and
`rad ρ` is the radical of `ρ` as a `ℂ[G]`-module.
See more: arthur-intro-trace-formula, §30, eq. (30.5), local case, p. 243, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243.
Catalogue: nt-def-the-local-set-2-gl-n-and-the-representation. -/
def radical [TopologicalSpace V] (ρ : Representation ℂ G V) : Submodule ℂ V :=
  ⨅ (W : Subrepresentation ρ)
    (_ : Maximal (fun W : Subrepresentation ρ => W ≠ ⊤ ∧ IsClosed (W : Set V)) W), W.toSubmodule

/-- The top `V / rad V`: the unique irreducible quotient when `rad V` is the unique maximal one.
See more: arthur-intro-trace-formula, §30, eq. (30.5), local case, p. 243, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243.
Catalogue: nt-def-the-local-set-2-gl-n-and-the-representation. -/
def topQuotient [TopologicalSpace V] (ρ : Representation ℂ G V) :
    Representation ℂ G (V ⧸ ρ.radical) :=
  ρ.quotient ρ.radical fun g v hv => by
    simp only [radical, Submodule.mem_comap, Submodule.mem_iInf] at hv ⊢
    exact fun W hW => W.apply_mem_toSubmodule g (hv W hW)

/-- `⊗_i σ_i`, the representation of `∏ G_i` on `⨂ V_i`.
See more: arthur-intro-trace-formula, §30, eq. (30.5), local case, p. 243, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243.
Catalogue: nt-def-the-local-set-2-gl-n-and-the-representation. -/
def piTensor {ι : Type*} {Gi W : ι → Type*} [∀ i, Group (Gi i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] (σ : ∀ i, Representation ℂ (Gi i) (W i)) :
    Representation ℂ (∀ i, Gi i) (TensorSpace W) where
  toFun g := PiTensorProduct.map fun i => σ i (g i)
  map_one' := by simp only [Pi.one_apply, map_one]; exact PiTensorProduct.map_one
  map_mul' g h := by simp only [Pi.mul_apply, map_mul]; exact PiTensorProduct.map_mul _ _

variable [TopologicalSpace G] {M : Type*} [Group M] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul ℂ V]

/-- The space of `I_P^G(σ)` twisted by `χ`: smooth `f : G → V`, `f(i(m) u g) = χ(m) σ(m) f(g)`, with
the topology of uniform convergence on compact sets.
See more: arthur-intro-trace-formula, §30, eq. (30.5), local case, p. 243, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243.
Catalogue: nt-def-the-local-set-2-gl-n-and-the-representation. -/
def inducedSpace (i : M →* G) (U : Set G) (χ : M → ℂ) (σ : Representation ℂ M V) :
    Submodule ℂ C(G, V) where
  carrier := {f | (∀ m, ∀ u ∈ U, ∀ g, f (i m * u * g) = χ m • σ m (f g)) ∧ IsSmoothFunction f}
  zero_mem' := ⟨fun _ _ _ _ => by simp only [ContinuousMap.zero_apply, map_zero, smul_zero],
    IsSmoothFunction.zero⟩
  add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨fun m u hu g => by
    simp only [ContinuousMap.add_apply, ha m u hu g, hb m u hu g, map_add, smul_add], ha'.add hb'⟩
  smul_mem' c _ := fun ⟨ha, ha'⟩ => ⟨fun m u hu g => by
    simp only [ContinuousMap.smul_apply, ha m u hu g, map_smul, smul_comm c], ha'.smul c⟩

/-- `I_P^G(σ)`: right translation `(h · f)(g) = f(g h)` on `inducedSpace i U χ σ` (as in
Mathlib's `Representation.coind`).
See more: arthur-intro-trace-formula, §30, eq. (30.5), local case, p. 243, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243.
Catalogue: nt-def-the-local-set-2-gl-n-and-the-representation. -/
def induced [IsTopologicalGroup G] (i : M →* G) (U : Set G) (χ : M → ℂ)
    (σ : Representation ℂ M V) : Representation ℂ G (inducedSpace i U χ σ) where
  toFun h :=
    { toFun f := ⟨f.1.comp ⟨(· * h), continuous_mul_const h⟩, fun m u hu g => by
          simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_assoc] using
            f.2.1 m u hu (g * h), f.2.2.comp_mul_right h⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext <| ContinuousMap.ext fun g =>
    congrArg f.1 (mul_one g)
  map_mul' a b := LinearMap.ext fun f => Subtype.ext <| ContinuousMap.ext fun g =>
    congrArg f.1 (mul_assoc g a b).symm

end Representation

namespace Matrix.GeneralLinearGroup

variable {r : ℕ} {κ : Fin r → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (R : Type*) [CommRing R]

/-- The Levi embedding `∏ GL(κ_i) → GL(Σ i, κ i)`, `m ↦ diag(m_1, …, m_r)`.
See more: arthur-intro-trace-formula, §30, eq. (30.7), local case, p. 243, unnumbered.
Catalogue: nt-def-the-local-set-gl-n-and-the-representation-for-a-formal-direc. -/
def blockDiagonalHom : (∀ i, GL (κ i) R) →* GL (Σ i, κ i) R :=
  (Units.map (blockDiagonal'RingHom κ R).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

/-- `N_P`: block upper triangular (for `Sigma.fst`) with identity diagonal blocks.
See more: arthur-intro-trace-formula, §30, eq. (30.7), local case, p. 243, unnumbered.
Catalogue: nt-def-the-local-set-gl-n-and-the-representation-for-a-formal-direc. -/
def sigmaBlockUnipotent : Set (GL (Σ i, κ i) R) :=
  {u | (u : Matrix (Σ i, κ i) (Σ i, κ i) R).BlockTriangular Sigma.fst ∧ ∀ a b : Σ i, κ i,
    a.1 = b.1 → (u : Matrix (Σ i, κ i) (Σ i, κ i) R) a b = (1 : Matrix (Σ i, κ i) _ R) a b}

variable {R}

/-- `m ↦ Π_i |det m_i|^{λ_i + ρ_i}`, `ρ_i = (Σ_{j>i} |κ_j| - Σ_{j<i} |κ_j|)/2` (`δ_P^{1/2} = ρ`),
for a positive `|·| : Rˣ →* ℝ≥0` (so a character of `∏ GL(κ_i)`).
See more: arthur-intro-trace-formula, §30, eq. (30.7), local case, p. 243, unnumbered.
Catalogue: nt-def-the-local-set-gl-n-and-the-representation-for-a-formal-direc. -/
def blockTwist (abs : Rˣ →* ℝ≥0) (lam : Fin r → ℝ) (m : ∀ i, GL (κ i) R) : ℂ :=
  ∏ i, (((abs (det (m i)) ^ (lam i + ((∑ j ∈ Finset.Ioi i, (Fintype.card (κ j) : ℝ)) -
    ∑ j ∈ Finset.Iio i, (Fintype.card (κ j) : ℝ)) / 2) : ℝ≥0) : ℝ) : ℂ)

/-- The Speh exponents `((n-1)/2, (n-3)/2, …, -(n-1)/2)` of `ν^{(n-1)/2} ⊗ ⋯ ⊗ ν^{-(n-1)/2}`.
See more: arthur-intro-trace-formula, §30, eq. (30.5), local case, p. 243, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243.
Catalogue: nt-def-the-local-set-2-gl-n-and-the-representation. -/
def spehExponent (n : ℕ) (i : Fin n) : ℝ := ((n : ℝ) - 1) / 2 - i

end Matrix.GeneralLinearGroup

namespace ArthurGLData

variable (D : ArthurGLData.{u}) {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (abs : Rˣ →* ℝ≥0) {V : D.Block → Type*} [∀ μ, AddCommGroup (V μ)] [∀ μ, Module ℂ (V μ)]
  [∀ μ, TopologicalSpace (V μ)] (σ : ∀ μ, Representation ℂ (GL (Fin (D.rank μ)) R) (V μ))

/-- The standard module of `μ ⊠ ν_n`: `I_P^G(μ ⊗ ⋯ ⊗ μ)` (`n` copies) with the Speh twist, over a
local field `R`. `V μ` is the space of the smooth representation `μ`, with the discrete topology if
`R` is non-archimedean and its usual topology if `R` is `ℝ` or `ℂ`. Tensor products are not
completed: all `K`-finite functions have their values in them.
See more: arthur-intro-trace-formula, §30, eq. (30.5), local case, p. 243, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243.
Catalogue: nt-def-the-local-set-2-gl-n-and-the-representation. -/
def spehInduced (x : D.Block × ℕ+) :=
  Representation.induced (blockDiagonalHom R) (sigmaBlockUnipotent R)
    (blockTwist abs (spehExponent x.2)) (Representation.piTensor fun _ : Fin x.2 => σ x.1)

/-- `π_ψ` for `ψ = μ ⊠ ν_n ∈ Ψ_2(GL(N))`: the top (unique irreducible quotient) of (30.5).
See more: arthur-intro-trace-formula, §30, eq. (30.5), local case, p. 243, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243.
Catalogue: nt-def-the-local-set-2-gl-n-and-the-representation. -/
def discreteRep (x : D.Block × ℕ+) := (D.spehInduced abs σ x).topQuotient

/-- `π_ψ = I_P^G((π_{ψ_1})^{⊗ℓ_1} ⊗ ⋯ ⊗ (π_{ψ_r})^{⊗ℓ_r})` (30.7), `ψ = Σ_j xs_j` (untwisted).
See more: arthur-intro-trace-formula, §30, eq. (30.7), local case, p. 243, unnumbered.
See more: arthur-intro-trace-formula, equations (30.6)-(30.7), §30, unnumbered, pp. 238-239.
See more: clay-harmonic-analysis-trace-formula, §30, equation (30.6).
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, formula (30.7), p. 239.
Catalogue: nt-def-the-local-set-gl-n-and-the-representation-for-a-formal-direc,
nt-def-arthur-parameter-2. -/
def paramRep {r : ℕ} (xs : Fin r → D.Block × ℕ+) :=
  Representation.induced (blockDiagonalHom R) (sigmaBlockUnipotent R) (blockTwist abs 0)
    (Representation.piTensor fun j => D.discreteRep abs σ (xs j))

/-- `Ψ̃⁺(GL(N))`: formal sums of `(μ ⊗ |det|^x) ⊠ ν_n`, `x ∈ ℝ` (`μ ⊗ |det|^x ∈ Π_2`).
See more: arthur-intro-trace-formula, §30, pp. 245-246, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 245-246.
Catalogue: nt-def-the-larger-local-set-g-and-the-twisted-character-by-analytic. -/
def PlusParam (N : ℕ) : Type u :=
  {ψ : Multiset ((D.Block × ℝ) × ℕ+) // (ψ.map fun x => D.rank x.1.1 * x.2).sum = N}

/-- `Ψ̃⁺`: the `θ`-fixed ones, `(μ ⊗ |det|^x)^θ = μ^∨ ⊗ |det|^{-x}`.
See more: arthur-intro-trace-formula, §30, pp. 245-246, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 245-246.
Catalogue: nt-def-the-larger-local-set-g-and-the-twisted-character-by-analytic. -/
def plusSelfDualParams (N : ℕ) : Set (D.PlusParam N) :=
  {ψ | ψ.1.map (fun x => ((D.dual x.1.1, -x.1.2), x.2)) = ψ.1}

/-- `ψ_t ∈ Ψ̃⁺`: the exponents scaled, `(μ ⊗ |det|^x) ⊠ ν_n ↦ (μ ⊗ |det|^{t x}) ⊠ ν_n`. Read with
imaginary exponents (`|det|^{i t x}`) it is the tempered unitary twist `ψ_{it}` of `ψ`.
See more: arthur-intro-trace-formula, §30, pp. 245-246, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 245-246.
Catalogue: nt-def-the-larger-local-set-g-and-the-twisted-character-by-analytic. -/
def scaleExponents {N : ℕ} (t : ℝ) (ψ : D.plusSelfDualParams N) : D.plusSelfDualParams N :=
  ⟨⟨ψ.1.1.map fun x => ((x.1.1, t * x.1.2), x.2), by rw [Multiset.map_map]; exact ψ.1.2⟩, by
    show Multiset.map _ (Multiset.map _ ψ.1.1) = Multiset.map _ ψ.1.1
    conv_rhs => rw [← ψ.2]
    simp only [Multiset.map_map, Function.comp_def, mul_neg]⟩

end ArthurGLData

namespace ArthurParameter

/-- `f̃_{G̃}(ψ)` for `ψ ∈ Ψ̃⁺`, by continuation in the central characters from the tempered case:
`χ f φ` is the tempered twisted character `f̃_{G̃}` of `f̃ = f` at the tempered parameter
`Σ (μ_j ⊗ |det|^{i y_j}) ⊠ ν_{n_j}` for `φ = Σ ((μ_j, y_j), n_j)`; the value is `F(1)` for the
entire `F` with `F(it) = f̃_{G̃}(ψ_{it})` (`h`; unique by the identity theorem), `ψ = ψ_1`.
See more: arthur-intro-trace-formula, §30, pp. 245-246, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 245-246.
Catalogue: nt-def-the-larger-local-set-g-and-the-twisted-character-by-analytic. -/
def continuedCharacter (D : ArthurGLData.{u}) {N : ℕ} {Hf : Type*}
    (χ : Hf → D.plusSelfDualParams N → ℂ) (f : Hf) (ψ : D.plusSelfDualParams N)
    (h : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ t : ℝ, F (t * Complex.I) = χ f (D.scaleExponents t ψ)) : ℂ :=
  h.choose 1

variable {N : ℕ} {Γ H : Type*} [Group Γ] [Group H] (L : Subgroup (GL (Fin N) ℂ × Γ))
  (ψG : H →* L) (s : GL (Fin N) ℂ)

/-- `ᴸG' = Ĝ' · ψ_G(L_ψ × SL(2, ℂ)) ≤ ᴸG`, `Ĝ' = Cent(s', Ĝ)°`, `Ĝ = {g | (g, 1) ∈ ᴸG}`.
See more: arthur-intro-trace-formula, §30, p. 245, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 245.
Catalogue: nt-con-the-endoscopic-datum-g-g-s-and-parameter-s-attached-to-a-sem. -/
def descentLGroup : Subgroup (GL (Fin N) ℂ × Γ) :=
  ((Subgroup.connectedComponentOfOne (Subgroup.centralizer {s} ⊓
    L.comap (MonoidHom.inl _ Γ) :)).map (Subgroup.subtype _)).map (MonoidHom.inl _ Γ) ⊔
      ψG.range.map L.subtype

/-- `ψ' = ψ_{s'}`: `ψ_G` factored through `ᴸG'` (`ξ' ∘ ψ_{G'} = ψ_G`, `ξ'` the inclusion).
See more: arthur-intro-trace-formula, §30, p. 245, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 245.
Catalogue: nt-con-the-endoscopic-datum-g-g-s-and-parameter-s-attached-to-a-sem. -/
def descentParameter : H →* descentLGroup L ψG s :=
  MonoidHom.codRestrict (L.subtype.comp ψG) _ fun x => Subgroup.mem_sup_right ⟨_, ⟨x, rfl⟩, rfl⟩

variable {O P : Type*} [Group O] [MulAction O P]

/-- `Π̃_unit(G)`: the `Out_{G̃}(G)`-orbits (`MulAction.orbitRel.Quotient O P`) of unitary `π`.
See more: arthur-intro-trace-formula, §30, p. 245, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 245.
Catalogue: nt-def-g-fin-g-and-the-pairing-f-fg. -/
def unitaryOrbits (U : Set P) : Set (MulAction.orbitRel.Quotient O P) := Quotient.mk _ '' U

/-- `Π̃_{fin,unit}(G) ⊆ Π̃_fin(G) = (Π̃(G) →₀ ℕ)`: the combinations of unitary orbits.
See more: arthur-intro-trace-formula, §30, p. 245, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 245.
Catalogue: nt-def-g-fin-g-and-the-pairing-f-fg. -/
def unitaryCombinations (U : Set P) : Submodule ℕ (MulAction.orbitRel.Quotient O P →₀ ℕ) :=
  Finsupp.supported ℕ ℕ (unitaryOrbits (O := O) U)

/-- `f ↦ f_G(π) = Σ_p n_p f_G(p)` for `π = Σ n_p p ∈ Π̃_fin(G)`, `t f = (p ↦ f_G(p))`.
See more: arthur-intro-trace-formula, §30, p. 245, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 245.
Catalogue: nt-def-g-fin-g-and-the-pairing-f-fg. -/
def characterPairing {Hf : Type*} [AddCommGroup Hf] [Module ℂ Hf]
    (t : Hf →ₗ[ℂ] MulAction.orbitRel.Quotient O P → ℂ)
    (π : MulAction.orbitRel.Quotient O P →₀ ℕ) : Hf →ₗ[ℂ] ℂ :=
  Finsupp.sum π fun p n => (n : ℂ) • (LinearMap.proj p ∘ₗ t)

/-- `Π̃_ψ = {I_P^G(π_{M,λ})}`: each `π_M = σ a ∈ Π̃_{ψ_M}` induced with `e^{⟨λ + ρ_P, H_M(m)⟩}`,
`H_M : M → a_M` the Harish-Chandra homomorphism (so the twist is a character of `M`).
See more: arthur-intro-trace-formula, §30, Remark 3 after Theorem 30.1, eq. (28.9) analogue, p. 247.
See more: clay-harmonic-analysis-trace-formula, §30, Remark 3 after Theorem 30.1, p. 247.
Catalogue: nt-con-the-induced-packet-from-a-nontempered-twist-m. -/
def inducedPacket {G M A aM : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M]
    [AddCommGroup aM] [Module ℝ aM] (i : M →* G) (U : Set G) (HM : M →* Multiplicative aM)
    (ρP lam : Module.Dual ℝ aM) {W : A → Type*} [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
    [∀ a, TopologicalSpace (W a)] [∀ a, IsTopologicalAddGroup (W a)]
    [∀ a, ContinuousConstSMul ℂ (W a)] (σ : ∀ a, Representation ℂ M (W a)) (a : A) :=
  Representation.induced i U
    (fun m => (Real.exp ((lam + ρP) (Multiplicative.toAdd (HM m))) : ℂ)) (σ a)

end ArthurParameter
