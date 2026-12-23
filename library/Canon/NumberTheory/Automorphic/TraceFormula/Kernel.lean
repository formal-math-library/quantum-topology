import Canon.NumberTheory.Automorphic.TraceFormula.RootDatum
import Canon.RepresentationTheory.Smooth.Measure

open MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace AutomorphicForm

variable {G : Type*} [Group G] (Γ : Subgroup G) {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*}
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] (ι : Ginf → G) {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin] (j : Gfin →* G) (r : ℕ∞)

/-- `C^r(G(ℚ)\G(𝔸)¹/K₀)`: the `φ` on `G(𝔸)¹ = G`, left invariant under `G(ℚ) = Γ`, right
invariant under `j(K₀)`, with `g ↦ φ(x ι(g))` of class `C^r` on `G(ℝ)¹` for every `x`.
See more: arthur-intro-trace-formula, §13, unnumbered, p. 70.
See more: clay-harmonic-analysis-trace-formula, §13, p. 70, prose.
Catalogue: nt-def-the-space-c-g-q-g-a-1-and-its-finite-differentiability-varia. -/
def contMDiffFunctionsLevel (K₀ : Subgroup Gfin) : Submodule ℂ (G → ℂ) where
  carrier := {φ | (∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) ∧ (∀ k ∈ K₀, ∀ x, φ (x * j k) = φ x) ∧
    ∀ x, ContMDiff 𝓜 𝓘(ℝ, ℂ) r fun g => φ (x * ι g)}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => contMDiff_const⟩
  add_mem' := fun {φ ψ} hφ hψ => ⟨fun γ hγ x => by simp only [Pi.add_apply, hφ.1 γ hγ, hψ.1 γ hγ],
    fun k hk x => by simp only [Pi.add_apply, hφ.2.1 k hk, hψ.2.1 k hk],
    fun x => (hφ.2.2 x).add (hψ.2.2 x)⟩
  smul_mem' := fun c φ hφ => ⟨fun γ hγ x => by simp only [Pi.smul_apply, hφ.1 γ hγ],
    fun k hk x => by simp only [Pi.smul_apply, hφ.2.1 k hk],
    fun x => (contMDiff_iff_contDiff.2 (contDiff_const_smul c)).comp (hφ.2.2 x)⟩

/-- `C^r(G(ℚ)\G(𝔸)¹) = lim_{→ K₀} C^r(G(ℚ)\G(𝔸)¹/K₀)` over the open compact subgroups `K₀` of
`G(𝔸_fin) = G_fin` (`r = ⊤`: `C^∞(G(ℚ)\G(𝔸)¹)`); with no open compact `K₀` it is `0`.
See more: arthur-intro-trace-formula, §13, unnumbered, p. 70.
See more: clay-harmonic-analysis-trace-formula, §13, p. 70, prose.
Catalogue: nt-def-the-space-c-g-q-g-a-1-and-its-finite-differentiability-varia. -/
def contMDiffFunctions : Submodule ℂ (G → ℂ) :=
  ⨆ K₀ : {K₀ : Subgroup Gfin // IsOpen (K₀ : Set Gfin) ∧ IsCompact (K₀ : Set Gfin)},
    contMDiffFunctionsLevel Γ 𝓜 ι j r K₀

end AutomorphicForm

namespace TraceFormula

section Distribution

variable {S ιd : Type*} [AddCommGroup S] [Module ℂ S] (E : ιd → Type*) [∀ i, AddCommGroup (E i)]
  [∀ i, Module ℂ (E i)] [∀ i, TopologicalSpace (E i)] (e : ∀ i, E i →ₗ[ℂ] S)

/-- The distributions on `G(𝔸)`: the linear forms `I` on `S = C_c^∞(G(𝔸))` continuous for the
inductive-limit topology of `S = ⋃ᵢ e i (E i)`, i.e. with `I ∘ e i` continuous on every step
`E i` (a level `K₀` and a compact support, with its `C^∞` topology).
See more: arthur-intro-trace-formula, §9, unnumbered, p. 52.
Catalogue: nt-def-distribution-continuous-linear-form-on-test-functions. -/
def distributions : Submodule ℂ (Module.Dual ℂ S) where
  carrier := {T | ∀ i, Continuous (T ∘ₗ e i)}
  zero_mem' := fun _ => continuous_const
  add_mem' := fun hT hT' i => (hT i).add (hT' i)
  smul_mem' := fun c _ hT i => (hT i).const_smul c

end Distribution

/-- The conjugate `f^y(x) = f(y x y⁻¹)` of a function `f` on `G(𝔸) = G` by `y ∈ G(𝔸)`.
See more: arthur-intro-trace-formula, §9, unnumbered, p. 52.
Catalogue: nt-not-conjugate-of-a-test-function-f-y. -/
def conjTestFunction {G V : Type*} [Group G] (y : G) (f : G → V) : G → V :=
  fun x => f (y * x * y⁻¹)

variable {ιd : Type*} (E : ιd → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, TopologicalSpace (E i)] {G : Type*} [Group G] {S : Submodule ℂ (G → ℂ)}
  (e : ∀ i, E i →ₗ[ℂ] S)

/-- The invariant distributions on `G(𝔸) = G`: distributions `I` on `S = C_c^∞(G(𝔸))` with
`I(f^y) = I(f)` for every `f ∈ S` and `y ∈ G`.
See more: arthur-intro-trace-formula, §9, unnumbered, p. 52.
Catalogue: nt-def-invariant-distribution. -/
def invariantDistributions : Submodule ℂ (Module.Dual ℂ S) where
  carrier := {T | T ∈ distributions E e ∧
    ∀ (y : G) (f f' : S), (f' : G → ℂ) = conjTestFunction y f → T f' = T f}
  zero_mem' := ⟨(distributions E e).zero_mem, fun _ _ _ _ => rfl⟩
  add_mem' := fun hT hT' => ⟨(distributions E e).add_mem hT.1 hT'.1, fun y f f' h => by
    simp only [LinearMap.add_apply, hT.2 y f f' h, hT'.2 y f f' h]⟩
  smul_mem' := fun c T hT => ⟨(distributions E e).smul_mem c hT.1, fun y f f' h => by
    simp only [LinearMap.smul_apply, hT.2 y f f' h]⟩

end TraceFormula

/-- `dλ` on `i𝔞_P^*` is dual to `dH` on `𝔞_P = 𝔞`: `dλ` is translation invariant and
`∫_{i𝔞_P^*} ∫_{𝔞_P} h(H) e^{-λ(H)} dH dλ = h(0)` for `h ∈ C_c^∞(𝔞_P)`, where `λ = iμ` and `dλ` is
a measure on `μ ∈ Module.Dual ℝ 𝔞`.
See more: arthur-intro-trace-formula, §7, p. 32, prose.
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
Catalogue: nt-not-fourier-dual-haar-measure. -/
def MeasureTheory.Measure.IsFourierDual {𝔞 : Type*} [NormedAddCommGroup 𝔞] [NormedSpace ℝ 𝔞]
    [MeasurableSpace 𝔞] [MeasurableSpace (Module.Dual ℝ 𝔞)] (dH : Measure 𝔞)
    (dl : Measure (Module.Dual ℝ 𝔞)) : Prop :=
  (∀ h : 𝔞 → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
    ∫ μ, ∫ H, h H * Complex.exp (-((μ H : ℂ) * Complex.I)) ∂dH ∂dl = h 0) ∧ dl.IsAddLeftInvariant

/-- Right translation `Hx ↦ Hxy` of the right coset space `H\G` by `y ∈ G`.
See more: arthur-intro-trace-formula, §4, unnumbered, p. 23.
See more: clay-harmonic-analysis-trace-formula, §4, unnumbered, p. 23.
Catalogue: nt-con-the-induced-representation-r-p. -/
def Subgroup.rightCosetTranslate {G : Type*} [Group G] (H : Subgroup G) (y : G) :
    Quotient (QuotientGroup.rightRel H) → Quotient (QuotientGroup.rightRel H) :=
  Quotient.map' (· * y) fun a b hab => QuotientGroup.rightRel_apply.mpr (by
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using
      QuotientGroup.rightRel_apply.mp hab)

namespace TraceFormula

variable {G : Type*} [Group G]

/-- `R_P`: `(R_P(y)φ)(x) = φ(xy)` on `L²(N_P(𝔸)M_P(ℚ)\G(𝔸))`, the right coset space of
`H = N_P(𝔸)M_P(ℚ)` with a measure `μ` preserved by right translations (`H = G(ℚ)`: `R`).
See more: arthur-intro-trace-formula, §4, unnumbered, p. 23.
See more: clay-harmonic-analysis-trace-formula, §4, unnumbered, p. 23.
Catalogue: nt-con-the-induced-representation-r-p. -/
def quotientRegularRep [MeasurableSpace G] (H : Subgroup G)
    (μ : Measure (Quotient (QuotientGroup.rightRel H)))
    (hμ : ∀ y, MeasurePreserving (H.rightCosetTranslate y) μ μ) :
    Representation ℂ G (Lp ℂ 2 μ) where
  toFun y := Lp.compMeasurePreservingₗ ℂ (H.rightCosetTranslate y) (hμ y)
  map_one' := by
    ext1 φ
    have key : ∀ t (ht : MeasurePreserving t μ μ), t = id →
        Lp.compMeasurePreservingₗ ℂ t ht φ = φ := by
      rintro t ht rfl; exact Lp.compMeasurePreserving_id_apply φ
    exact key _ _ (funext fun q => Quotient.inductionOn' q fun x => by
      simp only [Subgroup.rightCosetTranslate, mul_one, Quotient.map'_mk'', id_eq])
  map_mul' y z := by
    ext1 φ
    have key : ∀ t (ht : MeasurePreserving t μ μ),
        t = H.rightCosetTranslate z ∘ H.rightCosetTranslate y →
        Lp.compMeasurePreservingₗ ℂ t ht φ = Lp.compMeasurePreservingₗ ℂ _ (hμ y)
          (Lp.compMeasurePreservingₗ ℂ _ (hμ z) φ) := by
      rintro t ht rfl; exact Lp.compMeasurePreserving_comp_apply φ (hμ z) (hμ y)
    exact key _ _ (funext fun q => Quotient.inductionOn' q fun x => by
      simp only [Subgroup.rightCosetTranslate, Quotient.map'_mk'', Function.comp_apply,
        mul_assoc])

/-- `I_P(λ)`: `[I_P(λ,y)φ](x) = φ(xy) e^{(λ+ρ_P)(H_P(xy))} e^{-(λ+ρ_P)(H_P(x))}`, `λ = ν`.
See more: arthur-intro-trace-formula, §7, p. 32-33, prose.
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
Catalogue: nt-def-normalised-parabolically-induced-representation. -/
def normalizedInducedRep {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] (HP : G → 𝔞)
    (ρP : Module.Dual ℝ 𝔞) (ν : 𝔞 →ₗ[ℝ] ℂ) : Representation ℂ G (G → ℂ) where
  toFun y :=
    { toFun := fun φ x => φ (x * y) *
        Complex.exp (ν (HP (x * y)) + ρP (HP (x * y)) - (ν (HP x) + ρP (HP x)))
      map_add' := fun φ ψ => funext fun x => add_mul _ _ _
      map_smul' := fun c φ => funext fun x => mul_assoc _ _ _ }
  map_one' := LinearMap.ext fun φ => funext fun x => by
    simp only [mul_one, sub_self, Complex.exp_zero, LinearMap.coe_mk, AddHom.coe_mk,
      Module.End.one_apply]
  map_mul' y z := LinearMap.ext fun φ => funext fun x => by
    simp only [Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mul_assoc x y z, mul_assoc, ← Complex.exp_add]
    congr 2
    ring

/-- The kernel `K_P(x,y) = ∫_{N_P(𝔸)} Σ_{γ ∈ M_P(ℚ)} f(x⁻¹γny) dn` of `R_P(f)` (`N = N_P(𝔸)`,
`Γ = M_P(ℚ)`); for a standard parabolic `Q` it is `K_Q(x,y)`.
See more: arthur-intro-trace-formula, equation (4.1), p. 23.
See more: clay-harmonic-analysis-trace-formula, equation (4.1), p. 23.
See more: arthur-intro-trace-formula, §7, p. 36-37, prose.
Catalogue: nt-def-the-kernel-of-r-p-f, nt-def-kernel-k-q-x-y-of-r-q-f-along-a-parabolic-subgroup. -/
def parabolicKernel [MeasurableSpace G] (N Γ : Subgroup G) (dn : Measure N) (f : G → ℂ)
    (x y : G) : ℂ :=
  ∫ n : N, ∑' γ : Γ, f (x⁻¹ * γ * n * y) ∂dn

/-- `R̂_𝔓`: `[R̂_𝔓(y)F]_P(λ) = I_P(λ,y) F_P(λ)` on families `F = (F_P)_{P ∈ 𝔓}` of maps
`F_P : i𝔞_P^* = Λ P → H_P = V P` (`L̂_𝔓` is an invariant subspace); `R_𝔓` is
`Representation.subrepresentation` of `R` on `L²_𝔓(G(ℚ)\G(𝔸))`.
See more: arthur-intro-trace-formula, §7, p. 35, prose (discussion following Theorem 7.2(b)).
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered (prose following Theorem 7.2).
Catalogue: nt-def-the-constituents-r-p-and-r-p-of-the-regular-representation-a. -/
def familyInducedRep {ι : Type*} {Λ V : ι → Type*} [∀ P, AddCommGroup (V P)]
    [∀ P, Module ℂ (V P)] (I : ∀ P, Λ P → Representation ℂ G (V P)) :
    Representation ℂ G (∀ P, Λ P → V P) where
  toFun y :=
    { toFun := fun F P l => I P l y (F P l)
      map_add' := fun F F' => funext fun P => funext fun l => map_add _ _ _
      map_smul' := fun c F => funext fun P => funext fun l => map_smul _ _ _ }
  map_one' := LinearMap.ext fun F => funext fun P => funext fun l => by
    simp only [map_one, Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk]
  map_mul' y z := LinearMap.ext fun F => funext fun P => funext fun l => by
    simp only [map_mul, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]

end TraceFormula

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- `R_{G,disc,λ}(x) = R_{G,disc}(x) e^{λ(H_G(x))}`: the twist of `ρ = R_{G,disc}` by the character
`x ↦ e^{ν(H_G(x))}`, `ν = λ ∈ 𝔞_{G,ℂ}^*`.
See more: arthur-intro-trace-formula, §7, p. 32, prose.
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
Catalogue: nt-def-twisted-discrete-representation-r-g-disc. -/
def expCharTwist {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] (ρ : Representation ℂ G V)
    (HG : G →* Multiplicative 𝔞) (ν : 𝔞 →ₗ[ℝ] ℂ) : Representation ℂ G V where
  toFun x := Complex.exp (ν (HG x).toAdd) • ρ x
  map_one' := by simp only [map_one, toAdd_one, map_zero, Complex.exp_zero, one_smul]
  map_mul' x y := by
    rw [map_mul HG, toAdd_mul, map_add, Complex.exp_add, map_mul ρ, smul_mul_smul_comm]

variable [TopologicalSpace V] (ρ : Representation ℂ G V)

/-- `W` is an irreducible subspace of `(ρ, V)`: closed, nonzero, `ρ`-invariant, and with no
closed `ρ`-invariant subspaces other than `0` and `W`.
See more: arthur-intro-trace-formula, §7, p. 34, prose.
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
Catalogue: nt-def-k-finite-vectors-in-an-induced-representation. -/
def IsIrreducibleClosedSubspace (W : Submodule ℂ V) : Prop :=
  IsClosed (W : Set V) ∧ W ≠ ⊥ ∧ (∀ g, W ≤ W.comap (ρ g)) ∧ ∀ W' : Submodule ℂ V,
    IsClosed (W' : Set V) → (∀ g, W' ≤ W'.comap (ρ g)) → W' ≤ W → W' = ⊥ ∨ W' = W

/-- `H^0` of `(ρ, V)`: the `φ` whose translates `ρ(k)φ`, `k ∈ K`, span a finite-dimensional
space, and which lie in the span of finitely many irreducible closed invariant subspaces. The
source's `H_P^0` is the value at `(ρ, V) = (I_P(λ), H_P)` for `λ ∈ i𝔞_P^*` (e.g. `λ = 0`), with
`V` carrying the Hilbert topology of `H_P` (`‖φ‖² = ∫_K ∫ |φ(mk)|² dm dk`), not the pointwise
topology of `G → ℂ`. For `λ` off `i𝔞_P^*` the value depends on `λ`: the spherical `φ_K = 1` lies
in it at `λ = -ρ_P`, not at `λ = ρ_P`.
See more: arthur-intro-trace-formula, §7, p. 34, prose.
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
Catalogue: nt-def-k-finite-vectors-in-an-induced-representation. -/
def kFiniteIrreducibleVectors (K : Subgroup G) : Submodule ℂ V where
  carrier := {φ | FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => ρ k φ)) ∧
    ∃ Ws : Set (Submodule ℂ V), Ws.Finite ∧ (∀ W ∈ Ws, IsIrreducibleClosedSubspace ρ W) ∧
      φ ∈ sSup Ws}
  zero_mem' := ⟨Submodule.finiteDimensional_of_le (S₂ := ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => by
      simp only [Submodule.bot_coe, map_zero, Set.mem_singleton_iff])),
    ∅, Set.finite_empty, fun _ h => h.elim, zero_mem _⟩
  add_mem' := fun {φ ψ} hφ hψ => by
    obtain ⟨hφ₁, Ws, hWs, hirr, hmem⟩ := hφ
    obtain ⟨hψ₁, Ws', hWs', hirr', hmem'⟩ := hψ
    refine ⟨Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ (Set.range fun k : K => ρ k φ) ⊔
        Submodule.span ℂ (Set.range fun k : K => ρ k ψ))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_)), Ws ∪ Ws', hWs.union hWs',
      fun W hW => hW.elim (hirr W) (hirr' W), ?_⟩
    · rw [map_add]
      exact Submodule.add_mem_sup (Submodule.subset_span (Set.mem_range_self k))
        (Submodule.subset_span (Set.mem_range_self k))
    · rw [sSup_union]
      exact Submodule.add_mem_sup hmem hmem'
  smul_mem' := fun c φ hφ => by
    obtain ⟨hφ₁, Ws, hWs, hirr, hmem⟩ := hφ
    refine ⟨Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ (Set.range fun k : K => ρ k φ))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_)), Ws, hWs, hirr,
      Submodule.smul_mem _ c hmem⟩
    rw [map_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self k))

end Representation
