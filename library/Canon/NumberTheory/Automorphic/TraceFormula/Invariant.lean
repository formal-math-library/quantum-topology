import Canon.Manifold.SmoothFormTopology
import Canon.NumberTheory.Automorphic.TraceFormula.Kernel
import Canon.NumberTheory.Automorphic.TraceFormula.Setup
import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.Basic
import Mathlib.RepresentationTheory.Basic

noncomputable section

open MeasureTheory TensorProduct Pointwise
open scoped ContDiff Manifold Topology

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]

/-- The `ζ⁻¹`-equivariant Hecke space `H(G_V, ζ_V)` on `G_V = G_∞ × G_{V,fin}` (`G_∞` charted by
`𝓜`): the `K_V`-finite `f : G_V → ℂ` that are smooth in the archimedean variable, invariant under
right translation by a neighbourhood of `1` in the finite variable (locally constant there),
satisfy `f(zx) = ζ_V(z)⁻¹ f(x)` for `z ∈ Z_V`, and are compactly supported modulo `Z_V`
(`tsupport f ⊆ Z_V · C`, `C` compact): Arthur's Hecke algebra on `G_V` (K-finite functions in
`C_c^∞`, p. 118), made `ζ_V⁻¹`-equivariant. `Z_V` central, `ζ_V` continuous and `K_V` compact are
hypotheses of statements.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 205, prose).
See more: arthur-intro-trace-formula, p. 205, prose.
Catalogue: nt-def-the-v-1-equivariant-hecke-algebra-h-g-v-v. -/
def equivariantHeckeSpace (Z : Subgroup (Ginf × Gfin)) (ζ : Z →* ℂˣ)
    (K : Subgroup (Ginf × Gfin)) : Submodule ℂ (Ginf × Gfin → ℂ) :=
  Submodule.kFinite
    { carrier := {f | (∀ y, ContMDiff 𝓜 𝓘(ℝ, ℂ) ∞ fun x => f (x, y)) ∧
        (∃ U ∈ 𝓝 (1 : Gfin), ∀ x y, ∀ u ∈ U, f (x, y * u) = f (x, y)) ∧
        (∀ (z : Z) (g : Ginf × Gfin), f (z * g) = ((ζ z)⁻¹ : ℂˣ) * f g) ∧
        ∃ C : Set (Ginf × Gfin), IsCompact C ∧ tsupport f ⊆ (Z : Set (Ginf × Gfin)) * C}
      zero_mem' := ⟨fun _ => contMDiff_const, ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ => rfl⟩,
        fun _ _ => by simp only [Pi.zero_apply, Units.val_inv_eq_inv_val, mul_zero], ∅,
        isCompact_empty, by simp only [tsupport_zero, Set.mul_empty, Std.le_refl]⟩
      add_mem' := by
        rintro f g ⟨hf, ⟨U, hU, hfU⟩, hfz, C, hC, hfC⟩ ⟨hg, ⟨V, hV, hgV⟩, hgz, D, hD, hgD⟩
        refine ⟨fun y => (hf y).add (hg y), ⟨U ∩ V, Filter.inter_mem hU hV, fun x y u hu => by
          simp only [Pi.add_apply, hfU x y u hu.1, hgV x y u hu.2]⟩,
          fun z x => by
            simp only [Pi.add_apply, hfz, Units.val_inv_eq_inv_val, hgz, mul_add],
          C ∪ D, hC.union hD, ?_⟩
        rw [Set.mul_union]
        exact (tsupport_add f g).trans (Set.union_subset_union hfC hgD)
      smul_mem' := by
        rintro c f ⟨hf, ⟨U, hU, hfU⟩, hfz, C, hC, hfC⟩
        exact ⟨fun y => (contMDiff_iff_contDiff.2 (contDiff_const_smul c)).comp (hf y),
          ⟨U, hU, fun x y u hu => by simp only [Pi.smul_apply, hfU x y u hu]⟩,
          fun z x => by
            simp only [Pi.smul_apply, hfz, Units.val_inv_eq_inv_val, smul_eq_mul, mul_left_comm],
          C, hC,
          (tsupport_smul_subset_right (fun _ => c) f).trans hfC⟩ }
    K

/-- The invariant space `I(G_V, ζ_V)`: the functions `π ↦ f_G(π) = Θ_π(f)` on a set `Π` of
(tempered) representations, `f ∈ H(G_V, ζ_V)`, for their characters `Θ_π`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered.
See more: arthur-intro-trace-formula, §29, unnumbered.
Catalogue: nt-con-the-equivariant-hecke-algebras-h-g-v-and-i-g-v. -/
def invariantHeckeSpace (Z : Subgroup (Ginf × Gfin)) (ζ : Z →* ℂˣ) (K : Subgroup (Ginf × Gfin))
    {Rep : Type*} (Θ : Rep → Module.Dual ℂ (Z.equivariantHeckeSpace 𝓜 ζ K)) :
    Submodule ℂ (Rep → ℂ) :=
  LinearMap.range (LinearMap.pi Θ)

/-- `G_V^Z = {x ∈ G_V | H_G(x) ∈ a_Z}`, with `a_Z` read as the real span of `H_G(Z_V)` in `a_G`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered.
See more: arthur-intro-trace-formula, §29, unnumbered.
Catalogue: nt-con-the-equivariant-hecke-algebras-h-g-v-and-i-g-v. -/
def centralHarishChandraSubgroup (Z : Subgroup G) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (HG : G →* Multiplicative E) : Subgroup G :=
  Subgroup.comap HG (AddSubgroup.toSubgroup
    (Submodule.span ℝ ((fun z => Multiplicative.toAdd (HG z)) '' (Z : Set G))).toAddSubgroup)

/-- `H(G, V, ζ) = H(G_V^Z, ζ_V)`: the restrictions to `G_V^Z` of the functions in `H(G_V, ζ_V)`
(as `C_c^∞(G(𝔸)¹)` is realised by restriction); with `K_V ≤ G_V^Z` and `G_V = G_V^Z · A` for a
closed central `A` (the case `V ⊇ S_∞`), this is the Hecke space of `G_V^Z` itself. Its invariant
analogue `I(G, V, ζ)` is the range of `f ↦ (π ↦ Θ_π(f))` on it, as in `invariantHeckeSpace`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered.
See more: arthur-intro-trace-formula, §29, unnumbered.
Catalogue: nt-con-the-equivariant-hecke-algebras-h-g-v-and-i-g-v. -/
def centralEquivariantHeckeSpace (Z : Subgroup (Ginf × Gfin)) (ζ : Z →* ℂˣ)
    (K : Subgroup (Ginf × Gfin)) {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (HG : Ginf × Gfin →* Multiplicative 𝔞) :
    Submodule ℂ (Z.centralHarishChandraSubgroup HG → ℂ) :=
  (Z.equivariantHeckeSpace 𝓜 ζ K).map
    (LinearMap.funLeft ℂ ℂ ((↑) : Z.centralHarishChandraSubgroup HG → Ginf × Gfin))

/-- The invariant space `I(G, V, ζ) = I(G_V^Z, ζ_V)`: the functions `π ↦ f_G(π) = Θ_π(f)` on a set
`Π` of representations of `G_V^Z`, `f ∈ H(G, V, ζ)`, for their (input) characters `Θ_π`; for a Levi
`M` in place of `G`, the codomain `I(M, V, ζ)` of `φ_M`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered.
See more: arthur-intro-trace-formula, §29, unnumbered.
Catalogue: nt-con-the-equivariant-hecke-algebras-h-g-v-and-i-g-v. -/
def centralInvariantHeckeSpace (Z : Subgroup (Ginf × Gfin)) (ζ : Z →* ℂˣ)
    (K : Subgroup (Ginf × Gfin)) {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (HG : Ginf × Gfin →* Multiplicative 𝔞) {Rep : Type*}
    (Θ : Rep → Module.Dual ℂ (Z.centralEquivariantHeckeSpace 𝓜 ζ K HG)) :
    Submodule ℂ (Rep → ℂ) :=
  LinearMap.range (LinearMap.pi Θ)

end Subgroup

namespace ComplementaryLemmas

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]

/-- The step of `C_c^∞(G_V, ζ_V)` for a set `C` and a subgroup `U` of `G_{V,fin}`: the functions
with support in `Z_V C` that are invariant under right translation by `U`. Here `C_c^∞(G_V, ζ_V)` is
the space `equivariantHeckeSpace` for `K = 1`, where every function is `K`-finite. -/
def equivariantStep (Z : Subgroup (Ginf × Gfin)) (ζ : Z →* ℂˣ) (C : Set (Ginf × Gfin))
    (U : Subgroup Gfin) : Submodule ℂ (Z.equivariantHeckeSpace 𝓜 ζ ⊥) where
  carrier := {f | tsupport (f : Ginf × Gfin → ℂ) ⊆ Z * C ∧
    ∀ x y, ∀ u ∈ U, (f : Ginf × Gfin → ℂ) (x, y * u) = (f : Ginf × Gfin → ℂ) (x, y)}
  zero_mem' := ⟨by simp, fun _ _ _ _ => rfl⟩
  add_mem' := fun hf hg => ⟨(tsupport_add _ _).trans (Set.union_subset hf.1 hg.1),
    fun x y u hu => by simp [hf.2 x y u hu, hg.2 x y u hu]⟩
  smul_mem' := fun c _ hf => ⟨(tsupport_smul_subset_right (fun _ => c) _).trans hf.1,
    fun x y u hu => by simp [hf.2 x y u hu]⟩

/-- The `C^∞` topology of a step: functions converge when at every `y ∈ G_{V,fin}` all derivatives
of the `x ↦ f (x, y)` converge uniformly on the compact subsets of `G_∞`. This is the topology
`Manifold.smoothFormTopology` of the forms of degree `0`. -/
@[instance_reducible]
def equivariantStepTopology [IsManifold 𝓜 ∞ Ginf] (Z : Subgroup (Ginf × Gfin)) (ζ : Z →* ℂˣ)
    (C : Set (Ginf × Gfin)) (U : Subgroup Gfin) : TopologicalSpace (equivariantStep 𝓜 Z ζ C U) :=
  ⨅ y : Gfin, .induced (fun f x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓜 x)
    (Fin 0) ((f : Ginf × Gfin → ℂ) (x, y))) (Manifold.smoothFormTopology 𝓜 Ginf ℂ 0)

end ComplementaryLemmas

namespace Subgroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]

/-- `D(G_V, ζ_V)`: the invariant distributions on `G_V` that are `ζ_V`-equivariant under `Z_V` and
supported on the preimage of finitely many conjugacy classes of `G_V / Z_V`. They are the linear
forms on all smooth `ζ_V⁻¹`-equivariant functions of compact support modulo `Z_V`, `K`-finite or
not, that

* are continuous on the functions with support in `Z_V C` that are right invariant under `U`, for
  every compact `C` and every open subgroup `U` of `G_{V,fin}`;
* take the same value on a function and on all its conjugates;
* vanish on every `f` whose support is disjoint from the closure of `Z_V · (finitely many classes)`,
  so that derivatives across the classes are allowed.

A distribution is regarded as a linear form on `H(G_V, ζ_V)` by restriction to the `K_V`-finite
functions.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (p. 205, prose).
See more: arthur-intro-trace-formula, p. 205, prose.
Catalogue: nt-def-the-space-of-invariant-distributions-d-g-v-v. -/
def equivariantInvariantDistributions [IsManifold 𝓜 ∞ Ginf] (Z : Subgroup (Ginf × Gfin))
    (ζ : Z →* ℂˣ) : Submodule ℂ (Module.Dual ℂ (Z.equivariantHeckeSpace 𝓜 ζ ⊥)) where
  carrier := {T | T ∈ (
      let ι := {C : Set (Ginf × Gfin) // IsCompact C} × OpenSubgroup Gfin
      letI (i : ι) := ComplementaryLemmas.equivariantStepTopology 𝓜 Z ζ i.1 i.2
      TraceFormula.invariantDistributions (fun i : ι => ComplementaryLemmas.equivariantStep 𝓜 Z ζ i.1 i.2)
        fun _ => Submodule.subtype _) ∧
    ∃ S : Finset (Ginf × Gfin), ∀ f : Z.equivariantHeckeSpace 𝓜 ζ ⊥,
      Disjoint (tsupport (f : Ginf × Gfin → ℂ)) (_root_.closure
        ((Z : Set (Ginf × Gfin)) * ⋃ s ∈ S, Set.range fun g => g * s * g⁻¹)) → T f = 0}
  zero_mem' := ⟨Submodule.zero_mem _, ∅, fun _ _ => rfl⟩
  add_mem' := by
    classical
    rintro T T' ⟨hT, S, hS⟩ ⟨hT', S', hS'⟩
    refine ⟨Submodule.add_mem _ hT hT', S ∪ S', fun f hf => ?_⟩
    have hmono : ∀ S₀ : Finset (Ginf × Gfin), S₀ ⊆ S ∪ S' →
        Disjoint (tsupport (f : Ginf × Gfin → ℂ)) (_root_.closure
          ((Z : Set (Ginf × Gfin)) * ⋃ s ∈ S₀, Set.range fun g => g * s * g⁻¹)) :=
      fun S₀ h => hf.mono_right (_root_.closure_mono (Set.mul_subset_mul_left
        (Set.iUnion₂_subset fun s hs => Set.subset_iUnion₂ (s := fun s (_ : s ∈ S ∪ S') =>
          Set.range fun g : Ginf × Gfin => g * s * g⁻¹) s (h hs))))
    rw [LinearMap.add_apply, hS f (hmono S Finset.subset_union_left),
      hS' f (hmono S' Finset.subset_union_right), add_zero]
  smul_mem' := by
    rintro c T ⟨hT, S, hS⟩
    exact ⟨Submodule.smul_mem _ c hT, S,
      fun f hf => by simp only [LinearMap.smul_apply, hS f hf, smul_eq_mul, mul_zero]⟩

end Subgroup

namespace Representation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]

/-- The basis `Π(G_V^Z, ζ_V) = ⊔_{t ≥ 0} Π_t(G_V^Z, ζ_V)`: the family of irreducible characters
`Θ_π ∈ H(G_V^Z, ζ_V)^*`, indexed by the disjoint union over `t ≥ 0` of the sets `Π_t ⊆ X`
(archimedean infinitesimal character of norm `t`), for input characters `Θ : X → H(G_V^Z, ζ_V)^*`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 227-228).
Catalogue: nt-def-the-basis-g-v-z-v-of-irreducible-characters. -/
def irreducibleCharacterBasis (Z : Subgroup (Ginf × Gfin)) (ζ : Z →* ℂˣ)
    (K : Subgroup (Ginf × Gfin)) {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (HG : Ginf × Gfin →* Multiplicative 𝔞) {X : Type*} (Pt : ℝ → Set X)
    (Θ : X → Module.Dual ℂ (Z.centralEquivariantHeckeSpace 𝓜 ζ K HG)) :
    (Σ t : Set.Ici (0 : ℝ), Pt t) → Module.Dual ℂ (Z.centralEquivariantHeckeSpace 𝓜 ζ K HG) :=
  fun p => Θ p.2

/-- The unramified normalizing factor `r_{Q|P}(c_λ) = L(0, c_λ, ρ_{Q|P}) L(1, c_λ, ρ_{Q|P})⁻¹`, for
the continued unramified L-function `L λ s = L(s, c_λ, ρ_{Q|P})`: the factor (28.12) at the places
where `ε = 1`. As in (28.12), both values are those of `ρ_{Q|P}`. The display on p. 219 prints its
contragredient `ρ_{Q|P}^∨` in the second one, which differs from our formal reading: the factor would then no longer be the
value of the intertwining integral on the spherical function.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 219), following (28.12).
See more: arthur-intro-trace-formula, §29, unnumbered.
Catalogue: nt-con-the-unramified-normalizing-factor-rq-p-c. -/
def unramifiedNormalizingFactor {ι : Type*} (L : (ι → ℂ) → ℂ → ℂ) (ν : ι → ℂ) : ℂ :=
  L ν 0 * (L ν 1)⁻¹

/-- The `(G, M)`-family `r_Q(Λ, c_λ) = r_{Q|Q̄}(c_λ)⁻¹ r_{Q|Q̄}(c_{λ+Λ/2})`, `Q ∈ P(M)`, with
`L q λ s = L(s, c_λ, ρ_{q|q̄})`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 219).
Catalogue: nt-con-g-m-family. -/
def unramifiedGMFamily {Q ι : Type*} (L : Q → (ι → ℂ) → ℂ → ℂ) (q : Q) (ν Λ : ι → ℂ) : ℂ :=
  (unramifiedNormalizingFactor (L q) ν)⁻¹ *
    unramifiedNormalizingFactor (L q) (ν + (1 / 2 : ℂ) • Λ)

/-- `π × c = π ⊗ π^V(c)`, a representation of `M(𝔸) = M_V × M^V`, for `π` of `M_V` and the
unramified `πc = π^V(c)` of `M^V` (unitarity is a hypothesis of statements).
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 219).
Catalogue: nt-def-the-representation-c. -/
def unramifiedProduct {GV GW W W' : Type*} [Group GV] [Group GW] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] (π : Representation ℂ GV W) (πc : Representation ℂ GW W') :
    Representation ℂ (GV × GW) (W ⊗[ℂ] W') :=
  Representation.tprod (π.comp (MonoidHom.fst GV GW)) (πc.comp (MonoidHom.snd GV GW))

end Representation

namespace MeasureTheory.QuotientHaarData

variable {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- `r^{G_v}_{M_v}(k) = J_{M_v}(k, u_v) = |D(k)|^{1/2} ∫_{G_k\G} u_v(x⁻¹kx) v_M(x) dx`, `u_v = 1_K`
(`K = K_v` hyperspecial), `D = D(k)` the Weyl discriminant, `μ` quotient data on `A\G`, `A = G_k`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 225-226).
Catalogue: nt-def-weighted-orbital-integral-3. -/
def unramifiedWeightedOrbitalIntegral (P : RootPairing ι ℤ M N) (L : Set ι) (Mₗ K : Subgroup G)
    (U : Set ι → Subgroup G) (H : Mₗ →* Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L)))
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℤ (P.leviCorootKernel L)) {A : Subgroup G}
    (μ : QuotientHaarData G A) (D : ℝ) (k : G) : ℂ :=
  ((|D| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (letI : MulAction G G := MulAction.compHom G MulAut.conj
    μ.weightedOrbitalIntegral P L Mₗ K U H e k ((K : Set G).indicator 1))

end MeasureTheory.QuotientHaarData

namespace TraceFormula

/-- `a^G(γ) = Σ_{M ∈ ℒ} |W_0^M| |W_0^G|⁻¹ Σ_k a_M^ell(γ_M × k) r_M^G(k)` (eq. 29.3), for
`aEll M k = a_M^ell(γ_M × k)` and `r M k = r_M^G(k) = J_M(k, u_S^V)` (eq. 29.2).
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (eq. 29.2, 29.3).
Catalogue: nt-con-geometric-coefficients-a-m-g-via-unramified-weighted-orbital. -/
def geometricCoefficient {ℒ : Type*} [Fintype ℒ] {κ : ℒ → Type*} (wM : ℒ → ℕ) (wG : ℕ)
    (aEll r : ∀ M, κ M → ℂ) : ℂ :=
  ∑ M, ((wM M : ℂ) / wG) * ∑ᶠ k, aEll M k * r M k

/-- `I^G(f) = J(f) - Σ_{M ∈ ℒ, M ≠ G} |W_0^M| |W_0^G|⁻¹ Î^M(φ_M(f))` on `H(G, V, ζ)` (the analogue
of (23.10)), for `J`, the maps `φ_M : H(G, V, ζ) → I(M, V, ζ)` and the forms `Î^M`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (eq. 29.1).
See more: arthur-intro-trace-formula, §29, unnumbered.
See more: arthur-intro-trace-formula, §29, eq. (29.1).
Catalogue: nt-con-the-invariant-linear-form-i-i-g-on-h-g-v. -/
def invariantLinearForm {ℒ : Type*} [Fintype ℒ] [DecidableEq ℒ] {H : Type*} [AddCommGroup H]
    [Module ℂ H] {IM : ℒ → Type*} [∀ M, AddCommGroup (IM M)] [∀ M, Module ℂ (IM M)] (G : ℒ)
    (wM : ℒ → ℕ) (J : Module.Dual ℂ H) (φ : ∀ M, H →ₗ[ℂ] IM M) (Ihat : ∀ M, Module.Dual ℂ (IM M)) :
    Module.Dual ℂ H :=
  J - ∑ M ∈ Finset.univ.erase G, ((wM M : ℂ) / wM G) • (Ihat M).comp (φ M)

/-- `C^V_disc(M, ζ)`: the families `c` with `π × c ∈ Π_{t,disc}(M, ζ)` for some `t ≥ 0`, some `π`.
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 219).
Catalogue: nt-def-the-set-c-v-disc-m. -/
def discreteUnramifiedFamilies {X C Y : Type*} (times : X → C → Y) (Pdisc : ℝ → Set Y) : Set C :=
  {c | ∃ t, 0 ≤ t ∧ ∃ π, times π c ∈ Pdisc t}

/-- `Π_t(G, V, ζ) = {π_λ^G | M ∈ ℒ, π ∈ Π_{t,disc}(M), λ ∈ i a_{M,Z}^*/i a_{G,Z}^*}` (after (22.6)).
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 219), cited as [A27, p. 205].
Catalogue: nt-def-the-set-t-g-v-and-the-measure-d. -/
def spectralSupport {ℒ Y : Type*} {X Λ : ℒ → Type*} (Pdisc : ∀ M, Set (X M))
    (ind : ∀ M, X M → Λ M → Y) : Set Y :=
  ⋃ M, ⋃ π ∈ Pdisc M, Set.range (ind M π)

/-- `dπ = Σ_M |W_0^M| |W_0^G|⁻¹ Σ_{π ∈ Π_{t,disc}(M)} (λ ↦ π_λ^G)_* dλ` on `Π_t(G, V, ζ)` (22.7).
See more: clay-harmonic-analysis-trace-formula, §29, unnumbered (p. 219), cited as [A27, p. 205].
Catalogue: nt-def-the-set-t-g-v-and-the-measure-d. -/
def spectralMeasure {ℒ Y : Type*} [Fintype ℒ] [MeasurableSpace Y] {X Λ : ℒ → Type*}
    [∀ M, MeasurableSpace (Λ M)] (wM : ℒ → ℕ) (wG : ℕ) (Pdisc : ∀ M, Set (X M))
    (ind : ∀ M, X M → Λ M → Y) (dl : ∀ M, Measure (Λ M)) : Measure Y :=
  ∑ M, ((wM M : ENNReal) / wG) • Measure.sum fun π : Pdisc M => (dl M).map (ind M π)

end TraceFormula
