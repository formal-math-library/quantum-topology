import Canon.RepresentationTheory.Endoscopy.SpectralTransfer
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Ring

noncomputable section

open Filter
open scoped NNReal

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The counting function `V_N = |{v ∈ V : q_v ≤ N}|` of a set `V` of finite places, `q_v = |R/v|`
the cardinality of the residue field; places with infinite residue field are not counted.
See more: clay-harmonic-analysis-trace-formula, p. 253, unnumbered.
Catalogue: nt-not-counting-function-v-n-v-v-q-v-n. -/
def residueCardCount (V : Set (HeightOneSpectrum R)) (N : ℝ) : ℕ∞ :=
  Set.encard {v ∈ V | Finite (R ⧸ v.asIdeal) ∧ (Nat.card (R ⧸ v.asIdeal) : ℝ) ≤ N}

end IsDedekindDomain.HeightOneSpectrum

namespace TraceFormula

variable {ι H : Type*} [AddCommGroup H] [Module ℂ H]

/-- `S_t,disc(f) = Σ_{c ∈ C_t,disc(G)} S_c(f)`: for every `t ≥ 0`, each `S_c = Sc t c` satisfies
`S_c(fφ) = S_c(f) φ_G(c_v)` for `φ ∈ H(G_v, K_v)` at almost all `v` (depending on `f`), `c_v` from
a representative of `c`; for each `f` only finitely many `S_c(f)` are nonzero, with sum
`S_t,disc(f) = St t f`. `conv v φ f = fφ`, `sat v φ c_v = φ_G(c_v)`.
See more: clay-harmonic-analysis-trace-formula, p. 254, unnumbered.
Catalogue: nt-def-t-discrete-hecke-eigendistributions-s-c-f-in-the-stable-trac. -/
def IsDiscreteEigendecomposition {LG : Type*} [Group LG] {Hv : ι → Type*}
    (conv : ∀ v, Hv v → H →ₗ[ℂ] H) (sat : ∀ v, Hv v → ConjClasses LG → ℂ)
    (St : ℝ≥0 → Module.Dual ℂ H)
    (Sc : ℝ≥0 → Germ (cofinite : Filter ι) (ConjClasses LG) → Module.Dual ℂ H) : Prop :=
  ∀ t, (∀ c, ∃ c₀ : ι → ConjClasses LG, (c₀ : Germ (cofinite : Filter ι) _) = c ∧
      ∀ f, ∀ᶠ v in cofinite, ∀ φ, Sc t c (conv v φ f) = Sc t c f * sat v φ (c₀ v)) ∧
    ∀ f, (Function.support fun c => Sc t c f).Finite ∧ St t f = ∑ᶠ c, Sc t c f

/-- `C_t,disc(G)`: the classes `c` indexing the decomposition of `S_t,disc`, those with `S_c ≠ 0`.
See more: clay-harmonic-analysis-trace-formula, p. 254, unnumbered.
Catalogue: nt-def-t-discrete-hecke-eigendistributions-s-c-f-in-the-stable-trac. -/
def discreteClasses {C : Type*} (Sc : ℝ≥0 → C → Module.Dual ℂ H) (t : ℝ≥0) : Set C :=
  {c | Sc t c ≠ 0}

variable {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}

/-- `C_temp,cusp(G)`: the classes `c ∈ C_disc(G) = ⋃_t C_t,disc(G)` not in the image of `C_disc(M)`
(`CM ℒ`) for any Levi L-subgroup `ℒ = ᴸM ∈ levis` with `ᴸM ≠ ᴸG`, and whose components `c_v` are
bounded in `Ĝ` (a representative has powers with `Ĝ`-components in a compact set) for almost all `v`.
See more: clay-harmonic-analysis-trace-formula, p. 254, unnumbered.
See more: arthur-intro-trace-formula, p. 254, prose.
See more: arthur-intro-trace-formula, p. 254, prose.
Catalogue: nt-def-set-of-temperate-cuspidal-discrete-hecke-eigenclasses-c-temp. -/
def temperedCuspidalClasses
    (Sc : ℝ≥0 → Germ (cofinite : Filter ι) (ConjClasses (Ghat ⋊[ρG] W)) → Module.Dual ℂ H)
    (levis : Set (Subgroup (Ghat ⋊[ρG] W)))
    (CM : ∀ ℒ : Subgroup (Ghat ⋊[ρG] W), Set (Germ (cofinite : Filter ι) (ConjClasses ℒ))) :
    Set (Germ (cofinite : Filter ι) (ConjClasses (Ghat ⋊[ρG] W))) :=
  {c | (∃ t, c ∈ discreteClasses Sc t) ∧
    (∀ ℒ ∈ levis, ℒ ≠ ⊤ → c ∉ Germ.map (ConjClasses.map ℒ.subtype) '' CM ℒ) ∧
    c.LiftPred fun cl => ∃ x, ConjClasses.mk x = cl ∧
      ∃ K : Set Ghat, IsCompact K ∧ ∀ k : ℤ, (x ^ k).left ∈ K}

/-- `S_temp,cusp(f) = S^G_temp,cusp(f) = Σ_{c ∈ C_temp,cusp(G)} S_c(f)`, summed over the pairs
`(t, c)` with `S_c = Sc t c`; `hS` is the absolute convergence the source asserts.
See more: clay-harmonic-analysis-trace-formula, p. 254, unnumbered.
See more: arthur-intro-trace-formula, p. 254, prose.
See more: arthur-intro-trace-formula, p. 254, prose.
Catalogue: nt-def-set-of-temperate-cuspidal-discrete-hecke-eigenclasses-c-temp. -/
def temperedCuspidalPart
    (Sc : ℝ≥0 → Germ (cofinite : Filter ι) (ConjClasses (Ghat ⋊[ρG] W)) → Module.Dual ℂ H)
    (levis : Set (Subgroup (Ghat ⋊[ρG] W)))
    (CM : ∀ ℒ : Subgroup (Ghat ⋊[ρG] W), Set (Germ (cofinite : Filter ι) (ConjClasses ℒ)))
    (hS : ∀ f, Summable fun p : {p : ℝ≥0 × _ // p.2 ∈ temperedCuspidalClasses Sc levis CM} =>
      Sc p.1.1 p.1.2 f) :
    Module.Dual ℂ H where
  toFun f := ∑' p : {p : ℝ≥0 × _ // p.2 ∈ temperedCuspidalClasses Sc levis CM}, Sc p.1.1 p.1.2 f
  map_add' f g := by
    simp only [map_add]
    exact (hS f).tsum_add (hS g)
  map_smul' a f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    exact tsum_mul_left

end TraceFormula

namespace Endoscopy

variable {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}

/-- `Π_prim(G)`: the `π ∈ P = Π_temp,cusp(G)` that are not functorial images, for any elliptic
L-embedding `ρ j : G'^ → ᴸG` of (A.1)* (`G'^` the extension `e j` of `W` by `Ĝ'`) with image proper
in `ᴸG`, of any `π' ∈ P' j = Π(G'⁺, η'⁺)`: the Hecke family `c π` is not `ρ j` applied to `c' j π'`.
See more: clay-harmonic-analysis-trace-formula, p. 257, unnumbered.
See more: arthur-intro-trace-formula, p. 257, prose.
Catalogue: nt-def-primitive-tempered-cuspidal-automorphic-representations-pi-p. -/
def primitiveRepresentations {J : Type*} {m : J → ℕ}
    {Hhat : ∀ j, Subgroup (Matrix.GeneralLinearGroup (Fin (m j)) ℂ)} {E : J → Type*}
    [∀ j, Group (E j)] (e : ∀ j, GroupExtension (Hhat j) (E j) W) (σ : ∀ j, (e j).Section)
    (ρ : ∀ j, E j →* Ghat ⋊[ρG] W) {ι R : Type*} {R' : J → Type*} (P : Set R)
    (c : R → Germ (cofinite : Filter ι) (ConjClasses (Ghat ⋊[ρG] W))) (P' : ∀ j, Set (R' j))
    (c' : ∀ j, R' j → Germ (cofinite : Filter ι) (ConjClasses (E j))) : Set R :=
  {π ∈ P | ∀ j, IsEllipticLEmbedding (e j) (σ j) (ρ j) → (ρ j).range ≠ ⊤ →
    ∀ π' ∈ P' j, c π ≠ Germ.map (ConjClasses.map (ρ j)) (c' j π')}

end Endoscopy
