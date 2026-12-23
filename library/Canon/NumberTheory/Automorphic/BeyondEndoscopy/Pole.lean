import Canon.NumberTheory.Automorphic.Functoriality
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Semisimple

noncomputable section

open Filter Topology IsDedekindDomain
open scoped NNReal

namespace Representation

variable {ι L E : Type*} [Group L] [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- `n(π, r) = m`: the order of the pole at `s = 1` of `L^V(s, π, r) = ∏_{v ∉ V} det(1 -
r(c_v) q_v^{-s})⁻¹` (`ι` the places outside `V`) is `m`, i.e. `Res_{s=1}(-L'/L) = m`, read as
`(σ - 1)(-L'/L)(σ) → m` for real `σ → 1⁺`.
See more: arthur-intro-trace-formula, p. 252, prose.
See more: clay-harmonic-analysis-trace-formula, p. 252, unnumbered.
Catalogue: nt-def-order-of-the-pole-at-s-1-of-the-partial-l-function-attached. -/
def HasPoleOrderAtOne (r : Representation ℂ L E) (c : ι → L) (q : ι → ℕ) (m : ℤ) : Prop :=
  Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) *
    -(deriv (r.partialLFunction c q) σ / r.partialLFunction c q σ)) (𝓝[>] 1) (𝓝 (m : ℂ))

end Representation

namespace LanglandsDual

variable {W : Type*} [Group W] {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
  {ρG : W →* MulAut Ghat}

/-- The ramification locus `V_ram(G, r)`: the places `v` at which `G` or `r` is ramified, i.e. some
`w` in the inertia group `I v` acts nontrivially on `Ĝ` or has `r(1 ⋊ w) ≠ 1`.
See more: arthur-intro-trace-formula, p. 252, prose.
See more: clay-harmonic-analysis-trace-formula, p. 252, unnumbered.
Catalogue: nt-def-ramification-locus-of-a-group-and-a-representation-of-the-l. -/
def ramificationLocus {ι E : Type*} [AddCommGroup E] [Module ℂ E] (I : ι → Subgroup W)
    (r : Representation ℂ (Ghat ⋊[ρG] W) E) : Set ι :=
  {v | ¬ ∀ w ∈ I v, ρG w = 1 ∧ r (.inr w) = 1}

variable {ι L E : Type*} [Group L] [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- `n(c, r) = m` for a family `c` of classes of `ᴸG` (a germ along the cofinite filter): for some
representative `c₀`, `n(π, r) = m` for the partial L-function `L(s, c^S, r)` of `c₀` outside `S`
for every large enough finite `S` (eventually along `atTop`). Two representatives are conjugate
off a finite set, so `m` depends neither on `c₀` nor on `S`.
See more: arthur-intro-trace-formula, p. 254-255, prose.
See more: clay-harmonic-analysis-trace-formula, p. 255, unnumbered.
Catalogue: nt-def-order-of-the-pole-n-c-r-for-a-stable-discrete-class-c. -/
def HasClassPoleOrder (r : Representation ℂ L E) (q : ι → ℕ)
    (c : Germ (cofinite : Filter ι) (ConjClasses L)) (m : ℤ) : Prop :=
  ∃ c₀ : ι → L, ((fun v => ConjClasses.mk (c₀ v) : ι → ConjClasses L) :
    Germ (cofinite : Filter ι) (ConjClasses L)) = c ∧
      ∀ᶠ S : Finset ι in atTop,
        r.HasPoleOrderAtOne (fun v : {v // v ∉ S} => c₀ v) (fun v => q v) m

end LanglandsDual

namespace TraceFormula

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {H : Type*} [AddCommGroup H] [Module ℂ H]
  {Hv : HeightOneSpectrum R → Type*}

/-- `φ^r_v ∈ H(G_v, K_v)` has Satake transform `(φ^r_v)_G(c(π_v)) = tr r(c(π_v))` at every place
`v ∉ V` and every unramified class `c(π_v) ∈ unr v` at `v` (the semisimple classes of `ᴸG` over
`Frob_v`); nothing is asked at the places of `V` or off `unr v`.
See more: arthur-intro-trace-formula, p. 253, prose.
See more: clay-harmonic-analysis-trace-formula, p. 253, unnumbered.
Catalogue: nt-con-langlands-test-functions-f-n-depending-on-a-representation-r. -/
def IsLanglandsTestFamily {L E : Type*} [Group L] [AddCommGroup E] [Module ℂ E]
    (sat : ∀ v, Hv v → ConjClasses L → ℂ) (r : Representation ℂ L E)
    (V : Set (HeightOneSpectrum R)) (unr : HeightOneSpectrum R → Set (ConjClasses L))
    (φr : ∀ v, Hv v) : Prop :=
  ∀ v ∉ V, ∀ x, ConjClasses.mk x ∈ unr v →
    sat v (φr v) (ConjClasses.mk x) = LinearMap.trace ℂ E (r x)

/-- Langlands' test function `f_N = f φ_N = Σ_{v ∉ V, q_v ≤ N} f φ^r_v`.
See more: arthur-intro-trace-formula, p. 253, prose.
See more: clay-harmonic-analysis-trace-formula, p. 253, unnumbered.
Catalogue: nt-con-langlands-test-functions-f-n-depending-on-a-representation-r. -/
def langlandsTestFunction (conv : ∀ v, Hv v → H →ₗ[ℂ] H) (φr : ∀ v, Hv v)
    (V : Set (HeightOneSpectrum R)) (N : ℕ) (f : H) : H :=
  ∑ᶠ v ∈ {v ∈ Vᶜ | Finite (R ⧸ v.asIdeal) ∧ (Nat.card (R ⧸ v.asIdeal) : ℝ) ≤ N}, conv v (φr v) f

/-- `I_temp,cusp(f) = tr R_temp,cusp(f) = Σ_{π ∈ P} m(π) tr π(f)`, `P` the tempered cuspidal
representations, `m` their cuspidal multiplicities, `χ π f = tr π(f)`; `hS` absolute convergence.
See more: arthur-intro-trace-formula, p. 253, prose.
See more: clay-harmonic-analysis-trace-formula, p. 253, unnumbered.
Catalogue: nt-def-tempered-cuspidal-part-of-the-invariant-trace-formula-and-it. -/
def temperedCuspidalTrace {X : Type*} (P : Set X) (m : X → ℕ) (χ : X → Module.Dual ℂ H)
    (hS : ∀ f, Summable fun π : P => (m π : ℂ) * χ π f) : Module.Dual ℂ H where
  toFun f := ∑' π : P, (m π : ℂ) * χ π f
  map_add' f g := by
    simp only [map_add, mul_add]
    exact (hS f).tsum_add (hS g)
  map_smul' a f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ a]
    exact tsum_mul_left

/-- The `r`-limit `Λ^r(f) = lim_N Λ(f_N) V_N⁻¹ = a` of a linear form `Λ` (`I_temp,cusp` gives
`I^r_temp,cusp`).
See more: arthur-intro-trace-formula, p. 253, prose.
See more: clay-harmonic-analysis-trace-formula, p. 253, unnumbered.
Catalogue: nt-def-tempered-cuspidal-part-of-the-invariant-trace-formula-and-it. -/
def HasRLimit (Λ : Module.Dual ℂ H) (conv : ∀ v, Hv v → H →ₗ[ℂ] H) (φr : ∀ v, Hv v)
    (V : Set (HeightOneSpectrum R)) (f : H) (a : ℂ) : Prop :=
  Tendsto (fun N : ℕ => Λ (langlandsTestFunction conv φr V N f) /
    ((HeightOneSpectrum.residueCardCount Vᶜ N).toNat : ℂ)) atTop (𝓝 a)

variable {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}

/-- `S^r_temp,cusp(f) = lim_N S_temp,cusp(f_N) V_N⁻¹ = a`.
See more: arthur-intro-trace-formula, p. 255, prose.
Catalogue: nt-def-the-r-limit-s-r-temp-cusp-f-of-the-stable-trace-formula. -/
def HasStableRLimit (Sc : ℝ≥0 → Germ (cofinite : Filter (HeightOneSpectrum R))
      (ConjClasses (Ghat ⋊[ρG] W)) → Module.Dual ℂ H) (levis : Set (Subgroup (Ghat ⋊[ρG] W)))
    (CM : ∀ ℒ : Subgroup (Ghat ⋊[ρG] W),
      Set (Germ (cofinite : Filter (HeightOneSpectrum R)) (ConjClasses ℒ)))
    (hS : ∀ f, Summable fun p : {p : ℝ≥0 × _ // p.2 ∈ temperedCuspidalClasses Sc levis CM} =>
      Sc p.1.1 p.1.2 f)
    (conv : ∀ v, Hv v → H →ₗ[ℂ] H) (φr : ∀ v, Hv v) (V : Set (HeightOneSpectrum R)) (f : H)
    (a : ℂ) : Prop :=
  HasRLimit (temperedCuspidalPart Sc levis CM hS) conv φr V f a

/-- The primitive tempered `π'`: `n(π', r') = dim (r')^{ᴸG̃'}`, the multiplicity of the trivial
representation in `r'`, for every finite-dimensional representation `r'` of `ᴸG̃' = Ĝ̃' ⋊ W` in the
source's sense: completely reducible (`IsSemisimpleRepresentation`), continuous (its matrix
coefficients are continuous on `Ĝ̃' × W`) and algebraic on `Ĝ̃'` (its matrix coefficients on `Ĝ̃'`
are polynomials in the entries of `h` and `det(h)⁻¹`, as in `Endoscopy.LHomomorphism`), and
bounded on `W` (its matrix coefficients on `1 ⋊ W` are bounded). `n(π', r')` is read on the Euler
product, which is the source's `n(π', r')` only when the product converges on `Re s > 1`; for
tempered `π'` it does when `r'` is bounded on `W`, which is automatic in the Galois form
(`W = Γ_{F'/F}` finite). In the Weil form an unbounded `r' = 1 ⊕ ‖·‖^{∓1}` has an Euler product
divergent on `1 < Re s < 2`, so `∏' = 1` there, `n = 0 ≠ 1`, and no `π'` would be primitive.
See more: arthur-intro-trace-formula, p. 256, prose.
See more: clay-harmonic-analysis-trace-formula, p. 256, unnumbered.
Catalogue: nt-def-the-primitive-stable-linear-form-s-prim. -/
def primitivePoleSet {ι X : Type*} (P : Set X) (c : X → ι → Ghat ⋊[ρG] W) (q : ι → ℕ) :
    Set X :=
  {π ∈ P | ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (r : Representation ℂ (Ghat ⋊[ρG] W) E), r.IsSemisimpleRepresentation →
    (∀ (φ : Module.Dual ℂ E) (e : E), Continuous fun x : Ghat × W => φ (r ⟨x.1, x.2⟩ e)) →
    (∀ (φ : Module.Dual ℂ E) (e : E), BddAbove (Set.range fun w : W => ‖φ (r (.inr w) e)‖)) →
    (∃ A : Module.Dual ℂ E → E → MvPolynomial (Option (Fin n × Fin n)) ℂ, ∀ φ e (h : Ghat),
      φ (r (.inl h) e) = MvPolynomial.eval (fun o => o.elim
        (((Matrix.GeneralLinearGroup.det (h : Matrix.GeneralLinearGroup (Fin n) ℂ))⁻¹ : ℂˣ) : ℂ)
        fun k => ((h : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) k.1 k.2)
        (A φ e)) →
    r.HasPoleOrderAtOne (c π) q (Module.finrank ℂ r.invariants)}

/-- `S'_prim(f) = Σ_{π'} a(π') tr π'(f)` over the primitive `π' ∈ P = Π_temp(G̃', η̃')`, `a` the
stable coefficients, `χ π' f = tr π'(f)`; `hS` is the absolute convergence.
See more: arthur-intro-trace-formula, p. 256, prose.
See more: clay-harmonic-analysis-trace-formula, p. 256, unnumbered.
Catalogue: nt-def-the-primitive-stable-linear-form-s-prim. -/
def primitiveStableForm {ι X : Type*} (P : Set X) (c : X → ι → Ghat ⋊[ρG] W) (q : ι → ℕ)
    (a : X → ℂ) (χ : X → Module.Dual ℂ H)
    (hS : ∀ f, Summable fun π : primitivePoleSet P c q => a π * χ π f) : Module.Dual ℂ H where
  toFun f := ∑' π : primitivePoleSet P c q, a π * χ π f
  map_add' f g := by
    simp only [map_add, mul_add]
    exact (hS f).tsum_add (hS g)
  map_smul' b f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ b]
    exact tsum_mul_left

/-- (A.5): `f ↦ Σ_{ψ : G_ψ = H} S^H_ψ(f^ψ_N) V_N⁻¹`, the sum of a series over the parameters `ψ`
with `grp ψ = G_ψ` equal to `H`, in general infinitely many. Here `S ψ = S^H_ψ` on `SI(H)`,
`tr ψ N f = f^ψ_N`, and `hS` is the absolute convergence.
See more: arthur-intro-trace-formula, equation (A.5) and surrounding prose, p. 255.
See more: clay-harmonic-analysis-trace-formula, (A.5).
Catalogue: nt-con-conjectural-contribution-of-a-group-g-psi-to-the-nontempered. -/
def nontemperedContribution {Ψ K SI : Type*} [AddCommGroup SI] [Module ℂ SI] (grp : Ψ → K)
    (Hψ : K) (S : Ψ → Module.Dual ℂ SI) (tr : Ψ → ℕ → H →ₗ[ℂ] SI) (V : Set (HeightOneSpectrum R))
    (N : ℕ) (hS : ∀ f, Summable fun ψ : {ψ // grp ψ = Hψ} => S ψ (tr ψ N f)) :
    Module.Dual ℂ H where
  toFun f := (∑' ψ : {ψ // grp ψ = Hψ}, S ψ (tr ψ N f)) /
    ((HeightOneSpectrum.residueCardCount Vᶜ N).toNat : ℂ)
  map_add' f g := by
    simp only [map_add]
    rw [(hS f).tsum_add (hS g), add_div]
  map_smul' b f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    rw [tsum_mul_left, mul_div_assoc]

end TraceFormula

namespace Endoscopy.LHomomorphism

variable {W : Type*} [Group W] [TopologicalSpace W] {n m : ℕ}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
  {Hhat : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)} {ρH : W →* MulAut Hhat}

/-- An L-homomorphism `ρ : ᴸG' → ᴸG` is elliptic: `S_ρ° ⊆ Z(Ĝ)^Γ` (for completely reducible
images, the image lies in no proper parabolic of `ᴸG`; parabolics of `ᴸG` are not built); the
topology on `ᴸG'` (that of `Ĝ' × W`) does not enter.
See more: arthur-intro-trace-formula, p. 256, prose.
See more: clay-harmonic-analysis-trace-formula, p. 256, unnumbered.
Catalogue: nt-def-elliptic-l-homomorphism. -/
def IsElliptic (ρ : LHomomorphism ρG ρH) : Prop :=
  letI : TopologicalSpace (Hhat ⋊[ρH] W) := .induced (fun x => (x.left, x.right)) inferInstance
  IsEllipticHom ρ.toHom

end Endoscopy.LHomomorphism

end
