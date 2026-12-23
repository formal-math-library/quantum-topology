import Canon.NumberTheory.Automorphic.AdelicQuotient
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.RepresentationTheory.Semisimple

open MeasureTheory TensorProduct
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] (𝓜 : ModelWithCorners ℝ E H) (Ginf : Type*) [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf]

/-- A smooth Lie group is `C³`, the smoothness Mathlib's `GroupLieAlgebra` asks for.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.9, p. 31.
Catalogue: nt-def-automorphic-form-2. -/
instance LieGroup.instMinSmoothnessThree : LieGroup 𝓜 (minSmoothness ℝ 3) Ginf :=
  LieGroup.of_le (n := ∞) (by
    simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

/-- The Lie algebra `𝔤 = Lie(G(F_∞))`, Mathlib's `GroupLieAlgebra 𝓜 G(F_∞)`, with its exponential
`exp : 𝔤 → G(F_∞)` (for each `X`, `t ↦ exp tX` is a one-parameter subgroup with velocity `X` at
`t = 0`; these laws determine `exp`) and the left-invariant derivations
`(Xf)(g) = d/dt f(g exp tX)|_{t=0}` on `C^∞(G(F_∞))`, a Lie algebra map `𝔤 → End C^∞(G(F_∞))`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.9, p. 31.
See more: Stein, Modular Forms: A Computational Approach, Definition A.5, p. 209.
Catalogue: nt-def-automorphic-form-2. -/
structure LieGroup.LieAlgebraDatum where
  /-- The exponential map `𝔤 → G(F_∞)`. -/
  exp : GroupLieAlgebra 𝓜 Ginf → Ginf
  exp_add : ∀ (X : GroupLieAlgebra 𝓜 Ginf) (s t : ℝ), exp ((s + t) • X) = exp (s • X) * exp (t • X)
  /-- The one-parameter subgroup `t ↦ exp tX` has velocity `X` at `t = 0`. -/
  hasMFDerivAt_exp : ∀ X : GroupLieAlgebra 𝓜 Ginf,
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓜 (fun t : ℝ => exp (t • X)) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight X)
  /-- The left-invariant derivation of `X ∈ 𝔤` on smooth functions. -/
  deriv : GroupLieAlgebra 𝓜 Ginf →ₗ⁅ℝ⁆ Module.End ℂ (smoothComplexFunctions 𝓜 Ginf)
  hasDerivAt : ∀ (X : GroupLieAlgebra 𝓜 Ginf) (f : smoothComplexFunctions 𝓜 Ginf) (g : Ginf),
    HasDerivAt (fun t : ℝ => f.1 (g * exp (t • X))) ((deriv X f).1 g) 0

variable {𝓜 Ginf}

/-- `f` is `Z(𝔤)`-finite: `{zf : z ∈ Z(𝔤)}` spans a finite-dimensional space (equivalently, an
ideal of finite codimension in `Z(𝔤)` kills `f`; `Z(𝔤_ℂ) = Z(𝔤) ⊗ ℂ`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.9, p. 31.
See more: Stein, Modular Forms: A Computational Approach, Definition A.5, p. 209.
Catalogue: nt-def-automorphic-form-2. -/
def LieGroup.LieAlgebraDatum.IsZFinite (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (f : smoothComplexFunctions 𝓜 Ginf) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun z : Subalgebra.center ℝ
    (UniversalEnvelopingAlgebra ℝ (GroupLieAlgebra 𝓜 Ginf)) =>
    UniversalEnvelopingAlgebra.lift ℝ D.deriv
      (z : UniversalEnvelopingAlgebra ℝ (GroupLieAlgebra 𝓜 Ginf)) f))

namespace AutomorphicForm

variable {G : Type*} [Group G]

open scoped Matrix in
/-- `ht : G(F_∞) → ℝ` is a norm on `G(F_∞)` (for `K = K_∞`): `ht g = tr(σ(g)ᴴ σ(g))^{1/2}` for a
continuous representation `σ : G(F_∞) → GL_n(ℂ)` with finite kernel, unitary on `K_∞` (for the
standard Hermitian inner product of `ℂⁿ`; any Hermitian inner product is standard in a suitable
basis, and conjugating `σ` by that basis turns its adjoint into `ᴴ`). Two conditions on `σ` are added
here; without them two norms need not be comparable. The image of `σ` is closed
in the space of all `n × n` matrices, as Borel and Jacquet ask (so `|x|` is not a norm on `ℝˣ`), and
`σ` is completely reducible, as every algebraic representation of a reductive group is.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.7, p. 30.
Catalogue: nt-def-harish-chandra-norm-function. -/
def IsNorm [TopologicalSpace G] (K : Subgroup G) (ht : G → ℝ) : Prop :=
  ∃ (n : ℕ) (σ : G →* GL (Fin n) ℂ), Continuous σ ∧ (σ.ker : Set G).Finite ∧
    IsClosed (Set.range fun g => (σ g : Matrix (Fin n) (Fin n) ℂ)) ∧
    Representation.IsSemisimpleRepresentation
      ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := ℂ))).comp
        ((Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp σ)) ∧
    (∀ k ∈ K, (σ k : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
    ∀ g, ht g = √(Matrix.trace
      ((σ g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (σ g : Matrix (Fin n) (Fin n) ℂ))).re

/-- `φ` is slowly increasing relative to the height `ht` (the relative notion;
`IsSlowlyIncreasingFor` quantifies `ht` over the norms `IsNorm`): for each `y`, `x ↦ φ(xy)` is
bounded by `C ht(x)^N` (every right translate of `φ` of moderate growth).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.8, p. 30.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.12, p. 31.
Catalogue: nt-def-automorphic-form, nt-def-function-of-moderate-growth. -/
def IsSlowlyIncreasing (ht : G → ℝ) (φ : G → ℂ) : Prop :=
  ∀ y, ∃ (C : ℝ) (N : ℕ), ∀ x, ‖φ (x * y)‖ ≤ C * ht x ^ N

/-- `φ : G(F_∞) → ℂ` is slowly increasing (of moderate growth): there exist a norm `ht` of
`G(F_∞)` for `K = K_∞` (`IsNorm`) and, for each `y`, `C` and `N` with `|φ(xy)| ≤ C ht(x)^N`
(`IsSlowlyIncreasing ht φ`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.8, p. 30.
Catalogue: nt-def-function-of-moderate-growth. -/
def IsSlowlyIncreasingFor [TopologicalSpace G] (K : Subgroup G) (φ : G → ℂ) : Prop :=
  ∃ ht, IsNorm K ht ∧ IsSlowlyIncreasing ht φ

/-- `φ` is `K`-finite: its right translates `x ↦ φ(xk)`, `k ∈ K`, span a finite-dimensional space
(equivalently `ξφ = φ` for an idempotent `ξ` of finitely many `K`-types).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.12, p. 31.
Catalogue: nt-def-automorphic-form. -/
def IsKFinite (K : Subgroup G) (φ : G → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun (k : K) (x : G) => φ (x * k)))

end AutomorphicForm

/-- `φ : G(F_∞) → ℂ` is an automorphic form for `Γ` (the image in `G(F_∞)` of an arithmetic
subgroup) and the maximal compact subgroup `K` (`K.IsMaximalCompact`: compact, and no strictly
larger subgroup is compact): smooth, slowly increasing (there exists a norm `ht` of `G(F_∞)` for
`K`, `AutomorphicForm.IsNorm`, with every right translate of `φ` bounded by `C ht(x)^N`; that is
`AutomorphicForm.IsSlowlyIncreasingFor K φ`), left `Γ`-invariant, `K`-finite and `Z(𝔤)`-finite.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.7, p. 30.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.8, p. 30.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.9, p. 31.
See more: Stein, Modular Forms: A Computational Approach, Definition A.5, p. 209.
Catalogue: nt-def-automorphic-form-2. -/
structure IsClassicalAutomorphicForm (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (Γ K : Subgroup Ginf) (φ : Ginf → ℂ) : Prop where
  isMaximalCompact : K.IsMaximalCompact
  smooth : φ ∈ smoothComplexFunctions 𝓜 Ginf
  slowlyIncreasing : ∃ ht, AutomorphicForm.IsNorm K ht ∧ AutomorphicForm.IsSlowlyIncreasing ht φ
  invariant : ∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x
  kFinite : AutomorphicForm.IsKFinite K φ
  zFinite : D.IsZFinite ⟨φ, smooth⟩

variable {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]

/-- `φ : G(𝔸_F) → ℂ` is an automorphic form: smooth (`C^∞` in `G(F_∞)`, locally constant in
`G(𝔸_F^∞)`), slowly increasing (for each `y ∈ G(𝔸_F)` there exist a norm `ht` of `G(F_∞)` for
`K_∞`, `AutomorphicForm.IsNorm`, and `C`, `N` with `|φ(xy)| ≤ C ht(x)^N` for all
`x ∈ G(F_∞)`), left `G(F)`- and
`A_G`-invariant, `K_∞ × K^∞`-finite (`K_∞` a maximal compact subgroup of `G(F_∞)`,
`Kinf.IsMaximalCompact`; `K^∞` compact open) and `Z(𝔤)`-finite (`Z(𝔤)` acting in the
archimedean variable).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.7, p. 30.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.8, p. 30.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.12, p. 31.
Catalogue: nt-def-automorphic-form. -/
structure IsAutomorphicForm (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (Γ : Subgroup (Ginf × Gfin)) (A Kinf : Subgroup Ginf) (Kfin : Subgroup Gfin)
    (φ : Ginf × Gfin → ℂ) : Prop where
  isMaximalCompact_Kinf : Kinf.IsMaximalCompact
  isCompact_Kfin : IsCompact (Kfin : Set Gfin)
  isOpen_Kfin : IsOpen (Kfin : Set Gfin)
  smoothInf : ∀ y, (fun x => φ (x, y)) ∈ smoothComplexFunctions 𝓜 Ginf
  smoothFin : ∀ x, IsLocallyConstant fun y => φ (x, y)
  slowlyIncreasing : ∀ y : Ginf × Gfin, ∃ ht, AutomorphicForm.IsNorm Kinf ht ∧
    ∃ (C : ℝ) (N : ℕ), ∀ x : Ginf, ‖φ ((x, 1) * y)‖ ≤ C * ht x ^ N
  invariant : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g
  kFinite : AutomorphicForm.IsKFinite (Kinf.prod Kfin) φ
  zFinite : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun (z : Subalgebra.center ℝ
    (UniversalEnvelopingAlgebra ℝ (GroupLieAlgebra 𝓜 Ginf))) (g : Ginf × Gfin) =>
      (UniversalEnvelopingAlgebra.lift ℝ D.deriv
        (z : UniversalEnvelopingAlgebra ℝ (GroupLieAlgebra 𝓜 Ginf)) ⟨_, smoothInf g.2⟩).1 g.1))
  centralInvariant : ∀ a ∈ A, ∀ g, φ ((a, 1) * g) = φ g

/-- The space of automorphic forms on `G(𝔸_F)` for `K_∞` and any compact open `K^∞`: the span of the
functions `IsAutomorphicForm`, whose sums are automorphic forms again.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.12, p. 31.
Catalogue: nt-def-automorphic-form. -/
def ComplementaryLemmas.automorphicForms (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (Γ : Subgroup (Ginf × Gfin)) (A Kinf : Subgroup Ginf) : Submodule ℂ (Ginf × Gfin → ℂ) :=
  Submodule.span ℂ {φ | ∃ Kfin, IsAutomorphicForm D Γ A Kinf Kfin φ}

namespace AutomorphicForm

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- The constant term `φ_N(g) = ∫_{N(F) \ N(𝔸_F)} φ(ng) dn` along `N` (`Γ = G(F)`, `μ` a measure
on `N(F) \ N(𝔸_F)`; the integrand is read at `Quotient.out`, harmless for left `Γ`-invariant `φ`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.13, p. 31.
See more: Stein, Modular Forms: A Computational Approach, §A.2.6, unnumbered, p. 211.
Catalogue: nt-def-cusp-form-cuspidal-automorphic-form-vanishing-constant-term. -/
def constantTerm (Γ N : Subgroup G)
    (μ : Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N)))) (φ : G → ℂ) (g : G) : ℂ :=
  ∫ n, φ ((Quotient.out n : N) * g) ∂μ

/-- Right translation `(Γ ∩ N) m ↦ (Γ ∩ N) m n` by `n ∈ N(𝔸_F)` on `N(F) \ N(𝔸_F)`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.13, p. 31.
Catalogue: nt-def-cusp-form-cuspidal-automorphic-form-vanishing-constant-term. -/
def quotientRightTranslate (Γ N : Subgroup G) (n : N) :
    Quotient (QuotientGroup.rightRel (Γ.subgroupOf N)) →
      Quotient (QuotientGroup.rightRel (Γ.subgroupOf N)) :=
  Quotient.map' (· * n) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    rwa [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

/-- `μ` is the measure `dn` of the constant term: a finite, nonzero, right `N(𝔸_F)`-invariant
measure on `N(F) \ N(𝔸_F)` (unique up to a positive scalar; any normalisation), for the quotient
of the Borel σ-algebra of `G(𝔸_F)` (`BorelSpace G`; under the trivial σ-algebra the invariance
would be vacuous and every Dirac measure would pass).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.13, p. 31.
Catalogue: nt-def-cusp-form-cuspidal-automorphic-form-vanishing-constant-term. -/
structure IsConstantTermMeasure [TopologicalSpace G] [BorelSpace G] (Γ N : Subgroup G)
    (μ : Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N)))) : Prop where
  isFiniteMeasure : IsFiniteMeasure μ
  ne_zero : μ ≠ 0
  measure_preimage : ∀ (n : N) (s : Set (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N)))),
    MeasurableSet s → μ (quotientRightTranslate Γ N n ⁻¹' s) = μ s

/-- `L²₀(G(F) A_G \ G(𝔸_F))`: the `φ ∈ L²` whose constant term along every `N ∈ 𝒩` is defined
and vanishes for `ν`-almost every `g` (`ν` a Haar measure on `G(𝔸_F)` for its Borel σ-algebra,
`BorelSpace G`; each `μN N` the invariant measure of `N(F) \ N(𝔸_F)`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 32, prose.
Catalogue: nt-def-cuspidal-subspace-of-l. -/
def cuspidalL2 [TopologicalSpace G] [BorelSpace G] (Γ A : Subgroup G)
    (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A)))) (𝒩 : Set (Subgroup G))
    (μN : ∀ N : Subgroup G, Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
    (_hμN : ∀ N ∈ 𝒩, IsConstantTermMeasure Γ N (μN N)) (ν : Measure G) [ν.IsHaarMeasure] :
    Submodule ℂ (G → ℂ) :=
  automorphicL2 Γ A μ ⊓
  { carrier := {φ | ∀ N ∈ 𝒩, ∀ᵐ g ∂ν, Integrable (fun n => φ ((Quotient.out n : N) * g)) (μN N) ∧
      constantTerm Γ N (μN N) φ g = 0}
    zero_mem' := fun N _ => Filter.Eventually.of_forall fun _ =>
      ⟨integrable_zero _ _ _, integral_zero _ _⟩
    add_mem' := fun {φ ψ} hφ hψ N hN => by
      filter_upwards [hφ N hN, hψ N hN] with g h₁ h₂
      unfold constantTerm at h₁ h₂ ⊢
      exact ⟨h₁.1.add h₂.1, (integral_add h₁.1 h₂.1).trans (by rw [h₁.2, h₂.2, add_zero])⟩
    smul_mem' := fun c φ hφ N hN => by
      filter_upwards [hφ N hN] with g h
      unfold constantTerm at h ⊢
      exact ⟨h.1.const_mul c, (integral_const_mul c _).trans (by rw [h.2, mul_zero])⟩ }

end AutomorphicForm

/-- `φ` is a cusp form: an automorphic form whose constant term along the unipotent radical
`N(𝔸_F)` of every proper parabolic `P = MN` (the family `𝒩`, each `μN N` the invariant measure of
`N(F) \ N(𝔸_F)`) is defined (the integrand is integrable) and vanishes identically; the
σ-algebras of `G(F_∞)` and `G(𝔸_F^∞)` are Borel (`BorelSpace`), and so is their product.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.13, p. 31.
See more: Stein, Modular Forms: A Computational Approach, §A.2.6, unnumbered, p. 211.
Catalogue: nt-def-cusp-form-cuspidal-automorphic-form-vanishing-constant-term. -/
def IsCuspForm [MeasurableSpace Ginf] [MeasurableSpace Gfin] [BorelSpace Ginf] [BorelSpace Gfin]
    [SecondCountableTopologyEither Ginf Gfin] (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (Γ : Subgroup (Ginf × Gfin)) (A Kinf : Subgroup Ginf) (Kfin : Subgroup Gfin)
    (𝒩 : Set (Subgroup (Ginf × Gfin)))
    (μN : ∀ N : Subgroup (Ginf × Gfin), Measure (Quotient (QuotientGroup.rightRel
      (Γ.subgroupOf N))))
    (_hμN : ∀ N ∈ 𝒩, AutomorphicForm.IsConstantTermMeasure Γ N (μN N)) (φ : Ginf × Gfin → ℂ) :
    Prop :=
  IsAutomorphicForm D Γ A Kinf Kfin φ ∧
    ∀ N ∈ 𝒩, ∀ g, Integrable (fun n => φ ((Quotient.out n : N) * g)) (μN N) ∧
      AutomorphicForm.constantTerm Γ N (μN N) φ g = 0

variable (𝓜 Ginf) (Kinf : Subgroup Ginf) [CompactSpace Kinf]

/-- A representation of `H_∞ = H(G(F_∞), K_∞)` on `V`: a multiplicative linear map to `End V`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 18, prose (§3.4).
Catalogue: nt-def-admissible-representation-4. -/
structure ArchimedeanHeckeRepresentation (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The action `S ↦ π(S)`. -/
  act : archimedeanHeckeAlgebra 𝓜 Ginf Kinf →ₗ[ℂ] Module.End ℂ V
  map_mul : ∀ S T, act (S * T) = act S * act T

variable {𝓜 Ginf Kinf} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `ξ ∈ H_∞` is an idempotent given by a continuous density on `K_∞` (`μK` a Haar measure on `K_∞`,
any normalisation). These are the idempotents of finitely many `K_∞`-types.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 3.6, p. 18.
Catalogue: nt-def-admissible-representation-4. -/
def ComplementaryLemmas.IsContinuousIdempotent [MeasurableSpace Kinf] (μK : Measure Kinf)
    (ξ : archimedeanHeckeAlgebra 𝓜 Ginf Kinf) : Prop :=
  ξ * ξ = ξ ∧ ∃ c : Kinf → ℂ, Continuous c ∧ ∀ f, ξ.1 f = ∫ k, c k * f.1 k ∂μK

/-- An `H_∞`-module is admissible: every vector is `K_∞`-finite, and `π(ξ)V` is finite-dimensional
for every idempotent `ξ ∈ H_∞` given by a continuous density on `K_∞`. A vector is `K_∞`-finite when
some `π(ξ)` fixes it.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 18, prose (§3.4).
Catalogue: nt-def-admissible-representation-4. -/
def ArchimedeanHeckeRepresentation.IsAdmissible [MeasurableSpace Kinf] [BorelSpace Kinf]
    (μK : Measure Kinf) [μK.IsHaarMeasure] (π : ArchimedeanHeckeRepresentation 𝓜 Ginf Kinf V) :
    Prop :=
  (∀ v, ∃ ξ, ComplementaryLemmas.IsContinuousIdempotent μK ξ ∧ π.act ξ v = v) ∧
    ∀ ξ, ComplementaryLemmas.IsContinuousIdempotent μK ξ → FiniteDimensional ℂ (LinearMap.range (π.act ξ))

namespace AutomorphicRepresentation

variable {ι M : Type*} [AddCommGroup M] [Module ℂ M]

/-- `(π, V)` is isomorphic to a subquotient of `L ≤ M` (`M` acted on by `ρ`): `W₁ ≤ W₂ ≤ L` with
`W₂` stable and `V ≃ W₂ / W₁` intertwining `π` with the action induced by `ρ`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 3.10, p. 19.
Catalogue: nt-def-automorphic-representation-3. -/
def IsSubquotientOf (π : ι → Module.End ℂ V) (ρ : ι → M → M) (L : Submodule ℂ M) : Prop :=
  ∃ (W₁ W₂ : Submodule ℂ M) (hW : ∀ i, ∀ w ∈ W₂, ρ i w ∈ W₂)
    (e : V ≃ₗ[ℂ] W₂ ⧸ W₁.comap W₂.subtype), W₁ ≤ W₂ ∧ W₂ ≤ L ∧ ∀ i (w : W₂),
      e (π i (e.symm (Submodule.Quotient.mk w))) = Submodule.Quotient.mk ⟨ρ i w, hW i w w.2⟩

/-- `(π, V)` is isomorphic to a subrepresentation `W ≤ L` (a `ρ`-stable subspace).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.15, p. 32.
Catalogue: nt-def-cuspidal-automorphic-representation-2. -/
def IsSubrepresentationOf (π : ι → Module.End ℂ V) (ρ : ι → M → M) (L : Submodule ℂ M) : Prop :=
  ∃ (W : Submodule ℂ M) (hW : ∀ i, ∀ w ∈ W, ρ i w ∈ W) (e : V ≃ₗ[ℂ] W),
    W ≤ L ∧ ∀ i (w : W), e (π i (e.symm w)) = ⟨ρ i w, hW i w w.2⟩

variable (𝓜 Ginf) in
/-- The functions `φ` on `G(𝔸_F)` smooth in the archimedean variable (`x ↦ φ(x, y)` smooth for
each `y`), the functions on which `𝔤` acts by right derivatives.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 5.18, p. 29.
Catalogue: nt-def-automorphic-representation-2. -/
def smoothInfFunctions (Gfin : Type*) : Submodule ℂ (Ginf × Gfin → ℂ) where
  carrier := {φ | ∀ y, (fun x => φ (x, y)) ∈ smoothComplexFunctions 𝓜 Ginf}
  zero_mem' _ := zero_mem (smoothComplexFunctions 𝓜 Ginf)
  add_mem' hφ hψ y := add_mem (hφ y) (hψ y)
  smul_mem' c _ hφ y := Submodule.smul_mem _ c (hφ y)

variable (𝓜 Ginf Kinf) in
/-- The action of `𝔤` (right derivative), `K_∞` and `G(𝔸_F^∞)` (right translation) on functions.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 5.18, p. 29.
Catalogue: nt-def-automorphic-representation-2. -/
def gkAction {Gfin : Type*} [Group Gfin] (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) :
    GroupLieAlgebra 𝓜 Ginf ⊕ Kinf ⊕ Gfin → (Ginf × Gfin → ℂ) → Ginf × Gfin → ℂ
  | .inl X, φ, x => _root_.deriv (fun t : ℝ => φ (x.1 * D.exp (t • X), x.2)) 0
  | .inr (.inl k), φ, x => φ (x * ((k : Ginf), 1))
  | .inr (.inr y), φ, x => φ (x * (1, y))

variable {Vi Vf : Type*} [AddCommGroup Vi] [Module ℂ Vi] [AddCommGroup Vf]
  [Module ℂ Vf] {Ad : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
  {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨 → Kinf}

/-- The exterior tensor product `V_∞ ⊗ V^∞` of a `(𝔤, K_∞)`-module and a `G(𝔸_F^∞)`-module.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 5.18, p. 29.
Catalogue: nt-def-automorphic-representation-2. -/
def gkTensorAction {Gfin : Type*} [Group Gfin]
    (Mi : GKModule (GroupLieAlgebra 𝓜 Ginf) Kinf Ad 𝔨 expK Vi) (ρf : Representation ℂ Gfin Vf) :
    GroupLieAlgebra 𝓜 Ginf ⊕ Kinf ⊕ Gfin → Module.End ℂ (Vi ⊗[ℂ] Vf)
  | .inl X => TensorProduct.map (Mi.lie X) LinearMap.id
  | .inr (.inl k) => TensorProduct.map (Mi.rep k) LinearMap.id
  | .inr (.inr y) => TensorProduct.map LinearMap.id (ρf y)

section QuotientMeasure

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Right translation `H x ↦ H x g` by `g ∈ G(𝔸_F)` on `H \ G(𝔸_F)` (`H = G(F) A_G`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 18, prose (§3.4).
Catalogue: nt-def-automorphic-representation-3. -/
def quotientTranslate (H : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel H) → Quotient (QuotientGroup.rightRel H) :=
  Quotient.map' (· * g) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    rwa [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

/-- `μ` is the measure of `L²(G(F) A_G \ G(𝔸_F))` on `H \ G(𝔸_F)` (`H = G(F) A_G`): finite (the
finite volume of Borel–Harish-Chandra; finiteness also excludes the counting measure, which is
invariant), nonzero, and invariant under right translation `H x ↦ H x g` by every `g ∈ G(𝔸_F)`
(unique up to a positive scalar; any normalisation), for the quotient of the Borel σ-algebra of
`G(𝔸_F)` (`BorelSpace G`; under the trivial σ-algebra the invariance would be vacuous).
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 18, prose (§3.4).
Catalogue: nt-def-automorphic-representation-3. -/
structure IsL2QuotientMeasure [TopologicalSpace G] [BorelSpace G] (H : Subgroup G)
    (μ : Measure (Quotient (QuotientGroup.rightRel H))) : Prop where
  isFiniteMeasure : IsFiniteMeasure μ
  ne_zero : μ ≠ 0
  measure_preimage : ∀ (g : G) (s : Set (Quotient (QuotientGroup.rightRel H))),
    MeasurableSet s → μ (quotientTranslate H g ⁻¹' s) = μ s

end QuotientMeasure

end AutomorphicRepresentation

section Hecke

variable (𝓜 Ginf Kinf) (Gfin) [IsTopologicalGroup Gfin] [MeasureSpace Gfin] [BorelSpace Gfin]
  [(volume : Measure Gfin).IsHaarMeasure]

/-- A representation of the global Hecke algebra `H = H_∞ ⊗ H^∞` (number field `F`), given as
the exterior tensor product `V_∞ ⊗ V^∞` of an `H_∞`-module and an `H^∞ = C_c^∞(G(𝔸_F^∞))`-module.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 18, prose (§3.4).
Catalogue: nt-def-admissible-representation-4. -/
structure GlobalHeckeRepresentation (Vi Vf : Type*) [AddCommGroup Vi] [Module ℂ Vi]
    [AddCommGroup Vf] [Module ℂ Vf] where
  /-- The archimedean factor `(π_∞, V_∞)`. -/
  inf : ArchimedeanHeckeRepresentation 𝓜 Ginf Kinf Vi
  /-- The finite factor `(π^∞, V^∞)`. -/
  fin : HeckeRepresentation (volume : Measure Gfin) Vf

namespace GlobalHeckeRepresentation

variable {𝓜 Ginf Kinf Gfin} {Vi Vf : Type*} [AddCommGroup Vi] [Module ℂ Vi] [AddCommGroup Vf]
  [Module ℂ Vf] (π : GlobalHeckeRepresentation 𝓜 Ginf Gfin Kinf Vi Vf)

/-- The action `π(S ⊗ f) = π_∞(S) ⊗ π^∞(f)` of `H` on `V_∞ ⊗ V^∞`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 18, prose (§3.4).
Catalogue: nt-def-admissible-representation-4. -/
def act : globalHeckeAlgebra 𝓜 Ginf Kinf Gfin →ₗ[ℂ] Module.End ℂ (Vi ⊗[ℂ] Vf) :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun S f => TensorProduct.map (π.inf.act S) (π.fin.act f))
    (fun _ _ _ => by rw [map_add, TensorProduct.map_add_left])
    (fun _ _ _ => by rw [map_smul, TensorProduct.map_smul_left])
    (fun _ _ _ => by rw [map_add, TensorProduct.map_add_right])
    (fun _ _ _ => by rw [map_smul, TensorProduct.map_smul_right])

/-- `(π, V)` is admissible: both `(π_∞, V_∞)` and `(π^∞, V^∞)` are admissible.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 18, prose (§3.4).
Catalogue: nt-def-admissible-representation-4. -/
def IsAdmissible [MeasurableSpace Kinf] [BorelSpace Kinf] (μK : Measure Kinf) [μK.IsHaarMeasure] :
    Prop :=
  π.inf.IsAdmissible μK ∧ π.fin.IsAdmissible

end GlobalHeckeRepresentation

namespace AutomorphicRepresentation

open Classical in
/-- `R(S ⊗ f)φ(x) = ∫ S(k ↦ φ(x_∞ k, x^∞ h)) f(h) dh` on functions smooth in the archimedean
variable (`0` elsewhere): the action of `H` on `L²(G(F) A_G \ G(𝔸_F))`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 3.10, p. 19.
Catalogue: nt-def-automorphic-representation-3. -/
def heckeAction (p : archimedeanHeckeAlgebra 𝓜 Ginf Kinf × smoothCompactSupport Gfin)
    (φ : Ginf × Gfin → ℂ) (x : Ginf × Gfin) : ℂ :=
  ∫ h, (if hs : (fun y => φ (y, x.2 * h)) ∈ smoothComplexFunctions 𝓜 Ginf then
    p.1.1 (smoothComplexFunctions.translate x.1 ⟨_, hs⟩) else 0) * p.2.1 h

end AutomorphicRepresentation

open AutomorphicRepresentation

variable {𝓜 Ginf Kinf Gfin} {Vi Vf : Type*} [AddCommGroup Vi] [Module ℂ Vi] [AddCommGroup Vf]
  [Module ℂ Vf] [MeasurableSpace Ginf]

/-- An automorphic representation: an irreducible admissible `H`-module isomorphic to a subquotient
of the space of automorphic forms on `G(F) A_G \ G(𝔸_F)` under `R` (`K_∞` a maximal compact subgroup
of `G(F_∞)`, `Kinf.IsMaximalCompact`; `A_G ≤ G(F_∞)`; `μK` Haar on `K_∞`). This is the definition of
Borel and Jacquet. The printed one differs in two points: it does not ask for irreducibility, and it
has `L²(G(F) A_G \ G(𝔸_F))` in place of the automorphic forms. An admissible module inside `L²`
consists of automorphic forms, but some automorphic forms are not square-integrable.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 3.10, p. 19.
Original citation: Milne, Algebraic Number Theory, §8.
See more: Fleig, Gustafsson, Kleinschmidt, Persson, Eisenstein series and automorphic representations,
arXiv:1511.04265, Definition 6.10.
Catalogue: nt-def-automorphic-representation-3. -/
def IsAutomorphicRepresentation [BorelSpace Kinf] (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (μK : Measure Kinf) [μK.IsHaarMeasure] (Γ : Subgroup (Ginf × Gfin)) (A : Subgroup Ginf)
    (π : GlobalHeckeRepresentation 𝓜 Ginf Gfin Kinf Vi Vf) : Prop :=
  Kinf.IsMaximalCompact ∧ π.IsAdmissible μK ∧
    IsSimpleModule (Algebra.adjoin ℂ (Set.range π.act)) (Vi ⊗[ℂ] Vf) ∧
    IsSubquotientOf (fun p => π.act (p.1 ⊗ₜ p.2)) (heckeAction 𝓜 Ginf Gfin Kinf)
      (ComplementaryLemmas.automorphicForms D Γ A Kinf)

end Hecke

open AutomorphicRepresentation

variable {Vi Vf : Type*} [AddCommGroup Vi] [Module ℂ Vi] [AddCommGroup Vf] [Module ℂ Vf]
  [MeasurableSpace Ginf] [MeasurableSpace Gfin]

variable {Ad : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
  {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨 → Kinf}

/-- An automorphic representation (number field `F`): an irreducible admissible
`(𝔤, K_∞) × G(𝔸_F^∞)`-module `V_∞ ⊗ V^∞` (`K_∞` a maximal compact subgroup of `G(F_∞)`,
`Kinf.IsMaximalCompact`; both factors admissible) isomorphic to a subquotient of the space of
automorphic forms on `G(F) A_G \ G(𝔸_F)`. The printed definition does not ask for irreducibility and
takes subquotients of `L²`; see `IsAutomorphicRepresentation`. The `(𝔤, K_∞)`-module data are those
of the group: `expK` is `D.exp` on `𝔨`, `𝔨 = Lie(K_∞) = {X | exp(tX) ∈ K_∞ for all t}`, and `Ad` is
the adjoint action, `exp(t Ad(k)X) = k exp(tX) k⁻¹`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 5.18, p. 29.
Catalogue: nt-def-automorphic-representation-2. -/
def IsAutomorphicGKRepresentation (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (Mi : GKModule (GroupLieAlgebra 𝓜 Ginf) Kinf Ad 𝔨 expK Vi) (ρf : Representation ℂ Gfin Vf)
    (Γ : Subgroup (Ginf × Gfin)) (A : Subgroup Ginf) : Prop :=
  Kinf.IsMaximalCompact ∧
    (∀ (X : 𝔨) (t : ℝ),
      ((expK (t • X) : Kinf) : Ginf) = D.exp (t • (X : GroupLieAlgebra 𝓜 Ginf))) ∧
    (∀ X : GroupLieAlgebra 𝓜 Ginf, X ∈ 𝔨 ↔ ∀ t : ℝ, D.exp (t • X) ∈ Kinf) ∧
    (∀ (k : Kinf) (X : GroupLieAlgebra 𝓜 Ginf) (t : ℝ),
      D.exp (t • Ad k X) = (k : Ginf) * D.exp (t • X) * (k : Ginf)⁻¹) ∧
    Mi.IsAdmissible ∧ ρf.IsAdmissible ∧
    IsSimpleModule (Algebra.adjoin ℂ (Set.range (gkTensorAction Mi ρf))) (Vi ⊗[ℂ] Vf) ∧
    IsSubquotientOf (gkTensorAction Mi ρf) (gkAction 𝓜 Ginf Kinf D)
      (ComplementaryLemmas.automorphicForms D Γ A Kinf)

/-- A cuspidal automorphic representation: an automorphic representation
(`IsAutomorphicGKRepresentation`, so irreducible, with the `(𝔤, K_∞)`-module data `Ad`, `𝔨`, `expK`
those of the group) isomorphic to a subrepresentation (not merely a subquotient) of
`L²₀(G(F) A_G \ G(𝔸_F))` taken inside the functions smooth in the archimedean variable, on which `𝔤`
acts (`μ` the finite invariant measure of the quotient, `IsL2QuotientMeasure`; the σ-algebras of
`G(F_∞)`, `G(𝔸_F^∞)` and their product are Borel).
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 6.15, p. 32.
Catalogue: nt-def-cuspidal-automorphic-representation-2. -/
def IsCuspidalAutomorphicRepresentation [BorelSpace Ginf] [BorelSpace Gfin]
    [SecondCountableTopologyEither Ginf Gfin] (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (Mi : GKModule (GroupLieAlgebra 𝓜 Ginf) Kinf Ad 𝔨 expK Vi) (ρf : Representation ℂ Gfin Vf)
    (Γ : Subgroup (Ginf × Gfin)) (A : Subgroup Ginf)
    (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.prod ⊥))))
    (_hμ : IsL2QuotientMeasure (Γ ⊔ A.prod ⊥) μ) (𝒩 : Set (Subgroup (Ginf × Gfin)))
    (μN : ∀ N : Subgroup (Ginf × Gfin),
      Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
    (hμN : ∀ N ∈ 𝒩, AutomorphicForm.IsConstantTermMeasure Γ N (μN N))
    (ν : Measure (Ginf × Gfin)) [ν.IsHaarMeasure] : Prop :=
  IsAutomorphicGKRepresentation D Mi ρf Γ A ∧ IsSubrepresentationOf (gkTensorAction Mi ρf)
    (gkAction 𝓜 Ginf Kinf D)
    (AutomorphicForm.cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ⊓ smoothInfFunctions 𝓜 Ginf Gfin)
