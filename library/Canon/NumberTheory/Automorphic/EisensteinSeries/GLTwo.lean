import Canon.NumberTheory.Automorphic.Adelic.Basic
import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Matrix.GeneralLinearGroup
open scoped RestrictedProduct ComplexConjugate InnerProductSpace

noncomputable section

namespace Matrix.GeneralLinearGroup

variable (R : Type*) [CommRing R]

/-- `d(a₁, a₂) = diag(a₁, a₂)` in `GL₂(R)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
def diagonalOfUnits (a₁ a₂ : Rˣ) : GL (Fin 2) R :=
  ⟨Matrix.diagonal ![(a₁ : R), a₂], Matrix.diagonal ![(a₁⁻¹ : Rˣ), (a₂⁻¹ : Rˣ)],
    by simp only [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_eq_diagonal_iff, Fin.forall_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Units.mul_inv, Matrix.cons_val_one, Matrix.cons_val_fin_one, and_self],
    by simp only [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_eq_diagonal_iff, Fin.forall_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Units.inv_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, and_self]⟩

/-- The Weyl element `w = (0 1; -1 0)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 275, prose.
Catalogue: nt-con-local-intertwining-operator-for-principal-series-of-gl-2. -/
def weylElement : GL (Fin 2) R :=
  ⟨!![0, 1; -1, 0], !![0, -1; 1, 0],
    by simp only [Matrix.cons_mul, Matrix.vecMul_cons, Matrix.head_cons, zero_smul,
      Matrix.tail_cons, one_smul, Matrix.empty_vecMul, add_zero, zero_add, neg_smul,
      Matrix.neg_cons, neg_zero, neg_neg, Matrix.neg_empty, Matrix.empty_mul,
      Equiv.symm_apply_apply, Matrix.one_fin_two],
    by simp only [Matrix.cons_mul, Matrix.vecMul_cons, Matrix.head_cons, zero_smul,
      Matrix.tail_cons, neg_smul, one_smul, Matrix.neg_cons, neg_neg, neg_zero, Matrix.neg_empty,
      Matrix.empty_vecMul, add_zero, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply,
      Matrix.one_fin_two]⟩

/-- The Borel subgroup `B_R` of upper-triangular matrices.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-eisenstein-series. -/
def borelGLTwo : Subgroup (GL (Fin 2) R) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Fin.isValue, Units.val_one, ne_eq, one_ne_zero,
      not_false_eq_true, Matrix.one_apply_ne]
  mul_mem' {g h} hg hh := by
    simp_all only [Set.mem_ofPred_eq, Fin.isValue, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, zero_mul, mul_zero, add_zero]
  inv_mem' {g} hg := by
    simp_all only [Set.mem_ofPred_eq, Fin.isValue, Matrix.coe_units_inv, Matrix.inv_def,
      Matrix.adjugate_fin_two, neg_zero, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, smul_eq_mul, mul_zero]

end Matrix.GeneralLinearGroup

namespace AutomorphicForm

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]

/-- `α_F^s(a) = |a|^s = exp(s · log|a|)`, `ℓ = log|·|` on `I = Aˣ`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
def idelePow (ℓ : Aˣ →* Multiplicative ℝ) (s : ℂ) (a : Aˣ) : ℂ :=
  Complex.exp (s * (Multiplicative.toAdd (ℓ a) : ℝ))

variable [TopologicalSpace A]

variable (F) in
/-- A pair `(µ, ν)` of (continuous) characters of `F^×\I` with `µν = η`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
structure EisensteinPair (η : Aˣ →* Circle) where
  /-- The character `µ`. -/
  μ : Aˣ →* Circle
  /-- The character `ν`. -/
  ν : Aˣ →* Circle
  μ_algebraMap : ∀ x : Fˣ, μ (Units.map (algebraMap F A : F →* A) x) = 1
  ν_algebraMap : ∀ x : Fˣ, ν (Units.map (algebraMap F A : F →* A) x) = 1
  mul_eq : μ * ν = η
  /-- `µ` is continuous (an idèle class character). -/
  continuous_μ : Continuous μ
  /-- `ν` is continuous (an idèle class character). -/
  continuous_ν : Continuous ν

variable {η : Aˣ →* Circle}

/-- The pair `(ν, µ)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 271.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
def EisensteinPair.swap (p : EisensteinPair F η) : EisensteinPair F η :=
  ⟨p.ν, p.μ, p.ν_algebraMap, p.μ_algebraMap, (mul_comm _ _).trans p.mul_eq, p.continuous_ν,
    p.continuous_μ⟩

/-- `(µ, ν) ~ (µ', ν')` iff `µ' = µα^r`, `ν' = να^{-r}` for some `r ∈ ℂ`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
def EisensteinPair.Twist (ℓ : Aˣ →* Multiplicative ℝ) (p q : EisensteinPair F η) : Prop :=
  ∃ r : ℂ, ∀ a, (q.μ a : ℂ) = p.μ a * idelePow ℓ r a ∧ (q.ν a : ℂ) = p.ν a * idelePow ℓ (-r) a

variable (F) in
/-- `P`: one representative of each twisting class, closed under `(µ,ν) ↦ (ν,µ)` (so `µ = ν`
when `(µ,ν) ~ (ν,µ)`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
structure EisensteinParameters (ℓ : Aˣ →* Multiplicative ℝ) (η : Aˣ →* Circle) where
  /-- The representatives. -/
  carrier : Set (EisensteinPair F η)
  existsUnique : ∀ p : EisensteinPair F η, ∃! q, q ∈ carrier ∧ p.Twist ℓ q
  swap_mem : ∀ p ∈ carrier, p.swap ∈ carrier

variable [IsTopologicalRing A] [LocallyCompactSpace A]

variable (A) in
/-- Iwasawa data for `GL₂(A)`, `A` a locally compact ring (the adèle ring of a global field, or a
local field): a maximal compact subgroup `K` (`Subgroup.IsMaximalCompact`: `K` is compact and no
strictly larger subgroup is), `ℓ = log|·|`, the decomposition `G = N D K`, and
`height(n(x)d(a₁,a₂)k) = log|a₁/a₂|`. Here `|a|` is the content of `a`, the factor by which
multiplication by `a` multiplies the Haar measures of `A` (`distribHaarChar A a`): on the adèle
ring it is `∏_v |a_v|_v`, on a local field the normalised absolute value. So `ℓ` is determined by
`A`, and `height` by `K`. The source's `K` is the standard maximal compact subgroup; here any
maximal compact subgroup for which the decomposition holds may be taken.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
structure GL2Iwasawa [IsTopologicalRing A] [LocallyCompactSpace A] where
  /-- The maximal compact subgroup. -/
  K : Subgroup (GL (Fin 2) A)
  isMaximalCompact_K : K.IsMaximalCompact
  /-- `log` of the content. -/
  ℓ : Aˣ →* Multiplicative ℝ
  toAdd_ℓ : ∀ a, Multiplicative.toAdd (ℓ a) = Real.log (distribHaarChar A a)
  /-- `g ↦ log|a₁/a₂|`. -/
  height : GL (Fin 2) A → ℝ
  exists_eq : ∀ g, ∃ (x : A) (a₁ a₂ : Aˣ), ∃ k ∈ K,
    g = upperRightHom x * diagonalOfUnits A a₁ a₂ * k
  height_mul : ∀ x a₁ a₂ g, height (upperRightHom x * diagonalOfUnits A a₁ a₂ * g) =
    Multiplicative.toAdd (ℓ a₁) - Multiplicative.toAdd (ℓ a₂) + height g
  height_mem : ∀ k ∈ K, height k = 0
  continuous_height : Continuous height

namespace GL2Iwasawa

variable (I : GL2Iwasawa A)

/-- `B(χ₁, χ₂)`: continuous `K`-finite `φ` on `G_A` with
`φ(n(x)d(a₁,a₂)g) = χ₁(a₁)χ₂(a₂)|a₁/a₂|^{1/2}φ(g)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
def principalSeries (χ₁ χ₂ : Aˣ → ℂ) : Submodule ℂ (GL (Fin 2) A → ℂ) where
  carrier := {φ | (∀ x a₁ a₂ g, φ (upperRightHom x * diagonalOfUnits A a₁ a₂ * g) =
      χ₁ a₁ * χ₂ a₂ * idelePow I.ℓ (1 / 2) (a₁ / a₂) * φ g) ∧
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : I.K => fun g => φ (g * k))) ∧
    Continuous φ}
  zero_mem' := by
    refine ⟨fun _ _ _ _ => by simp only [Pi.zero_apply, mul_zero], Submodule.finiteDimensional_of_le
      (S₂ := (⊥ : Submodule ℂ (GL (Fin 2) A → ℂ)))
      (Submodule.span_le.2 ?_), continuous_zero⟩
    rintro _ ⟨k, rfl⟩
    exact Submodule.zero_mem _
  add_mem' {φ ψ} hφ hψ := by
    refine ⟨fun x a₁ a₂ g => by simp only [Pi.add_apply, hφ.1, hψ.1]; ring, ?_,
      hφ.2.2.add hψ.2.2⟩
    have := hφ.2.1; have := hψ.2.1
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ (Set.range fun k : I.K => fun g => φ (g * k)) ⊔
        Submodule.span ℂ (Set.range fun k : I.K => fun g => ψ (g * k))) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
  smul_mem' c φ hφ := by
    refine ⟨fun x a₁ a₂ g => by simp only [Pi.smul_apply, smul_eq_mul, hφ.1]; ring, ?_,
      hφ.2.2.const_smul c⟩
    have := hφ.2.1
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ (Set.range fun k : I.K => fun g => φ (g * k)))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)

/-- `T_s`: multiplication by `|a₁/a₂|^{-s/2}`; it carries `B(µα^{s/2}, να^{-s/2})` onto `B(µ,ν)`
agreeing with `φ` on `K` (restriction to `K`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
def toFlat (s : ℂ) : (GL (Fin 2) A → ℂ) ≃ₗ[ℂ] (GL (Fin 2) A → ℂ) where
  toFun φ g := Complex.exp (-(s / 2) * I.height g) * φ g
  invFun φ g := Complex.exp (s / 2 * I.height g) * φ g
  map_add' φ ψ := by funext g; simp only [Pi.add_apply, mul_add]
  map_smul' c φ := by
    funext g; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]
  left_inv φ := by
    funext g
    simp only [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero,
      one_mul]
  right_inv φ := by
    funext g
    simp only [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
      one_mul]

end GL2Iwasawa

variable (F) in
/-- The Eisenstein series `E(g, φ, s)`, `φ ∈ B(µ,ν)`: `Σ_{γ ∈ B_F\G_F} (T_s⁻¹φ)(γg)` for
`Re s > 1`, meromorphic in `s` on `ℂ` and in normal form (so its value at every `s` is pinned:
the continuation of the series, `0` at a pole). `E` is a plain function of `φ`, not a linear map:
normal form is not additive across cancelling poles; `E` is additive off the poles. `ℓ` is trivial
on `F^×` (product formula), so the summand does not depend on the representative `γ.out`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-eisenstein-series. -/
structure EisensteinSeries (I : GL2Iwasawa A) (p : EisensteinPair F η) where
  /-- `φ ↦ (s, g) ↦ E(g, φ, s)`. -/
  E : (GL (Fin 2) A → ℂ) → ℂ → GL (Fin 2) A → ℂ
  /-- `ℓ = log|·|` is trivial on `F^×` (the product formula). -/
  ℓ_algebraMap : ∀ x : Fˣ, I.ℓ (Units.map (algebraMap F A : F →* A) x) = 1
  eq_tsum : ∀ φ ∈ I.principalSeries (fun a => (p.μ a : ℂ)) (fun a => (p.ν a : ℂ)),
    ∀ s : ℂ, 1 < s.re → ∀ g, E φ s g = ∑' γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)),
      (I.toFlat s).symm φ (map (n := Fin 2) (algebraMap F A) γ.out * g)
  meromorphicNFOn : ∀ φ ∈ I.principalSeries (fun a => (p.μ a : ℂ)) (fun a => (p.ν a : ℂ)),
    ∀ g, MeromorphicNFOn (fun s => E φ s g) Set.univ

/-- `M(s)φ(g) = ∫_{N_F\N_A} E(ng, T_sφ, s) dn - φ(g)` on `B(µα^{s/2}, να^{-s/2})`. `A` carries its
Borel σ-algebra and `dn` is the invariant (Haar) measure on `N_F\N_A = A ⧸ F` of total mass 1.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 270.
Catalogue: nt-con-intertwining-operator-constant-term-of-an-eisenstein-series. -/
def EisensteinSeries.constantTermOperator [MeasurableSpace A] [BorelSpace A] {I : GL2Iwasawa A}
    {p : EisensteinPair F η} (E : EisensteinSeries F I p)
    (dn : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup)) [dn.IsAddHaarMeasure]
    [IsProbabilityMeasure dn] (s : ℂ) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) : ℂ :=
  ∫ x, E.E (I.toFlat s φ) s (upperRightHom (Quotient.out x) * g) ∂dn - φ g

/-- `R(µ_v,ν_v,s)`: for `Re s > 0`, `L(1+s)/L(s) · ε(1-s)⁻¹ ∫ φ(w n(x) g) dx` (`L(s) =
L(s, µ_vν_v⁻¹)`, `ε(s) = ε(s, ν_vµ_v⁻¹, ψ_v)`, the factor of the inverse character), continued to
`Re s = 0` on flat sections. `K_v` is a locally compact topological field and `dx` an additive Haar
measure on it; `L`, `ε` and the normalisation of `dx` (self-dual for `ψ_v` in the source) are
inputs.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 275, prose.
Catalogue: nt-con-local-intertwining-operator-for-principal-series-of-gl-2. -/
structure LocalIntertwining {Kv : Type*} [Field Kv] [TopologicalSpace Kv] [IsTopologicalRing Kv]
    [LocallyCompactSpace Kv] [MeasurableSpace Kv] [BorelSpace Kv] (I : GL2Iwasawa Kv)
    (μ ν : Kvˣ → ℂ) (L ε : ℂ → ℂ) (dx : Measure Kv) [dx.IsAddHaarMeasure] where
  /-- `s ↦ R(µ_v, ν_v, s)`. -/
  R : ℂ → (GL (Fin 2) Kv → ℂ) →ₗ[ℂ] (GL (Fin 2) Kv → ℂ)
  eq_integral : ∀ s : ℂ, 0 < s.re →
    ∀ φ ∈ I.principalSeries (μ * idelePow I.ℓ (s / 2)) (ν * idelePow I.ℓ (-s / 2)), ∀ g,
      R s φ g =
        L (1 + s) / L s * (ε (1 - s))⁻¹ * ∫ x, φ (weylElement Kv * upperRightHom x * g) ∂dx
  continuousOn : ∀ φ ∈ I.principalSeries μ ν, ∀ g,
    ContinuousOn (fun s => I.toFlat (-s) (R s ((I.toFlat s).symm φ)) g) {s | 0 ≤ s.re}

/-- `m(s)`: multiplies the `(µ,ν)`-component by `Λ(1-s, νµ⁻¹)/Λ(1+s, µν⁻¹)` (`Λ` the Hecke
L-function of an idèle class character).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 275, prose.
Catalogue: nt-con-normalizing-factor-of-the-global-intertwining-operator-for-e. -/
def EisensteinParameters.normalizingFactor {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) (Λ : (Aˣ →* Circle) → ℂ → ℂ) (s : ℂ)
    (Φ : P.carrier → GL (Fin 2) A → ℂ) : P.carrier → GL (Fin 2) A → ℂ :=
  fun p => (Λ (p.1.ν * p.1.μ⁻¹) (1 - s) / Λ (p.1.μ * p.1.ν⁻¹) (1 + s)) • Φ p

/-- `M(s)(⊗_v φ_v)(g) = Λ(1-s, νµ⁻¹)/Λ(1+s, µν⁻¹) · ∏_v R(µ_v,ν_v,s)φ_v(g_v)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 275-276, prose.
Catalogue: nt-con-global-intertwining-operator-m-s. -/
def globalIntertwining {V : Type*} {Kv : V → Type*} [∀ v, Field (Kv v)]
    [∀ v, TopologicalSpace (Kv v)] [∀ v, IsTopologicalRing (Kv v)]
    [∀ v, LocallyCompactSpace (Kv v)] [∀ v, MeasurableSpace (Kv v)] [∀ v, BorelSpace (Kv v)]
    (O : ∀ v, Subring (Kv v)) {I : ∀ v, GL2Iwasawa (Kv v)}
    {μ ν : ∀ v, (Kv v)ˣ → ℂ} {L ε : V → ℂ → ℂ} {dx : ∀ v, Measure (Kv v)}
    [∀ v, (dx v).IsAddHaarMeasure]
    (R : ∀ v, LocalIntertwining (I v) (μ v) (ν v) (L v) (ε v) (dx v)) (Λ₁ Λ₂ : ℂ → ℂ) (s : ℂ)
    (φ : ∀ v, GL (Fin 2) (Kv v) → ℂ) (g : GL (Fin 2) (Πʳ v, [Kv v, O v])) : ℂ :=
  Λ₁ (1 - s) / Λ₂ (1 + s) * ∏' v, (R v).R s (φ v) (gl2Component Kv O v g)

/-- `N(s) = T_{-s} M(s) T_s⁻¹`, an operator on `s`-independent (flat) sections.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16, unnumbered (formula preceding the
Maass–Selberg computation).
Catalogue: nt-not-t-conjugated-global-intertwining-operator-n-s. -/
def GL2Iwasawa.conjugatedIntertwining (I : GL2Iwasawa A)
    (M : ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ) (s : ℂ) (φ : GL (Fin 2) A → ℂ) :
    GL (Fin 2) A → ℂ :=
  I.toFlat (-s) (M s ((I.toFlat s).symm φ))

/-- `M'(s) = T_{-s}⁻¹ N'(s) T_s` (the source's `T_s⁻¹N'(s)T_s`, with the target-side `T` of
`B(να^{-s/2}, µα^{s/2})`, which is `T_{-s}`), `N'(s)` the derivative in `s` of `N(s)` on flat
sections.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 276, prose.
Catalogue: nt-con-global-intertwining-operator-m-s. -/
def GL2Iwasawa.intertwiningDeriv (I : GL2Iwasawa A)
    (M : ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ) (s : ℂ) (φ : GL (Fin 2) A → ℂ) :
    GL (Fin 2) A → ℂ :=
  (I.toFlat (-s)).symm fun h => deriv (fun t => I.conjugatedIntertwining M t (I.toFlat s φ) h) s

/-- `R'(µ_v, ν_v, s) = T_{-s}⁻¹ (d/ds T_{-s}R(µ_v,ν_v,s)T_s⁻¹) T_s`, the local analogue of `M'(s)`.
The derivative is taken within the half-plane `Re s ≥ 0`, where the operators are given; it is the
usual one where they are differentiable.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 276, prose.
Catalogue: nt-con-global-intertwining-operator-m-s. -/
def LocalIntertwining.derivR {Kv : Type*} [Field Kv] [TopologicalSpace Kv]
    [IsTopologicalRing Kv] [LocallyCompactSpace Kv] [MeasurableSpace Kv] [BorelSpace Kv]
    {I : GL2Iwasawa Kv} {μ ν : Kvˣ → ℂ} {L ε : ℂ → ℂ} {dx : Measure Kv} [dx.IsAddHaarMeasure]
    (T : LocalIntertwining I μ ν L ε dx) (s : ℂ) (φ : GL (Fin 2) Kv → ℂ) : GL (Fin 2) Kv → ℂ :=
  (I.toFlat (-s)).symm fun h => derivWithin
    (fun t => I.conjugatedIntertwining (fun t => T.R t) t (I.toFlat s φ) h) {t | 0 ≤ t.re} s

/-- `ρ(g)`: `(ρ(g)φ)(h) = φ(hg)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 271.
Catalogue: nt-con-the-unitary-structure-on-b-f-s-2-f-s-2-for-s-purely-imaginar. -/
def rightTranslate (g : GL (Fin 2) A) : (GL (Fin 2) A → ℂ) →ₗ[ℂ] (GL (Fin 2) A → ℂ) where
  toFun φ h := φ (h * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ρ(g, µ, ν, s)` on flat sections: `T_s ρ(g) T_s⁻¹`, the action of `g` on
`B(µα^{s/2}, να^{-s/2})` carried to `B(µ,ν)` (restriction to `K` identifies `B(µ,ν)` with the dense
subspace of `B̂(µ,ν)` on which the source defines `ρ(g, µ, ν, s)`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 271.
Catalogue: nt-con-the-unitary-structure-on-b-f-s-2-f-s-2-for-s-purely-imaginar. -/
def GL2Iwasawa.flatTranslate (I : GL2Iwasawa A) (s : ℂ) (g : GL (Fin 2) A) :
    (GL (Fin 2) A → ℂ) →ₗ[ℂ] (GL (Fin 2) A → ℂ) :=
  (I.toFlat s).toLinearMap ∘ₗ rightTranslate g ∘ₗ (I.toFlat s).symm.toLinearMap

/-- `L̂`: finitely supported families `(φ_{µ,ν})_{(µ,ν) ∈ P}` with `φ_{µ,ν} ∈ B(µ,ν)` (the algebraic
sum; `L̂(s)` is its image under `⊕T_s⁻¹`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 271.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
def EisensteinParameters.algebraicSum (I : GL2Iwasawa A) (P : EisensteinParameters F I.ℓ η) :
    Submodule ℂ (P.carrier → GL (Fin 2) A → ℂ) where
  carrier := {Φ | (Function.support Φ).Finite ∧
    ∀ p, Φ p ∈ I.principalSeries (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ))}
  zero_mem' := ⟨by simp only [Function.support_zero, Set.finite_empty],
    fun _ => Submodule.zero_mem _⟩
  add_mem' {Φ Ψ} hΦ hΨ := by
    refine ⟨(hΦ.1.union hΨ.1).subset (Function.support_add Φ Ψ), fun p => ?_⟩
    rw [Pi.add_apply]
    exact Submodule.add_mem _ (hΦ.2 p) (hΨ.2 p)
  smul_mem' c Φ hΦ := by
    refine ⟨hΦ.1.subset (Function.support_const_smul_subset c Φ), fun p => ?_⟩
    rw [Pi.smul_apply]
    exact Submodule.smul_mem _ c (hΦ.2 p)

/-- `ρ(g, s) = ⊕_P ρ(g, µ, ν, s)`, componentwise on families of flat sections.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 271.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
def EisensteinParameters.flatAction (I : GL2Iwasawa A) (P : EisensteinParameters F I.ℓ η)
    (s : ℂ) (g : GL (Fin 2) A) :
    (P.carrier → GL (Fin 2) A → ℂ) →ₗ[ℂ] (P.carrier → GL (Fin 2) A → ℂ) :=
  LinearMap.pi fun p => I.flatTranslate s g ∘ₗ LinearMap.proj p

variable [MeasurableSpace (GL (Fin 2) A)]

/-- `B̂(µ,ν)`: the closure in `L²(K, dk)` of the restrictions to `K` of `B(µ,ν)` (equal to those
of `B(µα^{s/2}, να^{-s/2})`), inner product `∫_K φ₁ φ̄₂ dk`; `GL₂(A)` carries its Borel σ-algebra
and `dk` is the Haar measure of `K` of total mass 1.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 271.
Catalogue: nt-con-the-unitary-structure-on-b-f-s-2-f-s-2-for-s-purely-imaginar. -/
def GL2Iwasawa.completion [BorelSpace (GL (Fin 2) A)] (I : GL2Iwasawa A) (dk : Measure I.K)
    [dk.IsHaarMeasure] [IsProbabilityMeasure dk] (χ₁ χ₂ : Aˣ → ℂ) : Submodule ℂ (Lp ℂ 2 dk) :=
  Submodule.topologicalClosure
  { carrier := {f | ∃ φ ∈ I.principalSeries χ₁ χ₂, (f : I.K → ℂ) =ᵐ[dk] fun k => φ k}
    zero_mem' := ⟨0, Submodule.zero_mem _, Lp.coeFn_zero ..⟩
    add_mem' := by
      rintro f g ⟨φ, hφ, hf⟩ ⟨ψ, hψ, hg⟩
      exact ⟨φ + ψ, Submodule.add_mem _ hφ hψ, (Lp.coeFn_add f g).trans (hf.add hg)⟩
    smul_mem' := by
      rintro c f ⟨φ, hφ, hf⟩
      exact ⟨c • φ, Submodule.smul_mem _ c hφ, (Lp.coeFn_smul c f).trans (hf.const_smul c)⟩ }

/-- `L = ⊕̂_{(µ,ν) ∈ P} B̂(µ,ν)`, the Hilbert sum (`dk` the Haar probability measure of `K`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 271.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
abbrev EisensteinParameters.hilbertSum [BorelSpace (GL (Fin 2) A)] (I : GL2Iwasawa A)
    (P : EisensteinParameters F I.ℓ η) (dk : Measure I.K) [dk.IsHaarMeasure]
    [IsProbabilityMeasure dk] : Type _ :=
  lp (fun p : P.carrier => I.completion dk (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ))) 2

/-- `M(s)` on `L̂(s)`: the `(ν,µ)`-component of the image is `M(µ,ν,s)` of the `(µ,ν)`-component.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 271.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
def EisensteinParameters.swapOperator {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) (M : P.carrier → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ)
    (Φ : P.carrier → GL (Fin 2) A → ℂ) : P.carrier → GL (Fin 2) A → ℂ :=
  fun q => M ⟨q.1.swap, P.swap_mem _ q.2⟩ (Φ ⟨q.1.swap, P.swap_mem _ q.2⟩)

/-- `H`: `φ ∈ L²(X, μ; L)` with `φ(-t) = N(t)φ(t)` (`s = it`; `X = ℝ`, `μ = (c/π) dt`, or
`X = ℝ/(2π/log q)ℤ`, `μ = (c log q/π) dt` for a function field; `N(t) = T_{-s}M(s)T_s⁻¹`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, pp. 271-272.
Catalogue: nt-con-the-hilbert-space-h-of-eisenstein-data. -/
def eisensteinDataSpace {X L : Type*} [AddGroup X] [MeasurableSpace X] [MeasurableNeg X]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (μ : Measure X) [μ.IsNegInvariant]
    (N : X → L →L[ℂ] L) : Submodule ℂ (Lp L 2 μ) where
  carrier := {f | ∀ᵐ t ∂μ, f (-t) = N t (f t)}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero L 2 μ,
      (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_zero L 2 μ)] with t h1 h2
    simp only [Function.comp_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h2, h1, map_zero]
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f g,
      (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_add f g)] with t h1 h2 h3 h4
    simp only [Function.comp_apply, Pi.add_apply] at h3 h4 ⊢
    rw [h4, h3, h1, h2, map_add]
  smul_mem' c f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f,
      (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_smul c f)] with t h1 h3 h4
    simp only [Function.comp_apply, Pi.smul_apply] at h3 h4 ⊢
    rw [h4, h3, h1, map_smul]

open scoped Classical in
/-- `φ̃(s) ∈ L`: `⟪φ', φ̃(s)⟫ = (1/2c) ∫_{G_F Z_A\G_A} φ(g) \overline{E(g, φ', s)} ω₀(g)` for `φ'`
in the algebraic sum `L̂` (dense in `L`, so `φ̃(s)` is unique); `0` if there is no such element.
Mathlib's `⟪·,·⟫` is conjugate-linear in its first slot, so `φ ↦ φ̃(s)` is linear, and the
integrand `φ·Ē` is `Z_A`-invariant (`η η̄ = 1`). `dk` is the Haar probability measure of `K`, and
`ω` is right-`G_A`-invariant on `G_F Z_A\G_A` (`hω`, tested on left-`G_F Z_A`-invariant integrands).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 278, prose.
Catalogue: nt-con-the-map-s-from-a-to-the-eisenstein-hilbert-space-h. -/
def EisensteinParameters.eisensteinTransform [BorelSpace (GL (Fin 2) A)] (I : GL2Iwasawa A)
    (P : EisensteinParameters F I.ℓ η)
    (dk : Measure I.K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
    (E : ∀ p : P.carrier, EisensteinSeries F I p.1)
    (ω : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))
    (_hω : ∀ (h : GL (Fin 2) A) (f : GL (Fin 2) A → ℂ),
      (∀ z ∈ gl2RationalCentre F A, ∀ g, f (z * g) = f g) →
        ∫ q, f (q.out * h) ∂ω = ∫ q, f q.out ∂ω) (c : ℝ)
    (φ : GL (Fin 2) A → ℂ) (s : ℂ) : P.hilbertSum I dk :=
  if h : ∃ x : P.hilbertSum I dk, ∀ (y : P.hilbertSum I dk) (φ' : P.carrier → GL (Fin 2) A → ℂ),
      (Function.support φ').Finite →
      (∀ p, φ' p ∈ I.principalSeries (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ)) ∧
        ((y p : Lp ℂ 2 dk) : I.K → ℂ) =ᵐ[dk] fun k => φ' p k) →
      ⟪y, x⟫_ℂ = (2 * c)⁻¹ * ∫ q, φ q.out * conj (∑ᶠ p, (E p).E (φ' p) s q.out) ∂ω
  then h.choose else 0

end AutomorphicForm
