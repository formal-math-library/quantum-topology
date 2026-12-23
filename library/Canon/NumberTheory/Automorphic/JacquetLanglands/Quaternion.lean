import Canon.NumberTheory.Automorphic.Quaternion.Adelic
import Canon.NumberTheory.Automorphic.Adelic.Basic
import Canon.NumberTheory.Automorphic.FiniteFunction

open MeasureTheory Filter QuaternionAlgebra Matrix.GeneralLinearGroup
open scoped NNReal ENNReal RestrictedProduct TensorProduct

noncomputable section

namespace AutomorphicForm.Quaternion

attribute [local instance] localUnitTopology

variable {F M : Type*} [Field F] [Ring M] [Algebra F M] {V : Type*} [DecidableEq V]
  {K : V → Type*} [∀ v, Field (K v)] [∀ v, Algebra F (K v)] [∀ v, TopologicalSpace (K v)]
  {O : ∀ v, Subring (K v)} (s : SplittingFamily F M K O) (Kst : ∀ v, Subgroup (GL (Fin 2) (K v)))
  (abv : ∀ v, AbsoluteValue (K v) ℝ) [∀ v, MeasurableSpace (K v ⊗[F] M)ˣ]

/-- The local action `ρ(f)φ(g) = ∫_{G'_v} φ(g ι_v(h)) f(h) dμ(h)` of the measure `f dμ` on `G'_v` on
functions on `G'_A`, `ι_v : G'_v → G'_A` the inclusion of the `v`-component.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p. 240.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
def localAction (v : V) (μ : Measure (K v ⊗[F] M)ˣ) (f : (K v ⊗[F] M)ˣ → ℂ)
    (φ : s.adeleGroup Kst abv → ℂ) (g : s.adeleGroup Kst abv) : ℂ :=
  ∫ h, φ (g * RestrictedProduct.mulSingle (s.maximalCompact Kst abv) v h) * f h ∂μ

variable {H : V → Type*} [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)]
  [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)] {ε : ∀ v, H v}
  [Fact (∀ᶠ v in cofinite, IsIdempotentElem (ε v))]

variable (H ε) in
/-- The action `ρ` of `H' = ⊗_{ε_v} H_v` on functions on `G'_A`: `f_v ∈ H_v` is the measure
`density_v(f_v) dμ_v` on `G'_v`, `μ_v` left `K'_v`-invariant with `0 < μ_v(K'_v) < ∞` (`K'_v`
measurable), `ε_v` the normalised measure of `K'_v` (so `ρ(ε_v)` averages over `K'_v`), the
densities `K'_v`-finite, compactly supported and `μ_v`-integrable (each `f_v dμ_v` is a compactly
supported measure); on continuous `φ` fixed by `ρ(ε_v)` for `v ∉ S` (`S` finite,
`x_v = ε_v` off `S`), `ρ(⊗x_v)φ = ∏_{v ∈ S} ρ(x_v)φ`, and `ρ` is multiplicative on continuous `φ`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p. 240.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
structure HeckeAction where
  /-- The reference measures on `G'_v`. -/ μ : ∀ v, Measure (K v ⊗[F] M)ˣ
  /-- `K'_v` is measurable. -/
  measurableSet_maximalCompact : ∀ v,
    MeasurableSet (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ)
  /-- `μ_v` is left `K'_v`-invariant. -/
  integral_mul_left : ∀ v, ∀ k ∈ s.maximalCompact Kst abv v, ∀ f : (K v ⊗[F] M)ˣ → ℂ,
    ∫ h, f (k * h) ∂μ v = ∫ h, f h ∂μ v
  /-- `μ_v(K'_v) ≠ 0`. -/ measure_ne_zero : ∀ v, μ v (s.maximalCompact Kst abv v) ≠ 0
  /-- `μ_v(K'_v) ≠ ∞`. -/ measure_ne_top : ∀ v, μ v (s.maximalCompact Kst abv v) ≠ ⊤
  /-- `f_v ∈ H_v` as a density against `μ_v`. -/ density : ∀ v, H v →ₗ[ℂ] (K v ⊗[F] M)ˣ → ℂ
  /-- `ε_v` is the normalised measure of `K'_v`. -/
  density_ε : ∀ v, density v (ε v) = (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ).indicator
    fun _ => (((μ v (s.maximalCompact Kst abv v)).toReal : ℂ))⁻¹
  /-- The densities are `K'_v`-finite, on the left and on the right. -/
  density_mem_translationFinite : ∀ v f, density v f ∈ Function.translationFinite
    ((fun k (h : (K v ⊗[F] M)ˣ) => k * h) '' (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ) ∪
      (fun k (h : (K v ⊗[F] M)ˣ) => h * k) '' (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ))
  /-- The densities have compact support: `f_v dμ_v` is a compactly supported measure. -/
  density_hasCompactSupport : ∀ v f, HasCompactSupport (density v f)
  /-- The densities are `μ_v`-integrable. -/
  density_integrable : ∀ v f, Integrable (density v f) (μ v)
  /-- The action of `H'`. -/
  act : GlobalHeckeAlgebra H ε →ₗ[ℂ] Module.End ℂ (s.adeleGroup Kst abv → ℂ)
  /-- `ρ(⊗x_v)φ = ∏_{v ∈ S} ρ(x_v)φ` for continuous `φ` fixed by `ρ(ε_v)`, `v ∉ S`. -/
  act_tprod : ∀ (x : RestrictedTensorProduct.Tuple ε) (S : Finset V), (∀ v ∉ S, x.1 v = ε v) →
    ∀ φ, Continuous φ → (∀ v ∉ S, localAction s Kst abv v (μ v) (density v (ε v)) φ = φ) →
    act (RestrictedTensorProduct.tprod ℂ ε x) φ = (S.toList.map fun v =>
      localAction s Kst abv v (μ v) (density v (x.1 v))).foldr (· ∘ ·) id φ
  /-- `ρ(f f') = ρ(f) ρ(f')` on continuous `φ`. -/
  act_mul : ∀ f f' φ, Continuous φ → act (f * f') φ = act f (act f' φ)

variable (P : ∀ v, H v → Prop) (ρ : HeckeAction s Kst abv H ε)

/-- `φ : G'_A → ℂ` is an automorphic form: continuous, left `G'_F`-invariant, right
`K'_v`-invariant for almost all `v`, and for every elementary idempotent `ξ` of `H'` (local notion
`P`) the space `{ρ(ξf)φ : f ∈ H'}` is finite dimensional. The almost-everywhere invariance is a
hypothesis the source's definition lacks (it matches JL's intent in Definition 10.2): it is imposed
because `ρ` is pinned only on `φ` with `ρ(ε_v)φ = φ` for almost all `v`, which it gives. No growth
condition is imposed.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p. 240.
Catalogue: nt-def-automorphic-form-4. -/
structure IsAutomorphicForm (φ : s.adeleGroup Kst abv → ℂ) : Prop where
  /-- `φ` is continuous. -/ continuous : Continuous φ
  /-- `φ(γg) = φ(g)` for `γ ∈ G'_F`, `γ_v = 1 ⊗ x` with `x ∈ M'^×`. -/
  map_rational_mul : ∀ (x : Mˣ) (γ : s.adeleGroup Kst abv), (∀ v, γ v =
    Units.map (Algebra.TensorProduct.includeRight : M →ₐ[F] K v ⊗[F] M).toMonoidHom x) →
    ∀ g, φ (γ * g) = φ g
  /-- `φ(g ι_v(k)) = φ(g)` for `k ∈ K'_v`, for almost all `v`. -/
  eventually_mul_mulSingle : ∀ᶠ v in cofinite, ∀ k ∈ s.maximalCompact Kst abv v, ∀ g,
    φ (g * RestrictedProduct.mulSingle (s.maximalCompact Kst abv) v k) = φ g
  /-- `{ρ(ξf)φ : f ∈ H'}` is finite dimensional for every elementary idempotent `ξ`. -/
  finiteDimensional_hecke : ∀ ξ, GlobalHeckeAlgebra.IsElementaryIdempotent P ξ →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun f => ρ.act (ξ * f) φ))

/-- The space `A'` of automorphic forms on `G'_F\G'_A` (`H'` acts on it through `ρ`;
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p. 240.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
def automorphicForms : Submodule ℂ (s.adeleGroup Kst abv → ℂ) where
  carrier := {φ | IsAutomorphicForm s Kst abv P ρ φ}
  zero_mem' := ⟨continuous_const, fun _ _ _ _ => rfl, Eventually.of_forall fun _ _ _ _ => rfl,
    fun ξ _ =>
    FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton 0).subset <| by
      rintro _ ⟨f, rfl⟩; exact map_zero (ρ.act (ξ * f)))⟩
  add_mem' {φ ψ} hφ hψ := ⟨hφ.1.add hψ.1, fun x γ hγ g => by
    simp only [Pi.add_apply, hφ.2 x γ hγ g, hψ.2 x γ hγ g],
    (hφ.3.and hψ.3).mono fun _ h k hk g => by simp only [Pi.add_apply, h.1 k hk g, h.2 k hk g],
    fun ξ hξ => by
    have := hφ.4 ξ hξ; have := hψ.4 ξ hξ
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ Submodule.span ℂ
      (Set.range fun f => ρ.act (ξ * f) φ) ⊔ Submodule.span ℂ (Set.range fun f => ρ.act (ξ * f) ψ))
    rintro _ ⟨f, rfl⟩
    show ρ.act (ξ * f) (φ + ψ) ∈ _
    rw [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨f, rfl⟩) (Submodule.subset_span ⟨f, rfl⟩)⟩
  smul_mem' r φ hφ := ⟨hφ.1.const_smul r, fun x γ hγ g => by
    simp only [Pi.smul_apply, hφ.2 x γ hγ g],
    hφ.3.mono fun _ h k hk g => by simp only [Pi.smul_apply, h k hk g], fun ξ hξ => by
    have := hφ.4 ξ hξ
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ (Set.range fun f => ρ.act (ξ * f) φ))
    rintro _ ⟨f, rfl⟩
    show ρ.act (ξ * f) (r • φ) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨f, rfl⟩)⟩

/-- `A'(η)`: the automorphic forms `φ` with `φ(ag) = η(a)φ(g)` for `a ∈ Z'_A` (the centre of `G'_A`,
identified with `I`), `η` a quasi-character.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p. 240.
Catalogue: nt-con-central-quasi-character-eigenspace-a-of-automorphic-forms-on. -/
def centralCharEigenspace (η : Subgroup.center (s.adeleGroup Kst abv) →* ℂˣ) :
    Submodule ℂ (s.adeleGroup Kst abv → ℂ) :=
  automorphicForms s Kst abv P ρ ⊓
  { carrier := {φ | ∀ (a : Subgroup.center (s.adeleGroup Kst abv)) g, φ (↑a * g) = η a * φ g}
    zero_mem' := fun _ _ => by simp only [Pi.zero_apply, mul_zero]
    add_mem' := fun hφ hψ a g => by simp only [Pi.add_apply, hφ a g, hψ a g, mul_add]
    smul_mem' := fun c φ hφ a g => by
      simp only [Pi.smul_apply, smul_eq_mul, hφ a g]; ring }

/-- The scalars `I → Z'_A`, `(a_v)_v ↦ (a_v ⊗ 1)_v`, from the idèles `I = Πʳ v, [K_vˣ, O_vˣ]` into
the centre of `G'_A`, when `O_vˣ ⊗ 1 ⊆ K'_v` for almost all `v` (`Kst` is an input, so this is a
hypothesis). For `M'` central simple it identifies `I` with `Z'_A`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p. 240.
Catalogue: nt-con-central-quasi-character-eigenspace-a-of-automorphic-forms-on. -/
def scalarIdele (hO : ∀ᶠ v in cofinite, ∀ a ∈ (Submonoid.ofClass (O v)).units,
      Units.map (algebraMap (K v) (K v ⊗[F] M)).toMonoidHom a ∈ s.maximalCompact Kst abv v) :
    Πʳ v, [(K v)ˣ, (Submonoid.ofClass (O v)).units] →* Subgroup.center (s.adeleGroup Kst abv) where
  toFun a := ⟨⟨fun v => Units.map (algebraMap (K v) (K v ⊗[F] M)).toMonoidHom (a v),
      (a.2.and hO).mono fun _ h => h.2 _ h.1⟩,
    Subgroup.mem_center_iff.2 fun g => Subtype.ext <| funext fun v =>
      Units.ext (Algebra.commutes (a v : K v) (g v : K v ⊗[F] M)).symm⟩
  map_one' := Subtype.ext <| Subtype.ext <| funext fun _ => map_one _
  map_mul' a b := Subtype.ext <| Subtype.ext <| funext fun v => map_mul _ (a v) (b v)

/-- `A'(η)` for a quasi-character `η` of the idèles `I`: the automorphic forms `φ` with
`φ(ag) = η(a)φ(g)` for `a ∈ I`, acting on `G'_A` through the scalars `I → Z'_A`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p. 240.
Catalogue: nt-con-central-quasi-character-eigenspace-a-of-automorphic-forms-on. -/
def centralCharEigenspaceIdele (hO : ∀ᶠ v in cofinite, ∀ a ∈ (Submonoid.ofClass (O v)).units,
      Units.map (algebraMap (K v) (K v ⊗[F] M)).toMonoidHom a ∈ s.maximalCompact Kst abv v)
    (η : Πʳ v, [(K v)ˣ, (Submonoid.ofClass (O v)).units] →* ℂˣ) :
    Submodule ℂ (s.adeleGroup Kst abv → ℂ) :=
  automorphicForms s Kst abv P ρ ⊓
  { carrier := {φ | ∀ a g, φ (↑(scalarIdele s Kst abv hO a) * g) = η a * φ g}
    zero_mem' := fun _ _ => by simp only [Pi.zero_apply, mul_zero]
    add_mem' := fun hφ hψ a g => by simp only [Pi.add_apply, hφ a g, hψ a g, mul_add]
    smul_mem' := fun c φ hφ a g => by
      simp only [Pi.smul_apply, smul_eq_mul, hφ a g]; ring }

open Classical in
/-- The Hecke eigenvalue `λ_v(f) = φ(g)⁻¹ ∫_{G'_v} φ(gh) f(h) dh` of `φ` at `f` (measure `μ` on
`G'_v`), read at a chosen `g` with `φ(g) ≠ 0`; independent of `g` when `φ` is an eigenfunction.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 241, prose, within the proof of
Theorem 14.2.
Catalogue: nt-def-hecke-eigenvalue. -/
def heckeEigenvalue (v : V) (μ : Measure (K v ⊗[F] M)ˣ) (f : (K v ⊗[F] M)ˣ → ℂ)
    (φ : s.adeleGroup Kst abv → ℂ) : ℂ :=
  if h : ∃ g, φ g ≠ 0 then (φ h.choose)⁻¹ * localAction s Kst abv v μ f φ h.choose else 0

end AutomorphicForm.Quaternion

namespace AutomorphicForm.GLTwo

variable (F : Type*) {A : Type*} [Field F] [CommRing A] [Algebra F A] [MeasurableSpace A]

/-- The constant term `φ₀(g) = dx(F\A)⁻¹ ∫_{F\A} φ((1 x; 0 1) g) dx` of `φ` on `G_A = GL(2, A)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, within the proof of
Lemma 10.10.2.
Catalogue: nt-def-constant-term-of-an-automorphic-form. -/
def constantTerm (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup))
    (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) : ℂ :=
  ((dx Set.univ).toReal : ℂ)⁻¹ * ∫ x, φ (upperRightHom (Quotient.out x) * g) ∂dx

end AutomorphicForm.GLTwo

namespace MeasureTheory.Measure

variable {L A : Type*} [Field L] [Ring A] [Algebra L A] [TopologicalSpace A] [MeasurableSpace A]

/-- `μ` is self-dual for the character `x ↦ ψ(τ x)` of the `L`-algebra `A`: `μ` is a Haar measure
and Fourier inversion holds at `0`, `∫ (∫ ψ(τ(xy)) f(y) dμ(y)) dμ(x) = f(0)`, for continuous
integrable `f` with integrable transform. (Inversion at `0` alone characterises self-duality only
among Haar measures: the Dirac mass at `0` satisfies it for every `ψ`.)
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §15, unnumbered, p. 250–251, prose.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
def IsSelfDualFor (ψ : AddChar L Circle) (τ : A →ₗ[L] L) (μ : Measure A) : Prop :=
  μ.IsAddHaarMeasure ∧ ∀ f : A → ℂ, Continuous f → Integrable f μ →
    Integrable (fun x => ∫ y, (ψ (τ (x * y)) : ℂ) * f y ∂μ) μ →
    ∫ x, ∫ y, (ψ (τ (x * y)) : ℂ) * f y ∂μ ∂μ = f 0

open Classical in
/-- `n(μ)`: the constant `c > 0` with `c μ` self-dual for `x ↦ ψ(τ x)` (a chosen one; `0` if none).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 127, prose.
Catalogue: nt-con-the-normalising-constant-n-bf-making-e-self-dual. -/
def selfDualConstant (ψ : AddChar L Circle) (τ : A →ₗ[L] L) (μ : Measure A) : ℝ≥0 :=
  if h : ∃ c : ℝ≥0, 0 < c ∧ (c • μ).IsSelfDualFor ψ τ then h.choose else 0

/-- The measure `d^×x = |x|_A⁻¹ dx` on `Aˣ`, `|x|_A` the module of left multiplication by `x`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §15, unnumbered, p. 250–251, prose.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
def unitsMeasure [IsTopologicalAddGroup A] [LocallyCompactSpace A] [ContinuousConstSMul Aˣ A]
    (μ : Measure A) : Measure Aˣ :=
  (μ.comap Units.val).withDensity fun u => ((distribHaarChar A u : ℝ≥0∞))⁻¹

end MeasureTheory.Measure
