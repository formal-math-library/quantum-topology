import Canon.NumberTheory.Automorphic.AutomorphicForm.GLTwo

open scoped NNReal

noncomputable section

namespace AutomorphicForm.GLTwo

open Matrix.GeneralLinearGroup

variable {A : Type*} [CommRing A] [TopologicalSpace A] (F : Type*) [Field F] [Algebra F A]

/-- `diag(a₁, a₂) ∈ GL(2, A)` for units `a₁`, `a₂` of `A`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-def-space-b-of-nf-and-af-invariant-k-finite-hecke-finite-functio. -/
def torusElement (a₁ a₂ : Aˣ) : GL (Fin 2) A :=
  Units.map (Matrix.diagonalRingHom (Fin 2) A).toMonoidHom (MulEquiv.piUnits.symm ![a₁, a₂])

/-- The continuous `φ : G_A → ℂ` with (i) `φ(n(x) g) = φ(g)` for `x ∈ A`, (ii) `φ(diag(α, β) g) =
φ(g)` for `α, β ∈ F^×`, (iii) `φ` right `K`-finite: the first three conditions defining `B`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-def-space-b-of-nf-and-af-invariant-k-finite-hecke-finite-functio. -/
def unipotentTorusInvariant (K : Subgroup (GL (Fin 2) A)) : Submodule ℂ (GL (Fin 2) A → ℂ) where
  carrier := {φ | Continuous φ ∧ (∀ (x : A) g, φ (upperRightHom x * g) = φ g) ∧
    (∀ (α β : Fˣ) g, φ (torusElement (Units.map (algebraMap F A).toMonoidHom α)
      (Units.map (algebraMap F A).toMonoidHom β) * g) = φ g) ∧
    φ ∈ Function.translationFinite (Set.range fun (k : K) (x : GL (Fin 2) A) => x * k)}
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, fun _ _ _ => rfl, zero_mem _⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x g => by simp only [Pi.add_apply, hf.2.1 x g, hg.2.1 x g],
    fun α β g => by simp only [Pi.add_apply, hf.2.2.1 α β g, hg.2.2.1 α β g],
    add_mem hf.2.2.2 hg.2.2.2⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x g => by simp only [Pi.smul_apply, hf.2.1 x g],
    fun α β g => by simp only [Pi.smul_apply, hf.2.2.1 α β g], Submodule.smul_mem _ c hf.2.2.2⟩

variable {V : Type*} {H : V → Type*} [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)]
  [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)] {ε : ∀ v, H v}
  [Fact (∀ᶠ v in Filter.cofinite, IsIdempotentElem (ε v))] {K : Subgroup (GL (Fin 2) A)}
  {Gv : V → Type*} [∀ v, Group (Gv v)] [∀ v, MeasurableSpace (Gv v)]
  (ρ : HeckeAction A H ε K Gv) (P : ∀ v, H v → Prop)

/-- (iv) `φ` is Hecke-finite: `{ρ(ξ f)φ : f ∈ H}` is finite-dimensional for every elementary
idempotent `ξ` of `H` (local elementary idempotents `P`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-def-space-b-of-nf-and-af-invariant-k-finite-hecke-finite-functio. -/
def heckeFinite : Submodule ℂ (GL (Fin 2) A → ℂ) where
  carrier := {φ | ∀ ξ, GlobalHeckeAlgebra.IsElementaryIdempotent P ξ →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun f => ρ.act (ξ * f) φ))}
  zero_mem' ξ _ := FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton 0).subset <| by
    rintro _ ⟨f, rfl⟩; exact map_zero (ρ.act (ξ * f)))
  add_mem' {φ ψ} hφ hψ ξ hξ := by
    have := hφ ξ hξ; have := hψ ξ hξ
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ Submodule.span ℂ
      (Set.range fun f => ρ.act (ξ * f) φ) ⊔ Submodule.span ℂ (Set.range fun f => ρ.act (ξ * f) ψ))
    rintro _ ⟨f, rfl⟩
    show ρ.act (ξ * f) (φ + ψ) ∈ _
    rw [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨f, rfl⟩) (Submodule.subset_span ⟨f, rfl⟩)
  smul_mem' r φ hφ ξ hξ := by
    have := hφ ξ hξ
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ (Set.range fun f => ρ.act (ξ * f) φ))
    rintro _ ⟨f, rfl⟩
    show ρ.act (ξ * f) (r • φ) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨f, rfl⟩)

/-- The space `B` of continuous `φ` on `G_A` satisfying (i)–(iv): left invariant under `N_A` and
under the diagonal `A_F`, right `K`-finite, and Hecke-finite.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-def-space-b-of-nf-and-af-invariant-k-finite-hecke-finite-functio. -/
def spaceB : Submodule ℂ (GL (Fin 2) A → ℂ) :=
  unipotentTorusInvariant F K ⊓ heckeFinite ρ P

variable (A) in
/-- A quasi-character of `F^×\I`: a continuous homomorphism `I = Aˣ → ℂ^×` trivial on `F^×`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
abbrev QuasiCharacter : Type _ :=
  {χ : Aˣ →ₜ* ℂˣ // ∀ α : Fˣ, χ (Units.map (algebraMap F A).toMonoidHom α) = 1}

variable (absI : Aˣ →* ℝ≥0)

/-- The weight `|a₁/a₂|^{1/2} µ(a₁) ν(a₂) (log|a₁|)^m (log|a₂|)^n` of the index `(µ, ν, m, n)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
def isotypicWeight (i : QuasiCharacter A F × QuasiCharacter A F × ℕ × ℕ) (a₁ a₂ : Aˣ) : ℂ :=
  (((absI (a₁ / a₂) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (i.1.1 a₁ : ℂ) * (i.2.1.1 a₂ : ℂ) *
    (Real.log (absI a₁) : ℂ) ^ i.2.2.1 * (Real.log (absI a₂) : ℂ) ^ i.2.2.2

/-- `φ ↦ ((a₁, a₂, g) ↦ φ(diag(a₁, a₂) g))`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
def torusRestriction : (GL (Fin 2) A → ℂ) →ₗ[ℂ] (Aˣ × Aˣ × GL (Fin 2) A → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun p => torusElement p.1 p.2.1 * p.2.2

/-- The expansion `(a₁, a₂, g) ↦ |a₁/a₂|^{1/2} Σ µ(a₁) ν(a₂) (log|a₁|)^m (log|a₂|)^n c_{m,n,µ,ν}(g)`
of a finitely supported family `c` of functions on `G_A`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
def isotypicExpansion : ((QuasiCharacter A F × QuasiCharacter A F × ℕ × ℕ) →₀
    (GL (Fin 2) A → ℂ)) →ₗ[ℂ] (Aˣ × Aˣ × GL (Fin 2) A → ℂ) :=
  Finsupp.lsum ℂ fun i => LinearMap.mulLeft ℂ (fun p => isotypicWeight F absI i p.1 p.2.1) ∘ₗ
    LinearMap.funLeft ℂ ℂ fun p => p.2.2

open Classical in
/-- The isotypic components `φ_{m,n,µ,ν}` of `φ`: a family with `φ(diag(a₁, a₂) g) =
|a₁/a₂|^{1/2} Σ µ(a₁) ν(a₂) (log|a₁|)^m (log|a₂|)^n φ_{m,n,µ,ν}(g)`, and `0` if there is none.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
def isotypicComponents (φ : GL (Fin 2) A → ℂ) :
    (QuasiCharacter A F × QuasiCharacter A F × ℕ × ℕ) →₀ (GL (Fin 2) A → ℂ) :=
  if h : ∃ c, isotypicExpansion F absI c = torusRestriction φ then h.choose else 0

variable (K) in
/-- `B(S, M)`: the continuous `f` satisfying (i)–(iii) for which `f(diag(a₁, a₂) g)` has an
expansion over the pairs `(µ, ν) ∈ S` of quasi-characters of `F^×\I` and `m + n ≤ M` only.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-con-the-space-b-s-m-of-functions-with-bounded-isotypic-expansion. -/
def spaceBFiltration (S : Finset (QuasiCharacter A F × QuasiCharacter A F)) (M : ℕ) :
    Submodule ℂ (GL (Fin 2) A → ℂ) :=
  unipotentTorusInvariant F K ⊓ ((Finsupp.supported (GL (Fin 2) A → ℂ) ℂ
    {i | (i.1, i.2.1) ∈ S ∧ i.2.2.1 + i.2.2.2 ≤ M}).map (isotypicExpansion F absI)).comap
      torusRestriction

omit [TopologicalSpace A] in
/-- `torusRestriction φ (a₁, a₂, g) = φ(diag(a₁, a₂) g)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 174.
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
@[simp]
theorem torusRestriction_apply (φ : GL (Fin 2) A → ℂ) (p : Aˣ × Aˣ × GL (Fin 2) A) :
    torusRestriction φ p = φ (torusElement p.1 p.2.1 * p.2.2) := rfl

end AutomorphicForm.GLTwo
