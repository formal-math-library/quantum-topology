import Canon.NumberTheory.LocalField.ClassFieldTheory.Cohomological
import Canon.NumberTheory.ClassFieldTheory.Reciprocity
import Mathlib.RepresentationTheory.Semisimple

noncomputable section

open ValuativeRel

universe u

/-- The *norm group* `Nm_{L/K}(L^×) ⊆ K^×` of a field extension `L/K`: the image of the field norm
on units (`1` for `L/K` infinite, Mathlib's convention for `Algebra.norm`).
Original citation: Milne (2020), Class Field Theory, p. 20.
See more: Sutherland, 18.785 Number theory I, lecture notes, Lecture 27 (Fall 2021), Definition 27.3.
Catalogue: nt-def-norm-group-2. -/
def Algebra.normGroup (K L : Type*) [Field K] [Field L] [Algebra K L] : Subgroup Kˣ :=
  (Units.map (Algebra.norm K : L →* K)).range

/-- A subgroup `N ⊆ K^×` is a *norm group* if `N = Nm_{L/K}(L^×)` for some finite abelian
extension `L` of `K`.
Original citation: Milne (2020), Class Field Theory, p. 20.
See more: Sutherland, 18.785 Number theory I, lecture notes, Lecture 27 (Fall 2021), Definition 27.3.
Catalogue: nt-def-norm-group-2. -/
def Subgroup.IsNormGroup {K : Type u} [Field K] (N : Subgroup Kˣ) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
    FiniteDimensional K L ∧ IsAbelianGalois K L ∧ N = Algebra.normGroup K L

namespace IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  (Ks : Type*) [Field Ks] [Algebra K Ks]

/-- A *local Artin map* `φ_K : K^× → Gal(K^ab/K)` of the nonarchimedean local field `K`: a
homomorphism such that for every finite Galois (hence abelian) `L ⊆ K^ab`, `a ↦ φ_K(a)|_L`
induces `K^×/Nm(L^×) ≅ Gal(L/K)`, and every prime element acts on every finite unramified
`L ⊆ K^ab` as the arithmetic Frobenius `Frob_{L/K}`.
Original citation: Milne (2020), Class Field Theory, p. 11.
See more: Sutherland, 18.785 Number theory I, lecture notes, Lecture 27 (Fall 2021), Theorem 27.2;
Sharifi, Algebraic Number Theory, Definition 9.2.1.
Catalogue: nt-def-local-artin-map. -/
structure LocalArtinMap [IsNonarchimedeanLocalField K] [IsSepClosure K Ks] where
  /-- The homomorphism `φ_K : K^× → Gal(K^ab/K)`. -/
  toMonoidHom : Kˣ →* Gal(↥(maximalAbelianExtension K Ks)/K)
  /-- `a ↦ φ_K(a)|_L` is onto `Gal(L/K)`. -/
  restrict_surjective : ∀ (L : IntermediateField K (maximalAbelianExtension K Ks))
    [FiniteDimensional K L] [IsGalois K L],
    Function.Surjective fun a : Kˣ => (toMonoidHom a).restrictNormal L
  /-- The kernel of `a ↦ φ_K(a)|_L` is `Nm_{L/K}(L^×)`. -/
  restrict_eq_one_iff : ∀ (L : IntermediateField K (maximalAbelianExtension K Ks))
    [FiniteDimensional K L] [IsGalois K L] (a : Kˣ),
    (toMonoidHom a).restrictNormal L = 1 ↔ a ∈ Algebra.normGroup K L
  /-- A prime element `π` acts on a finite unramified `L` as the arithmetic Frobenius. -/
  isFrobenius_restrict : ∀ (L : IntermediateField K (maximalAbelianExtension K Ks))
    [FiniteDimensional K L] [IsGalois K L],
    Algebra.FormallyUnramified 𝒪[K] (integralClosure 𝒪[K] L) →
    ∀ (π : Kˣ) (ϖ : 𝒪[K]), Irreducible ϖ → (ϖ : K) = π →
    IsFrobenius ((toMonoidHom π).restrictNormal L)

/-- The *conductor* `f(L/K) ∈ ℕ` of a finite abelian extension `L/K`: the least `f ≥ 0` with
`U^{(f)} ⊆ Ker(φ_{L/K}) = Nm_{L/K}(L^×)`, where `U^{(0)} = U_K` and `U^{(f)} = 1 + 𝔪^f`; it is
`0` exactly when `U_K ⊆ Nm(L^×)` (for `L/K` unramified, by 1.8).
Original citation: Milne (2020), Class Field Theory.
See more: Sutherland, 18.785 Number theory I, lecture notes, Lecture 22 (Fall 2021), Definition 22.24;
Sharifi, Algebraic Number Theory, Definition 11.6.13.
Catalogue: nt-def-conductor. -/
def conductor [IsNonarchimedeanLocalField K] (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] : ℕ :=
  sInf {f : ℕ | (IsLocalRing.higherUnitGroup 𝒪[K] f).map (Units.map 𝒪[K].subtype.toMonoidHom) ≤
    Algebra.normGroup K L}

namespace LocalArtinMap

variable {K Ks} [IsNonarchimedeanLocalField K] [IsSepClosure K Ks]

/-- The field `K_π ⊆ K^ab` of a prime element `π`: the subfield fixed by `φ_K(π)` (equivalently by
the closed subgroup it generates). With `K^un ∩ K^ab`, the field fixed by `φ_K(U_K)`, it gives
`K^ab = K_π · K^un`; it is the union of the finite abelian `L/K` with `π ∈ Nm(L^×)`.
Original citation: Milne (2020), Class Field Theory.
See more: Sutherland, 18.785 Number theory I, lecture notes, Lecture 27 (Fall 2021), §27.3, before
Example 27.11.
Catalogue: nt-con-decomposition-k-ab-k-k-un. -/
def uniformizerField (r : LocalArtinMap K Ks) (π : Kˣ) :
    IntermediateField K (maximalAbelianExtension K Ks) :=
  IntermediateField.fixedField (Subgroup.zpowers (r.toMonoidHom π))

end LocalArtinMap

/-- The *Weil group* `W_K ⊆ Gal(K^s/K)`: the elements acting on `K^un` as an integral power
`Frob_K^m` of the arithmetic Frobenius (the notion
nt-def-weil-group-of-a-nonarchimedean-local-field, realised here for `G_n(K)`).
Original citation: Milne (2020), Class Field Theory, p. 15.
See more: Wiese, Galois Representations, Definition 3.2.11.
Catalogue: nt-def-weil-deligne-representation-5. -/
def weilGroup [IsNonarchimedeanLocalField K] [IsSepClosure K Ks] : Subgroup (Ks ≃ₐ[K] Ks) where
  carrier := {σ | ∃ m : ℤ, ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
    σ x = ((frobeniusMaxUnramified K Ks ^ m) x : Ks)}
  mul_mem' := by
    rintro σ τ ⟨m, hm⟩ ⟨m', hm'⟩
    exact ⟨m + m', fun x => by rw [AlgEquiv.mul_apply, hm', hm, zpow_add, AlgEquiv.mul_apply]⟩
  one_mem' := ⟨0, fun x => by simp⟩
  inv_mem' := by
    rintro σ ⟨m, hm⟩
    refine ⟨-m, fun x => σ.injective ?_⟩
    rw [hm, ← AlgEquiv.mul_apply (frobeniusMaxUnramified K Ks ^ m), ← zpow_add, add_neg_cancel,
      zpow_zero, AlgEquiv.one_apply, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

/-- An `n`-dimensional *Weil–Deligne representation* `(r, N)` of `W_K`: a semisimple
representation `r` of `W_K` on `ℂ^n`, trivial on an open subgroup of `W_K`, and a nilpotent `N`
with `r(σ) N r(σ)⁻¹ = |φ_K⁻¹(σ)| N`, where `|φ_K⁻¹(σ)| = q^{-m}` for `σ|_{K^un} = Frob_K^m`.
Original citation: Milne (2020), Class Field Theory, p. 15.
See more: Wiese, Galois Representations, Definition 3.2.11.
Catalogue: nt-def-weil-deligne-representation-5. -/
structure WeilDeligneRepresentation [IsNonarchimedeanLocalField K] [IsSepClosure K Ks] (n : ℕ)
    where
  /-- The representation `r : W_K → GL_n(ℂ)`. -/
  ρ : Representation ℂ (weilGroup K Ks) (Fin n → ℂ)
  /-- `r` is semisimple (every subrepresentation has a complement). -/
  isSemisimple : ρ.IsSemisimpleRepresentation
  /-- `r` is trivial on `U ∩ I_K` for a Krull-open subgroup `U` of `Gal(K^s/K)`. -/
  trivial_on_open : ∃ U : OpenSubgroup (Ks ≃ₐ[K] Ks), ∀ σ : weilGroup K Ks,
    (σ : Ks ≃ₐ[K] Ks) ∈ U → (∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
      (σ : Ks ≃ₐ[K] Ks) x = x) → ρ σ = 1
  /-- The monodromy operator `N`. -/
  N : Module.End ℂ (Fin n → ℂ)
  /-- `N` is nilpotent. -/
  isNilpotent_N : IsNilpotent N
  /-- `r(σ) N r(σ)⁻¹ = q^{-m} N` for `σ|_{K^un} = Frob_K^m`. -/
  conj_N : ∀ (σ : weilGroup K Ks) (m : ℤ), (∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
    (σ : Ks ≃ₐ[K] Ks) x = ((frobeniusMaxUnramified K Ks ^ m) x : Ks)) →
    ρ σ * N * ρ σ⁻¹ = ((Nat.card 𝓀[K] : ℂ) ^ (-m)) • N

/-- The set `G_n(K)` of equivalence classes of `n`-dimensional Weil–Deligne representations
`(r, N)` of `K` on `ℂ^n`, where `(r, N) ∼ (r', N')` when some `g ∈ GL_n(ℂ)` has
`g r(σ) = r'(σ) g` for all `σ` and `g N = N' g`.
Original citation: Milne (2020), Class Field Theory, p. 15.
See more: Wiese, Galois Representations, Definition 3.2.11.
Catalogue: nt-def-weil-deligne-representation-5. -/
def WeilDeligneRepresentation.IsoClass [IsNonarchimedeanLocalField K] [IsSepClosure K Ks]
    (n : ℕ) : Type _ :=
  Quot fun W W' : WeilDeligneRepresentation K Ks n =>
    ∃ g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), (∀ σ, g.toLinearMap ∘ₗ W.ρ σ = W'.ρ σ ∘ₗ g.toLinearMap) ∧
      g.toLinearMap ∘ₗ W.N = W'.N ∘ₗ g.toLinearMap

end IsNonarchimedeanLocalField
