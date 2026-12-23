import Canon.NumberTheory.Automorphic.LGroup
import Canon.NumberTheory.ClassFieldTheory.WeilGroup
import Mathlib.LinearAlgebra.Pi
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry.FunctorOfPoints TensorProduct

namespace FunctionField

/-- The datum of the double quotient `G(F)\G(A)/K_NΞ`: `G(F)` a discrete subgroup of the adelic
points `G(A)`, the level `K_N` compact open, `Ξ` a central subgroup, and the adelic points `U(A)`
(closed, with `U(F)\U(A)` compact) of the unipotent radicals `U` of the proper parabolics `P ⊊ G`
defined over `F`. The source's `Ξ` is a lattice in `Z(F)\Z(A)`; that is not a field of the datum.
See more: lafforgue-v-chtoucas, Notation 8.22.
See more: lafforgue-v-chtoucas, p. 150, prose, equation (12.3).
Catalogue: nt-not-cuspidal-automorphic-form, nt-def-cuspidal-automorphic-form-3. -/
structure AutomorphicQuotient (GA : Type v) [Group GA] [TopologicalSpace GA] where
  /-- `G(F) ⊆ G(A)`. -/
  rat : Subgroup GA
  discrete_rat : DiscreteTopology rat
  /-- The level `K_N`. -/
  level : Subgroup GA
  isOpen_level : IsOpen (level : Set GA)
  isCompact_level : IsCompact (level : Set GA)
  /-- The central subgroup `Ξ` (in the source a lattice in `Z(F)\Z(A)`; not required here). -/
  lattice : Subgroup GA
  lattice_le_center : lattice ≤ Subgroup.center GA
  /-- The `U(A)`, `U` the unipotent radical of a proper `F`-parabolic. -/
  unipotentRadicals : Set (Subgroup GA)
  isClosed_unipotentRadical : ∀ U ∈ unipotentRadicals, IsClosed (U : Set GA)
  cocompact_unipotentRadical : ∀ U ∈ unipotentRadicals, ∃ C : Set GA, IsCompact C ∧
    ∀ u ∈ U, ∃ γ ∈ U ⊓ rat, ∃ c ∈ C, u = γ * c

namespace AutomorphicQuotient

variable {GA : Type v} [Group GA] [TopologicalSpace GA] (D : AutomorphicQuotient GA)
  (E : Type w) [Field E]

/-- `C_c^cusp(G(F)\G(A)/K_NΞ, E)`: the `f : G(A) → E` left `G(F)`-invariant, right
`K_NΞ`-invariant, supported on finitely many double cosets, whose constant terms
`g ↦ ∫_{U(F)\U(A)} f(ug) du` vanish for every proper parabolic (`u ↦ f(ug)` is a coboundary), for
`E` of characteristic `0` (in characteristic `p` the coboundary form admits constants).
See more: lafforgue-v-chtoucas, Notation 8.22.
Catalogue: nt-not-cuspidal-automorphic-form. -/
def cuspidalFunctions [CharZero E] : Submodule E (GA → E) :=
  (⨅ γ ∈ D.rat, LinearMap.ker (LinearMap.funLeft E E (γ * ·) - LinearMap.id)) ⊓
  (⨅ k ∈ D.level ⊔ D.lattice, LinearMap.ker (LinearMap.funLeft E E (· * k) - LinearMap.id)) ⊓
  (⨆ S : Finset GA, LinearMap.ker (LinearMap.funLeft E E
    (Subtype.val : {g // ∀ s ∈ S, ∀ γ ∈ D.rat, ∀ k ∈ D.level ⊔ D.lattice, g ≠ γ * s * k} → GA))) ⊓
  ⨅ U ∈ D.unipotentRadicals, ⨅ g : GA, (Submodule.span E {φ : U → E | ∃ (ψ : U → E) (y : U),
    IsLocallyConstant ψ ∧ (∀ γ u : U, (γ : GA) ∈ D.rat → ψ (γ * u) = ψ u) ∧
      φ = ψ - fun u => ψ (u * y)}).comap (LinearMap.funLeft E E fun u : U => (u : GA) * g)

/-- `C_c^cusp(Bun_{G,N}(F_q)/Ξ, E) = ⊕_{α ∈ ker¹(F,G)} C_c^cusp(G_α(F)\G_α(A)/K_NΞ, E)` for `G`
not necessarily split: a family of cuspidal functions on the double quotients of the inner forms
`G_α` (`D α`), indexed by the finite set `ker¹(F,G)`.
See more: lafforgue-v-chtoucas, p. 150, prose, equation (12.3).
Catalogue: nt-def-cuspidal-automorphic-form-3. -/
def bunCuspidalFunctions [CharZero E] {A : Type*} [Finite A] {GA : A → Type v} [∀ α, Group (GA α)]
    [∀ α, TopologicalSpace (GA α)] (D : ∀ α, AutomorphicQuotient (GA α)) :
    Submodule E (∀ α, GA α → E) :=
  Submodule.pi Set.univ fun α => (D α).cuspidalFunctions E

/-- `β_Υ`, for `Υ : G → G'` over `F` (image normal in `G'`) with `Υ(Ξ) ⊆ Ξ'`: the continuous
`G(A) → G'(A)` carrying `G(F)` into `G'(F)` and `Ξ` into `Ξ'`, so inducing
`lim_N Bun_{G,N}(F_q)/Ξ → lim_N Bun_{G',N}(F_q)/Ξ'`.
See more: lafforgue-v-chtoucas, §12.2.1, unnumbered, pp. 152-153, prose.
Catalogue: nt-con-functorial-pushforward-on-cuspidal-functions-induced-by-a-mo. -/
structure Hom {GA' : Type v} [Group GA'] [TopologicalSpace GA'] (D' : AutomorphicQuotient GA')
    extends GA →* GA' where
  continuous_toFun : Continuous toFun
  map_rat : D.rat.map toMonoidHom ≤ D'.rat
  map_lattice : D.lattice.map toMonoidHom ≤ D'.lattice

/-- `β_Υ^* h = h ∘ β_Υ`, from functions on `G'(F)\G'(A)/Ξ'` to functions on `G(F)\G(A)/Ξ`.
See more: lafforgue-v-chtoucas, §12.2.1, unnumbered, pp. 152-153, prose.
Catalogue: nt-con-functorial-pushforward-on-cuspidal-functions-induced-by-a-mo. -/
def Hom.pullback {D : AutomorphicQuotient GA} {GA' : Type v} [Group GA'] [TopologicalSpace GA']
    {D' : AutomorphicQuotient GA'} (Υ : D.Hom D') : (GA' → E) →ₗ[E] (GA → E) :=
  LinearMap.funLeft E E Υ.toMonoidHom

end AutomorphicQuotient

end FunctionField

namespace LanglandsDual

variable {K Ks Kv Kvs : Type*} [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks] [Field Kv]
  [Field Kvs] [Algebra K Kv] [Algebra Kv Kvs] [Algebra K Kvs] [IsScalarTower K Kv Kvs]

/-- The local L-group `ᴸG_v = Ĝ ⋊ Gal(F̃_v/F_v) ⊆ ᴸG = Ĝ ⋊ Gal(F̃/F)`, for `π : Gal(F̄/F) → Γ`
onto `Γ = Gal(F̃/F)` and an embedding `σ : F̄ → F̄_v` over `F → F_v`: the preimage in `ᴸG` of the
image `Gal(F̃_v/F_v)` of `Gal(F̄_v/F_v)` in `Γ`. A change of `σ` conjugates it.
See more: lafforgue-v-chtoucas, p. 150, prose.
Catalogue: nt-def-local-l-group. -/
def localLGroup {N Γ : Type*} [Group N] [Group Γ] {φ : Γ →* MulAut N} (π : (Ks ≃ₐ[K] Ks) →* Γ)
    (σ : Ks →ₐ[K] Kvs) : Subgroup (N ⋊[φ] Γ) :=
  (π.comp (Field.galoisMapOfEmbedding (Kv := Kv) σ)).range.comap SemidirectProduct.rightHom

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω] {N : CommAlgCat.{u} E ⥤ GrpCat.{u}}
  [(N ⋙ forget GrpCat).IsCorepresentable]

/-- The coordinates of `g ∈ Ĝ(Ω)`: the `E`-algebra map `E[Ĝ] → Ω` corresponding to `g`.
See more: lafforgue-v-chtoucas, Théorème 12.3, conditions (C'1),(C'2),(C'5), p. 152.
Catalogue: nt-def-global-langlands-parameter. -/
def pointCoord (g : N.obj (.of E Ω)) :
    ringOfFunctions (C := CommAlgCat.{u} E) (N ⋙ forget GrpCat) →ₐ[E] Ω :=
  ((N ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom

variable {Γf : Type*} [Group Γf] (act : Γf →* Aut N)

/-- `σ : Gal(F̄/F) → ᴸG(Ω)` is a global Langlands parameter: (C'1) its values lie in `ᴸG(E')`
for a finite `E'/E` in `Ω`, it is continuous, and it factors through `π₁ : Gal(F̄/F) → π₁(X ∖ N̂)`;
(C'2) every representation of `Ĝ` is semisimple on `σ(ker π)`, which for `E` (hence `Ω`)
of characteristic `0` is reductivity of the Zariski closure; (C'5) `σ` composed with
`ᴸG → Γ = Gal(F̃/F)` is `π`. `E` and the topology of `Ω` are the caller's (in the source
`Ω = Q̄_ℓ`).
See more: lafforgue-v-chtoucas, Théorème 12.3, conditions (C'1),(C'2),(C'5), p. 152.
Catalogue: nt-def-global-langlands-parameter. -/
def IsGlobalLanglandsParameter [CharZero E] [TopologicalSpace Ω] {Γ P : Type*} [Group Γ]
    [TopologicalSpace Γ] [Group P] (π : Γ →* Γf) (π₁ : Γ →* P)
    (σ : Γ →* SemidirectLGroup act (.of E Ω)) : Prop :=
  (∃ E' : IntermediateField E Ω, FiniteDimensional E E' ∧ ∀ γ f, pointCoord (σ γ).left f ∈ E') ∧
  (∀ f, Continuous fun γ => pointCoord (σ γ).left f) ∧ π₁.ker ≤ σ.ker ∧
  (∀ (V : Type u) [AddCommGroup V] [Module E V] [Module.Finite E V]
    (r : AlgebraicGeometry.AffineGroupScheme.Representation N V) (W : Submodule Ω (Ω ⊗[E] V)),
    (∀ γ ∈ π.ker, W.map (Units.val ((r.app (.of E Ω)).hom (σ γ).left)) ≤ W) →
      ∃ W' : Submodule Ω (Ω ⊗[E] V), IsCompl W W' ∧
        ∀ γ ∈ π.ker, W'.map (Units.val ((r.app (.of E Ω)).hom (σ γ).left)) ≤ W') ∧
  SemidirectProduct.rightHom.comp σ = π

/-- Global Langlands parameters: the `Ĝ(Ω)`-conjugacy classes of `σ` with (C'1), (C'2), (C'5).
See more: lafforgue-v-chtoucas, Théorème 12.3, conditions (C'1),(C'2),(C'5), p. 152.
Catalogue: nt-def-global-langlands-parameter. -/
def GlobalLanglandsParameter [CharZero E] [TopologicalSpace Ω] {Γ P : Type*} [Group Γ]
    [TopologicalSpace Γ] [Group P] (π : Γ →* Γf) (π₁ : Γ →* P) : Type _ :=
  Quot fun σ τ : {σ // IsGlobalLanglandsParameter act π π₁ σ} => ∃ n : N.obj (.of E Ω),
    ∀ γ, τ.1 γ = .inl n * σ.1 γ * (.inl n)⁻¹

end LanglandsDual

namespace AlgebraicGeometry.AffineGroupScheme

/-- The pro-constant group scheme `Γ_k = lim_V (Γ/V)_k` of a profinite group `Γ` over `k`: its
`R`-points are the continuous maps `Spec R → Γ` (locally constant when `Γ` is discrete). For
`Γ = Gal(F̄_q/F_q) = Ẑ` (Krull topology) it is the `Ẑ` of `G_mot(F) ×_Ẑ ℤ`; on a connected `R` its
points are `Γ`.
See more: lafforgue-v-chtoucas, Remarque 12.14.
Catalogue: nt-def-motivic-weil-group. -/
def proConstant (k : Type*) [CommRing k] (Γ : Type v) [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] : CommAlgCat.{u} k ⥤ GrpCat.{max u v} where
  obj R := GrpCat.of C(PrimeSpectrum R, Γ)
  map {R S} f := GrpCat.ofHom (ContinuousMap.compMonoidHom'
    ⟨PrimeSpectrum.comap (f.hom : R →+* S), PrimeSpectrum.continuous_comap _⟩)

variable {k : Type*} [CommRing k] {Fq Ω : Type v} [Field Fq] [Fintype Fq] [Field Ω]
  [Algebra Fq Ω] [Algebra.IsAlgebraic Fq Ω]
  {G : CommAlgCat.{u} k ⥤ GrpCat.{max u v}} (ρ : G ⟶ proConstant k (Ω ≃ₐ[Fq] Ω))

/-- `(G ×_Ẑ ℤ)(R)`, for `Ω = F̄_q` and `ρ : G → Ẑ = Gal(F̄_q/F_q)` a map to the pro-constant group
scheme: the `g ∈ G(R)` with `ρ(g) = Fⁿ` for a locally constant `n : Spec R → ℤ` (an `R`-point of
the constant group scheme `ℤ`), `F` the geometric Frobenius.
See more: lafforgue-v-chtoucas, Remarque 12.14.
Catalogue: nt-def-motivic-weil-group. -/
def weilFibreProduct [IsAlgClosed Ω] (R : CommAlgCat.{u} k) : Subgroup (G.obj R) :=
  (LocallyConstant.toContinuousMapMonoidHom.comp (LocallyConstant.mapMonoidHom
    (zpowersHom (Ω ≃ₐ[Fq] Ω) (FiniteField.geomFrobenius Fq Ω)))).range.comap (ρ.app R).hom

/-- The motivic Weil group `GW_mot(F) = G_mot(F) ×_Ẑ ℤ`, `R ↦ (G ×_Ẑ ℤ)(R)`, for `G = G_mot(F)`
the motivic Galois group (of a fibre functor on `Q`-motives over `F`) and `ρ` its map to the
pro-constant `Ẑ = Gal(F̄_q/F_q)`.
See more: lafforgue-v-chtoucas, Remarque 12.14.
Catalogue: nt-def-motivic-weil-group. -/
def motivicWeilGroup [IsAlgClosed Ω] : CommAlgCat.{u} k ⥤ GrpCat.{max u v} where
  obj R := GrpCat.of (weilFibreProduct ρ R)
  map {R S} f := GrpCat.ofHom (((G.map f).hom.comp (weilFibreProduct ρ R).subtype).codRestrict _
    fun x => by
      obtain ⟨n, hn⟩ := x.2
      refine ⟨n.comap ⟨PrimeSpectrum.comap (f.hom : R →+* S), PrimeSpectrum.continuous_comap _⟩,
        ?_⟩
      have h := congrArg (fun φ => φ.hom x.1) (ρ.naturality f)
      simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at h
      simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype]
      rw [h, ← hn]
      rfl)
  map_id R := GrpCat.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (congrArg GrpCat.Hom.hom (G.map_id R)) x.1)
  map_comp f g := GrpCat.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (congrArg GrpCat.Hom.hom (G.map_comp f g)) x.1)

end AlgebraicGeometry.AffineGroupScheme
