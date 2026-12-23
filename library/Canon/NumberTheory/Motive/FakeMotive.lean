import Canon.NumberTheory.Motive.GaloisGerbe
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.WittVector.Isocrystal

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory TensorProduct IsDedekindDomain
open scoped Isocrystal RestrictedProduct

noncomputable section

namespace AlgebraicGroup

variable {F : Type u} [Field F] (V : Type u) [AddCommGroup V] [Module F V]

/-- The action of `GL(V)(A) = (End_F V ⊗_F A)ˣ` on `V(A) = A ⊗_F V`:
`f ⊗ a` acts as `a · (1 ⊗ f)`.
See more: milne-intro-shimura-varieties, p. 138-139, prose.
See more: p. 364, 15.13.
Catalogue: nt-con-q-vector-space-v-attached-to-a-fake-motive. -/
def glAction (A : Type u) [CommRing A] [Algebra F A] :
    (generalLinear (F := F) V).obj (.of F A) →* ((A ⊗[F] V) ≃ₗ[A] (A ⊗[F] V)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[F] V)).toMonoidHom.comp
    (Units.map ((LinearMap.tensorProductEnd F A V).toRingHom.comp
      (Algebra.TensorProduct.comm F (Module.End F V) A).toRingEquiv.toRingHom).toMonoidHom)

variable (F' L' : Type u) [Field F'] [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L']
  [IsScalarTower F F' L']

/-- The split extension `E_V(ℓ) = GL(V)(L') ⋊ Γ'`, `Γ' = Aut_{F'}(L')` acting through `Aut_F(L')`
(`F = ℚ`, `F' = ℚ_ℓ`, `L' = ℚ_ℓᵃ`).
See more: milne-intro-shimura-varieties, p. 138-139, prose.
See more: p. 364, 15.13.
Catalogue: nt-con-q-vector-space-v-attached-to-a-fake-motive. -/
abbrev localSplitGL : Type u :=
  (generalLinear (F := F) V).obj (.of F L') ⋊[(galoisAut L' (generalLinear (F := F) V)).comp
    (AlgEquiv.restrictScalarsHom F)] (L' ≃ₐ[F'] L')

end AlgebraicGroup

namespace FakeMotive

open AlgebraicGroup
variable {F : Type u} [Field F] (V : Type u) [AddCommGroup V] [Module F V]

/-- A section `s : Γ' → E_V(ℓ) = GL(V)(L') ⋊ Γ'` of the projection to `Γ' = Aut_{F'}(L')`: a
homomorphism with `(s τ).right = τ`, i.e. `s τ = (e_τ, τ)` (p. 139).
See more: milne-intro-shimura-varieties, p. 138-139, prose.
Catalogue: nt-con-q-vector-space-v-attached-to-a-fake-motive. -/
abbrev LocalSection (F' L' : Type u) [Field F'] [Field L'] [Algebra F F'] [Algebra F' L']
    [Algebra F L'] [IsScalarTower F F' L'] : Type u :=
  {s : (L' ≃ₐ[F'] L') →* localSplitGL (F := F) V F' L' //
    SemidirectProduct.rightHom.comp s = MonoidHom.id _}

/-- `V_ℓ(ρ) = V(L')^{Γ'}`: for `s = ρ(ℓ) ∘ σ_ℓ`, `s τ = (e_τ, τ)`, the `F'`-space of `v ∈ L' ⊗_F V`
with `e_τ (τ v) = v` for every `τ ∈ Γ' = Aut_{F'}(L')`. The input is a `LocalSection`: the section
condition `(s τ).right = τ` is part of its type (Milne, p. 139),
so the `e_τ` satisfy `e_σ ∘ σ e_τ = e_στ`.
See more: milne-intro-shimura-varieties, p. 138-139, prose.
See more: p. 364, 15.13.
Catalogue: nt-con-q-vector-space-v-attached-to-a-fake-motive. -/
def ladicSpace (F' L' : Type u) [Field F'] [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L']
    [IsScalarTower F F' L'] (s : LocalSection (F := F) V F' L') :
    Submodule F' (L' ⊗[F] V) :=
  ⨅ τ : L' ≃ₐ[F'] L', LinearMap.eqLocus
    (((glAction V L' (s.1 τ).left).toLinearMap.restrictScalars F').comp
      (AlgebraTensorModule.rTensor F V τ.toLinearMap)) LinearMap.id

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p] [Algebra F K(p, k)]

/-- `σ ⊗ 1` on `K₀ ⊗_F V`, `K₀ = K(p, k)`, for `σ` fixing `F` (automatic for `F = ℚ`).
See more: milne-intro-shimura-varieties, p. 139, prose.
See more: p. 365, 15.14.
Catalogue: nt-con-isocrystal-d-attached-to-a-fake-motive. -/
def frobeniusTensor (hσ : ∀ c : F, WittVector.FractionRing.frobenius p k (algebraMap F K(p, k) c) =
    algebraMap F K(p, k) c) : (K(p, k) ⊗[F] V) ≃ᶠˡ[p, k] (K(p, k) ⊗[F] V) :=
  let σ : K(p, k) ≃ₐ[F] K(p, k) := { WittVector.FractionRing.frobenius p k with commutes' := hσ }
  let e := TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl F V)
  { toFun := e
    map_add' := map_add e
    map_smul' := fun c x => by
      induction x using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul a v =>
        exact congrArg (· ⊗ₜ[F] _) (map_mul (WittVector.FractionRing.frobenius p k) c a)
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }

/-- The isocrystal `D(ρ) = (K₀ ⊗_F V, b ∘ (σ ⊗ 1))`, `(b, σ) ∈ GL(V)(K₀) ⋊ Γ` the image under `ρ`
of the Frobenius lift of the Dieudonné extension (as in Example 15.11).
See more: milne-intro-shimura-varieties, p. 139, prose.
See more: p. 365, 15.14.
Catalogue: nt-con-isocrystal-d-attached-to-a-fake-motive. -/
@[instance_reducible] def isocrystal (hσ : ∀ c : F, WittVector.FractionRing.frobenius p k
    (algebraMap F K(p, k) c) = algebraMap F K(p, k) c)
    (b : (generalLinear (F := F) V).obj (.of F K(p, k))) :
    WittVector.Isocrystal p k (K(p, k) ⊗[F] V) where
  frob := (frobeniusTensor V p k hσ).trans (glAction V K(p, k) b)

omit [IsDomain k] in
/-- `σ ⊗ 1` on a pure tensor: `c ⊗ v ↦ σ(c) ⊗ v`.
See more: milne-intro-shimura-varieties, p. 139, prose.
See more: p. 365, 15.14.
Catalogue: nt-con-isocrystal-d-attached-to-a-fake-motive. -/
@[simp] lemma frobeniusTensor_tmul (hσ : ∀ c : F, WittVector.FractionRing.frobenius p k
    (algebraMap F K(p, k) c) = algebraMap F K(p, k) c) (c : K(p, k)) (v : V) :
    frobeniusTensor V p k hσ (c ⊗ₜ v) = WittVector.FractionRing.frobenius p k c ⊗ₜ v := rfl

end FakeMotive

/-- The prime-to-`p` finite adèles `𝔸_f^p = ∏'_{v ≠ p} (K_v, 𝒪_v)`.
See more: milne-intro-shimura-varieties, p. 139, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered
  (p. 365, in the construction of V(ρ)).
Catalogue: nt-con-prime-to-p-adelic-module-v-f-p-of-a-fake-motive. -/
abbrev IsDedekindDomain.PrimeToFiniteAdeleRing (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (p : HeightOneSpectrum R) : Type _ :=
  Πʳ v : {v : HeightOneSpectrum R // v ≠ p}, [v.1.adicCompletion K, v.1.adicCompletionIntegers K]

/-- The prime-to-`p` integral adèles `Ẑ^p = ∏_{v ≠ p} 𝒪_v ⊆ 𝔸_f^p`.
See more: milne-intro-shimura-varieties, Aside 15.16.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
def IsDedekindDomain.PrimeToFiniteAdeleRing.integralSubring (R K : Type*) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (p : HeightOneSpectrum R) :
    Subring (PrimeToFiniteAdeleRing R K p) where
  carrier := {x | ∀ v, x v ∈ v.1.adicCompletionIntegers K}
  mul_mem' hx hy v := mul_mem (hx v) (hy v)
  one_mem' _ := one_mem _
  add_mem' hx hy v := add_mem (hx v) (hy v)
  zero_mem' _ := zero_mem _
  neg_mem' hx v := neg_mem (hx v)

namespace FakeMotive

/-- `V_f^p(ρ)`: a free `𝔸_f^p`-module `M` of finite rank with `M ⊗_{𝔸_f^p} ℚ_ℓ ≅ W_ℓ = V_ℓ(ρ)`
for every prime `ℓ ≠ p`.
See more: milne-intro-shimura-varieties, p. 139, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered
  (p. 365, in the construction of V(ρ)).
Catalogue: nt-con-prime-to-p-adelic-module-v-f-p-of-a-fake-motive. -/
structure PrimeToAdelicModule (p : HeightOneSpectrum ℤ) (M : Type*) [AddCommGroup M]
    [Module (PrimeToFiniteAdeleRing ℤ ℚ p) M] (W : {v : HeightOneSpectrum ℤ // v ≠ p} → Type*)
    [∀ v, AddCommGroup (W v)] [∀ v, Module (v.1.adicCompletion ℚ) (W v)] where
  free : Module.Free (PrimeToFiniteAdeleRing ℤ ℚ p) M
  finite : Module.Finite (PrimeToFiniteAdeleRing ℤ ℚ p) M
  /-- `M ⊗_{𝔸_f^p} ℚ_ℓ ≅ W_ℓ`, along the projection `𝔸_f^p → ℚ_ℓ`. -/
  baseChange : ∀ v, letI := (RestrictedProduct.evalRingHom _ v :
    PrimeToFiniteAdeleRing ℤ ℚ p →+* v.1.adicCompletion ℚ).toAlgebra
    (v.1.adicCompletion ℚ) ⊗[PrimeToFiniteAdeleRing ℤ ℚ p] M ≃ₗ[v.1.adicCompletion ℚ] W v

/-- An integral structure on the realisations of a fake abelian variety, with `P = (p)`: a
`Ẑ^p`-lattice `Λ ⊆ V_f^p(ρ)` (finitely generated, spanning `V_f^p(ρ)` over `𝔸_f^p`), whose images
`Λ_ℓ ⊆ W_ℓ = V_ℓ(ρ)` are the `ℤ_ℓ`-lattices (`ℤ_ℓ^n` at almost all `ℓ ≠ p`), and a Dieudonné
lattice `M ⊆ D = D(ρ)`: a `W(k)`-lattice with `F M ⊆ M` and `V M = p F⁻¹ M ⊆ M`.
See more: milne-intro-shimura-varieties, Aside 15.16.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
structure IntegralStructure (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k]
    [CharP k p] [PerfectRing k p] (P : HeightOneSpectrum ℤ) (M : Type*) [AddCommGroup M]
    [Module (PrimeToFiniteAdeleRing ℤ ℚ P) M] (W : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*)
    [∀ v, AddCommGroup (W v)] [∀ v, Module (v.1.adicCompletion ℚ) (W v)]
    (A : PrimeToAdelicModule P M W) (D : Type*) [AddCommGroup D]
    [WittVector.Isocrystal p k D] where
  /-- The Tate index is the Witt prime: `P = (p)`. -/
  asIdeal_eq : P.asIdeal = Ideal.span {(p : ℤ)}
  /-- The `Ẑ^p`-lattice `Λ ⊆ V_f^p`. -/
  tate : Submodule (PrimeToFiniteAdeleRing.integralSubring ℤ ℚ P).toSubsemiring M
  fg_tate : tate.FG
  span_tate : Submodule.span (PrimeToFiniteAdeleRing ℤ ℚ P) (tate : Set M) = ⊤
  /-- The Dieudonné lattice `M ⊆ D`, a `W(k)`-submodule (`W(k)` as its image in `K₀`). -/
  dieudonne : Submodule (algebraMap (WittVector p k) K(p, k)).range.toSubsemiring D
  fg_dieudonne : dieudonne.FG
  span_dieudonne : Submodule.span K(p, k) (dieudonne : Set D) = ⊤
  frobenius_mem : ∀ x ∈ dieudonne, Φ(p, k) x ∈ dieudonne
  p_smul_symm_mem : ∀ x ∈ dieudonne, (p : K(p, k)) • (Φ(p, k)).symm x ∈ dieudonne

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p] {P : HeightOneSpectrum ℤ} {M M' : Type*} [AddCommGroup M]
  [Module (PrimeToFiniteAdeleRing ℤ ℚ P) M] [AddCommGroup M']
  [Module (PrimeToFiniteAdeleRing ℤ ℚ P) M'] {W W' : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*}
  [∀ v, AddCommGroup (W v)] [∀ v, Module (v.1.adicCompletion ℚ) (W v)] [∀ v, AddCommGroup (W' v)]
  [∀ v, Module (v.1.adicCompletion ℚ) (W' v)] {A : PrimeToAdelicModule P M W}
  {A' : PrimeToAdelicModule P M' W'} {D D' : Type*} [AddCommGroup D]
  [WittVector.Isocrystal p k D] [AddCommGroup D'] [WittVector.Isocrystal p k D']

/-- The `ℤ_ℓ`-lattice `Λ_ℓ ⊆ W_ℓ`: the `ℤ_ℓ`-span of the image of `Λ` under
`M → ℚ_ℓ ⊗_{𝔸_f^p} M ≅ W_ℓ`.
See more: milne-intro-shimura-varieties, Aside 15.16.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
def IntegralStructure.tateLattice (S : IntegralStructure p k P M W A D) (v) :
    Submodule (v.1.adicCompletionIntegers ℚ).toSubring.toSubsemiring (W v) :=
  letI := (RestrictedProduct.evalRingHom _ v :
    PrimeToFiniteAdeleRing ℤ ℚ P →+* v.1.adicCompletion ℚ).toAlgebra
  Submodule.span _
    ((fun x : M => A.baseChange v ((1 : v.1.adicCompletion ℚ) ⊗ₜ x)) '' (S.tate : Set M))

end FakeMotive

namespace ComplementaryLemmas.FakeMotive

open AlgebraicGroup

section Morphisms

variable {F L : Type u} [Field F] [Field L] [Algebra F L] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}
  {E : GaloisGroupExtension L G} {V V' : Type u} [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V']

/-- The action of `e ∈ E` on `V(L) = L ⊗_F V` through a representation `ρ : E → E_V`: if
`ρ(e) = (g, σ)`, then `e · v = g (σ v)`.
See more: milne-intro-shimura-varieties, p. 135, prose.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
def act (ρ : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension) (e : E.E) :
    L ⊗[F] V →ₗ[F] L ⊗[F] V :=
  ((glAction V L (ρ.toMonoidHom e).left).toLinearMap.restrictScalars F) ∘ₗ
    (ρ.toMonoidHom e).right.toLinearMap.rTensor V

/-- The `F`-space of morphisms `ρ → ρ'` of representations of `E` (for `E = P`, of fake motives):
the `L`-linear maps `V(L) → V'(L)` that commute with the actions of `E`.
See more: milne-intro-shimura-varieties, p. 135 and p. 138, prose.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
def morphisms (ρ : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension)
    (ρ' : E.Hom (AffineExtension.splitGL L V').toGaloisGroupExtension) :
    Submodule F (L ⊗[F] V →ₗ[L] L ⊗[F] V') where
  carrier := {f | ∀ e x, f (act ρ e x) = act ρ' e (f x)}
  add_mem' hf hg e x := by simp only [LinearMap.add_apply, hf e x, hg e x, map_add]
  zero_mem' e x := by simp only [LinearMap.zero_apply, map_zero]
  smul_mem' c f hf e x := by simp only [LinearMap.smul_apply, hf e x, map_smul]

/-- `E` acts on `V(L)` by semilinear maps.
See more: milne-intro-shimura-varieties, p. 135, prose.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
theorem act_smul (ρ : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension) (e : E.E) (c : L)
    (x : L ⊗[F] V) : act ρ e (c • x) = E.seq.rightHom e c • act ρ e x := by
  have h : (ρ.toMonoidHom e).right = E.seq.rightHom e := ρ.comm_rightHom e
  have h1 : (ρ.toMonoidHom e).right.toLinearMap.rTensor V (c • x) =
      E.seq.rightHom e c • (ρ.toMonoidHom e).right.toLinearMap.rTensor V x := by
    rw [h]
    induction x with
    | zero => simp only [smul_zero, map_zero]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul b v => exact congrArg (· ⊗ₜ[F] v) (map_mul (E.seq.rightHom e) c b)
  exact (congrArg (glAction V L (ρ.toMonoidHom e).left) h1).trans (map_smul _ _ _)

/-- The action on `V(Ω) = Ω ⊗_L V(L)`, through a representation `ρ` of `E`, of an automorphism `τ`
of an extension `Ω` of `L` and an `e ∈ E` over its restriction to `L`: `ω ⊗ x ↦ τ(ω) ⊗ e · x`.
See more: milne-intro-shimura-varieties, p. 139, prose.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
def actExt {Ω : Type*} [Field Ω] [Algebra L Ω]
    (ρ : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension) (τ : Ω ≃+* Ω) (e : E.E)
    (h : ∀ c, τ (algebraMap L Ω c) = algebraMap L Ω (E.seq.rightHom e c)) :
    Ω ⊗[L] (L ⊗[F] V) →+ Ω ⊗[L] (L ⊗[F] V) :=
  liftAddHom
    { toFun ω := (TensorProduct.mk L Ω (L ⊗[F] V) (τ ω)).toAddMonoidHom.comp
        (act ρ e).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' ω ω' := by ext; simp }
    fun c ω x => by
      change τ (c • ω) ⊗ₜ[L] act ρ e x = τ ω ⊗ₜ[L] act ρ e (c • x)
      rw [act_smul, Algebra.smul_def, map_mul, h, ← Algebra.smul_def, smul_tmul]

end Morphisms

section Realisations

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
  {P : HeightOneSpectrum ℤ} {L : Type} [Field L] [Algebra ℚ L] {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
  (E : GaloisGroupExtension L G) (Ωl : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*)
  [∀ v, Field (Ωl v)] [∀ v, Algebra L (Ωl v)] [∀ v, Algebra (v.1.adicCompletion ℚ) (Ωl v)]
  (Ω : Type*) [Field Ω] [Algebra L Ω] [Algebra K(p, k) Ω]

/-- The homomorphisms `σ_ℓ` and `D → P(p)` with which the realisations of fake motives are made:
for every automorphism `τ` of `Ω_ℓ ⊇ L` over `ℚ_ℓ`, and for every automorphism `τ` of `Ω ⊇ L` that
is the Frobenius on `K₀`, an element of `E` over the restriction of `τ` to `L`. In the source
`L = ℚᵃ`, and the values lie in the local forms of `E = P`, in which the kernel is larger.
See more: milne-intro-shimura-varieties, Propositions 15.13 and 15.14.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
structure LocalSections where
  /-- `σ_ℓ`. -/
  ladic (v) : (Ωl v ≃ₐ[v.1.adicCompletion ℚ] Ωl v) →* E.E
  /-- `σ_ℓ(τ)` lies over the restriction of `τ`. -/
  ladic_comm (v τ c) : τ (algebraMap L (Ωl v) c) =
    algebraMap L (Ωl v) (E.seq.rightHom (ladic v τ) c)
  /-- The element over a lift of the Frobenius. -/
  crystalline (τ : {τ : Ω ≃+* Ω // ∀ c, τ (algebraMap K(p, k) Ω c) =
    algebraMap K(p, k) Ω (WittVector.FractionRing.frobenius p k c)}) : E.E
  /-- It lies over the restriction of this lift. -/
  crystalline_comm (τ c) : τ.1 (algebraMap L Ω c) =
    algebraMap L Ω (E.seq.rightHom (crystalline τ) c)

variable {p k E Ωl Ω} {V : Type} [AddCommGroup V] [Module ℚ V]

/-- The realisations `V_ℓ(ρ) = W_ℓ` and `D(ρ) = D` of a fake motive `ρ`: the `ℚ_ℓ`-form `W_ℓ` of
`V(Ω_ℓ)` that the `τ` over `ℚ_ℓ` fix, and the `K₀`-form `D` of `V(Ω)` on which the lifts of the
Frobenius act as `F`; they act through `ρ` and the sections `s`.
See more: milne-intro-shimura-varieties, p. 139, prose.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
structure Comparison (s : LocalSections p k E Ωl Ω)
    (ρ : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension)
    (W : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*) [∀ v, AddCommGroup (W v)]
    [∀ v, Module (v.1.adicCompletion ℚ) (W v)] (D : Type*) [AddCommGroup D]
    [WittVector.Isocrystal p k D] where
  /-- `V_ℓ(ρ) ⊆ V(Ω_ℓ)`. -/
  ladic (v) : W v →ₗ[v.1.adicCompletion ℚ] Ωl v ⊗[L] (L ⊗[ℚ] V)
  /-- `Ω_ℓ ⊗ V_ℓ(ρ) = V(Ω_ℓ)`. -/
  isBaseChange_ladic (v) : IsBaseChange (Ωl v) (ladic v)
  /-- The automorphisms of `Ω_ℓ` over `ℚ_ℓ` fix `V_ℓ(ρ)`. -/
  act_ladic (v τ x) :
    actExt ρ τ.toRingEquiv (s.ladic v τ) (s.ladic_comm v τ) (ladic v x) = ladic v x
  /-- `D(ρ) ⊆ V(Ω)`. -/
  crystalline : D →ₗ[K(p, k)] Ω ⊗[L] (L ⊗[ℚ] V)
  /-- `Ω ⊗ D(ρ) = V(Ω)`. -/
  isBaseChange_crystalline : IsBaseChange Ω crystalline
  /-- The lifts of the Frobenius act on `D(ρ)` as `F`. -/
  act_crystalline (τ x) : actExt ρ τ.1 (s.crystalline τ) (s.crystalline_comm τ) (crystalline x) =
    crystalline (Φ(p, k) x)

end Realisations

end ComplementaryLemmas.FakeMotive

namespace FakeMotive

open ComplementaryLemmas.FakeMotive

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p] {P : HeightOneSpectrum ℤ} {M M' : Type*} [AddCommGroup M]
  [Module (PrimeToFiniteAdeleRing ℤ ℚ P) M] [AddCommGroup M']
  [Module (PrimeToFiniteAdeleRing ℤ ℚ P) M'] {W W' : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*}
  [∀ v, AddCommGroup (W v)] [∀ v, Module (v.1.adicCompletion ℚ) (W v)] [∀ v, AddCommGroup (W' v)]
  [∀ v, Module (v.1.adicCompletion ℚ) (W' v)] {A : PrimeToAdelicModule P M W}
  {A' : PrimeToAdelicModule P M' W'} {D D' : Type*} [AddCommGroup D]
  [WittVector.Isocrystal p k D] [AddCommGroup D'] [WittVector.Isocrystal p k D']
  {L : Type} [Field L] [Algebra ℚ L] {Ωl : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*}
  [∀ v, Field (Ωl v)] [∀ v, Algebra L (Ωl v)] [∀ v, Algebra (v.1.adicCompletion ℚ) (Ωl v)]
  {Ω : Type*} [Field Ω] [Algebra L Ω] [Algebra K(p, k) Ω] {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
  {E : GaloisGroupExtension L G} {V V' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V']
  [Module ℚ V']

/-- The `ℤ`-module of morphisms `(ρ, Λ, M) → (ρ', Λ', M')` of the integral category: the morphisms
`f : ρ → ρ'` of fake motives whose realisations `V_ℓ(f)`, `ℓ ≠ p`, and `D(f)` carry the lattices
`Λ_ℓ` into `Λ'_ℓ` and `M` into `M'`.
See more: milne-intro-shimura-varieties, Aside 15.16.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
def IntegralStructure.hom (S : IntegralStructure p k P M W A D)
    (S' : IntegralStructure p k P M' W' A' D')
    {ρ : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension}
    {ρ' : E.Hom (AffineExtension.splitGL L V').toGaloisGroupExtension}
    {s : LocalSections p k E Ωl Ω} (c : Comparison s ρ W D) (c' : Comparison s ρ' W' D') :
    AddSubgroup (L ⊗[ℚ] V →ₗ[L] L ⊗[ℚ] V') where
  carrier := {f | f ∈ morphisms ρ ρ' ∧
    (∀ v, ∀ x ∈ S.tateLattice v, ∃ y ∈ S'.tateLattice v,
      c'.ladic v y = f.baseChange (Ωl v) (c.ladic v x)) ∧
    ∀ x ∈ S.dieudonne, ∃ y ∈ S'.dieudonne, c'.crystalline y = f.baseChange Ω (c.crystalline x)}
  add_mem' := by
    rintro f g ⟨hf, h1, h2⟩ ⟨hg, h3, h4⟩
    refine ⟨add_mem hf hg, fun v x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨y, hy, e⟩, z, hz, e'⟩ := And.intro (h1 v x hx) (h3 v x hx)
      exact ⟨y + z, add_mem hy hz, by
        rw [map_add, e, e', LinearMap.baseChange_add, LinearMap.add_apply]⟩
    · obtain ⟨⟨y, hy, e⟩, z, hz, e'⟩ := And.intro (h2 x hx) (h4 x hx)
      exact ⟨y + z, add_mem hy hz, by
        rw [map_add, e, e', LinearMap.baseChange_add, LinearMap.add_apply]⟩
  zero_mem' := ⟨zero_mem _,
    fun v x _ => ⟨0, zero_mem _, by rw [map_zero, LinearMap.baseChange_zero, LinearMap.zero_apply]⟩,
    fun x _ => ⟨0, zero_mem _, by rw [map_zero, LinearMap.baseChange_zero, LinearMap.zero_apply]⟩⟩
  neg_mem' := by
    rintro f ⟨hf, h1, h2⟩
    refine ⟨neg_one_smul ℚ f ▸ (morphisms ρ ρ').smul_mem (-1) hf, fun v x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, e⟩ := h1 v x hx
      refine ⟨-y, ?_, by rw [map_neg, e, LinearMap.baseChange_neg, LinearMap.neg_apply]⟩
      simpa only [Subsemiring.smul_def, neg_smul, one_smul] using (S'.tateLattice v).smul_mem
        ⟨-1, (v.1.adicCompletionIntegers ℚ).toSubring.neg_mem (one_mem _)⟩ hy
    · obtain ⟨y, hy, e⟩ := h2 x hx
      refine ⟨-y, ?_, by rw [map_neg, e, LinearMap.baseChange_neg, LinearMap.neg_apply]⟩
      simpa only [Subsemiring.smul_def, neg_smul, one_smul] using S'.dieudonne.smul_mem
        ⟨-1, (algebraMap (WittVector p k) K(p, k)).range.neg_mem (one_mem _)⟩ hy

end FakeMotive

namespace GaloisGroupExtension.Hom

variable {F L : Type u} [Field F] [Field L] [Algebra F L] {G₁ G₂ G₃ : CommAlgCat.{u} F ⥤ GrpCat.{u}}
  {E₁ : GaloisGroupExtension L G₁} {E₂ : GaloisGroupExtension L G₂} {E₃ : GaloisGroupExtension L G₃}

/-- The composite `ψ ∘ φ : E₁ → E₃` of homomorphisms of extensions (for `ρ_V ∘ ρ_{μ_Φ}`).
See more: milne-intro-shimura-varieties, p. 140, prose.
Catalogue: nt-con-the-fake-abelian-variety-attached-to-an-abelian-variety-of-c. -/
def comp (ψ : E₂.Hom E₃) (φ : E₁.Hom E₂) : E₁.Hom E₃ where
  toMonoidHom := ψ.toMonoidHom.comp φ.toMonoidHom
  kerHom R _ _ _ _ := (ψ.kerHom R).comp (φ.kerHom R)
  kerHom_natural R S _ _ _ _ _ _ _ _ f g := by
    simp only [MonoidHom.comp_apply, φ.kerHom_natural R S f, ψ.kerHom_natural R S f]
  comm_inl g := by simp only [MonoidHom.comp_apply, φ.comm_inl, ψ.comm_inl]
  comm_rightHom e := by simp only [MonoidHom.comp_apply, φ.comm_rightHom, ψ.comm_rightHom]

end GaloisGroupExtension.Hom

namespace FakeMotive

variable {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L]

/-- The homomorphism `E_G → E_H`, `(g, σ) ↦ (r(g), σ)`, of split extensions induced by `r : G → H`.
See more: milne-intro-shimura-varieties, p. 140, prose.
Catalogue: nt-con-the-fake-abelian-variety-attached-to-an-abelian-variety-of-c. -/
def splitMap {G H : CommAlgCat.{u} F ⥤ GrpCat.{u}} (r : G ⟶ H) :
    (AffineExtension.split L G).Hom (AffineExtension.split L H) where
  toMonoidHom := SemidirectProduct.map (r.app (.of F L)).hom (MonoidHom.id _) fun σ => by
    ext x
    change (r.app _).hom ((G.map (CommAlgCat.ofHom σ.toAlgHom)).hom x) =
      (H.map (CommAlgCat.ofHom σ.toAlgHom)).hom ((r.app _).hom x)
    simpa only [GrpCat.hom_comp, MonoidHom.comp_apply] using
      congrArg (fun f => f.hom x) (r.naturality (CommAlgCat.ofHom σ.toAlgHom))
  kerHom R _ _ _ _ := (r.app (.of F R)).hom
  kerHom_natural R S _ _ _ _ _ _ _ _ f g := by
    simpa only [GrpCat.hom_comp, MonoidHom.comp_apply] using
      congrArg (fun h => h.hom g) (r.naturality (CommAlgCat.ofHom (f.restrictScalars F)))
  comm_inl g := SemidirectProduct.map_inl _ _ _ g
  comm_rightHom _ := rfl

variable (E : Type u) [Field E] [Algebra F E] (V : Type u) [AddCommGroup V] [Module F V]
  [Module E V] [IsScalarTower F E V]

/-- The representation `ρ_V : T → GL(V)` of `T = (𝔾_m)_{E/F}` on an `E`-space `V` (for a CM abelian
variety `A`, `V = H₁(A, ℚ)`): `(E ⊗_F A)ˣ → (End_F V ⊗_F A)ˣ` induced by `E → End_F V`.
See more: milne-intro-shimura-varieties, p. 140, prose.
Catalogue: nt-con-the-fake-abelian-variety-attached-to-an-abelian-variety-of-c. -/
def weilRestrictionGmRep : AlgebraicTorus.weilRestrictionGm E ⋙ forget₂ CommGrpCat GrpCat ⟶
    AlgebraicGroup.generalLinear (F := F) V where
  app A := GrpCat.ofHom (Units.map
    (Algebra.TensorProduct.map (Algebra.lsmul F F V) (AlgHom.id F A)).toMonoidHom)
  naturality A B f := by
    ext x
    apply Units.ext
    change (Algebra.TensorProduct.map (Algebra.lsmul F F V) (AlgHom.id F B)).comp
      (Algebra.TensorProduct.map (AlgHom.id F E) f.hom) x.val =
      (Algebra.TensorProduct.map (AlgHom.id F (Module.End F V)) f.hom).comp
        (Algebra.TensorProduct.map (Algebra.lsmul F F V) (AlgHom.id F A)) x.val
    simp only [← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp]

/-- The fake abelian variety `ρ_V ∘ φ : P → E_T → E_V` of a CM abelian variety of type `(E, Φ)`,
`φ = ρ_{μ_Φ} : P → E_T` the homomorphism of Proposition 15.15 and `V = H₁(A, ℚ)`.
See more: milne-intro-shimura-varieties, p. 140, prose.
Catalogue: nt-con-the-fake-abelian-variety-attached-to-an-abelian-variety-of-c. -/
def ofCM {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {P : GaloisGroupExtension L G}
    (φ : P.Hom (AffineExtension.split L
      (AlgebraicTorus.weilRestrictionGm E ⋙ forget₂ CommGrpCat GrpCat)).toGaloisGroupExtension) :
    P.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension :=
  (splitMap L (weilRestrictionGmRep E V)).comp φ

end FakeMotive
