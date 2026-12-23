import Canon.NumberTheory.PAdicHodge.Kisin.OpenDisc
import Canon.NumberTheory.PAdicHodge.PhiNModule
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section

open TensorProduct CategoryTheory

universe u

namespace PowerSeries.openUnitDiscAlgebra

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀] (σ : K₀ →+* K₀)
  (hσ : ∀ a, ‖σ a‖ = ‖a‖) (p : ℕ) [Fact p.Prime] (E : Polynomial K₀)

local notation "𝒪" => openUnitDiscAlgebra K₀

/-- The element `E(u)/E(0) ∈ 𝒪`, the polynomial `E(0)⁻¹ E` evaluated at the coordinate `u`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.1.1)–(10.1.2), p. 156.
Catalogue: nt-con-the-element-a-replacement-for-the-p-adic-logarithm. -/
def eisensteinRatio : 𝒪 := Polynomial.aeval (coordinate K₀) (Polynomial.C (E.coeff 0)⁻¹ * E)

/-- Kisin's `λ = ∏_{n ≥ 0} φ_𝒪^n(E(u)/E(0))` as a power series. Its `m`-th coefficient is that of
the partial product over `n ≤ m`, which is the `u`-adic limit of the product.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.1.1)–(10.1.2), p. 156.
Catalogue: nt-con-the-element-a-replacement-for-the-p-adic-logarithm. -/
def lambdaSeries : K₀⟦X⟧ :=
  mk fun m => coeff m ((∏ n ∈ Finset.range (m + 1),
    (frobenius σ hσ p ^ n) (eisensteinRatio E) : 𝒪) : K₀⟦X⟧)

/-- The differential operator `N_∇ = -λ u d/du`, a `K₀`-derivation of `K₀[[u]]`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.1.1.
Catalogue: nt-def-the-differential-operator-n-on-o. -/
def monodromyDerivation : Derivation K₀ K₀⟦X⟧ K₀⟦X⟧ :=
  -(lambdaSeries σ hσ p E * X) • derivative K₀

/-- An object of `Mod^φ_{/𝒪}`. It is a finite free `𝒪`-module `M` with an injective
`φ_𝒪`-semilinear `φ_M` such that `E^h M ⊆ 𝒪 · φ_M(M)` for some `h ≥ 0`. This says the cokernel of
`1 ⊗ φ_M : φ_𝒪^* M → M` is killed by `E^h`, i.e. `M` has finite `E`-height.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.1.3.
Catalogue: nt-def-phi-module-of-finite-e-height. -/
structure PhiModule where
  /-- The underlying module `M`. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module 𝒪 carrier]
  [moduleK₀ : Module K₀ carrier]
  [isScalarTower : IsScalarTower K₀ 𝒪 carrier]
  [free : Module.Free 𝒪 carrier]
  [finite : Module.Finite 𝒪 carrier]
  /-- The Frobenius `φ_M`. -/
  phi : carrier →ₛₗ[frobenius σ hσ p] carrier
  phi_injective : Function.Injective phi
  exists_pow_smul_mem : ∃ h : ℕ, ∀ m,
    Polynomial.aeval (coordinate K₀) E ^ h • m ∈ Submodule.span 𝒪 (Set.range phi)

attribute [instance] PhiModule.addCommGroup PhiModule.module PhiModule.moduleK₀
  PhiModule.isScalarTower PhiModule.free PhiModule.finite

open scoped Classical in
/-- The `E`-height of `M`: the least `h ≥ 0` with `E^h M ⊆ 𝒪 · φ_M(M)`, i.e. the least `h` such
that `E^h` kills the cokernel of `1 ⊗ φ_M : φ_𝒪^* M → M`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.1.3.
Catalogue: nt-def-phi-module-of-finite-e-height. -/
def PhiModule.eHeight (M : PhiModule σ hσ p E) : ℕ :=
  Nat.find M.exists_pow_smul_mem

/-- A morphism of `Mod^φ_{/𝒪}`: an `𝒪`-linear map commuting with `φ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.1.3.
Catalogue: nt-def-phi-module-of-finite-e-height. -/
@[ext] structure PhiModule.Hom (M N : PhiModule σ hσ p E) where
  /-- The underlying `𝒪`-linear map. -/
  toLinearMap : M.carrier →ₗ[𝒪] N.carrier
  map_phi : ∀ m, toLinearMap (M.phi m) = N.phi (toLinearMap m)

/-- The category `Mod^φ_{/𝒪}` of `φ`-modules of finite `E`-height over `𝒪`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.1.3.
Catalogue: nt-def-phi-module-of-finite-e-height. -/
instance : Category (PhiModule σ hσ p E) where
  Hom := PhiModule.Hom σ hσ p E
  id M := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun m => by
    simp only [LinearMap.comp_apply, f.map_phi, g.map_phi]⟩
  id_comp f := PhiModule.Hom.ext (LinearMap.comp_id _)
  comp_id f := PhiModule.Hom.ext (LinearMap.id_comp _)
  assoc f g h := PhiModule.Hom.ext (LinearMap.comp_assoc _ _ _)

/-- An object of `Mod^{φ,N_∇}_{/𝒪}`: `(M, φ_M)` in `Mod^φ_{/𝒪}` with a `K₀`-linear `N_{∇M}` such
that (a) `N(fm) = N_∇(f) m + f N(m)`, and (b) `N ∘ φ_M = p (E(u)/E(0)) φ_M ∘ N`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.1.4.
Catalogue: nt-def-the-category-mod-n-o-of-n-modules-over-o. -/
structure PhiNablaModule where
  /-- The underlying object of `Mod^φ_{/𝒪}`. -/
  toPhiModule : PhiModule σ hσ p E
  /-- The monodromy operator `N_{∇M}`. -/
  monodromy : toPhiModule.carrier →ₗ[K₀] toPhiModule.carrier
  monodromy_smul : ∀ f g : 𝒪, (g : K₀⟦X⟧) = monodromyDerivation σ hσ p E f →
    ∀ m, monodromy (f • m) = g • m + f • monodromy m
  monodromy_phi : ∀ m, monodromy (toPhiModule.phi m) =
    ((p : 𝒪) * eisensteinRatio E) • toPhiModule.phi (monodromy m)

/-- A morphism of `Mod^{φ,N_∇}_{/𝒪}`: a morphism of `Mod^φ_{/𝒪}` commuting with `N_∇`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.1.4.
Catalogue: nt-def-the-category-mod-n-o-of-n-modules-over-o. -/
@[ext] structure PhiNablaModule.Hom (M N : PhiNablaModule σ hσ p E) where
  /-- The underlying morphism of `φ`-modules. -/
  hom : M.toPhiModule ⟶ N.toPhiModule
  map_monodromy : ∀ m, hom.toLinearMap (M.monodromy m) = N.monodromy (hom.toLinearMap m)

/-- The category `Mod^{φ,N_∇}_{/𝒪}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.1.4.
Catalogue: nt-def-the-category-mod-n-o-of-n-modules-over-o. -/
instance : Category (PhiNablaModule σ hσ p E) where
  Hom := PhiNablaModule.Hom σ hσ p E
  id M := ⟨𝟙 _, fun _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun m => by
    change g.hom.toLinearMap (f.hom.toLinearMap _) = _
    rw [f.map_monodromy, g.map_monodromy]; rfl⟩
  id_comp f := PhiNablaModule.Hom.ext (Category.id_comp _)
  comp_id f := PhiNablaModule.Hom.ext (Category.comp_id _)
  assoc f g h := PhiNablaModule.Hom.ext (Category.assoc _ _ _)

/-- The fibre `D(M) = M/uM` of `M` at the origin of `Δ`, a `K₀`-vector space.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.2, p. 162.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
abbrev fiber (M : PhiModule σ hσ p E) : Type u :=
  M.carrier ⧸ (Ideal.span {coordinate K₀} • ⊤ : Submodule 𝒪 M.carrier).restrictScalars K₀

/-- The Frobenius `φ_M mod u` on `D(M)`, which is `σ`-semilinear.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.2, p. 162.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
def fiberPhi (M : PhiModule σ hσ p E) : fiber σ hσ p E M →ₛₗ[σ] fiber σ hσ p E M :=
  have hC (a : K₀) : frobenius σ hσ p (algebraMap K₀ 𝒪 a) = algebraMap K₀ 𝒪 (σ a) :=
    Subtype.ext (by
      change expand p (Fact.out : p.Prime).ne_zero (map σ (algebraMap K₀ K₀⟦X⟧ a)) =
        algebraMap K₀ K₀⟦X⟧ (σ a)
      simp only [algebraMap_eq, map_C, expand_C])
  have hu : frobenius σ hσ p (coordinate K₀) = coordinate K₀ ^ p :=
    Subtype.ext (by
      change expand p (Fact.out : p.Prime).ne_zero (map σ (X : K₀⟦X⟧)) = X ^ p
      simp only [map_X, expand_X])
  Submodule.mapQ _ _ ⟨⟨M.phi, map_add M.phi⟩, fun a m => by
      change M.phi (a • m) = σ a • M.phi m
      rw [← algebraMap_smul 𝒪 a m, map_smulₛₗ, hC, algebraMap_smul]⟩ fun m hm => by
    rw [Submodule.restrictScalars_mem] at hm
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
    refine Submodule.smul_induction_on (p := fun x => M.phi x ∈
      (Ideal.span {coordinate K₀} • ⊤ : Submodule 𝒪 M.carrier)) hm (fun r hr n _ => ?_)
      fun x y hx hy => by simpa only [map_add] using add_mem hx hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [map_smulₛₗ]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [map_mul, hu]
    exact Ideal.mul_mem_left _ _
      (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ (Fact.out : p.Prime).pos)

/-- The functor `D` on morphisms: a morphism `f : M → N` of `Mod^φ_{/𝒪}` specialised at `u = 0`,
`f mod u : D(M) → D(N)`. It commutes with `φ mod u`, and for a morphism of `Mod^{φ,N_∇}_{/𝒪}`
with `N mod u`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.2, p. 162.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
def fiberMap {M N : PhiModule σ hσ p E} (f : M ⟶ N) :
    fiber σ hσ p E M →ₗ[K₀] fiber σ hσ p E N :=
  Submodule.mapQ _ _ (f.toLinearMap.restrictScalars K₀) fun _ hm =>
    Submodule.smul_top_le_comap_smul_top _ f.toLinearMap hm

/-- The functor `D` on morphisms of `Mod^{φ,N_∇}_{/𝒪}`: `f mod u : D(M) → D(N)`, the
specialisation at `u = 0` of the underlying morphism of `Mod^φ_{/𝒪}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.2, p. 162.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
def fiberNablaMap {M N : PhiNablaModule σ hσ p E} (f : M ⟶ N) :
    fiber σ hσ p E M.toPhiModule →ₗ[K₀] fiber σ hσ p E N.toPhiModule :=
  fiberMap σ hσ p E f.hom

/-- Lemma 10.2.5's comparison map `ξ : 𝒪_r ⊗_{K₀} D(M) → 𝒪_r ⊗_𝒪 M`, for a ring `R` standing for
`𝒪_r` (`|π| < r < |π|^{1/p}`). It is `R`-linear and injective, with image `R · φ_M(M)`, the image
of `φ_𝒪^* M`. These two laws do not pin `ξ`; `ComparisonMap.Pinned` adds the laws that do.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.2, (10.2.2)–(10.2.3), p. 162.
Catalogue: nt-con-the-effective-filtration-on-d-m-k-via-specialization-at-pi. -/
structure ComparisonMap (M : PhiModule σ hσ p E) (R : Type u) [CommRing R] [Algebra K₀ R]
    [Algebra 𝒪 R] [IsScalarTower K₀ 𝒪 R] where
  /-- The map `ξ`. -/
  toLinearMap : R ⊗[K₀] fiber σ hσ p E M →ₗ[R] R ⊗[𝒪] M.carrier
  injective : Function.Injective toLinearMap
  range_eq : LinearMap.range toLinearMap = Submodule.span R (Set.range fun m => 1 ⊗ₜ M.phi m)

/-- Lemma 10.2.5's `ξ` with its pinning laws, over a ring endomorphism `φ_R` of `R` extending
`φ_𝒪` (for `R = 𝒪_r`, `φ_𝒪` maps `𝒪_r` into `𝒪_{r^{1/p}} ⊆ 𝒪_r`). `ξ` is `φ`-compatible,
`ξ ∘ (φ_R ⊗ φ_{D(M)}) = (φ_R ⊗ φ_M) ∘ ξ`, and `ξ ≡ id mod u`, i.e. `ξ(1 ⊗ (m mod u)) ≡ 1 ⊗ m`
modulo `u (R ⊗ M)`. The two Frobenius maps are carried by their values on pure tensors, which
determine them.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Lemma 10.2.5 and §10.2, (10.2.2)–(10.2.3),
p. 162.
Catalogue: nt-con-the-effective-filtration-on-d-m-k-via-specialization-at-pi. -/
structure ComparisonMap.Pinned (M : PhiModule σ hσ p E) (R : Type u) [CommRing R] [Algebra K₀ R]
    [Algebra 𝒪 R] [IsScalarTower K₀ 𝒪 R] extends ComparisonMap σ hσ p E M R where
  /-- The Frobenius `φ_R` of `R`. -/
  phiR : R →+* R
  phiR_algebraMap : ∀ f : 𝒪, phiR (algebraMap 𝒪 R f) = algebraMap 𝒪 R (frobenius σ hσ p f)
  /-- `φ_R ⊗ φ_{D(M)}` on `R ⊗_{K₀} D(M)`. -/
  phiFiber : R ⊗[K₀] fiber σ hσ p E M →+ R ⊗[K₀] fiber σ hσ p E M
  phiFiber_tmul : ∀ r d, phiFiber (r ⊗ₜ d) = phiR r ⊗ₜ fiberPhi σ hσ p E M d
  /-- `φ_R ⊗ φ_M` on `R ⊗_𝒪 M`. -/
  phiTensor : R ⊗[𝒪] M.carrier →+ R ⊗[𝒪] M.carrier
  phiTensor_tmul : ∀ r m, phiTensor (r ⊗ₜ m) = phiR r ⊗ₜ M.phi m
  map_phi : ∀ x, toLinearMap (phiFiber x) = phiTensor (toLinearMap x)
  tmul_mk_sub_mem : ∀ m, toLinearMap (1 ⊗ₜ (Submodule.Quotient.mk m : fiber σ hσ p E M)) -
    1 ⊗ₜ m ∈ (Ideal.span {algebraMap 𝒪 R (coordinate K₀)} • ⊤ : Submodule R (R ⊗[𝒪] M.carrier))

variable {σ hσ p E} in
/-- The effective filtration on `D(M)_K = (R/E) ⊗_{K₀} D(M)`, for a pinned `ξ`, as
`R/E`-submodules (`R/E = K` for `R = 𝒪_r`). `Fil^i` is the reduction mod `E` of
`ξ⁻¹(E^i (R ⊗ M))`, which is `ξ⁻¹(φ^*M ∩ E^i M)` transported along (10.2.3) and then (10.2.2); the
reduction is stable under `R`, so its `R/E`-span is the reduction itself. For `i ≤ 0` it is
everything.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.2, (10.2.2)–(10.2.3), p. 162.
Catalogue: nt-con-the-effective-filtration-on-d-m-k-via-specialization-at-pi. -/
def ComparisonMap.Pinned.fil {M : PhiModule σ hσ p E} {R : Type u} [CommRing R] [Algebra K₀ R]
    [Algebra 𝒪 R] [IsScalarTower K₀ 𝒪 R] (ξ : ComparisonMap.Pinned σ hσ p E M R) (i : ℤ) :
    Submodule (R ⧸ Ideal.span {algebraMap 𝒪 R (Polynomial.aeval (coordinate K₀) E)})
      ((R ⧸ Ideal.span {algebraMap 𝒪 R (Polynomial.aeval (coordinate K₀) E)}) ⊗[K₀]
        fiber σ hσ p E M) :=
  Submodule.span _ (SetLike.coe (((Submodule.comap ξ.toLinearMap ((Ideal.span {algebraMap 𝒪 R
      (Polynomial.aeval (coordinate K₀) E)} ^ i.toNat) • ⊤)).restrictScalars K₀).map
    (LinearMap.rTensor _ (Ideal.Quotient.mkₐ K₀ _).toLinearMap)))

section Lambda

variable [Fact (lambdaSeries σ hσ p E ∈ openUnitDiscAlgebra K₀)]

/-- Kisin's `λ ∈ 𝒪`, given its convergence on `Δ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.1.1)–(10.1.2), p. 156.
Catalogue: nt-con-the-element-a-replacement-for-the-p-adic-logarithm. -/
def lambda : 𝒪 := ⟨lambdaSeries σ hσ p E, Fact.out⟩

/-- The meromorphic connection `∇(m) = -(1/λ) N_{∇M}(m) du/u` on `M`, recorded by its
`du`-coefficient `-N(m)/(λu) ∈ M[1/(λu)]`, with `Ω¹_{Δ/K₀} = 𝒪 du`. It is the `K₀`-linear
restriction of `∇` to `M ⊆ M[1/(λu)]`; the Leibniz rule `∇(fm) = f ∇(m) + (df/du) m` determines
the extension to `M[1/(λu)]`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Remark 10.1.5.
Catalogue: nt-con-meromorphic-connection-associated-to-a-monodromy-operator-n. -/
def connection (M : PhiNablaModule σ hσ p E) : M.toPhiModule.carrier →ₗ[K₀]
    LocalizedModule (Submonoid.powers (lambda σ hσ p E * coordinate K₀)) M.toPhiModule.carrier where
  toFun m := LocalizedModule.mk (-M.monodromy m) ⟨_, Submonoid.mem_powers _⟩
  map_add' m m' := by
    rw [map_add, neg_add, LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
    exact ⟨1, by simp only [one_smul, smul_add, Submonoid.smul_def, mul_smul]⟩
  map_smul' c m := by
    rw [map_smul, RingHom.id_apply, ← algebraMap_smul 𝒪 c, ← algebraMap_smul 𝒪 c,
      LocalizedModule.smul'_mk, smul_neg]

/-- The monodromy `N_{∇M} mod u` on `D(M)`. It is well defined since `N(um) = u(N(m) - λm)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.2, p. 162.
Catalogue: nt-con-the-functor-d-mod-phi-nabla-o-mf-phi-n-fil-0-k-fiber-at-the. -/
def fiberMonodromy (M : PhiNablaModule σ hσ p E) :
    fiber σ hσ p E M.toPhiModule →ₗ[K₀] fiber σ hσ p E M.toPhiModule :=
  Submodule.mapQ _ _ M.monodromy fun m hm => by
    rw [Submodule.restrictScalars_mem] at hm
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
    refine Submodule.smul_induction_on (p := fun x => M.monodromy x ∈
      (Ideal.span {coordinate K₀} • ⊤ : Submodule 𝒪 M.toPhiModule.carrier)) hm
      (fun r hr n _ => ?_) fun x y hx hy => by simpa only [map_add] using add_mem hx hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    have hN := M.monodromy_smul (coordinate K₀) (-(lambda σ hσ p E * coordinate K₀)) (by
      change -(lambdaSeries σ hσ p E * X) = (-(lambdaSeries σ hσ p E * X) • derivative K₀) X
      rw [Derivation.smul_apply, derivative_X, smul_eq_mul, mul_one]) (a • n)
    change M.monodromy ((a * coordinate K₀) • n) ∈ _
    rw [mul_comm, mul_smul, hN, neg_smul, mul_comm (lambda σ hσ p E), mul_smul, ← smul_neg,
      ← smul_add]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

variable {G : Type*} [Group G] [MulSemiringAction G K₀] {K : Type*} [Field K]
  [Algebra K₀ K] [MulSemiringAction G K]
  {hG : ∀ (g : G) (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
  {V : Type*} [AddCommGroup V] [Module K₀ V]

local notation "Ô[" n "]" => completedLocalRing K₀ (Polynomial.expand K₀ (p ^ n) E)
local notation "P[" n "]" => algebraMap 𝒪 Ô[n]
  (Polynomial.aeval (coordinate K₀) (Polynomial.expand K₀ (p ^ n) E))

/-- The Laurent expansion `ι_n : 𝒪[1/λ] ⊗_{K₀} D → Ô[1/P_n] ⊗_{K₀} D` at `x_n`, i.e.
`(loc ⊗ 1) ∘ (φ_W^{-n} ⊗ φ_D^{-n})`. The `twist` is `loc ∘ φ_W^{-n}`, and the coefficient field
is `K → K₀(π_n) ⊆ Ô`, `π ↦ π_n^{p^n}`. `D` is any filtered `(φ, N)`-module; the laws pin `twist`
when `σ` is bijective and `ι_n` on `𝒪 ⊗ D` when moreover `φ_D` is bijective (the source's case).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 160, (ι_n).
Catalogue: nt-con-the-laurent-expansion-map-n-at-x-n. -/
structure LaurentExpansion (D : FilteredPhiNModule p σ G K hG V) (π : K) (n : ℕ) where
  /-- `ψ = loc ∘ φ_W^{-n} : 𝒪 → Ô`. -/
  twist : 𝒪 →+* Ô[n]
  twist_comp : ∀ f, twist ((coeffFrobenius σ hσ ^ n) f) = algebraMap 𝒪 Ô[n] f
  /-- The coefficient field `K → Ô`. -/
  coeffField : K →ₐ[K₀] Ô[n]
  coeffField_sub_mem : coeffField π - algebraMap 𝒪 Ô[n] (coordinate K₀ ^ p ^ n) ∈
    Ideal.span {P[n]}
  /-- The map `ι_n`. -/
  toFun : Localization.Away (lambda σ hσ p E) ⊗[K₀] V →+ Localization.Away P[n] ⊗[K₀] V
  map_smul : ∀ (f : 𝒪) x, toFun (f • x) = twist f • toFun x
  map_tmul : ∀ d, toFun (1 ⊗ₜ (⇑D.phi)^[n] d) = 1 ⊗ₜ d

/-- The lattice `Σ_{j ∈ ℤ} (u - π_n)^{-j} Fil^j(D_K)` over `Ô`, i.e. the `Ô`-span of
`P_n^{-j} ⊗ Fil^j(D_K)`; here `P_n = (u - π_n) · unit` in `Ô`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 160, prose.
Catalogue: nt-con-the-o-submodule-m-d-o-1-k0-d-case-n-d-0. -/
def LaurentExpansion.lattice {D : FilteredPhiNModule p σ G K hG V} {π : K} {n : ℕ}
    (ι : LaurentExpansion σ hσ p E D π n) : Submodule Ô[n] (Localization.Away P[n] ⊗[K₀] V) :=
  Submodule.span _ {z | ∃ (j : ℤ) (y : K ⊗[K₀] V), y ∈ D.fil j ∧
    z = (((IsLocalization.map_units (Localization.Away P[n])
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers P[n])).unit ^ (-j) : _ˣ) : _) •
      LinearMap.rTensor V ((IsScalarTower.toAlgHom K₀ Ô[n] _).comp ι.coeffField).toLinearMap y}

/-- Berger's `M(D)` for `N_D = 0`: the `δ ∈ 𝒪[1/λ] ⊗_{K₀} D` with `ι_n(δ)` in the lattice at every
`x_n`, `n ≥ 0`. It is relative to the family `ι`, which is unique when `σ` and `φ_D` are bijective.
Effectivity of `D` is not needed to define it; for effective `D` with `φ_D` bijective it contains
`𝒪 ⊗ D`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 160, prose.
Catalogue: nt-con-the-o-submodule-m-d-o-1-k0-d-case-n-d-0. -/
def bergerModule (D : FilteredPhiNModule p σ G K hG V) (π : K)
    (ι : ∀ n, LaurentExpansion σ hσ p E D π n) (_hN : D.monodromy = 0) :
    Submodule 𝒪 (Localization.Away (lambda σ hσ p E) ⊗[K₀] V) where
  carrier := {δ | ∀ n, (ι n).toFun δ ∈ (ι n).lattice}
  add_mem' ha hb n := by rw [map_add]; exact add_mem (ha n) (hb n)
  zero_mem' n := by rw [map_zero]; exact zero_mem _
  smul_mem' f δ hδ n := by rw [(ι n).map_smul]; exact Submodule.smul_mem _ _ (hδ n)

/-- `M(D)` as an object of `Mod^{φ,N_∇}_{/𝒪}`. It is an object isomorphic to `M(D)`, with
`φ ↔ φ_𝒪 ⊗ φ_D` and `N ↔ N_∇ ⊗ 1`; the two ambient operators are given by their laws, which
determine them. `D` is as in `bergerModule`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.2, p. 161.
Catalogue: nt-con-frobenius-and-monodromy-operators-making-m-d-an-object-of-mo. -/
structure BergerObject (D : FilteredPhiNModule p σ G K hG V) (π : K)
    (ι : ∀ n, LaurentExpansion σ hσ p E D π n) (hN : D.monodromy = 0) where
  /-- The object of `Mod^{φ,N_∇}_{/𝒪}`. -/
  obj : PhiNablaModule σ hσ p E
  /-- Its identification with `M(D)`. -/
  equiv : obj.toPhiModule.carrier ≃ₗ[𝒪] bergerModule σ hσ p E D π ι hN
  /-- `φ_𝒪 ⊗ φ_D` on `𝒪[1/λ] ⊗ D`. -/
  ambientPhi : Localization.Away (lambda σ hσ p E) ⊗[K₀] V →+
    Localization.Away (lambda σ hσ p E) ⊗[K₀] V
  ambientPhi_smul : ∀ (f : 𝒪) x, ambientPhi (f • x) = frobenius σ hσ p f • ambientPhi x
  ambientPhi_tmul : ∀ d, ambientPhi (1 ⊗ₜ d) = 1 ⊗ₜ D.phi d
  /-- `N_∇ ⊗ 1` on `𝒪[1/λ] ⊗ D`. -/
  ambientN : Localization.Away (lambda σ hσ p E) ⊗[K₀] V →+
    Localization.Away (lambda σ hσ p E) ⊗[K₀] V
  ambientN_smul : ∀ f g : 𝒪, (g : K₀⟦X⟧) = monodromyDerivation σ hσ p E f →
    ∀ x, ambientN (f • x) = g • x + f • ambientN x
  ambientN_tmul : ∀ d, ambientN (1 ⊗ₜ d) = 0
  equiv_phi : ∀ m, (equiv (obj.toPhiModule.phi m) : _ ⊗[K₀] V) = ambientPhi (equiv m)
  equiv_monodromy : ∀ m, (equiv (obj.monodromy m) : _ ⊗[K₀] V) = ambientN (equiv m)

end Lambda

end PowerSeries.openUnitDiscAlgebra
