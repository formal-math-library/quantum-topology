import Canon.NumberTheory.PAdicHodge.Breuil.Module
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

noncomputable section

open CategoryTheory WithConv

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] (E : Polynomial (WittVector p k))

local notation "𝔖" => BreuilKisinRing p k

namespace BreuilKisinRing

variable {p k} {M : Type u} [AddCommGroup M] [Module (BreuilKisinRing p k) M]

/-- `φ_M` has `E`-height `≤ h`: `E(u)^h M ⊆ 𝔖 · φ_M(M)`, i.e. the cokernel of `1 ⊗ φ_M` is
killed by `E(u)^h`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.1.
Catalogue: nt-def-the-category-mod-tor-s. -/
def HasEHeightLE (φM : M →ₛₗ[frobenius p k] M) (h : ℕ) : Prop :=
  ∀ m, Polynomial.aeval (PowerSeries.X : BreuilKisinRing p k) E ^ h • m ∈
    Submodule.span (BreuilKisinRing p k) (Set.range φM)

/-- The linearisation `1 ⊗ φ_M : 𝔖 ⊗_{φ,𝔖} M → M`, `s ⊗ m ↦ s φ_M(m)`: the adjoint of `φ_M`,
an `𝔖`-linear map `M → φ_* M`, under extension ⊣ restriction of scalars along `φ_𝔖`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.1.
Catalogue: nt-def-the-category-mod-tor-s. -/
def linearization (φM : M →ₛₗ[frobenius p k] M) :
    (ModuleCat.extendScalars (frobenius p k)).obj (ModuleCat.of (BreuilKisinRing p k) M) ⟶
      ModuleCat.of (BreuilKisinRing p k) M :=
  ((ModuleCat.extendRestrictScalarsAdj (frobenius p k)).homEquiv _ _).symm
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (frobenius p k)).obj
        (ModuleCat.of (BreuilKisinRing p k) M))
      { toFun := φM, map_add' := φM.map_add, map_smul' := fun a m => φM.map_smulₛₗ a m })

end BreuilKisinRing

/-- An object of `Mod^{φ,tor}_{/𝔖}`: a finite `𝔖`-module `M` killed by a power of `p`, of
projective dimension `≤ 1`, with a `φ_𝔖`-semilinear `φ_M` whose linearisation `1 ⊗ φ_M` is
injective with cokernel killed by some `E(u)^h`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.1.
Catalogue: nt-def-the-category-mod-tor-s. -/
structure TorsionBreuilKisinModule where
  /-- The underlying module `M`. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module 𝔖 carrier]
  [finite : Module.Finite 𝔖 carrier]
  exists_pow_smul_eq_zero : ∃ n : ℕ, ∀ m : carrier, (p : 𝔖) ^ n • m = 0
  projectiveDimension_le : HasProjectiveDimensionLE (ModuleCat.of 𝔖 carrier) 1
  /-- The Frobenius `φ_M`. -/
  phi : carrier →ₛₗ[BreuilKisinRing.frobenius p k] carrier
  injective_linearization : Function.Injective (BreuilKisinRing.linearization phi).hom
  exists_hasEHeightLE : ∃ h : ℕ, BreuilKisinRing.HasEHeightLE E phi h

attribute [instance] TorsionBreuilKisinModule.addCommGroup TorsionBreuilKisinModule.module
  TorsionBreuilKisinModule.finite

/-- A morphism of `Mod^{φ,tor}_{/𝔖}`: an `𝔖`-linear map commuting with `φ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.1.
Catalogue: nt-def-the-category-mod-tor-s. -/
@[ext] structure TorsionBreuilKisinModule.Hom (M N : TorsionBreuilKisinModule p k E) where
  /-- The underlying `𝔖`-linear map. -/
  toLinearMap : M.carrier →ₗ[𝔖] N.carrier
  map_phi : ∀ m, toLinearMap (M.phi m) = N.phi (toLinearMap m)

/-- The category `Mod^{φ,tor}_{/𝔖}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.1.
Catalogue: nt-def-the-category-mod-tor-s. -/
instance TorsionBreuilKisinModule.instCategory : Category (TorsionBreuilKisinModule p k E) where
  Hom := TorsionBreuilKisinModule.Hom p k E
  id M := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun m => by
    simp only [LinearMap.comp_apply, f.map_phi, g.map_phi]⟩
  id_comp f := TorsionBreuilKisinModule.Hom.ext (LinearMap.comp_id _)
  comp_id f := TorsionBreuilKisinModule.Hom.ext (LinearMap.id_comp _)
  assoc f g h := TorsionBreuilKisinModule.Hom.ext (LinearMap.comp_assoc _ _ _)

/-- `(Mod /𝔖)`, torsion Breuil–Kisin modules: the full subcategory of `Mod^{φ,tor}_{/𝔖}` of the
objects of `E`-height `≤ 1`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 12.4.1.
Catalogue: nt-def-breuil-module. -/
abbrev TorsionBreuilKisinModule.HeightLEOne : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun M : TorsionBreuilKisinModule p k E =>
    BreuilKisinRing.HasEHeightLE E M.phi 1

variable {p k E} in
/-- An object of `(Mod /𝔖)` is connected if `φ_M` is topologically nilpotent: for every `n` some
iterate `φ_M^N` maps `M` into `uⁿ M`. The connected objects form the full subcategory
`ObjectProperty.FullSubcategory IsConnected`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 193, unnumbered.
Catalogue: nt-def-connected-objects-of-mod-s. -/
def TorsionBreuilKisinModule.HeightLEOne.IsConnected (M : HeightLEOne p k E) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ m, (⇑M.obj.phi)^[N] m ∈
    (Ideal.span {(PowerSeries.X : 𝔖)} ^ n • ⊤ : Submodule 𝔖 M.obj.carrier)

/-- `BT^φ_{/𝔖}`: the full subcategory of `Mod^φ_{/𝔖}` of the objects of `E`-height `≤ 1`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 12.3.1.
Catalogue: nt-def-breuil-kisin-module-3. -/
abbrev BreuilKisinModule.HeightLEOne : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun M : BreuilKisinModule p k E =>
    BreuilKisinRing.HasEHeightLE E M.phi 1

namespace PadicIntTorsionRep

variable {p} (O : Type u) {K Kbar : Type u} [CommRing O] [Field K] [Field Kbar] [Algebra O K]
  [Algebra K Kbar] [Algebra O Kbar] [IsScalarTower O K Kbar]

/-- `T ∈ Rep^tor(G_K)` is flat: `T ≅ G(K̄)` `G_K`-equivariantly for a finite flat commutative group
scheme `G = Spec A` over `O_K` (`A` a commutative, cocommutative Hopf algebra, finite and flat),
`G(K̄) = Alg_{O_K}(A, K̄)` with the convolution product and `σ` acting by post-composition.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 12.4.5.
Catalogue: nt-def-flat-representation-finite-flat-group-scheme-representation. -/
def IsFlat (T : PadicIntTorsionRep p Gal(Kbar/K)) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra O A) (_ : Coalgebra.IsCocomm O A)
    (_ : Module.Finite O A) (_ : Module.Flat O A)
    (e : Additive (WithConv (A →ₐ[O] Kbar)) ≃+ T.obj), ∀ (σ : Gal(Kbar/K)) (x : A →ₐ[O] Kbar),
      e (.ofMul (toConv (((σ : Kbar →ₐ[K] Kbar).restrictScalars O).comp x))) =
        T.obj.ρ σ (e (.ofMul (toConv x)))

/-- `T ∈ Rep^tor(G_K)` is connected: `T ≅ G(K̄)` as in `IsFlat` for a finite flat commutative group
scheme `G = Spec A` over `O_K` that is moreover connected (`Spec A` is connected).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 12.4.5.
Catalogue: nt-def-flat-representation-finite-flat-group-scheme-representation. -/
def IsConnected (T : PadicIntTorsionRep p Gal(Kbar/K)) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra O A) (_ : Coalgebra.IsCocomm O A)
    (_ : Module.Finite O A) (_ : Module.Flat O A) (_ : ConnectedSpace (PrimeSpectrum A))
    (e : Additive (WithConv (A →ₐ[O] Kbar)) ≃+ T.obj), ∀ (σ : Gal(Kbar/K)) (x : A →ₐ[O] Kbar),
      e (.ofMul (toConv (((σ : Kbar →ₐ[K] Kbar).restrictScalars O).comp x))) =
        T.obj.ρ σ (e (.ofMul (toConv x)))

end PadicIntTorsionRep
