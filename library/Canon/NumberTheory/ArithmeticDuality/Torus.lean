import Canon.AlgebraicGeometry.Group.Reductive.Split
import Canon.NumberTheory.ArithmeticDuality.PoitouTate
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.NumberTheory.NumberField.AdeleRing

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry IsDedekindDomain
open scoped NumberField RestrictedProduct TensorProduct

namespace AlgebraicGroup

variable {k : Type u} [Field k]

/-- A commutative group functor on `k`-algebras is *algebraic* if its underlying set-valued functor
is represented by a `k`-scheme of finite type.
See more: milne-adt, §0, unnumbered, p. 11.
Catalogue: nt-def-ext-groups-of-algebraic-group-schemes-over-a-field. -/
def IsAlgebraic (A : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) : Prop :=
  ∃ X : Over (Spec (CommRingCat.of k)), LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧
    Nonempty (A ⋙ forget CommGrpCat ≅ (algSpec (CommRingCat.of k)).rightOp ⋙ yoneda.obj X)

variable (k) in
/-- `Gp_k`: commutative algebraic group schemes over `k`, as a full subcategory of group functors.
See more: milne-adt, §0, unnumbered, p. 11.
Catalogue: nt-def-ext-groups-of-algebraic-group-schemes-over-a-field. -/
abbrev CommCat := ObjectProperty.FullSubcategory (IsAlgebraic (k := k))

/-- `Ext^r_k(A,B)` in the abelian category `Gp_k` (Mathlib's `Abelian.Ext`; for `r ≥ 1` the
classes of `r`-fold extensions of `A` by `B`).
See more: milne-adt, §0, unnumbered, p. 11.
Catalogue: nt-def-ext-groups-of-algebraic-group-schemes-over-a-field. -/
abbrev Ext [Abelian (CommCat k)] [HasExt.{w} (CommCat k)] (A B : CommCat k) (r : ℕ) : Type w :=
  Abelian.Ext A B r

section Cohomology

variable {k : Type} [Field k] (A : CommAlgCat.{0} k ⥤ CommGrpCat.{0}) (L : Type) [Field L]
  [Algebra k L]

/-- `A(L)` as a `Gal(L/k)`-module: `σ` acts by `A(σ)`.
See more: milne-adt, §0, unnumbered, p. 11.
Catalogue: nt-not-notation-h-r-k-a-for-galois-cohomology-of-an-algebraic-group. -/
def pointsRep : Rep.{0} ℤ (L ≃ₐ[k] L) :=
  Rep.of (({
    toFun := fun σ => (A.map (CommAlgCat.ofHom (σ : L →ₐ[k] L))).hom.toAdditive.toIntLinearMap
    map_one' := LinearMap.ext fun x =>
      congrArg (fun f : A.obj _ ⟶ A.obj _ => Additive.ofMul (f.hom x.toMul)) (A.map_id _)
    map_mul' := fun σ τ => LinearMap.ext fun x =>
      congrArg (fun f : A.obj _ ⟶ A.obj _ => Additive.ofMul (f.hom x.toMul))
        (A.map_comp (CommAlgCat.ofHom (τ : L →ₐ[k] L))
          (CommAlgCat.ofHom (σ : L →ₐ[k] L))) } :
    Representation ℤ (L ≃ₐ[k] L) (Additive (A.obj (CommAlgCat.of k L)))))

/-- `H^r(Gal(L/k), A(L))`, continuous cohomology of the discrete part of `A(L)`.
See more: milne-adt, §0, unnumbered, p. 11.
Catalogue: nt-not-notation-h-r-k-a-for-galois-cohomology-of-an-algebraic-group. -/
def pointsCohomology (r : ℕ) : ModuleCat.{0} ℤ :=
  DiscreteRep.cohomology (Rep.toDiscreteRep.obj (pointsRep A L)) r

/-- `H^r(k,A) = H^r(Gal(k^s/k), A(k^s))`.
See more: milne-adt, §0, unnumbered, p. 11.
Catalogue: nt-not-notation-h-r-k-a-for-galois-cohomology-of-an-algebraic-group. -/
abbrev galoisCohomology (r : ℕ) : ModuleCat.{0} ℤ := pointsCohomology A (SeparableClosure k) r

/-- `H^r(K_v,X) = Ĥ^r(G_v, X(K_v^s))` at an archimedean place: Tate cohomology of the (finite)
absolute Galois group.
See more: milne-adt, §6, prose, p. 73.
Catalogue: nt-not-cohomology-notation-h-r-gs-x-and-h-r-kv-x-for-algebraic-grou. -/
abbrev tateGaloisCohomology [Fintype (SeparableClosure k ≃ₐ[k] SeparableClosure k)] (r : ℤ) :
    ModuleCat.{0} ℤ :=
  tateCohomology (pointsRep A (SeparableClosure k)) r

end Cohomology

variable (k) in
/-- The multiplicative group `𝔾_m : R ↦ Rˣ` as a functor to commutative groups: Canon's
`AffineGroupScheme.multiplicativeGroup` made commutative by `AffineGroupScheme.toCommGrp`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-def-t-r-s-x-t-z-e-s. -/
def commMultiplicativeGroup : CommAlgCat.{u} k ⥤ CommGrpCat.{u} :=
  AffineGroupScheme.toCommGrp (AffineGroupScheme.multiplicativeGroup k) fun R =>
    mul_comm (G := (R : Type u)ˣ)

/-- `X_*(T)` over `L`: homomorphisms `𝔾_m → T` of group functors on `L`-algebras. Over the base
(`L = k`) this is Canon's `AffineGroupScheme.cocharacterGroup T`; the variant over `L` is needed
for `X_*(T)` over `K_S`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-def-t-r-s-x-t-z-e-s. -/
abbrev cocharacterGroup (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) (L : CommAlgCat.{u} k) :=
  Under.forget L ⋙ commMultiplicativeGroup k ⋙ CommGrpCat.toAddCommGrp ⟶
    Under.forget L ⋙ T ⋙ CommGrpCat.toAddCommGrp

/-- `X^*(T)` over `L`: homomorphisms `T → 𝔾_m` of group functors on `L`-algebras. Over the base
(`L = k`) this is Canon's `AffineGroupScheme.characterGroup (T ⋙ forget₂ _ _)`; the variant over
`L` is needed for `X^*(T)` over `K_S`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
abbrev characterGroup (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) (L : CommAlgCat.{u} k) :=
  Under.forget L ⋙ T ⋙ CommGrpCat.toAddCommGrp ⟶
    Under.forget L ⋙ commMultiplicativeGroup k ⋙ CommGrpCat.toAddCommGrp

variable (k) in
/-- Maps `F → G` of functors on `L`-algebras as an `Aut_k(L)`-module: `σ` reindexes `f` along
`σ : L → L`, `(σf)_{(A,φ)} = f_{(A, φ ∘ σ)}` (whiskering along `Under.map σ`); on `L`-points this
is `σ ∘ f ∘ σ⁻¹`. For `X^*(T)` and `X_*(T)` over `K_S`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
def underHomRep (F G : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (L : Type u) [CommRing L]
    [Algebra k L] : Rep.{u + 1} ℤ (L ≃ₐ[k] L) :=
  Rep.of (({
    toFun := fun σ => AddMonoidHom.toIntLinearMap
      { toFun := fun f => Functor.whiskerLeft (Under.map (CommAlgCat.ofHom (σ : L →ₐ[k] L))) f
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    map_one' := rfl
    map_mul' := fun _ _ => rfl } :
    Representation ℤ (L ≃ₐ[k] L)
      (Under.forget (CommAlgCat.of k L) ⋙ F ⟶ Under.forget (CommAlgCat.of k L) ⋙ G)))

/-- The topology on `T(R)`: the coarsest making every natural `T(-) → (-)` continuous.
See more: milne-adt, §8, p. 114, prose, before Theorem 8.14.
Catalogue: nt-def-k-t. -/
@[instance_reducible]
def pointsTopology (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) (R : CommAlgCat.{u} k)
    [TopologicalSpace R] : TopologicalSpace (T.obj R) :=
  ⨅ f : T ⋙ forget CommGrpCat ⟶ forget (CommAlgCat.{u} k),
    TopologicalSpace.induced (fun x : T.obj R => f.app R x) ‹TopologicalSpace R›

/-- `Π_k(T) = T(k)_0`, the identity component, for a topological (local) field `k`.
See more: milne-adt, §8, p. 114, prose, before Theorem 8.14.
Catalogue: nt-def-k-t. -/
def pointsIdentityComponent (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) [TopologicalSpace k] :
    Set (T.obj (CommAlgCat.of k k)) :=
  @connectedComponent _ (pointsTopology T (CommAlgCat.of k k)) 1

variable (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {L : Type u} [Field L] [Algebra k L] {Γ : Type*}
  [Group Γ]

/-- `a : Γ → G(L)` is a `1`-cocycle for `ρ : Γ → Aut_k(L)`: `a(στ) = a(σ) · σa(τ)`.
Kept beside Canon's `ContinuousCrossedHom` (`Canon.AlgebraicGeometry.Variety.Descent`), which
needs a `MulDistribMulAction`: Canon supplies that only for `Gal(k^s/k)` on `G(k^s)`, while the
local conditions of `HasHassePrinciple` use a group `Γ_v` acting on `L_v` through `ρ_v`.
See more: milne-adt, §9, p.120 (pdf p.128), prose (The Hasse principle for algebraic groups).
Catalogue: nt-def-hasse-principle-for-algebraic-groups. -/
def IsCocycle (ρ : Γ →* (L ≃ₐ[k] L)) (a : Γ → G.obj (CommAlgCat.of k L)) : Prop :=
  ∀ σ τ, a (σ * τ) = a σ * (G.map (CommAlgCat.ofHom (ρ σ : L →ₐ[k] L))).hom (a τ)

/-- `a ∼ b`: `b(σ) = m⁻¹ a(σ) σ(m)` for some `m ∈ G(L)`.
See more: milne-adt, §9, p.120 (pdf p.128), prose (The Hasse principle for algebraic groups).
Catalogue: nt-def-hasse-principle-for-algebraic-groups. -/
def Cohomologous (ρ : Γ →* (L ≃ₐ[k] L)) (a b : Γ → G.obj (CommAlgCat.of k L)) : Prop :=
  ∃ m, ∀ σ, b σ = m⁻¹ * a σ * (G.map (CommAlgCat.ofHom (ρ σ : L →ₐ[k] L))).hom m

/-- `G` satisfies the Hasse principle: `H^1(k,G) → ∏_v H^1(k_v,G)` is injective. A place `v` is
`e v : k^s → L_v = k_v^s` with `ρ v : G_v → Aut_k(L_v)` and `ι v : G_v → Gal(k^s/k)`,
`e ∘ ι σ = ρ σ ∘ e`.
See more: milne-adt, §9, p.120 (pdf p.128), prose (The Hasse principle for algebraic groups).
See more: deligne-travaux-de-shimura, §0, unnumbered (preceding (0.1)), p. 125.
Catalogue: nt-def-hasse-principle-for-algebraic-groups. -/
def HasHassePrinciple {V : Type*} (Lv : V → Type u) [∀ v, Field (Lv v)]
    [∀ v, Algebra k (Lv v)]
    (Γv : V → Type u) [∀ v, Group (Γv v)] (ρ : ∀ v, Γv v →* (Lv v ≃ₐ[k] Lv v))
    (e : ∀ v, SeparableClosure k →ₐ[k] Lv v)
    (ι : ∀ v, Γv v →* (SeparableClosure k ≃ₐ[k] SeparableClosure k))
    (_hι : ∀ v σ x, e v (ι v σ x) = ρ v σ (e v x)) : Prop :=
  ∀ a b : (SeparableClosure k ≃ₐ[k] SeparableClosure k) →
      G.obj (CommAlgCat.of k (SeparableClosure k)),
    @Continuous _ _ _ ⊥ a → @Continuous _ _ _ ⊥ b →
    IsCocycle G (MonoidHom.id _) a → IsCocycle G (MonoidHom.id _) b →
    (∀ v, Cohomologous G (ρ v) (fun σ => (G.map (CommAlgCat.ofHom (e v))).hom (a (ι v σ)))
      (fun σ => (G.map (CommAlgCat.ofHom (e v))).hom (b (ι v σ)))) →
    Cohomologous G (MonoidHom.id _) a b

end AlgebraicGroup

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)
  {V : Type*} {Gv : V → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] (ι : ∀ v, Gv v →ₜ* G)
  {W : Type*} {Gw : W → Type u} [∀ w, Group (Gw w)] [∀ w, Fintype (Gw w)]
  (κ : ∀ w, Gw w →* G)

/-- The Hasse principle holds for `M`: `H^1(K,M) → ∏_v H^1(K_v,M)` is injective.
See more: milne-adt, §9, p.117 (pdf p.125), prose.
Catalogue: nt-def-hasse-principle. -/
def HasHassePrinciple : Prop := Function.Injective (localizationProd A hA ι κ 1)

end ContinuousCohomology

namespace NumberField

variable {K : Type u} [Field K] [NumberField K] (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u})
  (S : Set (HeightOneSpectrum (𝓞 K)))

/-- `H^r(G_S,X) = H^r(G_S, X(K_S))`.
See more: milne-adt, §6, prose, p. 73.
Catalogue: nt-not-cohomology-notation-h-r-gs-x-and-h-r-kv-x-for-algebraic-grou. -/
abbrev cohomologyRamifiedIn {K : Type} [Field K] [NumberField K]
    (X : CommAlgCat.{0} K ⥤ CommGrpCat.{0})
    (S : Set (HeightOneSpectrum (𝓞 K))) (r : ℕ) : ModuleCat.{0} ℤ :=
  AlgebraicGroup.pointsCohomology X (maximalExtensionRamifiedIn K S) r

/-- `𝔸_{F,S}`, the `S`-adèles: `∏_{w | ∞} F_w × Πʳ_{w ∈ S} [F_w, O_w]`.
See more: milne-adt, §4, p. 53–54, prose.
Catalogue: nt-con-adelic-points-of-an-algebraic-group. -/
abbrev SAdeleRing (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) :=
  InfiniteAdeleRing F × Πʳ (v : S), [v.1.adicCompletion F, v.1.adicCompletionIntegers F]

/-- `F → 𝔸_{F,S}`, the diagonal embedding.
See more: milne-adt, §4, p. 53–54, prose.
Catalogue: nt-con-adelic-points-of-an-algebraic-group. -/
instance (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Algebra F (SAdeleRing F S) :=
  ((algebraMap F (InfiniteAdeleRing F)).prod
    ((RestrictedProduct.mapAlongRingHom (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (fun v : S => v.1.adicCompletion F) Subtype.val Subtype.val_injective.tendsto_cofinite
      (B₁ := fun v => v.adicCompletionIntegers F)
      (B₂ := fun v : S => v.1.adicCompletionIntegers F)
      (fun _ => RingHom.id _) (Filter.Eventually.of_forall fun _ => Set.mapsTo_id _)).comp
      (FiniteAdeleRing.algebraMap (𝓞 F) F))).toAlgebra

/-- `𝔸_S = lim_→ 𝔸_{F,S} = 𝔸_{K,S} ⊗_K K_S`.
See more: milne-adt, §4, p. 53–54, prose.
Catalogue: nt-con-adelic-points-of-an-algebraic-group. -/
abbrev SAdeleLimit : Type u := SAdeleRing K S ⊗[K] maximalExtensionRamifiedIn K S

/-- `T(𝔸_{F,S})` for a finite `F/K`.
See more: milne-adt, §4, p. 53–54, prose.
Catalogue: nt-con-adelic-points-of-an-algebraic-group. -/
abbrev sAdelicPoints (F : Type u) [Field F] [NumberField F] [Algebra K F] : Type u :=
  letI : Algebra K (SAdeleRing F (primesAbove F S)) :=
    ((algebraMap F _).comp (algebraMap K F)).toAlgebra
  T.obj (CommAlgCat.of K (SAdeleRing F (primesAbove F S)))

/-- `T(𝔸_S)`.
See more: milne-adt, §4, p. 53–54, prose.
Catalogue: nt-con-adelic-points-of-an-algebraic-group. -/
abbrev adelicPoints : Type u := T.obj (CommAlgCat.of K (SAdeleLimit S))

/-- `T(R_S) = X_*(T) ⊗_ℤ E_S`, `X_*(T)` the cocharacters over `K_S`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-def-t-r-s-x-t-z-e-s. -/
abbrev sIntegerPoints :=
  AlgebraicGroup.cocharacterGroup T (CommAlgCat.of K (maximalExtensionRamifiedIn K S)) ⊗[ℤ]
    Additive (sUnitsLimit K S)

/-- `𝔸_S` as a `K_S`-algebra, through `K_S → 𝔸_{K,S} ⊗_K K_S`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
abbrev sAdeleLimitUnder : Under (CommAlgCat.of K (maximalExtensionRamifiedIn K S)) :=
  Under.mk (CommAlgCat.ofHom (X := maximalExtensionRamifiedIn K S) (Y := SAdeleLimit S)
    Algebra.TensorProduct.includeRight)

/-- `X^*(T) × T(𝔸_S) → 𝔾_m(𝔸_S)`, `(χ, t) ↦ χ(t)`: `χ` goes to its component at
`𝔸_S`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
def characterPairing :
    AlgebraicGroup.characterGroup T (CommAlgCat.of K (maximalExtensionRamifiedIn K S)) →+
      ((Under.forget _ ⋙ T ⋙ CommGrpCat.toAddCommGrp).obj (sAdeleLimitUnder S) ⟶
        (Under.forget _ ⋙ AlgebraicGroup.commMultiplicativeGroup K ⋙
          CommGrpCat.toAddCommGrp).obj (sAdeleLimitUnder S)) :=
  AddMonoidHom.mk' (fun χ => χ.app (sAdeleLimitUnder S)) fun χ ψ => NatTrans.app_add _ χ ψ

/-- The inclusion `E_S → K_Sˣ` (an `S`-unit of a finite `F ⊆ K_S` is a unit of `K_S`).
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
def sUnitsToUnits : sUnitsLimit K S →* (maximalExtensionRamifiedIn K S)ˣ :=
  ((MonoidHom.ofInjective (Units.map_injective (f := ((maximalExtensionRamifiedIn K S).val :
    maximalExtensionRamifiedIn K S →* SeparableClosure K)) Subtype.val_injective)).symm :
      _ →* _).comp (Subgroup.inclusion (K := (Units.map ((maximalExtensionRamifiedIn K S).val :
        maximalExtensionRamifiedIn K S →* SeparableClosure K)).range)
        (iSup_le fun F => Subgroup.map_le_iff_le_comap.2 fun y _ =>
          ⟨Units.map (IntermediateField.inclusion F.2.1 : F.1 →* maximalExtensionRamifiedIn K S)
            y, Units.ext rfl⟩))

/-- `E_S → 𝔾_m(𝔸_S)`, through `E_S ⊆ K_Sˣ ↪ 𝔸_Sˣ`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
def sUnitsToAdeleUnits :
    Additive (sUnitsLimit K S) →+ (Under.forget _ ⋙ AlgebraicGroup.commMultiplicativeGroup K ⋙
      CommGrpCat.toAddCommGrp).obj (sAdeleLimitUnder S) :=
  ((Units.map (Algebra.TensorProduct.includeRight (R := K) (A := SAdeleRing K S)
    (B := maximalExtensionRamifiedIn K S)).toRingHom.toMonoidHom).comp
      (sUnitsToUnits S)).toAdditive

/-- `T(R_S) → T(𝔸_S)`, `μ ⊗ e ↦ μ(e)`: the component of the cocharacter `μ` at `𝔸_S`
applied to `e ∈ E_S ⊆ K_Sˣ ↪ 𝔸_Sˣ`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
def sIntegerPointsToAdelicPoints :
    sIntegerPoints T S →+ (Under.forget _ ⋙ T ⋙ CommGrpCat.toAddCommGrp).obj
      (sAdeleLimitUnder S) :=
  let F := AddMonoidHom.mk'
    (fun μ : AlgebraicGroup.cocharacterGroup T
        (CommAlgCat.of K (maximalExtensionRamifiedIn K S)) =>
      (μ.app (sAdeleLimitUnder S)).hom.comp (sUnitsToAdeleUnits S))
    fun μ ν => by rw [NatTrans.app_add, AddCommGrpCat.hom_add, AddMonoidHom.add_comp]
  TensorProduct.liftAddHom F fun n μ e =>
    (map_zsmul (F.flip e) n μ).trans (map_zsmul (F μ) n e).symm

/-- `T(𝔸_S)/T(R_S)`, the cokernel of `T(R_S) → T(𝔸_S)`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
abbrev adelicPointsModSIntegerPoints :=
  (Under.forget _ ⋙ T ⋙ CommGrpCat.toAddCommGrp).obj (sAdeleLimitUnder S) ⧸
    (sIntegerPointsToAdelicPoints T S).range

/-- `X^*(T)` over `K_S` as a `G_S`-module (`underHomRep`: `σ` acts by `χ ↦ σ ∘ χ ∘ σ⁻¹`).
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
abbrev characterRep : Rep.{u + 1} ℤ (GaloisGroupRamifiedIn K S) :=
  AlgebraicGroup.underHomRep K (T ⋙ CommGrpCat.toAddCommGrp)
    (AlgebraicGroup.commMultiplicativeGroup K ⋙ CommGrpCat.toAddCommGrp)
    (maximalExtensionRamifiedIn K S)

/-- `X_*(T)` over `K_S` as a `G_S`-module (`underHomRep`: `σ` acts by `μ ↦ σ ∘ μ ∘ σ⁻¹`).
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
abbrev cocharacterRep : Rep.{u + 1} ℤ (GaloisGroupRamifiedIn K S) :=
  AlgebraicGroup.underHomRep K
    (AlgebraicGroup.commMultiplicativeGroup K ⋙ CommGrpCat.toAddCommGrp)
    (T ⋙ CommGrpCat.toAddCommGrp) (maximalExtensionRamifiedIn K S)

/-- `σ ↦ id ⊗ σ`: `G_S` acting on `𝔸_S = 𝔸_{K,S} ⊗_K K_S` through `K_S`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
def sAdeleLimitAut : GaloisGroupRamifiedIn K S →* (SAdeleLimit S ≃ₐ[K] SAdeleLimit S) where
  toFun σ := Algebra.TensorProduct.congr AlgEquiv.refl σ
  map_one' := Algebra.TensorProduct.congr_refl
  map_mul' σ τ := Algebra.TensorProduct.congr_trans AlgEquiv.refl AlgEquiv.refl τ σ

/-- `T(𝔸_S)` as a `G_S`-module: `σ` acts by `T(id ⊗ σ)`.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
def adelicPointsRep : Rep.{u} ℤ (GaloisGroupRamifiedIn K S) :=
  Rep.of (({
    toFun := fun σ => (T.map (CommAlgCat.ofHom
      (sAdeleLimitAut S σ).toAlgHom)).hom.toAdditive.toIntLinearMap
    map_one' := LinearMap.ext fun x => by
      have h : T.map (CommAlgCat.ofHom (X := SAdeleLimit S) (Y := SAdeleLimit S)
          (sAdeleLimitAut S 1).toAlgHom) = 𝟙 _ := by
        rw [map_one]; exact T.map_id _
      exact congrArg (fun f : T.obj _ ⟶ T.obj _ => Additive.ofMul (f.hom x.toMul)) h
    map_mul' := fun σ τ => LinearMap.ext fun x => by
      have h : T.map (CommAlgCat.ofHom (X := SAdeleLimit S) (Y := SAdeleLimit S)
          (sAdeleLimitAut S (σ * τ)).toAlgHom) =
          T.map (CommAlgCat.ofHom (X := SAdeleLimit S) (Y := SAdeleLimit S)
            (sAdeleLimitAut S τ).toAlgHom) ≫
            T.map (CommAlgCat.ofHom (X := SAdeleLimit S) (Y := SAdeleLimit S)
              (sAdeleLimitAut S σ).toAlgHom) := by
        rw [map_mul, ← T.map_comp]; rfl
      exact congrArg (fun f : T.obj _ ⟶ T.obj _ => Additive.ofMul (f.hom x.toMul)) h } :
    Representation ℤ (GaloisGroupRamifiedIn K S)
      ((Under.forget _ ⋙ T ⋙ CommGrpCat.toAddCommGrp).obj (sAdeleLimitUnder S))))

/-- `T(R_S) = X_*(T) ⊗ E_S` as a `G_S`-module, `σ(μ ⊗ e) = σμ ⊗ σe` (`E_S` is PoitouTate's
`sUnitsRep`).
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
def sIntegerPointsRep : Rep.{u + 1} ℤ (GaloisGroupRamifiedIn K S) :=
  Rep.of ((cocharacterRep T S).ρ.tprod (sUnitsRep K S).ρ)

/-- `T(R_S) → T(𝔸_S)` is `G_S`-equivariant. The map is `sIntegerPointsToAdelicPoints`; the
two modules live in different universes, so this is an intertwining map, not a `Rep` morphism.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
def sIntegerPointsToAdelicPointsIntertwining :
    (sIntegerPointsRep T S).ρ.IntertwiningMap (adelicPointsRep T S).ρ where
  toLinearMap := (sIntegerPointsToAdelicPoints T S).toIntLinearMap
  isIntertwining' σ := TensorProduct.ext' fun μ (e : Additive (sUnitsLimit K S)) => by
    let V := (Under.map (CommAlgCat.ofHom
      (σ : maximalExtensionRamifiedIn K S →ₐ[K] maximalExtensionRamifiedIn K S))).obj
        (sAdeleLimitUnder S)
    have key (z : sUnitsLimit K S) :
        (((sUnitsToUnits S z : (maximalExtensionRamifiedIn K S)ˣ) :
          maximalExtensionRamifiedIn K S) : SeparableClosure K) =
          ((z : (SeparableClosure K)ˣ) : SeparableClosure K) :=
      congrArg (fun t : (SeparableClosure K)ˣ => (t : SeparableClosure K))
        (MonoidHom.apply_ofInjective_symm (Units.map_injective
          (f := ((maximalExtensionRamifiedIn K S).val :
            maximalExtensionRamifiedIn K S →* SeparableClosure K)) Subtype.val_injective)
          (Subgroup.inclusion _ z))
    have hU : sUnitsToUnits S (σ • e.toMul) =
        Units.map (σ : maximalExtensionRamifiedIn K S →* maximalExtensionRamifiedIn K S)
          (sUnitsToUnits S e.toMul) :=
      Units.ext (Subtype.ext ((key _).trans (congrArg (fun t : maximalExtensionRamifiedIn K S =>
        ((σ t : maximalExtensionRamifiedIn K S) : SeparableClosure K))
          (Subtype.ext (key e.toMul).symm))))
    have hι : (AlgebraicGroup.commMultiplicativeGroup K ⋙ CommGrpCat.toAddCommGrp).map
        (CommAlgCat.ofHom (X := SAdeleLimit S) (Y := SAdeleLimit S)
          (sAdeleLimitAut S σ).toAlgHom) (sUnitsToAdeleUnits S e) =
        sUnitsToAdeleUnits S (Additive.ofMul (σ • e.toMul)) := by
      change Additive.ofMul (Units.map _ (Units.map _ (sUnitsToUnits S e.toMul))) =
        Additive.ofMul (Units.map _ (sUnitsToUnits S (σ • e.toMul)))
      rw [hU]
      rfl
    have hw : (sAdeleLimitUnder S).hom ≫ CommAlgCat.ofHom (X := SAdeleLimit S)
        (Y := SAdeleLimit S) (sAdeleLimitAut S σ).toAlgHom = V.hom :=
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
    have hl : sIntegerPointsToAdelicPoints T S ((sIntegerPointsRep T S).ρ σ (μ ⊗ₜ e)) =
        (μ.app V).hom (sUnitsToAdeleUnits S (Additive.ofMul (σ • e.toMul))) := rfl
    have hr : (adelicPointsRep T S).ρ σ (sIntegerPointsToAdelicPoints T S (μ ⊗ₜ e)) =
        (T.map (CommAlgCat.ofHom (X := SAdeleLimit S) (Y := SAdeleLimit S)
          (sAdeleLimitAut S σ).toAlgHom)).hom ((μ.app (sAdeleLimitUnder S)).hom
            (sUnitsToAdeleUnits S e)) := rfl
    exact hl.trans <| (congrArg (μ.app V).hom hι.symm).trans <|
      (ConcreteCategory.congr_hom (μ.naturality (Under.homMk (U := sAdeleLimitUnder S)
        (V := V) _ hw)) (sUnitsToAdeleUnits S e)).trans hr.symm

/-- `T(𝔸_S)/T(R_S)` as a `G_S`-module: the quotient of `T(𝔸_S)` by the image of `T(R_S)`,
which is `G_S`-stable because `T(R_S) → T(𝔸_S)` is equivariant.
See more: milne-adt, §4, p. 54, prose.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
def adelicPointsModSIntegerPointsRep : Rep.{u} ℤ (GaloisGroupRamifiedIn K S) :=
  Rep.quotient (adelicPointsRep T S) (sIntegerPointsToAdelicPoints T S).range.toIntSubmodule
    fun σ => by
      rintro _ ⟨x, rfl⟩
      exact ⟨(sIntegerPointsRep T S).ρ σ x,
        Representation.IntertwiningMap.isIntertwining _ _
          (sIntegerPointsToAdelicPointsIntertwining T S) σ x⟩

/-- `Π_K(T) = (T(𝔸_K)/T(K))_0` for a number field `K`.
See more: milne-adt, §8, p. 114, prose, before Theorem 8.14.
Catalogue: nt-def-k-t. -/
def adelicQuotientIdentityComponent :
    Set (T.obj (CommAlgCat.of K (AdeleRing (𝓞 K) K)) ⧸
      (T.map (CommAlgCat.ofHom (Algebra.ofId K (AdeleRing (𝓞 K) K)))).hom.range) :=
  @connectedComponent _ (TopologicalSpace.coinduced QuotientGroup.mk
    (AlgebraicGroup.pointsTopology T (CommAlgCat.of K (AdeleRing (𝓞 K) K)))) 1

end NumberField
