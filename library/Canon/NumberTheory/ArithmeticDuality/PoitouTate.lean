import Canon.NumberTheory.ClassFieldTheory.SIdele
import Canon.RepresentationTheory.Homological.GroupCohomology.CupProduct
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

noncomputable section

universe u

open CategoryTheory MeasureTheory
open scoped RestrictedProduct

namespace groupCohomology

variable {k H : Type u} [CommRing k] [Group H] [Fintype H] (B : Rep.{u} k H)

/-- In degree `0`, the map from the complex of cochains `M → M → C¹` to the Tate complex
`X₋₁ → M → C¹`, the identity on `M`; on homology it is `M^H → M^H / N_H M`.
See more: milne-adt, §4, p. 55, prose.
Catalogue: nt-def-local-cohomology-groups-h-r-k-v-m-and-the-localization-maps. -/
def toTateComplexZero : (inhomogeneousCochains B).sc' 0 0 1 ⟶ (tateComplex B).sc' (-1) 0 1 where
  τ₁ := 0
  τ₂ := 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := by
    show 0 ≫ (tateComplex B).d (-1) 0 = (inhomogeneousCochains B).d 0 0 ≫ 𝟙 _
    rw [(inhomogeneousCochains B).shape 0 0 (Nat.succ_ne_zero 0), Limits.zero_comp,
      Limits.zero_comp]
    rfl
  comm₂₃ := by
    erw [Category.id_comp]

/-- The comparison `H^r(H,M) → Ĥ^r(H,M)` of a finite group: the quotient map
`M^H → M^H / N_H M` in degree `0`, Mathlib's isomorphism in degree `r > 0`.
See more: milne-adt, §4, p. 55, prose.
Catalogue: nt-def-local-cohomology-groups-h-r-k-v-m-and-the-localization-maps. -/
def toTateCohomology : (r : ℕ) → (groupCohomology B r ⟶ tateCohomology B r)
  | 0 => ShortComplex.homologyMap ((inhomogeneousCochains B).isoSc' 0 0 1
        CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)).hom ≫
      ShortComplex.homologyMap (toTateComplexZero B) ≫
      ShortComplex.homologyMap ((tateComplex B).isoSc' (-1) 0 1
        ((CochainComplex.prev ℤ 0).trans (zero_sub 1)) (CochainComplex.next ℤ 0)).inv
  | n + 1 => (TateCohomology.isoGroupCohomology (n + 1)).inv.app B

/-- The explicit cup product of inhomogeneous cochains for a bilinear pairing `φ : M × N → P`:
`(a ∪ b)(g₁,…,g_{p+q}) = φ(a(g₁,…,g_p), (g₁⋯g_p)·b(g_{p+1},…,g_{p+q}))`.
See more: Milne, Arithmetic duality theorems, §4, unnumbered, p. 64.
Catalogue: nt-con-explicit-cochain-description-of-the-duality-pairing-between. -/
def cochainCup {G : Type u} [Group G] {M P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup P]
    [Module k P] {N : Rep.{u} k G} (φ : M →ₗ[k] N →ₗ[k] P) {p q : ℕ} (a : (Fin p → G) → M)
    (b : (Fin q → G) → N) : (Fin (p + q) → G) → P := fun g =>
  φ (a fun i => g (Fin.castAdd q i))
    (N.ρ (List.ofFn fun i => g (Fin.castAdd q i)).prod (b fun j => g (Fin.natAdd p j)))

end groupCohomology

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)
  {V : Type*} {Gv : V → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] (ι : ∀ v, Gv v →ₜ* G)
  (I : ∀ v, Subgroup (Gv v)) [∀ v, (I v).Normal]
  {W : Type*} {Gw : W → Type u} [∀ w, Group (Gw w)] [∀ w, Fintype (Gw w)] (κ : ∀ w, Gw w →* G)

/-- The cochain map `C^•_cont(G,M) → C^•(G,M)` forgetting continuity.
See more: milne-adt, §4, p. 55, prose.
Catalogue: nt-def-local-cohomology-groups-h-r-k-v-m-and-the-localization-maps. -/
def toInhomogeneousCochains :
    inhomogeneousCochains A hA ⟶ groupCohomology.inhomogeneousCochains A where
  f n := ModuleCat.ofHom
    { toFun := fun x => ⇑x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm' i j hij := by
    subst hij
    ext x : 2
    simp only [inhomogeneousCochains, groupCohomology.inhomogeneousCochains, CochainComplex.of_d,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    rfl

/-- `H^r(K_v,M) = H^r_cont(G_v,M)` at a nonarchimedean place `v`, `M` restricted along `ι v`.
See more: milne-adt, §4, p. 55, prose.
Catalogue: nt-def-local-cohomology-groups-h-r-k-v-m-and-the-localization-maps. -/
abbrev localCohomology (v : V) (r : ℕ) : ModuleCat k :=
  inhomogeneousCohomology (Rep.res (ι v).toMonoidHom A)
    (by exact hA.comp ((map_continuous (ι v)).prodMap continuous_id)) r

/-- The localisation map `H^r(G_S,M) → H^r(K_v,M)` induced by `ι v : G_v → G_S`.
See more: milne-adt, §4, p. 55, prose.
Catalogue: nt-def-local-cohomology-groups-h-r-k-v-m-and-the-localization-maps. -/
def localization (v : V) (r : ℕ) : inhomogeneousCohomology A hA r ⟶ localCohomology A hA ι v r :=
  HomologicalComplex.homologyMap
    (inhomogeneousCochainsMap (Rep.res (ι v).toMonoidHom A) _ hA (ι v) (𝟙 _) continuous_id) r

/-- `H^r(K_w,M) = Ĥ^r(G_w,M)`, Tate cohomology of the finite group `G_w`, at an archimedean `w`.
See more: milne-adt, §4, p. 55, prose.
Catalogue: nt-def-local-cohomology-groups-h-r-k-v-m-and-the-localization-maps. -/
abbrev archLocalCohomology (w : W) (r : ℕ) : ModuleCat k :=
  tateCohomology (Rep.res (κ w) A) r

/-- The localisation `H^r(G_S,M) → H^r(G_w,M) → Ĥ^r(G_w,M)` at an archimedean place `w`.
See more: milne-adt, §4, p. 55, prose.
Catalogue: nt-def-local-cohomology-groups-h-r-k-v-m-and-the-localization-maps. -/
def archLocalization (w : W) (r : ℕ) :
    inhomogeneousCohomology A hA r ⟶ archLocalCohomology A κ w r :=
  HomologicalComplex.homologyMap
    (toInhomogeneousCochains A hA ≫ groupCohomology.cochainsMap (κ w) (𝟙 _)) r ≫
    groupCohomology.toTateCohomology _ r

/-- `H^r_un(K_v,M)`: the image of inflation `H^r(G_v/I_v, M^{I_v}) → H^r(G_v,M)`.
See more: milne-adt, §4, p. 55, prose.
Catalogue: nt-def-unramified-cohomology. -/
def unramifiedCohomology (v : V) (r : ℕ) : Submodule k (localCohomology A hA ι v r) :=
  LinearMap.range (inflation (Rep.res (ι v).toMonoidHom A)
    (by exact hA.comp ((map_continuous (ι v)).prodMap continuous_id)) (I v) r).hom

/-- `P^r_S(K,M)`: the restricted product of the `H^r(K_v,M)` relative to the `H^r_un(K_v,M)`,
times the product of the archimedean `H^r(K_w,M)`.
See more: milne-adt, §4, p. 55, prose.
Catalogue: nt-def-restricted-product-p-r-s-k-m. -/
abbrev RestrictedProductCohomology (r : ℕ) : Type _ :=
  (Πʳ v, [localCohomology A hA ι v r, unramifiedCohomology A hA ι I v r]) ×
    (∀ w, archLocalCohomology A κ w r)

/-- The localisation into the full product `∏_{v ∈ S} H^r(K_v,M)`.
See more: milne-adt, §4, p. 56, prose.
Catalogue: nt-def-tate-shafarevich-group-3. -/
def localizationProd (r : ℕ) : inhomogeneousCohomology A hA r →ₗ[k]
    (∀ v, localCohomology A hA ι v r) × (∀ w, archLocalCohomology A κ w r) :=
  (LinearMap.pi fun v => (localization A hA ι v r).hom).prod
    (LinearMap.pi fun w => (archLocalization A hA κ w r).hom)

/-- `β^r_S(K,M) : H^r(G_S,M) → P^r_S(K,M)`, given that localisations are almost all unramified
(Lemma 4.8).
See more: milne-adt, §4, p. 56, prose.
Catalogue: nt-not-localization-map-r-s-k-m. -/
def localizationMap (r : ℕ) (h : ∀ x, ∀ᶠ v in Filter.cofinite,
      (localization A hA ι v r).hom x ∈ unramifiedCohomology A hA ι I v r) :
    inhomogeneousCohomology A hA r →ₗ[k] RestrictedProductCohomology A hA ι I κ r where
  toFun x := (RestrictedProduct.mk (fun v => (localization A hA ι v r).hom x) (h x),
    fun w => (archLocalization A hA κ w r).hom x)
  map_add' x y := Prod.ext
    (RestrictedProduct.ext (h := fun v => map_add (localization A hA ι v r).hom x y))
    (funext fun w => map_add (archLocalization A hA κ w r).hom x y)
  map_smul' c x := Prod.ext
    (RestrictedProduct.ext (h := fun v => map_smul (localization A hA ι v r).hom c x))
    (funext fun w => map_smul (archLocalization A hA κ w r).hom c x)

/-- `Ш^r_S(K,M)`: the classes of `H^r(G_S,M)` trivial at every place of `S`.
See more: milne-adt, §4, p. 56, prose.
Catalogue: nt-def-tate-shafarevich-group-3. -/
def tateShafarevich (r : ℕ) : Submodule k (inhomogeneousCohomology A hA r) :=
  LinearMap.ker (localizationProd A hA ι κ r)

variable (B : Rep.{u} k G) [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousConstSMul k B]
  (hB : Continuous fun p : G × B => B.ρ p.1 p.2)

/-- `λ^r_S(K,M) : P^r_S(K,M^D) → H^s(G_S,M)^*` (`r + s = 2`), the transpose of `β^s_S(K,M)` under
the pairing `P^r_S(K,M^D) × P^s_S(K,M) → D`; `B` is `M^D`.
See more: milne-adt, §4, p. 56, prose.
Catalogue: nt-not-duality-maps-r-s-k-m. -/
def dualityMap {D : Type*} [AddCommGroup D] [Module k D] (r s : ℕ) (hrs : r + s = 2)
    (pair : RestrictedProductCohomology B hB ι I κ r →ₗ[k]
      RestrictedProductCohomology A hA ι I κ s →ₗ[k] D)
    (h : ∀ x, ∀ᶠ v in Filter.cofinite,
      (localization A hA ι v s).hom x ∈ unramifiedCohomology A hA ι I v s) :
    RestrictedProductCohomology B hB ι I κ r →ₗ[k] inhomogeneousCohomology A hA s →ₗ[k] D :=
  pair.compl₂ (localizationMap A hA ι I κ s h)

open scoped Classical in
/-- The class in `H^n_cont(H,E)` of an `n`-cochain `c`, if `c` is a continuous cocycle; else `0`.
See more: milne-adt, §4, unnumbered, p. 64.
Catalogue: nt-con-explicit-cochain-description-of-the-duality-pairing-between. -/
def cochainClass {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (E : Rep.{u} k H)
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul k E]
    (hE : Continuous fun p : H × E => E.ρ p.1 p.2) (n : ℕ) (c : (Fin n → H) → E) :
    inhomogeneousCohomology E hE n :=
  if h : ∃ z : LinearMap.ker ((inhomogeneousCochains E hE).sc n).g.hom,
      ∀ g, (show C(Fin n → H, E) from z.1) g = c g then
    ((inhomogeneousCochains E hE).sc n).moduleCatHomologyIso.inv.hom
      (Submodule.Quotient.mk h.choose)
  else 0

section ShaPairing

variable {S : Type*} {Gs : S → Type u} [∀ v, Group (Gs v)] [∀ v, TopologicalSpace (Gs v)]
  [∀ v, IsTopologicalGroup (Gs v)] (ι : ∀ v, Gs v →ₜ* G)

/-- The choices of the explicit `Ш¹ × Ш²` pairing (`E = E_S`, `(Rep.ihom A).obj E = M^D`):
continuous cocycles `α`, `α'`, continuous local primitives `dβ_v = α_v`, `dβ'_v = α'_v`, and a
continuous `γ` with `dγ = α ∪ α'` (the topologies of `E` and `M^D` are given; discrete in the
source).  The index `v` runs over all places of `S`, the archimedean ones too: there `G_v` is
finite and discrete, and its continuous cochains are all its cochains.
See more: milne-adt, §4, unnumbered, p. 64.
Catalogue: nt-con-explicit-cochain-description-of-the-duality-pairing-between. -/
structure ShaPairingChoice (E : Rep.{u} k G) [TopologicalSpace E]
    [TopologicalSpace ((Rep.ihom A).obj E)] where
  /-- The `1`-cocycle `α` representing `a ∈ Ш¹_S(K,M)`. -/
  α : (Fin 1 → G) → A
  /-- The `2`-cocycle `α'` representing `a' ∈ Ш²_S(K,M^D)`. -/
  α' : (Fin 2 → G) → (Rep.ihom A).obj E
  /-- The `0`-cochains `β_v`. -/
  β : ∀ v, (Fin 0 → Gs v) → Rep.res (ι v).toMonoidHom A
  /-- The `1`-cochains `β'_v`. -/
  β' : ∀ v, (Fin 1 → Gs v) → Rep.res (ι v).toMonoidHom ((Rep.ihom A).obj E)
  /-- The `2`-cochain `γ` with values in `E`. -/
  γ : (Fin 2 → G) → E
  /-- `α` is continuous. -/
  continuous_α : Continuous α
  /-- `α'` is continuous. -/
  continuous_α' : Continuous α'
  /-- Each `β_v` is continuous. -/
  continuous_β : ∀ v, Continuous fun g => (β v g : A)
  /-- Each `β'_v` is continuous. -/
  continuous_β' : ∀ v, Continuous fun g => (β' v g : (Rep.ihom A).obj E)
  /-- `γ` is continuous. -/
  continuous_γ : Continuous γ
  /-- `α` is a `1`-cocycle: `dα = 0`. -/
  hα : (_root_.inhomogeneousCochains.d A 1).hom α = 0
  /-- `α'` is a `2`-cocycle: `dα' = 0`. -/
  hα' : (_root_.inhomogeneousCochains.d _ 2).hom α' = 0
  /-- `β_v` is a primitive of the restriction of `α` to `G_v`: `dβ_v = α_v`. -/
  hβ : ∀ v, (_root_.inhomogeneousCochains.d _ 0).hom (β v) = fun g => α fun i => ι v (g i)
  /-- `β'_v` is a primitive of the restriction of `α'` to `G_v`: `dβ'_v = α'_v`. -/
  hβ' : ∀ v, (_root_.inhomogeneousCochains.d _ 1).hom (β' v) = fun g => α' fun i => ι v (g i)
  /-- `γ` is a primitive of the cup product: `dγ = α ∪ α'`. -/
  hγ : (_root_.inhomogeneousCochains.d E 2).hom γ = groupCohomology.cochainCup LinearMap.applyₗ α α'

/-- `⟨a,a'⟩ = Σ_{v ∈ S} inv_v(c_v)`, `c_v` the class of `e_v ∘ (β_v ∪ α'_v − γ_v)` in
`H²(G_v, K_v^{s×})`.  The sum runs over all places of `S`, the archimedean ones too: without one of
them it would depend on the choice of `γ`.  The maps `e v : E_S → K_v^{s×}` and `inv v` are data.
See more: milne-adt, §4, unnumbered, p. 64.
Catalogue: nt-con-explicit-cochain-description-of-the-duality-pairing-between. -/
def ShaPairingChoice.value [Fintype S] {E : Rep.{u} k G} [TopologicalSpace E]
    [TopologicalSpace ((Rep.ihom A).obj E)] {D : Type*} [AddCommGroup D] [Module k D]
    (Ev : ∀ v, Rep.{u} k (Gs v)) [∀ v, TopologicalSpace (Ev v)] [∀ v, IsTopologicalAddGroup (Ev v)]
    [∀ v, ContinuousConstSMul k (Ev v)]
    (hEv : ∀ v, Continuous fun p : Gs v × Ev v => (Ev v).ρ p.1 p.2)
    (e : ∀ v, E →ₗ[k] Ev v) (inv : ∀ v, inhomogeneousCohomology (Ev v) (hEv v) 2 →ₗ[k] D)
    (χ : ShaPairingChoice A ι E) : D :=
  ∑ v, inv v (cochainClass (Ev v) (hEv v) 2 fun g => e v
    (groupCohomology.cochainCup (N := Rep.res (ι v).toMonoidHom ((Rep.ihom A).obj E))
      LinearMap.applyₗ (χ.β v) (fun h => χ.α' fun i => ι v (h i)) g -
      χ.γ fun i => ι v (g i)))

end ShaPairing

/-- The Haar measure on `P^1_S(K,M)` (`S` possibly infinite) giving measure `1` to the compact open
subgroup `K₀ = ∏_{v ∈ V} H^1_un(K_v,M) × {0}` (restricted-product topology of the given factor
topologies; it is a topological group when the `H^1_un(K_v,M)` are open).
See more: milne-adt, p.71 (pdf p.79), prose, 'An extension to infinite S'.
Catalogue: nt-con-normalized-haar-measure-on-ps-1-k-m-for-infinite-s. -/
def haarMeasure [∀ v, TopologicalSpace (localCohomology A hA ι v 1)]
    [∀ w, TopologicalSpace (archLocalCohomology A κ w 1)]
    [IsTopologicalAddGroup (RestrictedProductCohomology A hA ι I κ 1)]
    [MeasurableSpace (RestrictedProductCohomology A hA ι I κ 1)]
    [BorelSpace (RestrictedProductCohomology A hA ι I κ 1)]
    (K₀ : TopologicalSpace.PositiveCompacts (RestrictedProductCohomology A hA ι I κ 1))
    (hK₀ : (K₀ : Set (RestrictedProductCohomology A hA ι I κ 1)) =
      {x | (∀ v, x.1 v ∈ unramifiedCohomology A hA ι I v 1) ∧ x.2 = 0}) :
    Measure (RestrictedProductCohomology A hA ι I κ 1) :=
  Measure.addHaarMeasure K₀

end ContinuousCohomology

namespace NumberField

variable (K : Type u) [Field K] [NumberField K] (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

/-- `E_S`, the `S`-units of `K_S`, as a `G_S`-module written additively.
See more: milne-adt, §4, p. 56, prose.
Catalogue: nt-def-dual-m-d-of-a-finite-g-s-module. -/
abbrev sUnitsRep : Rep.{u} ℤ (GaloisGroupRamifiedIn K S) :=
  Rep.ofMulDistribMulAction (GaloisGroupRamifiedIn K S) (sUnitsLimit K S)

/-- `M^D = Hom(M, E_S)` with `(σf)(m) = σ f(σ⁻¹m)`.
See more: milne-adt, §4, p. 56, prose.
Catalogue: nt-def-dual-m-d-of-a-finite-g-s-module. -/
abbrev sUnitDual (M : Rep.{u} ℤ (GaloisGroupRamifiedIn K S)) :
    Rep.{u} ℤ (GaloisGroupRamifiedIn K S) :=
  (Rep.ihom M).obj (sUnitsRep K S)

end NumberField
