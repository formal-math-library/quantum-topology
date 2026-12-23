import Canon.NumberTheory.PAdicHodge.Sen.CyclotomicTower
import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Filtration
import Canon.NumberTheory.PAdicHodge.Semilinear
import Canon.RepresentationTheory.Semilinear.Basic
import Mathlib.Algebra.Module.Lattice
import Mathlib.Algebra.Ring.Action.Invariant
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.Group.Quotient

universe u v

open CategoryTheory IntermediateField

noncomputable section

variable (p : ℕ) (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]

set_option quotPrecheck false in
local notation "𝐇" => (pPowCyclotomic p K Kbar).fixingSubgroup

/-- `H_K = Gal(K̄/K_∞)` is normal in `G_K`: every `σ ∈ G_K` maps `K_∞ = K(μ_{p^∞})` into itself.
This is the typing prerequisite of `Γ_K = G_K ⧸ H_K` (the standing setup of Brinon–Conrad §15.2,
`H_K = ker(G_K → Γ_K)`), not a stated result.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 284, prose.
Catalogue: nt-con-the-subring-l-dr-of-b-dr. -/
instance IntermediateField.pPowCyclotomic_fixingSubgroup_normal : (𝐇).Normal where
  conj_mem τ hτ σ := by
    have hmap : ∀ x ∈ pPowCyclotomic p K Kbar, σ⁻¹ x ∈ pPowCyclotomic p K Kbar := fun x hx => by
      have hx' : σ⁻¹ x ∈ (pPowCyclotomic p K Kbar).map (σ⁻¹ : Gal(Kbar/K)).toAlgHom := ⟨x, hx, rfl⟩
      rw [pPowCyclotomic, adjoin_map] at hx'
      refine adjoin.mono K _ _ ?_ hx'
      rintro _ ⟨y, ⟨n, hn⟩, rfl⟩
      exact ⟨n, by rw [← map_pow, hn, map_one]⟩
    rw [mem_fixingSubgroup_iff] at hτ ⊢
    intro y hy
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτ _ (hmap y hy)]
    exact AlgEquiv.apply_symm_apply σ y

/-- A `G`-stable subring `S` of a topological `G`-ring on which `G` acts continuously.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.2.3.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
instance IsInvariantSubring.continuousSMul {G A : Type*} [Monoid G] [TopologicalSpace G] [Ring A]
    [TopologicalSpace A] [MulSemiringAction G A] [ContinuousSMul G A] (S : Subring A)
    [IsInvariantSubring G S] : ContinuousSMul G S :=
  ⟨(continuous_smul.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk fun q : G × S => (q.1 • q.2).2⟩

/-- `G/H` acts continuously on `A^H` (quotient topology), `H` normal, if `G` does on `A`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.2.3.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
instance FixedPoints.continuousSMul_quotient {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommRing A] [TopologicalSpace A] [MulSemiringAction G A]
    [ContinuousSMul G A] (H : Subgroup G) [H.Normal] : ContinuousSMul (G ⧸ H) (subring A H) where
  continuous_smul := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    exact (continuous_smul.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk
      fun q : G × subring A H => ((QuotientGroup.mk q.1 : G ⧸ H) • q.2).2

section Rings

variable {B : Type*} [CommRing B] [MulSemiringAction Gal(Kbar/K) B] (Bplus : Subring B)
  [IsInvariantSubring Gal(Kbar/K) Bplus]

/-- `L_dR = B_dR^{H_K}`, the `H_K`-invariants of `B = B_dR`, `H_K = Gal(K̄/K_∞)`; `Γ_K = G_K/H_K`
acts on it. It is `L_dR⁺[1/t]`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 284, prose.
Catalogue: nt-con-the-subring-l-dr-of-b-dr. -/
abbrev FixedPoints.cyclotomicSubring (B : Type*) [CommRing B] [MulSemiringAction Gal(Kbar/K) B] :
    Subring B :=
  FixedPoints.subring B 𝐇

/-- `L_dR⁺ = (B_dR⁺)^{H_K}`, the `H_K`-invariants of `B⁺ = Bplus` (`Γ_K = G_K/H_K` acts on it).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 266, opening clause of Lemma 15.2.1.
Catalogue: nt-con-the-ring-of-h-k-invariants-l-dr-of-b-dr. -/
abbrev FixedPoints.cyclotomicSubringPlus : Subring Bplus :=
  FixedPoints.subring Bplus 𝐇

/-- The de Rham topology `τ_dR` on `K_∞[[t]]`, for its realisation `ι : K_∞[[t]] → L_dR⁺` through
a chosen `t`: the topology induced from `L_dR⁺` (the subspace topology of `B_dR⁺`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §15.3, unnumbered, p. 271.
Catalogue: nt-def-the-de-rham-topology-on-k-infty-t. -/
@[instance_reducible]
def PowerSeries.deRhamTopology [TopologicalSpace B]
    (ι : PowerSeries (pPowCyclotomic p K Kbar) →+*
      FixedPoints.cyclotomicSubringPlus p K Kbar Bplus) :
    TopologicalSpace (PowerSeries (pPowCyclotomic p K Kbar)) :=
  TopologicalSpace.induced ι inferInstance

end Rings

/-- `Rep_A(G)`: finitely generated `A`-modules with a continuous `G`-semilinear action (Canon's
`SemilinearRep`, module topology), `A` a topological `G`-ring; `Rep_{B_dR⁺}(G_K)` for `A = B_dR⁺`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.2.3.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
structure SemilinearRepCat (G : Type u) (A : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [MulSemiringAction G A] [ContinuousSMul G A] where
  /-- The underlying module. -/
  carrier : Type v
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module A carrier]
  [isTopologicalSpace : TopologicalSpace carrier]
  [isModuleTopology : IsModuleTopology A carrier]
  /-- The continuous semilinear action of `G`. -/
  rep : SemilinearRep G A carrier

namespace SemilinearRepCat
variable {G : Type u} {A : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [MulSemiringAction G A]
  [ContinuousSMul G A]

/-- An object of `Rep_A(G)` is used as its underlying module. -/
instance : CoeSort (SemilinearRepCat G A) (Type v) := ⟨carrier⟩
attribute [instance] isAddCommGroup isModule isTopologicalSpace isModuleTopology

/-- A morphism of `Rep_A(G)`: a `G`-equivariant `A`-linear map (automatically continuous).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.2.3.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
@[ext] structure Hom (X Y : SemilinearRepCat G A) where
  /-- The underlying `A`-linear map. -/
  hom : X →ₗ[A] Y
  /-- `G`-equivariance. -/
  comm (g : G) (x : X) : hom (X.rep.act g x) = Y.rep.act g (hom x)

/-- The category `Rep_A(G)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.2.3.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
instance : Category (SemilinearRepCat G A) where
  Hom := Hom
  id _ := ⟨.id, fun _ _ => rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun γ m => by
    change g.hom (f.hom _) = _
    rw [f.comm, g.comm]; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end SemilinearRepCat

/-- `Rep_{L_dR⁺}(Γ_K)`: `Rep_A(Γ_K)` for `A = L_dR⁺ = (B⁺)^{H_K}` and `Γ_K = G_K/H_K`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.2.3.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
abbrev SemilinearRepCat.cyclotomic {B : Type u} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [MulSemiringAction Gal(Kbar/K) B] [ContinuousSMul Gal(Kbar/K) B]
    (Bplus : Subring B) [IsInvariantSubring Gal(Kbar/K) Bplus] :=
  SemilinearRepCat (Gal(Kbar/K) ⧸ 𝐇) (FixedPoints.subring Bplus 𝐇)

/-- `W` has a `G`-stable lattice over `B⁺ ⊆ B`: a finite free `B⁺`-submodule `Λ` spanning `W` over
`B`, with `G × Λ → Λ` continuous for the module topology of `Λ`. (A lattice makes `W` finite.)
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.4.8.
Catalogue: nt-def-the-category-rep-b-dr-g-k. -/
def SemilinearModuleCat.hasContinuousLattice (G : Type*) {B : Type u} [Group G] [TopologicalSpace G]
    [CommRing B] [TopologicalSpace B] [MulSemiringAction G B] (Bplus : Subring B) :
    ObjectProperty (SemilinearModuleCat B G) := fun W =>
  ∃ Λ : Submodule Bplus W, Λ.IsLattice B ∧ Module.Free Bplus Λ ∧
    ∃ hΛ : ∀ (g : G), ∀ x ∈ Λ, W.act g x ∈ Λ,
      @Continuous (G × Λ) Λ (@instTopologicalSpaceProd G Λ _ (moduleTopology Bplus Λ))
        (moduleTopology Bplus Λ) fun q => ⟨W.act q.1 q.2, hΛ q.1 q.2 q.2.2⟩

/-- `Rep_{B_dR}(G_K)`, the `t`-isogeny category of `Rep_{B_dR⁺}(G_K)`: `(B,G)`-modules with a
continuous `G`-stable `B⁺`-lattice, and all `G`-equivariant `B`-linear maps.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 15.4.8.
Catalogue: nt-def-the-category-rep-b-dr-g-k. -/
abbrev LatticeSemilinearRepCat (G : Type*) {B : Type u} [Group G] [TopologicalSpace G] [CommRing B]
    [TopologicalSpace B] [MulSemiringAction G B] (Bplus : Subring B) :=
  (SemilinearModuleCat.hasContinuousLattice G Bplus).FullSubcategory

/-- `Rep_{L_dR}(Γ_K)`: `Rep_{B_dR}(G_K)` with `L_dR = B^{H_K}`, its subring `L_dR⁺ = B⁺ ∩ L_dR`
and `Γ_K = G_K/H_K` in place of `B_dR`, `B_dR⁺` and `G_K`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 284, prose.
Catalogue: nt-def-the-category-rep-l-dr-k. -/
abbrev LatticeSemilinearRepCat.cyclotomic {B : Type u} [CommRing B] [TopologicalSpace B]
    [MulSemiringAction Gal(Kbar/K) B] (Bplus : Subring B) :=
  LatticeSemilinearRepCat (Gal(Kbar/K) ⧸ 𝐇) (Bplus.comap (FixedPoints.subring B 𝐇).subtype)

end
