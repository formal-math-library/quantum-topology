import Canon.RepresentationTheory.Homological.GroupCohomology.CupProduct
import Mathlib.GroupTheory.Torsion

universe u

open CategoryTheory

namespace DiscreteRep

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The restriction of a discrete `G`-module `M` to a subgroup `S ≤ G`, a discrete `S`-module.
See more: Milne, *Arithmetic duality theorems*, §1, display (1.1), p. 17.
Catalogue: nt-def-class-formation. -/
def res (S : Subgroup G) (M : DiscreteRep k G) : DiscreteRep k S :=
  ⟨Rep.res S.subtype M.obj, by
    let _ : TopologicalSpace M.obj := ⊥
    exact M.property.comp (continuous_subtype_val.prodMap continuous_id)⟩

/-- The discrete `G/S`-module `M^S` of a discrete `G`-module `M` and a normal subgroup `S`.
See more: Milne, *Arithmetic duality theorems*, §1, prose, before Lemma 1.2, p. 17.
Catalogue: nt-con-fundamental-class. -/
noncomputable def quotientToInvariants (M : DiscreteRep k G) (S : Subgroup G) [S.Normal] :
    DiscreteRep k (G ⧸ S) :=
  ⟨M.obj.quotientToInvariants S, by
    let _ : TopologicalSpace M.obj := ⊥
    let _ : TopologicalSpace (M.obj.quotientToInvariants S) := ⊥
    have : DiscreteTopology (M.obj.quotientToInvariants S) := ⟨rfl⟩
    refine continuous_prod_of_discrete_right.2 fun x =>
      (QuotientGroup.isQuotientMap_mk S).continuous_iff.2 (continuous_discrete_rng.2 fun b => ?_)
    have h : Continuous fun g : G => M.obj.ρ g (x : M.obj) :=
      M.property.comp (continuous_id.prodMk continuous_const)
    have h2 : IsOpen ((fun g : G => M.obj.ρ g (x : M.obj)) ⁻¹' {(b : M.obj)}) :=
      h.isOpen_preimage _ trivial
    convert h2 using 1
    exact Set.ext fun g => Subtype.ext_iff⟩

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The map `Hⁿ(H, B) → Hⁿ(G, A)` on continuous cohomology induced by a continuous homomorphism
`f : G → H` and a `G`-map `φ : B → A` (`B` a `G`-module through `f`), on cochains
`x ↦ φ ∘ x ∘ fⁿ`: restriction, inflation and functoriality in the module are special cases.
See more: Milne, *Arithmetic duality theorems*, §1, display (1.1), p. 17.
Catalogue: nt-def-class-formation. -/
noncomputable def cohomologyMap {A : DiscreteRep k G} {B : DiscreteRep k H} (f : G →ₜ* H)
    (φ : Rep.res f.toMonoidHom B.obj ⟶ A.obj) (n : ℕ) : B.cohomology n ⟶ A.cohomology n :=
  letI : TopologicalSpace A.obj := ⊥
  letI : TopologicalSpace B.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  haveI : DiscreteTopology B.obj := ⟨rfl⟩
  haveI : ContinuousConstSMul k A.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  haveI : ContinuousConstSMul k B.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  HomologicalComplex.homologyMap (ContinuousCohomology.inhomogeneousCochainsMap A.obj A.property
    B.property f φ continuous_of_discreteTopology) n

/-- The inflation map `Inf : Hⁿ(G/S, M^S) → Hⁿ(G, M)` of a normal subgroup `S ≤ G`.
See more: Milne, *Arithmetic duality theorems*, §1, prose, before Lemma 1.2, p. 17.
Catalogue: nt-con-fundamental-class. -/
noncomputable def inflation (M : DiscreteRep k G) (S : Subgroup G) [S.Normal] (n : ℕ) :
    (M.quotientToInvariants S).cohomology n ⟶ M.cohomology n :=
  cohomologyMap ⟨QuotientGroup.mk' S, QuotientGroup.continuous_mk⟩
    (Rep.ofHom (M.obj.ρ.quotientToInvariants_lift S)) n

end DiscreteRep

/-- A *class formation* `(G, C, (inv_U)_U)`: a profinite group `G`, a discrete `G`-module `C` and
isomorphisms `inv_U : H²(U, C) ≅ ℚ/ℤ` for the open subgroups `U`, such that (1.1a)
`H¹(U, C) = 0` for every open `U`, and (1.1b) `inv_V ∘ Res_{V,U} = (U : V) · inv_U` for open
`V ⊆ U`.
See more: Milne, *Arithmetic duality theorems*, §1, display (1.1), p. 17.
Catalogue: nt-def-class-formation. -/
structure ClassFormation (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (C : DiscreteRep ℤ G) where
  /-- The invariant map `inv_U : H²(U, C) ≅ ℚ/ℤ`. -/
  inv : ∀ U : OpenSubgroup G,
    ((C.res (U : Subgroup G)).cohomology 2) ≃+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
  /-- (1.1a) `H¹(U, C) = 0`. -/
  subsingleton_h1 : ∀ U : OpenSubgroup G, Subsingleton ((C.res (U : Subgroup G)).cohomology 1)
  /-- (1.1b) `inv_V (Res x) = (U : V) · inv_U x`. -/
  inv_res : ∀ (U V : OpenSubgroup G) (h : (V : Subgroup G) ≤ U) x,
    inv V ((DiscreteRep.cohomologyMap (A := C.res V) (B := C.res U)
      ⟨Subgroup.inclusion h, continuous_subtype_val.subtype_mk _⟩ (𝟙 _) 2).hom x) =
      (V : Subgroup G).relIndex U • inv U x

/-- A *`P`-class formation*, `P` a set of primes: as a class formation, but each
`inv_U : H²(U, C) → ℚ/ℤ` is only injective, and (a) for open `V ⊴ U`,
`inv_U ∘ Inf : H²(U/V, C^V) → ℚ/ℤ` is a bijection onto `(U : V)⁻¹ℤ/ℤ`; (b) for `ℓ ∈ P`,
`inv_U` maps `H²(U, C)(ℓ)` onto `(ℚ/ℤ)(ℓ)`. `P` all primes: a class formation; `P = ∅`:
an Artin–Tate class formation.
See more: Milne, *Arithmetic duality theorems*, §1, 'A generalization', unnumbered, prose, p. 25.
Catalogue: nt-def-p-class-formation. -/
structure PClassFormation (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (C : DiscreteRep ℤ G) (P : Set Nat.Primes) where
  /-- The invariant map `inv_U : H²(U, C) → ℚ/ℤ`. -/
  inv : ∀ U : OpenSubgroup G,
    ((C.res (U : Subgroup G)).cohomology 2) →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
  injective_inv : ∀ U, Function.Injective (inv U)
  /-- (1.1a) `H¹(U, C) = 0`. -/
  subsingleton_h1 : ∀ U : OpenSubgroup G, Subsingleton ((C.res (U : Subgroup G)).cohomology 1)
  /-- (1.1b) `inv_V (Res x) = (U : V) · inv_U x`. -/
  inv_res : ∀ (U V : OpenSubgroup G) (h : (V : Subgroup G) ≤ U) x,
    inv V ((DiscreteRep.cohomologyMap (A := C.res V) (B := C.res U)
      ⟨Subgroup.inclusion h, continuous_subtype_val.subtype_mk _⟩ (𝟙 _) 2).hom x) =
      (V : Subgroup G).relIndex U • inv U x
  /-- (a) `inv_{U/V} : H²(U/V, C^V) ≅ (U : V)⁻¹ℤ/ℤ` for `V ⊴ U`. -/
  inv_inflation : ∀ (U V : OpenSubgroup G) (_ : (V : Subgroup G) ≤ U)
    [((V : Subgroup G).subgroupOf U).Normal],
    Function.Injective
      (fun x => inv U (((C.res U).inflation ((V : Subgroup G).subgroupOf U) 2).hom x)) ∧
      Set.range (fun x => inv U (((C.res U).inflation ((V : Subgroup G).subgroupOf U) 2).hom x)) =
        {y | (V : Subgroup G).relIndex U • y = 0}
  /-- (b) `H²(U, C)(ℓ) → (ℚ/ℤ)(ℓ)` is onto for `ℓ ∈ P`. -/
  primary_mem_range : ∀ (U : OpenSubgroup G) (ℓ : Nat.Primes), ℓ ∈ P →
    ∀ y ∈ AddCommGroup.primaryComponent (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ℓ, ∃ x, inv U x = y

namespace ClassFormation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {C : DiscreteRep ℤ G} (F : ClassFormation G C)

/-- The invariant map `inv_G : H²(G, C) → ℚ/ℤ` relative to `G` itself: `inv_⊤` after the
identification `H²(G, C) = H²(⊤, C)`.
See more: Milne, *Arithmetic duality theorems*, §1, display (1.1), p. 17.
Catalogue: nt-def-class-formation. -/
noncomputable def invTop : C.cohomology 2 →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  (F.inv ⊤).toAddMonoidHom.comp (DiscreteRep.cohomologyMap (A := C.res ⊤) (B := C)
    ⟨(⊤ : Subgroup G).subtype, continuous_subtype_val⟩ (𝟙 _) 2).hom.toAddMonoidHom

open scoped Classical in
/-- The *fundamental class* `u_{G/U} ∈ H²(G/U, C^U)` of an open normal subgroup `U` of index
`n`: the unique class with `inv_G (Inf u_{G/U}) = 1/n`, i.e. `inv_{G/U} (u_{G/U}) = 1/n`.
See more: Milne, *Arithmetic duality theorems*, §1, prose, before Lemma 1.2, p. 17.
Catalogue: nt-con-fundamental-class. -/
noncomputable def fundamentalClass (U : OpenSubgroup G) [(U : Subgroup G).Normal] :
    (C.quotientToInvariants U).cohomology 2 :=
  if h : ∃ u, F.invTop ((C.inflation U 2).hom u) = (((U : Subgroup G).index : ℚ)⁻¹ : ℚ) then
    h.choose
  else 0

/-- The *duality map* `α⁰(G, M) : Hom_G(M, C) → H²(G, M)^*`, `f ↦ (x ↦ inv_G (f_* x))`: the
pairing `Ext⁰_G(M, C) × H²(G, M) → H²(G, C) ≅ ℚ/ℤ`. For `M = ℤ` it is `C^G → H²(G, ℤ)^*`.
See more: Milne, *Arithmetic duality theorems*, §1, prose, before Lemma 1.7, p. 20.
Catalogue: nt-con-duality-maps-r-g-m. -/
noncomputable def dualityMapZero (M : DiscreteRep ℤ G) (f : M ⟶ C) :
    M.cohomology 2 →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  F.invTop.comp (DiscreteRep.cohomologyMap (ContinuousMonoidHom.id G) f.hom 2).hom.toAddMonoidHom

end ClassFormation

/-- The topology of the *dual module* `M⁰ = Hom(M, C)` (Mathlib's `(Rep.ihom M).obj C`, with
`(g φ)(m) = g φ(g⁻¹ m)`): pointwise convergence, i.e. induced by `M⁰ ⊆ C^M`. Without it the same
`G`-module is the source's `M'`.
See more: Milne, *Arithmetic duality theorems*, §8, unnumbered, prose introducing 'The duality
theorem', p. 105.
Catalogue: nt-def-dual-module-m-0-or-m. -/
@[instance_reducible]
def Rep.dualModuleTopology {k : Type} [CommRing k] {Γ : Type} [Group Γ] (M C : Rep k Γ)
    [TopologicalSpace C] : TopologicalSpace ((Rep.ihom M).obj C) :=
  TopologicalSpace.induced (fun φ : M.V →ₗ[k] C.V => (φ : M → C)) inferInstance
