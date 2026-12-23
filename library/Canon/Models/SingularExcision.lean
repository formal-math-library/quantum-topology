import Canon.Models.SmallChains
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The excision theorem for singular homology

Let `S` and `T` be subsets of a space `E`. Write `C(S + T)` for the chains on the singular simplices
of `E` that are contained in `S` or in `T`. In every degree these simplices are obtained by gluing
the simplices of `S` to those of `T` along the simplices of `S ∩ T`, and therefore
`C(T) / C(S ∩ T) ≅ C(S + T) / C(S)`. No hypothesis on `S` and `T` is needed for this.

If moreover the interiors of `S` and `T` cover `E`, then `C(S + T) → C(E)` is a quasi-isomorphism by
the theorem on small simplices, and the five lemma gives the same for
`C(S + T) / C(S) → C(E) / C(S)`. The composite of the two maps is the one induced by the inclusion
of pairs `(T, S ∩ T) → (E, S)`, so that inclusion is an isomorphism on homology.

## Main results

* `SingularExcision.isIso_relToSmallRel`: the isomorphism `C(T) / C(S ∩ T) ≅ C(S + T) / C(S)`.
* `SingularExcision.isIso_singularHomologyMap_pairIncl`: excision for two sets whose interiors
  cover the space. `SingularExcision.isIso_singularHomologyMap_pairIncl_compl` is the version in
  which one removes a set whose closure lies in the interior of the subspace.
* `SingularExcision.isIso_singularHomologyMap_inclU`,
  `SingularExcision.isIso_singularHomologyMap_inclV`: both excision maps used to define a local
  degree are isomorphisms.
-/

universe u

noncomputable section

open CategoryTheory Limits
open AlgebraicTopology Simplicial Opposite

namespace SingularExcision

section Chains

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]
  [HasCoproducts.{u} 𝒜] (G : 𝒜)

/-- A degreewise injective map of simplicial sets induces a monomorphism on chains. -/
theorem mono_chainComplexMap {K L : SSet.{u}} (g : K ⟶ L)
    (inj : ∀ k, Function.Injective (g.app k)) :
    Mono (SSet.chainComplexMap g G) := by
  refine SingularHomology.mono_chainComplexMap G g ?_
  intro m
  exact inj (op ⦋m⦌)

/-- An injective continuous map is injective on singular simplices. -/
theorem toSSet_map_app_injective {Y Z : TopCat.{u}} (g : Y ⟶ Z)
    (inj : Function.Injective g) (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((TopCat.toSSet.map g).app k) :=
  fun _ _ e => SingularHomology.injective_toSSet_map_app g inj k e

omit [HasCoproducts 𝒜] in
/-- The short exact sequence formed by a monomorphism of chain complexes and its cokernel. -/
theorem shortExact_cokernel {K L : ChainComplex 𝒜 ℕ} (i : K ⟶ L) [Mono i] :
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
  ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel i)

variable (E : TopCat.{u}) (S T : Set E)

/-- The inclusion of a subset, carrying the subspace topology, into the whole space. -/
abbrev subspaceι {Z : TopCat.{u}} (W : Set Z) :
    TopCat.of W ⟶ Z := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The chain map `C(W) → C(Z)` coming from the inclusion of a subset `W` of `Z`. -/
abbrev chainsIncl (Z : TopCat.{u}) (W : Set Z) :
    (TopCat.toSSet.obj (TopCat.of W)).chainComplex G ⟶ (TopCat.toSSet.obj Z).chainComplex G :=
  SSet.chainComplexMap (TopCat.toSSet.map (subspaceι W)) G

/-- `C(W) → C(Z)` is a monomorphism. -/
theorem mono_chainsIncl (Z : TopCat.{u}) (W : Set Z) : Mono (chainsIncl G Z W) := by
  refine mono_chainComplexMap G _ fun m => ?_
  exact toSSet_map_app_injective (subspaceι W) Subtype.val_injective m

/-- The image in the ambient space of a singular simplex of `W` has all its values in `W`. -/
theorem range_simplex_subset {Z : TopCat.{u}} (W : Set Z) {k : SimplexCategoryᵒᵖ}
    (s : (TopCat.toSSet.obj (TopCat.of W)).obj k) :
    Set.range (Z.toSSetObjEquiv k ((TopCat.toSSet.map (subspaceι W)).app k s)) ⊆ W := by
  rintro _ ⟨v, rfl⟩
  exact SingularHomology.range_toSSetObjEquiv_map_subspaceι W k s (Set.mem_range_self v)

/-- A singular simplex whose values all lie in `W` comes from a simplex of `W`. -/
theorem exists_simplex_of_range_subset {Y : TopCat.{u}} (W : Set Y) {k : SimplexCategoryᵒᵖ}
    (r : (TopCat.toSSet.obj Y).obj k) (hr : Set.range (Y.toSSetObjEquiv k r) ⊆ W) :
    ∃ s, (TopCat.toSSet.map (subspaceι W)).app k s = r := by
  obtain ⟨s, hs⟩ := SingularHomology.exists_toSSet_map_subspaceι_app_eq W k r hr
  exact ⟨s, hs⟩

/-- The simplicial set of those singular simplices of `E` that lie in `S` or in `T`. -/
abbrev smallSSet : SSet.{u} :=
  (TopCat.smallSimplices E ![S, T] : SSet.{u})

/-- The small chains included in all chains, `C(S + T) → C(E)`. -/
abbrev smallChainsι :
    (smallSSet E S T).chainComplex G ⟶ (TopCat.toSSet.obj E).chainComplex G :=
  SSet.chainComplexMap (TopCat.smallSimplices E ![S, T]).ι G

/-- The simplices of `S` and those of `T` are small for the family `{S, T}`. -/
theorem range_toSSet_map_le (i : Fin 2) :
    SSet.Subcomplex.range (TopCat.toSSet.map (subspaceι (![S, T] i))) ≤
      TopCat.smallSimplices E ![S, T] := by
  intro k r hr
  obtain ⟨s, rfl⟩ := hr
  exact ⟨i, range_simplex_subset (![S, T] i) s⟩

/-- The simplices of `S`, viewed as small simplices. -/
def liftLeft : TopCat.toSSet.obj (TopCat.of S) ⟶ smallSSet E S T :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (subspaceι S)) (range_toSSet_map_le E S T 0)

/-- The simplices of `T`, viewed as small simplices. -/
def liftRight : TopCat.toSSet.obj (TopCat.of T) ⟶ smallSSet E S T :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (subspaceι T)) (range_toSSet_map_le E S T 1)

/-- The chain map `C(S) → C(S + T)`. -/
def chainsInl :
    (TopCat.toSSet.obj (TopCat.of S)).chainComplex G ⟶ (smallSSet E S T).chainComplex G :=
  SSet.chainComplexMap (liftLeft E S T) G

/-- The chain map `C(T) → C(S + T)`. -/
def chainsInr :
    (TopCat.toSSet.obj (TopCat.of T)).chainComplex G ⟶ (smallSSet E S T).chainComplex G :=
  SSet.chainComplexMap (liftRight E S T) G

/-- `C(S) → C(E)` factors through `C(S + T)`. -/
theorem chainsInl_comp_smallChainsι : chainsInl G E S T ≫ smallChainsι G E S T =
    chainsIncl G E S := by
  exact (Functor.map_comp _ _ _).symm

/-- `C(T) → C(E)` factors through `C(S + T)`. -/
theorem chainsInr_comp_smallChainsι : chainsInr G E S T ≫ smallChainsι G E S T =
    chainsIncl G E T := by
  exact (Functor.map_comp _ _ _).symm

/-- Since `C(S) → C(E)` is a monomorphism, so is `C(S) → C(S + T)`. -/
theorem mono_chainsInl : Mono (chainsInl G E S T) := by
  haveI : Mono (chainsIncl G E S) := mono_chainsIncl G E S
  exact mono_of_mono_fac (chainsInl_comp_smallChainsι G E S T)

/-- `S ∩ T` as a subset of the space `T`. -/
abbrev interIn : Set (TopCat.of T) := {t | t.1 ∈ S}

/-- The inclusion `S ∩ T → S` as a continuous map. -/
abbrev interι :
    TopCat.of (interIn E S T) ⟶ TopCat.of S :=
  TopCat.ofHom
    ⟨fun z => ⟨z.1.1, z.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- The chain map `C(S ∩ T) → C(S)`. -/
abbrev chainsInter :
    (TopCat.toSSet.obj (TopCat.of (interIn E S T))).chainComplex G ⟶
      (TopCat.toSSet.obj (TopCat.of S)).chainComplex G :=
  SSet.chainComplexMap (TopCat.toSSet.map (interι E S T)) G

/-- The simplices of `S` and of `T` together make up the small simplices, and their common part
consists of the simplices of `S ∩ T`. -/
theorem isUnionSquare_smallSSet :
    SingularHomology.IsUnionSquare
      (TopCat.toSSet.map (subspaceι (interIn E S T))) (TopCat.toSSet.map (interι E S T))
      (liftRight E S T) (liftLeft E S T) where
  comm := rfl
  injective_iB _ :=
    toSSet_map_app_injective _ (fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun z => z.1) e))) _
  injective_jA _ _ _ e := by
    exact toSSet_map_app_injective (subspaceι T) Subtype.val_injective _
      (congrArg Subtype.val e)
  injective_jB _ _ _ e := by
    exact toSSet_map_app_injective (subspaceι S) Subtype.val_injective _
      (congrArg Subtype.val e)
  exists_of_eq _ b a e := by
    -- `a` and `b` are the same simplex of `E`, hence `b` has its values in `S` as well
    have hE := congrArg Subtype.val e
    obtain ⟨c, hc⟩ := exists_simplex_of_range_subset (interIn E S T) b (by
      rintro _ ⟨v, rfl⟩
      exact range_simplex_subset S a ⟨v, congrArg (fun r => E.toSSetObjEquiv _ r v) hE.symm⟩)
    refine ⟨c, hc, toSSet_map_app_injective (subspaceι S) Subtype.val_injective _ ?_⟩
    exact (congrArg ((TopCat.toSSet.map (subspaceι T)).app _) hc).trans hE
  exists_or _ r := by
    obtain ⟨j, hj⟩ := r.2
    fin_cases j
    · obtain ⟨a, ha⟩ := exists_simplex_of_range_subset S r.1 hj
      refine Or.inr ⟨a, ?_⟩
      exact Subtype.ext ha
    · obtain ⟨b, hb⟩ := exists_simplex_of_range_subset T r.1 hj
      refine Or.inl ⟨b, ?_⟩
      exact Subtype.ext hb

/-- Both ways of mapping `C(S ∩ T)` to `C(S + T)` agree. -/
theorem chainsInter_comp_chainsInl : chainsIncl G (TopCat.of T) (interIn E S T) ≫
      chainsInr G E S T = chainsInter G E S T ≫ chainsInl G E S T := by
  have sq := (isUnionSquare_smallSSet E S T).isPushout_chainComplexMap G
  exact sq.w

/-- Both ways of mapping `C(S ∩ T)` to `C(E)` agree. -/
theorem chainsInter_comp_chainsIncl : chainsIncl G (TopCat.of T) (interIn E S T) ≫
      chainsIncl G E T = chainsInter G E S T ≫ chainsIncl G E S :=
  calc chainsIncl G (TopCat.of T) (interIn E S T) ≫ chainsIncl G E T
      = (chainsIncl G (TopCat.of T) (interIn E S T) ≫ chainsInr G E S T) ≫
          smallChainsι G E S T := by
        rw [Category.assoc, chainsInr_comp_smallChainsι G E S T]
    _ = chainsInter G E S T ≫ chainsIncl G E S := by
        rw [chainsInter_comp_chainsInl G E S T, Category.assoc,
          chainsInl_comp_smallChainsι G E S T]

/-- The map `C(T) / C(S ∩ T) → C(S + T) / C(S)` between quotients. -/
def relToSmallRel :
    cokernel (chainsIncl G (TopCat.of T) (interIn E S T)) ⟶ cokernel (chainsInl G E S T) :=
  cokernel.map _ _ (chainsInter G E S T) (chainsInr G E S T)
    (chainsInter_comp_chainsInl G E S T)

/-- The map `C(S + T) / C(S) → C(E) / C(S)` between quotients. -/
def smallRel :
    cokernel (chainsInl G E S T) ⟶ cokernel (chainsIncl G E S) :=
  cokernel.map _ _ (𝟙 _) (smallChainsι G E S T)
    ((chainsInl_comp_smallChainsι G E S T).trans (Category.id_comp _).symm)

/-- The map `C(T) / C(S ∩ T) → C(S + T) / C(S)` is an isomorphism for all subsets `S` and `T`. -/
theorem isIso_relToSmallRel : IsIso (relToSmallRel G E S T) := by
  have sq := isUnionSquare_smallSSet E S T
  exact sq.isIso_cokernel_map G

/-- If `C(S + T) → C(E)` is a quasi-isomorphism, then so is the map it induces on the quotients by
`C(S)`. -/
theorem quasiIso_smallRel (hq : QuasiIso (smallChainsι G E S T)) :
    QuasiIso (smallRel G E S T) := by
  haveI := mono_chainsInl G E S T
  haveI := mono_chainsIncl G E S
  have w : chainsInl G E S T ≫ smallChainsι G E S T = 𝟙 _ ≫ chainsIncl G E S :=
    (chainsInl_comp_smallChainsι G E S T).trans (Category.id_comp _).symm
  exact SingularHomology.quasiIso_cokernel_map (chainsInl G E S T) (chainsIncl G E S) (𝟙 _)
    (smallChainsι G E S T) w inferInstance hq

/-- The map `C(T) / C(S ∩ T) → C(E) / C(S)` factors through `C(S + T) / C(S)` as the two maps
above. -/
theorem cokernel_map_eq :
    cokernel.map _ _ (chainsInter G E S T) (chainsIncl G E T)
        (chainsInter_comp_chainsIncl G E S T) =
      relToSmallRel G E S T ≫ smallRel G E S T := by
  apply coequalizer.hom_ext
  simp only [smallRel, relToSmallRel, Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc]
  rw [← Category.assoc, chainsInr_comp_smallChainsι G E S T]

end Chains

section Cover

variable (E : TopCat.{u}) (S T : Set E)

/-- If the interiors of `S` and `T` cover the space, so do those of the family `![S, T]`. -/
theorem iUnion_interior_pair (cov : interior S ∪ interior T = Set.univ) :
    ⋃ i, interior (![S, T] i) = Set.univ := by
  refine Eq.trans ?_ cov
  ext z
  simp [Fin.exists_fin_two]

/-- If `closure N ⊆ interior S`, the interiors of `S` and of the complement of `N` cover the
space. -/
theorem interior_union_interior_compl (N : Set E) (hN : closure N ⊆ interior S) :
    interior S ∪ interior Nᶜ = Set.univ := by
  rw [interior_compl]
  refine Set.eq_univ_of_forall fun z => ?_
  by_cases hz : z ∈ closure N
  · exact Set.mem_union_left _ (hN hz)
  · exact Set.mem_union_right _ hz

end Cover

section ModuleCat

variable (k : Type u) [CommRing k]
variable (X : TopCat.{u}) (S T : Set X)

/-- The map of relative singular chain complexes induced by a map of pairs. -/
def relMap {a b : TopPair.{u}} (m : a ⟶ b) :
    TopPair.singularChainComplex k a ⟶ TopPair.singularChainComplex k b :=
  cokernel.map _ _ ((TopCat.singularChainComplex k).map m.hom.left)
    ((TopCat.singularChainComplex k).map m.hom.right) (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      rw [TopPair.Hom.w])

/-- The inclusion `(T, S ∩ T) → (X, S)` as a map of pairs. -/
def pairIncl :
    TopPair.ofSubset (interIn X S T) ⟶ TopPair.ofSubset S :=
  TopPair.ofHom (subspaceι T) (interι X S T) rfl

/-- Excision for chains: the inclusion `(T, S ∩ T) → (X, S)` is a quasi-isomorphism on relative
chains as soon as the interiors of `S` and `T` cover `X`. -/
theorem quasiIso_relMap_pairIncl (cov : interior S ∪ interior T = Set.univ) :
    QuasiIso (relMap k (pairIncl X S T)) := by
  have hq := SmallChains.quasiIso_smallChainComplexι k X ![S, T]
    (iUnion_interior_pair X S T cov)
  have hsecond := quasiIso_smallRel (ModuleCat.of k k) X S T hq
  have hfirst := isIso_relToSmallRel (ModuleCat.of k k) X S T
  change QuasiIso (cokernel.map _ _
    (chainsInter (ModuleCat.of k k) X S T) (chainsIncl (ModuleCat.of k k) X T)
    (chainsInter_comp_chainsIncl _ X S T))
  rw [cokernel_map_eq]
  infer_instance

/-- Excision: the inclusion `(T, S ∩ T) → (X, S)` induces isomorphisms on singular homology when
the interiors of `S` and `T` cover `X`. -/
theorem isIso_singularHomologyMap_pairIncl (cov : interior S ∪ interior T = Set.univ)
    (i : ℕ) : IsIso (TopPair.singularHomologyMap k (pairIncl X S T) i) := by
  have hrel := quasiIso_relMap_pairIncl k X S T cov
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap (relMap k (pairIncl X S T)) i))

/-- Classical excision: removing from the pair `(X, S)` a set `N` with `closure N ⊆ interior S`
does not change the homology. -/
theorem isIso_singularHomologyMap_pairIncl_compl (N : Set X)
    (hN : closure N ⊆ interior S) (i : ℕ) :
    IsIso (TopPair.singularHomologyMap k (pairIncl X S Nᶜ) i) := by
  have cov := interior_union_interior_compl X S N hN
  exact isIso_singularHomologyMap_pairIncl k X S Nᶜ cov i

end ModuleCat

section LocalDegree

variable {d : ℕ} {g : _} {p : _} (L : @TopCat.LocalDegreeData d g p)

/-- If `O` is an open set of a `T₁` space and `a ∈ O`, the interiors of `O` and of the complement
of `a` cover the space. -/
theorem interior_compl_singleton_union {Z : Type*} [TopologicalSpace Z] [T1Space Z]
    {a : Z} {O : Set Z} (hO : IsOpen O) (ha : a ∈ O) :
    interior ({a}ᶜ : Set Z) ∪ interior O = Set.univ := by
  rw [hO.interior_eq, isOpen_compl_singleton.interior_eq]
  refine Set.eq_univ_of_forall fun z => ?_
  by_cases hz : z = a
  · rw [hz]
    exact Set.mem_union_right _ ha
  · exact Set.mem_union_left _ (Set.mem_compl_singleton_iff.2 hz)

/-- The excision map of local degree data around the source point `p` is an isomorphism. -/
theorem isIso_singularHomologyMap_inclU (i : ℕ) :
    IsIso (TopPair.singularHomologyMap ℤ L.inclU i) := by
  refine isIso_singularHomologyMap_pairIncl ℤ _ {p}ᶜ L.U ?_ i
  exact interior_compl_singleton_union L.isOpen_U L.mem_U

/-- The excision map of local degree data around the target point `g p` is an isomorphism. -/
theorem isIso_singularHomologyMap_inclV (i : ℕ) :
    IsIso (TopPair.singularHomologyMap ℤ L.inclV i) := by
  refine isIso_singularHomologyMap_pairIncl ℤ _ {g p}ᶜ L.V ?_ i
  exact interior_compl_singleton_union L.isOpen_V (L.mapsTo L.mem_U)

end LocalDegree

end SingularExcision
