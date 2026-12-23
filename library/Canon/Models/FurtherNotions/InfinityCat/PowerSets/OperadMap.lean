import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.Lemmas.FurtherTheory.PrLModules.Projections
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Power sets among presentable infinity-categories

The subsets of a set, ordered by inclusion, are a presentable infinity-category.  A map out of a
product of sets takes a family of subsets to the image of their product, which preserves unions in
each variable.  In this way taking subsets is a map of operads from the sets with the cartesian
product to the presentable infinity-categories.

## Main definitions and results

* `InfinityCat.PowerSets.functor`: the families of sets go to the families of their power sets.
* `InfinityCat.PowerSets.map`, `InfinityCat.PowerSets.isOperadMap_map`: the map of operads.
-/

open CategoryTheory SSet Simplicial Opposite
open scoped Cardinal

noncomputable section

namespace InfinityCat

/-- A monotone map of several variables, on nerves. -/
def piNerveMap {ι : Type} {Q : ι → Type} [∀ i, Preorder (Q i)] {R : Type} [Category.{0} R]
    [Quiver.IsThin R] (g : (∀ i, Q i) → R) (hg : ∀ {x y : ∀ i, Q i}, x ≤ y → (g x ⟶ g y)) :
    piSSet (fun i => nerve (Q i)) ⟶ nerve R where
  app d := ↾fun x => (show ComposableArrows R d.unop.len from
    { obj := fun t => g fun i => (x i).obj t
      map := fun f => hg fun i => leOfHom ((x i).map f)
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ })
  naturality _ _ _ := rfl

/-- The nerve of a thin category whose objects are the families of a product is the product of the
nerves. -/
def piNerveIso {ι : Type} {Q : ι → Type} [∀ i, Preorder (Q i)] {R : Type} [Category.{0} R]
    [Quiver.IsThin R] (e : (∀ i, Q i) ≃ R) (he : ∀ {x y : ∀ i, Q i}, x ≤ y → (e x ⟶ e y))
    (he' : ∀ {a b : R}, (a ⟶ b) → e.symm a ≤ e.symm b) :
    piSSet (fun i => nerve (Q i)) ≅ nerve R where
  hom := piNerveMap e he
  inv := piSSetLift fun i => nerveMap
    { obj := fun a => e.symm a i
      map := fun f => homOfLE (he' f i)
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  hom_inv_id := piSSet_hom_ext fun i => nerve_hom_ext_of_isThin fun _ =>
    ComposableArrows.ext₀ (congrFun (e.symm_apply_apply _) i)
  inv_hom_id := nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ (e.apply_symm_apply _)

namespace PowerSets

/-- The subsets of a set are a presentable infinity-category. -/
theorem isPresentable_nerve_set (A : Type) : IsPresentable.{0} (nerve (Set A)) :=
  (PresentableCategorySanity.isPresentable_nerve_iff _).2
    ⟨fun S _ => ⟨sSup S, isLUB_sSup S⟩, ℵ₀, {x | x.Finite}, Cardinal.isRegular_aleph0,
      inferInstance, fun _ hs => FoundationsSanity.isCardinalCompact_aleph0_nerve_set_of_finite hs,
      fun x => ⟨{t | t.Finite ∧ t ⊆ x}, fun _ ht => ht.1,
        fun A hA hAf => ⟨⋃ a ∈ A, a,
          ⟨(Set.finite_coe_iff.1 ((hasCardinalLT_aleph0_iff _).1 hAf)).biUnion
              fun _ ha => (hA ha).1,
            Set.iUnion₂_subset fun _ ha => (hA ha).2⟩,
          fun _ ha => Set.subset_biUnion_of_mem (u := fun a => a) ha⟩,
        fun _ ht => ht.2, fun _ hb z hz => Set.singleton_subset_iff.1
          (hb ⟨Set.finite_singleton z, Set.singleton_subset_iff.2 hz⟩)⟩⟩

/-- The presentable infinity-category of the subsets of a set. -/
def obj (A : Type) : PresentableObj.{0, 0} :=
  ⟨nerve (Set A), inferInstance, isPresentable_nerve_set A⟩

variable {X Y : TypeProd} (f : X ⟶ Y) (j : Fin Y.card)

/-- The image of a product of subsets. -/
def image (s : ∀ i : {i // f.index i = some j}, Set (X.mem i.1)) : Set (Y.mem j) :=
  f.map j '' {x | ∀ i hi, x i hi ∈ s ⟨i, hi⟩}

/-- Images of larger subsets are larger. -/
theorem image_mono {s t : ∀ i : {i // f.index i = some j}, Set (X.mem i.1)} (h : s ≤ t) :
    image f j s ≤ image f j t :=
  Set.image_mono fun _ hx i hi => h ⟨i, hi⟩ (hx i hi)

/-- The image of a product of subsets, on nerves. -/
def operation : piSSet (fun i : {i // f.index i = some j} => (obj (X.mem i.1)).carrier) ⟶
    (obj (Y.mem j)).carrier :=
  piNerveMap (Q := fun i : {i // f.index i = some j} => Set (X.mem i.1)) (image f j)
    fun h => homOfLE (image_mono f j h)

/-- The subset at a vertex. -/
def elements {A : Type} (v : (obj A).carrier _⦋0⦌) : Set A :=
  (show ComposableArrows (Set A) 0 from v).obj 0

/-- The subset at a vertex of the product is the image. -/
theorem elements_operation
    (x : (piSSet fun i : {i // f.index i = some j} => (obj (X.mem i.1)).carrier) _⦋0⦌) :
    elements ((operation f j).app (op ⦋0⦌) x) = image f j fun i => elements (x i) :=
  rfl

/-- An element of the image when one of the subsets varies. -/
theorem mem_operation_insert {i : {i // f.index i = some j}}
    (x : ∀ i', i' ≠ i → (obj (X.mem i'.1)).carrier _⦋0⦌) (v : (obj (X.mem i.1)).carrier _⦋0⦌)
    (y : Y.mem j) :
    y ∈ elements ((piSSetInsert i x ≫ operation f j).app (op ⦋0⦌) v) ↔
      ∃ a, a i.1 i.2 ∈ elements v ∧ (∀ i' h, a i'.1 i'.2 ∈ elements (x i' h)) ∧
        f.map j a = y := by
  have hi : (piSSetInsert (X := fun i : {i // f.index i = some j} => (obj (X.mem i.1)).carrier)
      i x).app (op ⦋0⦌) v i = v :=
    congrArg (fun φ => φ.app (op ⦋0⦌) v) (piSSetInsert_proj_self i x)
  have hi' : ∀ i' (h : i' ≠ i),
      (piSSetInsert (X := fun i : {i // f.index i = some j} => (obj (X.mem i.1)).carrier)
        i x).app (op ⦋0⦌) v i' = x i' h := fun i' h =>
    (congrArg (fun φ => φ.app (op ⦋0⦌) v) (piSSetInsert_proj_of_ne i x h)).trans
      (const_app_vertex _ _)
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, (congrArg (a i.1 i.2 ∈ elements ·) hi).mp (ha i.1 i.2),
      fun i' h => (congrArg (a i'.1 i'.2 ∈ elements ·) (hi' i' h)).mp (ha i'.1 i'.2), rfl⟩
  · rintro ⟨a, ha, ha', rfl⟩
    refine ⟨a, fun l hl => ?_, rfl⟩
    by_cases h : (⟨l, hl⟩ : {i // f.index i = some j}) = i
    · subst h
      exact (congrArg (a l hl ∈ elements ·) hi).mpr ha
    · exact (congrArg (a l hl ∈ elements ·) (hi' _ h)).mpr (ha' _ h)

/-- Images preserve unions in each variable. -/
theorem preservesColimitsSeparately_operation :
    PreservesColimitsSeparately.{0} (operation f j) := by
  intro i x
  let g : Set (X.mem i.1) → Set (Y.mem j) := fun s =>
    elements ((piSSetInsert i x ≫ operation f j).app (op ⦋0⦌) (nerveEquiv.symm s))
  have hg : Monotone g := fun s t h y hy => by
    obtain ⟨a, ha, h'⟩ := (mem_operation_insert f j x _ y).1 hy
    exact (mem_operation_insert f j x _ y).2 ⟨a, h ha, h'⟩
  have e : piSSetInsert i x ≫ operation f j = nerveMap hg.functor :=
    nerve_hom_ext_of_isThin (J := Set (Y.mem j)) fun v => nerveEquiv.injective
      (congrArg (fun v => elements ((piSSetInsert i x ≫ operation f j).app (op ⦋0⦌) v))
        (nerveEquiv.symm_apply_apply v).symm)
  rw [e]
  refine OrderedMonoidModule.preservesSmallColimits_nerveMap hg fun S b hb => ?_
  obtain rfl := hb.unique (isLUB_sSup S)
  refine ⟨?_, fun c hc y hy => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hg (le_sSup hs)
  · obtain ⟨a, ⟨s, hs, ha⟩, h'⟩ := (mem_operation_insert f j x _ y).1 hy
    exact hc ⟨s, hs, rfl⟩ ((mem_operation_insert f j x _ y).2 ⟨a, ha, h'⟩)

/-- The family of power sets of a family of sets. -/
abbrev family (X : TypeProd) : PresentableFamily.subcategory.{0, 0}.Obj :=
  ⟨X.card, fun i => obj (X.mem i)⟩

/-- Maps to a power set with the same values at vertices are equal. -/
theorem hom_ext {A : Type} {S : SSet.{0}} {g g' : S ⟶ (obj A).carrier}
    (h : ∀ v, elements (g.app (op ⦋0⦌) v) = elements (g'.app (op ⦋0⦌) v)) : g = g' :=
  nerve_hom_ext_of_isThin (J := Set A) fun v => nerveEquiv.injective (h v)

/-- The morphism of families given by images. -/
def hom : family X ⟶ family Y :=
  PrLTensor.familyHom _ _ f.index (operation f) (preservesColimitsSeparately_operation f)

/-- Its operations are the images. -/
theorem operation_hom : CatFamily.operation (hom f).1 j = operation f j :=
  CatFamily.operation_homMk (X := PresentableFamily.toCatFamily (family X))
    (Y := PresentableFamily.toCatFamily (family Y)) f.index (operation f) j

/-- Images under the identity. -/
theorem image_id (X : TypeProd) (j : Fin X.card)
    (s : ∀ i : {i // (𝟙 X : X ⟶ X).index i = some j}, Set (X.mem i.1)) :
    image (𝟙 X) j s = s ⟨j, rfl⟩ := by
  refine Set.ext fun y => ⟨?_, fun hy => ⟨fun i hi => Option.some.inj hi ▸ y, fun i hi => ?_, rfl⟩⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha j rfl
  · obtain rfl := Option.some.inj hi
    exact hy

/-- Images under a composite. -/
theorem image_comp {X Y Z : TypeProd} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Fin Z.card)
    (s : ∀ i : {i // (f ≫ g).index i = some k}, Set (X.mem i.1)) :
    image (f ≫ g) k s = image g k fun j => image f j.1 fun i => s ⟨i.1, by
      rw [TypeProd.comp_index, i.2]
      exact j.2⟩ := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, fun j hj => ⟨_, fun i hi => ha i _, rfl⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    choose a ha hab using hb
    have key : ∀ i, (f ≫ g).index i = some k → ∃ j, f.index i = some j ∧ g.index j = some k :=
      fun i hi => Option.bind_eq_some_iff.1 hi
    choose c hc hc' using key
    refine ⟨fun i hi => a (c i hi) (hc' i hi) i (hc i hi), fun i hi => ha _ _ _ _, ?_⟩
    refine congrArg (g.map k) (funext fun j => funext fun hj => ?_)
    refine (congrArg (f.map j) (funext fun i => funext fun hi => ?_)).trans (hab j hj)
    have key : ∀ j' (h : j' = j) (hj' : g.index j' = some k) (hi' : f.index i = some j'),
        a j' hj' i hi' = a j hj i hi := by
      rintro _ rfl _ _
      rfl
    exact key _ (Option.some.inj ((hc i _).symm.trans hi)) _ _

/-- The identity goes to the identity. -/
theorem hom_id (X : TypeProd) : hom (𝟙 X) = 𝟙 (family X) := by
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_)))
  refine (SimplicialCategory.homEquiv' _ _).symm.injective ((operation_hom (𝟙 X) j).trans
    (Eq.trans ?_ (CatFamily.operation_id (PresentableFamily.toCatFamily (family X)) j).symm))
  exact hom_ext fun x => image_id X j fun i => elements (x i)

/-- A composite goes to the composite. -/
theorem hom_comp {X Y Z : TypeProd} (f : X ⟶ Y) (g : Y ⟶ Z) : hom (f ≫ g) = hom f ≫ hom g := by
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun k => Subtype.ext ?_)))
  refine (SimplicialCategory.homEquiv' _ _).symm.injective ((operation_hom (f ≫ g) k).trans
    (Eq.trans ?_ (CatFamily.operation_comp (hom f).1 (hom g).1 k).symm))
  refine Eq.trans ?_ (congrArg₂ (fun φ ψ => piSSetLift φ ≫ ψ) (funext fun p => congrArg
    (CatFamily.restrictInputs (PresentableFamily.toCatFamily (family X)) f.index g.index k p ≫ ·)
      (operation_hom f p.1)) (operation_hom g k)).symm
  exact hom_ext fun x => image_comp f g k fun i => elements (x i)

/-- The families of sets go to the families of their power sets. -/
def functor : TypeProd ⥤ PresentableFamily.subcategory.{0, 0}.Obj where
  obj := family
  map := hom
  map_id := hom_id
  map_comp := hom_comp

/-- The power sets, as a map to the operad of presentable infinity-categories. -/
def map : nerve TypeProd ⟶ PrLTensor.{0, 0} :=
  nerveMap functor ≫ CoherentNerve.ofNerve PresentableFamily.subcategory.{0, 0}.Obj

/-- It lies over pointed finite sets. -/
theorem map_proj : map ≫ PrLTensor.proj = TypeProd.proj := by
  ext d x
  refine (Conjunction.proj_app d _).trans ?_
  exact (CoherentNerve.toNerveApp_ofOrderFunctor Conjunction.isConstantOnEdges_index _ _).trans rfl

section Factor

variable {f j} {i : Fin X.card} (hi : f.index i = some j) (hu : ∀ i', f.index i' = some j → i' = i)

include hu in
/-- A product with only one factor is that factor. -/
theorem bijective_eval :
    Function.Bijective fun a : ∀ i, f.index i = some j → X.mem i => a i hi := by
  refine ⟨fun a b h => funext fun i' => funext fun hi' => ?_, fun x => ?_⟩
  · obtain rfl := hu i' hi'
    exact h
  · refine ⟨fun i' hi' => hu i' hi' ▸ x, rfl⟩

/-- When a map out of a product is a bijection and there is only one factor, the subsets of the
factor are those of the target. -/
def isoOfBijective (hf : Function.Bijective (f.map j)) :
    (obj (X.mem i)).carrier ≅ (obj (Y.mem j)).carrier where
  hom := nerveMap (Monotone.functor (f := fun s : Set (X.mem i) => f.map j '' {a | a i hi ∈ s})
    fun _ _ h => Set.image_mono fun _ ha => h ha)
  inv := nerveMap (Monotone.functor (f := fun t : Set (Y.mem j) =>
    (fun a : ∀ i, f.index i = some j → X.mem i => a i hi) '' (f.map j ⁻¹' t))
      fun _ _ h => Set.image_mono fun _ ha => h ha)
  hom_inv_id := hom_ext fun _ =>
    (congrArg ((fun a : ∀ i, f.index i = some j → X.mem i => a i hi) '' ·)
      (Set.preimage_image_eq _ hf.1)).trans (Set.image_preimage_eq _ (bijective_eval hi hu).2)
  inv_hom_id := hom_ext fun _ =>
    (congrArg (f.map j '' ·) (Set.preimage_image_eq _ (bijective_eval hi hu).1)).trans
      (Set.image_preimage_eq _ hf.2)

/-- The operation of such a map is the projection to the factor followed by the isomorphism. -/
theorem operation_eq_proj (hf : Function.Bijective (f.map j)) :
    operation f j = piSSetProj (X := fun i : {i // f.index i = some j} =>
      (obj (X.mem i.1)).carrier) ⟨i, hi⟩ ≫ (isoOfBijective hi hu hf).hom :=
  hom_ext fun v => congrArg (f.map j '' ·) (Set.ext fun a => ⟨fun h => h i hi, fun h i' hi' => by
    obtain rfl := hu i' hi'
    exact h⟩)

end Factor

/-- **Power sets are a map of operads.** -/
theorem isOperadMap_map : IsOperadMap TypeProd.proj PrLTensor.proj map := by
  refine ⟨map_proj, fun e he => ⟨?_, ?_⟩⟩
  · have h := ConcreteCategory.congr_hom (congr_app map_proj (op ⦋1⦌)) e
    exact h.symm ▸ he.1
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hf : FinPtd.IsInert (TypeProd.index.map f) := he.1
    have hb := (TypeProd.isCoCartesianEdge_mk₁_iff f).1 he.2
    have h := FurtherTheory.isCoCartesianEdge_of_projections (hom f) hf
      (fun i j hi => isoOfBijective hi (fun i' hi' => (hf j).unique hi' hi) (hb j))
      fun j i => (operation_hom f j).trans (operation_eq_proj i.2 _ (hb j))
    have e' : map.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (CoherentNerve.ofNerve PresentableFamily.subcategory.{0, 0}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (hom f)) :=
      congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{0, 0}.Obj).app (op ⦋1⦌))
        (nerveMap_app_mk₁ functor f)
    exact e'.symm ▸ h

end PowerSets

end InfinityCat
