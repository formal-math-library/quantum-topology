/-
A functor of graded categories from functors of the components.
-/
import Canon.Lemmas.TensorCat.GradedBifunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Extending functors from the components

Let `γ`, `γ'` be gradings of `A`, `B` by a finite group and `Φ g` functors from the components of
`γ` into `B`.

* `TensorCat.Grading.extendFunctor γ Φ`: `X ↦ ⨁ g, Φ g (part of degree g of X)`.
* `TensorCat.Grading.extendFunctorOnComponent`: it restricts to `Φ g` on the component of
  degree `g`.
* `TensorCat.Grading.isEquivalence_extendFunctor`: it is an equivalence when every `Φ g` is
  fully faithful with essential image the component of `γ'` of degree `g`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u v' u'

namespace Grading

variable {G : Type w} [Group G] [Fintype G] [DecidableEq G] {A : Type u} [Category.{v} A]
  [Preadditive A] [MonoidalCategory A] [IsIdempotentComplete A] (γ : Grading G A)
  {B : Type u'} [Category.{v'} B] [Preadditive B]

omit [Fintype G] in
theorem comp_proj_comp_partπ (g : G) {X Y : A} (f : X ⟶ Y) :
    γ.partπ g X ≫ γ.partι g X ≫ f ≫ γ.partπ g Y = f ≫ γ.partπ g Y := by
  rw [γ.partπ_ι_assoc, reassoc_of% γ.proj_naturality g f, ← γ.partπ_ι, Category.assoc,
    γ.partι_π, Category.comp_id]

/-- Taking the part of degree `g`, as a functor to the component. -/
def partFunctor (g : G) : A ⥤ (γ.component g).FullSubcategory where
  obj X := ⟨γ.part g X, γ.part_mem g X⟩
  map {X Y} f := ObjectProperty.homMk (γ.partι g X ≫ f ≫ γ.partπ g Y)
  map_id X := ObjectProperty.hom_ext _ (by simp)
  map_comp {X Y Z} f f' := ObjectProperty.hom_ext _ (by
    simp only [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
      γ.comp_proj_comp_partπ g f'])

omit [Fintype G] in
@[simp]
theorem partFunctor_map_hom (g : G) {X Y : A} (f : X ⟶ Y) :
    ((γ.partFunctor g).map f).hom = γ.partι g X ≫ f ≫ γ.partπ g Y :=
  rfl

omit [Fintype G] in
instance (g : G) : (γ.partFunctor g).Additive where
  map_add {_ _ f f'} := ObjectProperty.hom_ext _ (by
    change _ = ((γ.partFunctor g).map f).hom + ((γ.partFunctor g).map f').hom
    simp
    rfl)

instance {k : Type*} [CommRing k] [Linear k A] (g : G) : (γ.partFunctor g).Linear k where
  map_smul f r := ObjectProperty.hom_ext _ (by
    change _ = r • ((γ.partFunctor g).map f).hom
    simp [Linear.comp_smul, Linear.smul_comp]
    rfl)

variable [HasFiniteBiproducts B] (Φ : ∀ g, (γ.component g).FullSubcategory ⥤ B)

/-- The extension of functors from the components. -/
def extendFunctor : A ⥤ B where
  obj X := ⨁ fun g => (Φ g).obj ((γ.partFunctor g).obj X)
  map f := biproduct.map fun g => (Φ g).map ((γ.partFunctor g).map f)
  map_id X := biproduct.hom_ext _ _ fun g => by simp
  map_comp f f' := biproduct.hom_ext _ _ fun g => by simp

theorem extendFunctor_map {X Y : A} (f : X ⟶ Y) :
    (γ.extendFunctor Φ).map f = biproduct.map fun g => (Φ g).map ((γ.partFunctor g).map f) :=
  rfl

variable [∀ g, (Φ g).Additive]

instance : (γ.extendFunctor Φ).Additive where
  map_add {_ _ f f'} := biproduct.hom_ext _ _ fun g => by
    simp only [extendFunctor_map]
    erw [biproduct.map_π, Preadditive.add_comp, biproduct.map_π, biproduct.map_π,
      Functor.map_add, Functor.map_add, Preadditive.comp_add]
    rfl

instance {k : Type*} [CommRing k] [Linear k A] [Linear k B] [∀ g, (Φ g).Linear k] :
    (γ.extendFunctor Φ).Linear k where
  map_smul f r := biproduct.hom_ext _ _ fun g => by
    simp only [extendFunctor_map]
    erw [biproduct.map_π, Linear.smul_comp, biproduct.map_π, Functor.map_smul, Functor.map_smul,
      Linear.comp_smul]
    rfl

omit [Fintype G] [HasFiniteBiproducts B] in
theorem isZero_map_part {a g : G} (ha : a ≠ g) {X : A} (hX : γ.component g X) :
    IsZero ((Φ a).obj ((γ.partFunctor a).obj X)) :=
  (Φ a).map_isZero ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (by
    change 𝟙 (γ.part a X) = 0
    rw [← γ.partι_π, γ.partι_eq_zero hX ha, zero_comp])))

omit [Fintype G] in
/-- A homogeneous object is its part of that degree. -/
def partIso (g : G) (x : (γ.component g).FullSubcategory) : (γ.partFunctor g).obj x.obj ≅ x where
  hom := ObjectProperty.homMk (γ.partι g x.obj)
  inv := ObjectProperty.homMk (γ.partπ g x.obj)
  hom_inv_id := ObjectProperty.hom_ext _ (γ.partι_π g x.obj)
  inv_hom_id := ObjectProperty.hom_ext _ (by
    change γ.partπ g x.obj ≫ γ.partι g x.obj = 𝟙 x.obj
    rw [γ.partπ_ι, γ.proj_of_mem x.property, if_pos rfl])

/-- A biproduct with one nonzero summand is that summand. -/
def biproductIsoOfIsZero (F : G → B) (g : G) (h : ∀ a, a ≠ g → IsZero (F a)) : ⨁ F ≅ F g where
  hom := biproduct.π F g
  inv := biproduct.ι F g
  hom_inv_id := biproduct.hom_ext _ _ fun a => by
    by_cases ha : a = g
    · subst ha
      simp
    · exact (h a ha).eq_of_tgt _ _
  inv_hom_id := biproduct.ι_π_self F g

/-- The extension restricts to the given functor on a component. -/
def extendFunctorOnComponent (g : G) : (γ.component g).ι ⋙ γ.extendFunctor Φ ≅ Φ g :=
  NatIso.ofComponents (fun x =>
    biproductIsoOfIsZero (fun a => (Φ a).obj ((γ.partFunctor a).obj x.obj)) g
      (fun _ ha => γ.isZero_map_part Φ ha x.property) ≪≫ (Φ g).mapIso (γ.partIso g x))
    (fun {x y} f => by
      change biproduct.map (fun a => (Φ a).map ((γ.partFunctor a).map f.hom)) ≫
          biproduct.π _ g ≫ (Φ g).map _ = (biproduct.π _ g ≫ (Φ g).map _) ≫ (Φ g).map f
      rw [biproduct.map_π_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (_ ≫ ·) (congrArg _ (ObjectProperty.hom_ext _ ?_))
      change (γ.partι g x.obj ≫ f.hom ≫ γ.partπ g y.obj) ≫ γ.partι g y.obj =
        γ.partι g x.obj ≫ f.hom
      simp [γ.proj_of_mem y.property])

omit [Group G] [DecidableEq G] in
theorem biproduct_lift_desc {F : G → B} {X Y : B} (p : ∀ g, X ⟶ F g) (q : ∀ g, F g ⟶ Y) :
    biproduct.lift p ≫ biproduct.desc q = ∑ g, p g ≫ q g := by
  classical
  have h : biproduct.lift p = ∑ g, p g ≫ biproduct.ι F g := biproduct.hom_ext _ _ fun b => by
    rw [biproduct.lift_π, Preadditive.sum_comp, Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [biproduct.ι_π_ne _ hc]
    · simp
  rw [h, Preadditive.sum_comp]
  simp

variable {γ}

/-- The extension carries the component of degree `g` to that of `γ'`. -/
theorem extendFunctor_obj_mem [MonoidalCategory B] {γ' : Grading G B}
    (hmem : ∀ g x, γ'.component g ((Φ g).obj x)) {g : G} {X : A} (hX : γ.component g X) :
    γ'.component g ((γ.extendFunctor Φ).obj X) :=
  haveI := γ'.isClosedUnderIsomorphisms g
  (γ'.component g).prop_of_iso ((γ.extendFunctorOnComponent Φ g).app ⟨X, hX⟩).symm (hmem g _)

section Equivalence

variable [MonoidalCategory B] {γ' : Grading G B}
  (hmem : ∀ g x, γ'.component g ((Φ g).obj x))

omit [∀ g, (Φ g).Additive] [MonoidalCategory B] in
theorem faithful_extendFunctor [∀ g, (Φ g).Faithful] : (γ.extendFunctor Φ).Faithful where
  map_injective {X Y f f'} e := by
    rw [← Category.id_comp f, ← Category.id_comp f', ← γ.sum_proj X, Preadditive.sum_comp,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    have h := congrArg (fun u => biproduct.ι _ g ≫ u ≫ biproduct.π _ g) e
    simp only [extendFunctor_map, biproduct.map_π, biproduct.ι_π_self_assoc] at h
    have h' := congrArg InducedCategory.Hom.hom ((Φ g).map_injective h)
    simp only [partFunctor_map_hom] at h'
    have h'' := congrArg (fun u => γ.partπ g X ≫ u ≫ γ.partι g Y) h'
    simp only [Category.assoc, γ.partπ_ι, γ.partπ_ι_assoc] at h''
    simpa only [← γ.proj_naturality, ← Category.assoc, γ.proj_comp_proj, if_true] using h''

omit [∀ g, (Φ g).Additive] in
include hmem in
theorem full_extendFunctor [∀ g, (Φ g).Full] : (γ.extendFunctor Φ).Full where
  map_surjective {X Y} e := by
    let p : ∀ g, γ.part g X ⟶ γ.part g Y := fun g =>
      ((Φ g).preimage (biproduct.ι (fun a => (Φ a).obj ((γ.partFunctor a).obj X)) g ≫ e ≫
        biproduct.π (fun a => (Φ a).obj ((γ.partFunctor a).obj Y)) g)).hom
    refine ⟨∑ g, γ.partπ g X ≫ p g ≫ γ.partι g Y, biproduct.hom_ext' _ _ fun a =>
      biproduct.hom_ext _ _ fun b => ?_⟩
    by_cases hab : a = b
    · subst hab
      simp only [extendFunctor_map]
      erw [Category.assoc, biproduct.map_π, biproduct.ι_π_self_assoc, Category.assoc]
      refine (congrArg _ (ObjectProperty.hom_ext _ ?_)).trans ((Φ a).map_preimage _)
      rw [partFunctor_map_hom, Preadditive.sum_comp, Preadditive.comp_sum,
        Finset.sum_eq_single a]
      · simp only [Category.assoc, γ.partι_π_assoc, γ.partι_π]
        exact Category.comp_id _
      · intro c _ hc
        simp only [Category.assoc]
        rw [← Category.assoc (γ.partι a X), γ.eq_zero_of_ne hc.symm (γ.part_mem a X)
          (γ.part_mem c X) (γ.partι a X ≫ γ.partπ c X), zero_comp]
      · simp
    · exact (γ'.eq_zero_of_ne hab (hmem a _) (hmem b _) _).trans
        (γ'.eq_zero_of_ne hab (hmem a _) (hmem b _) _).symm

variable [IsIdempotentComplete B] [HasFiniteBiproducts A]

theorem essSurj_extendFunctor
    (hsurj : ∀ g y, γ'.component g y → ∃ x, Nonempty ((Φ g).obj x ≅ y)) :
    (γ.extendFunctor Φ).EssSurj where
  mem_essImage Y := by
    choose x hx using fun g => hsurj g (γ'.part g Y) (γ'.part_mem g Y)
    let F := γ.extendFunctor Φ
    let e₀ : F.obj (⨁ fun g => (x g).obj) ≅ ⨁ fun g => F.obj (x g).obj :=
      { hom := biproduct.lift fun g => F.map (biproduct.π _ g)
        inv := biproduct.desc fun g => F.map (biproduct.ι (fun g => (x g).obj) g)
        hom_inv_id := by
          rw [biproduct_lift_desc]
          simp only [← Functor.map_comp]
          rw [← F.map_sum, ← biproduct_lift_desc, ← F.map_id]
          refine congrArg F.map ?_
          rw [show biproduct.lift (biproduct.π fun g => (x g).obj) = 𝟙 _ from
            biproduct.hom_ext _ _ fun j => by simp, Category.id_comp]
          exact biproduct.hom_ext' _ _ fun j => by simp
        inv_hom_id := biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun b => by
          rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, ← F.map_comp,
            Category.comp_id]
          by_cases hab : a = b
          · subst hab
            simp
          · rw [biproduct.ι_π_ne _ hab, biproduct.ι_π_ne _ hab, F.map_zero] }
    let e : F.obj (⨁ fun g => (x g).obj) ≅ ⨁ fun g => γ'.part g Y :=
      e₀ ≪≫ biproduct.mapIso fun g =>
        (γ.extendFunctorOnComponent Φ g).app (x g) ≪≫ (hx g).some
    exact ⟨_, ⟨e ≪≫
      { hom := biproduct.desc fun g => γ'.partι g Y
        inv := biproduct.lift fun g => γ'.partπ g Y
        hom_inv_id := biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun b => by
          by_cases hab : a = b
          · subst hab
            simp
          · simp only [Category.assoc, Category.comp_id, biproduct.lift_π,
              biproduct.ι_desc_assoc, biproduct.ι_π_ne _ hab]
            exact γ'.eq_zero_of_ne hab (γ'.part_mem a Y) (γ'.part_mem b Y) _
        inv_hom_id := by
          rw [biproduct_lift_desc]
          simp only [γ'.partπ_ι, γ'.sum_proj] }⟩⟩

include hmem in
theorem isEquivalence_extendFunctor [∀ g, (Φ g).Full] [∀ g, (Φ g).Faithful]
    (hsurj : ∀ g y, γ'.component g y → ∃ x, Nonempty ((Φ g).obj x ≅ y)) :
    (γ.extendFunctor Φ).IsEquivalence where
  faithful := faithful_extendFunctor Φ
  full := full_extendFunctor Φ hmem
  essSurj := essSurj_extendFunctor Φ hsurj

end Equivalence

end Grading

end TensorCat

end
