import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.SSet.FunctorComplexHo
import Mathlib.CategoryTheory.Grothendieck

/-!
# The Grothendieck construction as a category of elements

A functor `G` from a category `I` to categories gives a diagram of infinity-categories on the nerve
of `I`, with the nerves of the `G i` as values.  The coCartesian fibration of this diagram is the
nerve of the Grothendieck construction of `G`, with the projection to `I`.

## Main definitions

* `FurtherTheory.GrothendieckConstruction.nerves G`: the nerves of the values.

## Main results

* `FurtherTheory.GrothendieckConstruction.exists_isClassifyingEquivalence`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

namespace FurtherTheory.GrothendieckConstruction

/-! ### Functors along an embedding -/

/-- A functor lifts uniquely along a faithful functor that is injective on objects, as soon as its
objects and morphisms lie in the image. -/
theorem existsUnique_comp_eq {A B J : Type} [SmallCategory A] [SmallCategory B] [SmallCategory J]
    (U : A ⥤ B) [U.Faithful] (hU : Function.Injective U.obj) (c : J ⥤ B)
    (h : ∀ k, ∃ a, U.obj a = c.obj k)
    (h' : ∀ {k l : J} (f : k ⟶ l) {a b : A} (ha : U.obj a = c.obj k) (hb : U.obj b = c.obj l),
      ∃ φ : a ⟶ b, U.map φ = eqToHom ha ≫ c.map f ≫ eqToHom hb.symm) :
    ∃! x : J ⥤ A, x ⋙ U = c := by
  choose o ho using h
  choose m hm using fun (k l : J) (f : k ⟶ l) => h' f (ho k) (ho l)
  refine ⟨{ obj := o
            map := fun {k l} f => m k l f
            map_id := fun k => U.map_injective (by simp [hm])
            map_comp := fun f g => U.map_injective (by simp [hm]) },
    CategoryTheory.Functor.ext ho fun k l f => hm k l f, fun y hy => ?_⟩
  refine CategoryTheory.Functor.ext (fun k => hU ((Functor.congr_obj hy k).trans (ho k).symm))
    fun k l f => U.map_injective ?_
  subst hy
  simp [eqToHom_map, hm]

theorem isIso_eqToHom_comp {A : Type} [SmallCategory A] {a b c : A} (h : a = b) (m : b ⟶ c)
    (hm : IsIso m) : IsIso (eqToHom h ≫ m) := by
  subst h
  simpa using hm

variable {I : Type} [SmallCategory I] (G : I ⥤ Cat.{0, 0})

/-- The nerves of the values of a functor to categories, as infinity-categories. -/
noncomputable def nerves : I ⥤ CatObj.{0} where
  obj i := ⟨nerve (G.obj i), inferInstance⟩
  map f := nerveMap (G.map f).toFunctor
  map_id i := (congrArg nerveFunctor.map (G.map_id i)).trans (nerveFunctor.map_id _)
  map_comp f g := (congrArg nerveFunctor.map (G.map_comp f g)).trans (nerveFunctor.map_comp _ _)

variable {G}

theorem comp_eq {i j k : I} {f : i ⟶ j} {g : j ⟶ k} {h : i ⟶ k} (w : f ≫ g = h) :
    (G.map f).toFunctor ⋙ (G.map g).toFunctor = (G.map h).toFunctor := by
  subst w
  exact congrArg Cat.Hom.toFunctor (G.map_comp f g).symm

theorem map_id_obj (i : I) (a : G.obj i) : (G.map (𝟙 i)).toFunctor.obj a = a :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor (G.map_id i)) a

/-! ### Pushing objects along morphisms -/

variable (G) in
/-- The objects of the value at `i`, pushed along the morphisms out of `i`. -/
def push (i : I) : G.obj i × Under i ⥤ Grothendieck G where
  obj x := ⟨x.2.right, (G.map x.2.hom).toFunctor.obj x.1⟩
  map {x y} f := ⟨f.2.right, eqToHom (Functor.congr_obj (comp_eq (Under.w f.2)) _) ≫
    (G.map y.2.hom).toFunctor.map f.1⟩
  map_id x := by
    apply Grothendieck.ext
    · simp
      exact eqToHom_trans _ _
    · simp
  map_comp {x y z} f g := by
    apply Grothendieck.ext
    · simp
      have h := Functor.congr_hom (comp_eq (G := G) (Under.w g.2)) f.1
      dsimp at h
      rw [h]
      simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _).symm
    · simp

theorem isIso_fiber_push {i : I} {x y : G.obj i × Under i} (f : x ⟶ y) (hf : IsIso f.1) :
    IsIso ((push G i).map f).fiber :=
  isIso_eqToHom_comp _ _ (inferInstanceAs (IsIso ((G.map y.2.hom).toFunctor.map f.1)))

theorem hom_heq {k k' : I} {a b : G.obj k} {a' b' : G.obj k'} (h : a = b) (h' : a' = b')
    (r : k ⟶ k') {m : (G.map r).toFunctor.obj a ⟶ a'} {m' : (G.map r).toFunctor.obj b ⟶ b'}
    (hm : HEq m m') :
    HEq (show (⟨k, a⟩ : Grothendieck G) ⟶ ⟨k', a'⟩ from ⟨r, m⟩)
      (show (⟨k, b⟩ : Grothendieck G) ⟶ ⟨k', b'⟩ from ⟨r, m'⟩) := by
  subst h h'
  rw [eq_of_heq hm]

/-- Pushing is natural in the starting object. -/
theorem push_natural {i j : I} (f : i ⟶ j) :
    (G.map f).toFunctor.prod (𝟭 (Under j)) ⋙ push G j = (𝟭 _).prod (Under.map f) ⋙ push G i := by
  have h (x : Under j) : (G.map f).toFunctor ⋙ (G.map x.hom).toFunctor =
    (G.map (f ≫ x.hom)).toFunctor := comp_eq rfl
  refine CategoryTheory.Functor.hext (fun x => congrArg (Grothendieck.mk (F := G) x.2.right)
    (Functor.congr_obj (h x.2) x.1)) fun x y φ => ?_
  refine hom_heq (Functor.congr_obj (h x.2) x.1) (Functor.congr_obj (h y.2) y.1) φ.2.right ?_
  exact (eqToHom_comp_heq _ _).trans ((Functor.hcongr_hom (h y.2) φ.1).trans
    (eqToHom_comp_heq _ _).symm)

/-! ### The projection is a coCartesian fibration -/

/-- A morphism whose part in the fibre is invertible is coCartesian. -/
theorem isCoCartesianEdge_mk₁ {x y : Grothendieck G} (f : x ⟶ y) (hf : IsIso f.fiber) :
    IsCoCartesianEdge (nerveMap (Grothendieck.forget G)) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff _ f).2 fun z (g : x ⟶ z) (w : y.base ⟶ z.base)
    (hw : f.base ≫ w = g.base) => ?_
  have e : (G.map w).toFunctor.obj ((G.map f.base).toFunctor.obj x.fiber) =
    (G.map g.base).toFunctor.obj x.fiber := Functor.congr_obj (comp_eq hw) x.fiber
  let a := @inv _ _ _ _ f.fiber hf
  refine ⟨⟨w, (G.map w).toFunctor.map a ≫ eqToHom e ≫ g.fiber⟩, ⟨rfl, ?_⟩, ?_⟩
  · refine Grothendieck.ext _ _ hw ?_
    have h : (G.map w).toFunctor.map f.fiber ≫ (G.map w).toFunctor.map a = 𝟙 _ := by
      rw [← Functor.map_comp, @IsIso.hom_inv_id _ _ _ _ f.fiber hf, CategoryTheory.Functor.map_id]
    refine (congrArg (eqToHom _ ≫ ·) (congrArg (eqToHom _ ≫ ·)
      ((reassoc_of% h) (eqToHom e ≫ g.fiber)))).trans ?_
    exact (congrArg (eqToHom _ ≫ ·) (eqToHom_trans_assoc _ _ _)).trans
      ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _))
  · rintro ⟨w', k⟩ ⟨rfl : w' = w, rfl⟩
    have h : (G.map w').toFunctor.map a ≫ (G.map w').toFunctor.map f.fiber = 𝟙 _ := by
      rw [← Functor.map_comp, @IsIso.inv_hom_id _ _ _ _ f.fiber hf, CategoryTheory.Functor.map_id]
    refine congrArg (Grothendieck.Hom.mk w') (Eq.symm ?_)
    exact (congrArg ((G.map w').toFunctor.map a ≫ ·)
      ((eqToHom_trans_assoc e _ _).trans (Category.id_comp _))).trans ((reassoc_of% h) k)

theorem isCoCartesianEdge_of_isIso (e : ComposableArrows (Grothendieck G) 1)
    (he : IsIso (e.map (homOfLE (Fin.zero_le (1 : Fin 2)))).fiber) :
    IsCoCartesianEdge (nerveMap (Grothendieck.forget G)) e := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCoCartesianEdge_mk₁ f he

theorem isCoCartesianFibration_forget :
    IsCoCartesianFibration (nerveMap (Grothendieck.forget G)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨c, b, w, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : c = a.base := congrArg (fun s : ComposableArrows I 0 => s.obj 0) hxf
  refine ⟨ComposableArrows.mk₁ (a.toTransport w), ComposableArrows.ext₀ rfl, ?_,
    isCoCartesianEdge_mk₁ _ (inferInstanceAs (IsIso (𝟙 _)))⟩
  rw [nerveMap_app_mk₁]
  rfl

/-! ### The fibres are the values -/

theorem exists_ι_map {i : I} {a b : G.obj i} {x y : Grothendieck G} (g : x ⟶ y)
    (hg : HEq g.base (𝟙 i)) (ha : (Grothendieck.ι G i).obj a = x)
    (hb : (Grothendieck.ι G i).obj b = y) :
    ∃ φ : a ⟶ b, (Grothendieck.ι G i).map φ = eqToHom ha ≫ g ≫ eqToHom hb.symm := by
  subst ha hb
  obtain ⟨r, m⟩ := g
  obtain rfl : r = 𝟙 i := eq_of_heq hg
  refine ⟨eqToHom (map_id_obj i a).symm ≫ m, ?_⟩
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg (Grothendieck.Hom.mk (X := ⟨i, a⟩) (Y := ⟨i, b⟩) (𝟙 i))
    ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp m))

/-- A functor to the Grothendieck construction that lies over `i` is a functor to the value at
`i`. -/
theorem existsUnique_comp_ι (i : I) {J : Type} [SmallCategory J] (c : J ⥤ Grothendieck G)
    (hc : c ⋙ Grothendieck.forget G = (Functor.const J).obj i) :
    ∃! x : J ⥤ G.obj i, x ⋙ Grothendieck.ι G i = c := by
  refine existsUnique_comp_eq (Grothendieck.ι G i) (fun a b h => ?_) c (fun k => ?_)
    fun {k l} f {a b} ha hb => exists_ι_map (c.map f) (Functor.hcongr_hom hc f) ha hb
  · exact eq_of_heq (Grothendieck.mk.inj h).2
  · have h : (c.obj k).base = i := Functor.congr_obj hc k
    generalize c.obj k = y at h
    obtain ⟨j, y⟩ := y
    obtain rfl : j = i := h
    exact ⟨y, rfl⟩

/-- Pushing, on nerves. -/
noncomputable def pushMap (i : I) :
    ((nerves G).obj i).carrier ⊗ nerve (Under i) ⟶ nerve (Grothendieck G) where
  app _ := ↾fun x => Functor.prod' (show ComposableArrows (G.obj i) _ from x.1)
    (show ComposableArrows (Under i) _ from x.2) ⋙ push G i
  naturality _ _ _ := rfl

theorem pushMap_natural {i j : I} (f : i ⟶ j) :
    (show ((nerves G).obj i).carrier ⟶ ((nerves G).obj j).carrier from
        (nerves G).map f) ▷ nerve (Under j) ≫ pushMap j =
      ((nerves G).obj i).carrier ◁ nerveMap (Under.map f) ≫ pushMap i :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (Functor.prod' (show ComposableArrows (G.obj i) d.unop.len from x.1)
      (show ComposableArrows (Under j) d.unop.len from x.2) ⋙ ·) (push_natural f)

/-- Pushed along the identity, the objects of a value are its objects. -/
theorem lift_pushMap (i : I) :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ pushMap i =
      nerveMap (Grothendieck.ι G i) := by
  have h : (𝟭 (G.obj i)).prod' ((Functor.const _).obj (Under.mk (𝟙 i))) ⋙ push G i =
      Grothendieck.ι G i := by
    have h := congrArg Cat.Hom.toFunctor (G.map_id i)
    refine CategoryTheory.Functor.hext (fun x => congrArg (Grothendieck.mk i) (map_id_obj i x))
      fun x y φ => hom_heq (map_id_obj i x) (map_id_obj i y) (𝟙 i) ?_
    exact (eqToHom_comp_heq _ _).trans ((Functor.hcongr_hom h φ).trans (eqToHom_comp_heq _ _).symm)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg ((show ComposableArrows (G.obj i) d.unop.len from x) ⋙ ·) h

/-- The value at an object is the fibre over it. -/
theorem exists_fibre_equivalence (i : I) :
    ∃ J : ((nerves G).obj i).carrier ⟶ (fibre (nerveMap (Grothendieck.forget G))
        (nerveEquiv.symm i : (nerve I) _⦋0⦌) : SSet.{0}),
      IsEquivalence J ∧ J ≫ (fibre (nerveMap (Grothendieck.forget G))
        (nerveEquiv.symm i : (nerve I) _⦋0⦌)).ι =
          lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ pushMap i := by
  let J := Subcomplex.lift (nerveMap (Grothendieck.ι G i))
    (range_le_fibre (nerveMap (Grothendieck.forget G)) (nerveEquiv.symm i) _ rfl)
  have key (d : SimplexCategoryᵒᵖ) (c : (fibre (nerveMap (Grothendieck.forget G))
      (nerveEquiv.symm i : (nerve I) _⦋0⦌) : SSet.{0}).obj d) :
      ∃! x : ComposableArrows (G.obj i) d.unop.len, x ⋙ Grothendieck.ι G i = c.1 := by
    obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 c.2
    exact existsUnique_comp_ι i _ hg.symm
  have : IsIso J := by
    refine (NatTrans.isIso_iff_isIso_app J).2 fun d => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · exact fun x y h => (key d (J.app d x)).unique rfl (congrArg Subtype.val h).symm
    · exact fun c => (key d c).exists.imp fun _ h => Subtype.ext h
  exact ⟨J, isEquivalence_of_isIso J, (lift_pushMap i).symm ▸ Subcomplex.lift_ι _ _⟩

/-- **The category of elements of a functor to categories is its Grothendieck construction.** -/
theorem exists_isClassifyingEquivalence (G : I ⥤ Cat.{0, 0}) :
    ∃ f : catElements (strictDiagram (nerves G)) ⟶ nerve (Grothendieck G),
      IsClassifyingEquivalence (strictDiagram (nerves G)) (nerveMap (Grothendieck.forget G)) f := by
  have hc : ∀ (i : I) (x : ((nerves G).obj i).carrier _⦋1⦌) (v : (nerve (Under i)) _⦋1⦌),
      ((nerves G).obj i).carrier.IsInvertibleEdge x →
        IsCoCartesianEdge (nerveMap (Grothendieck.forget G)) ((pushMap i).app _ (x, v)) := by
    intro i x v hx
    obtain ⟨a, b, u, rfl⟩ :=
      ComposableArrows.mk₁_surjective (show ComposableArrows (G.obj i) 1 from x)
    exact isCoCartesianEdge_of_isIso _ (isIso_fiber_push (x := (a, _)) (y := (b, _)) (u, _)
      (SSet.isIso_of_isInvertibleEdge_nerve_mk₁ u hx))
  obtain ⟨f, hf, -⟩ := exists_isClassifyingEquivalence_strictDiagram (G := nerves G)
    isCoCartesianFibration_forget pushMap (fun _ => rfl) pushMap_natural hc
    exists_fibre_equivalence
  exact ⟨f, hf⟩

end FurtherTheory.GrothendieckConstruction
