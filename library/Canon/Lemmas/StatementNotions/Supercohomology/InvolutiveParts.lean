import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Parts
import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialSuperspaces

/-!
# Parts of diagrams of categories with an involution

Let `F` be a diagram of categories with an involution on finite sets, with all maps.  A property `P`
of the objects on a point cuts out a part of `F`: the objects on a finite set all of whose points
have the property.

## Main definitions

* `InvolutiveCat.full`, `InvolutiveCat.fullMap`, `InvolutiveCat.fullDiagram`: full subcategories.
* `FiniteSets.nerves F`, `FiniteSets.superspace F`: the nerves and their superspace.
* `FiniteSets.part F P`, with the inclusions `FiniteSets.partι` and `FiniteSets.partMap`.

## Main results

* `FiniteSets.isPart_partι`: if joined objects have the property together, the nerves of the part
  are the simplices whose points lie in some of the components.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification.InvolutiveCat

/-- A full subcategory of a category with an involution. -/
def full (C : InvolutiveCat.{u}) (P : ObjectProperty C.carrier) : InvolutiveCat.{u} where
  carrier := P.FullSubcategory
  involution :=
    { app X := ObjectProperty.homMk (C.involution.app X.1)
      naturality f := ObjectProperty.hom_ext _ (C.involution.naturality f.1)
      square X := ObjectProperty.hom_ext _ (C.involution.square X.1) }

section

variable {C D : InvolutiveCat.{u}} {P : ObjectProperty C.carrier} {Q : ObjectProperty D.carrier}

/-- An equivariant functor on full subcategories. -/
def fullMap (F : C ⟶ D) (h : ∀ x, P x → Q (F.1.obj x)) : C.full P ⟶ D.full Q :=
  ⟨Q.lift (P.ι ⋙ F.1) fun x => h x.1 x.2, fun x => ObjectProperty.hom_ext _ (F.2 x.1)⟩

theorem fullMap_congr {F F' : C ⟶ D} (e : F = F') (h : ∀ x, P x → Q (F.1.obj x))
    (h' : ∀ x, P x → Q (F'.1.obj x)) : fullMap F h = fullMap F' h' := by
  subst e
  rfl

end

variable {J : Type v} [Category.{w} J] (F : J ⥤ InvolutiveCat.{u})
  (P : ∀ j, ObjectProperty (F.obj j).carrier)
  (hP : ∀ ⦃i j⦄ (f : i ⟶ j) x, P i x → P j ((F.map f).1.obj x))

/-- Full subcategories of a diagram of categories with an involution. -/
def fullDiagram : J ⥤ InvolutiveCat.{u} where
  obj j := (F.obj j).full (P j)
  map f := fullMap (F.map f) (hP f)
  map_id j := fullMap_congr (F.map_id j) _ fun _ h => h
  map_comp f g := fullMap_congr (F.map_comp f g) _ fun _ h => hP g _ (hP f _ h)

end FurtherProofs.MultifusionClassification.InvolutiveCat

namespace FurtherProofs.FiniteSets

open MultifusionClassification MultifusionClassification.InvolutiveCat

/-- Functors to a full subcategory that agree in the category are equal. -/
theorem eq_of_comp_ι {C : Type u} [Category.{v} C] {P : ObjectProperty C} {I : Type*} [Category* I]
    {s t : I ⥤ P.FullSubcategory} (h : s ⋙ P.ι = t ⋙ P.ι) : s = t := by
  have key (s : I ⥤ P.FullSubcategory) (g : I ⥤ C) (e : g = s ⋙ P.ι) :
      P.lift g (fun i => e ▸ (s.obj i).2) = s := by
    subst e
    rfl
  exact (key s _ rfl).symm.trans (key t _ h)

/-- A full subcategory that is closed under morphisms is a union of components. -/
theorem isComponentwiseMono_nerveMap_ι {C : Type u} [Category.{v} C] {P : ObjectProperty C}
    (hP : ∀ {x y : C}, (x ⟶ y) → (P x ↔ P y)) : IsComponentwiseMono (nerveMap P.ι) := by
  refine ⟨fun n s t h => eq_of_comp_ι h, fun n s v ⟨t, ht⟩ => ⟨P.lift s fun i => ?_, rfl⟩⟩
  have h₀ : P (s.obj (v.toOrderHom 0)) := (congrArg (fun g => P (g.obj 0)) ht).mp (t.obj 0).2
  rcases le_total (v.toOrderHom 0) i with h | h
  · exact (hP (s.map (homOfLE h))).1 h₀
  · exact (hP (s.map (homOfLE h))).2 h₀

variable (F : FiniteSetsᵒᵖ ⥤ InvolutiveCat.{u})

/-- The nerves of a diagram of categories with an involution. -/
noncomputable abbrev nerves : FiniteSetsᵒᵖ ⥤ SSet.{u} :=
  F ⋙ InvolutiveCat.superspace ⋙ Mod.forget _

/-- The superspace of a diagram of categories with an involution. -/
noncomputable abbrev superspace : Superspace.{u} :=
  Superspace.diagonal.obj (ofSimplex.op ⋙ F ⋙ InvolutiveCat.superspace)

/-- A map of diagrams on the nerves. -/
noncomputable abbrev nervesMap {F G : FiniteSetsᵒᵖ ⥤ InvolutiveCat.{u}} (η : F ⟶ G) :
    nerves F ⟶ nerves G :=
  Functor.whiskerRight η (InvolutiveCat.superspace ⋙ Mod.forget _)

variable {F}

theorem map_map_obj {S T U : FiniteSets} (f : S ⟶ T) (g : T ⟶ U) (x : (F.obj (op U)).carrier) :
    (F.map f.op).1.obj ((F.map g.op).1.obj x) = (F.map (f ≫ g).op).1.obj x := by
  rw [op_comp, F.map_comp]
  rfl

variable (F) (P : ObjectProperty (F.obj (op ⟨0⟩)).carrier)

/-- The objects on a finite set all of whose points have a property. -/
def pointwise (S : FiniteSetsᵒᵖ) : ObjectProperty (F.obj S).carrier :=
  fun x => ∀ i : Fin (S.unop.last + 1), P ((F.map (point i).op).1.obj x)

/-- On one point this is the property. -/
theorem pointwise_zero : pointwise F P (op ⟨0⟩) = P := by
  have h (i : Fin 1) (x : (F.obj (op ⟨0⟩)).carrier) : (F.map (point i).op).1.obj x = x :=
    (congrArg (fun f : (⟨0⟩ : FiniteSets) ⟶ ⟨0⟩ => (F.map f.op).1.obj x) (show point i = 𝟙 _ from
      funext fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans
        (congrArg (fun f => f.1.obj x) (F.map_id (op ⟨0⟩)))
  exact funext fun x => propext ⟨fun h' => h 0 x ▸ h' 0, fun h' i => (h i x).symm ▸ h'⟩

/-- The part of a diagram on the objects all of whose points have a property. -/
def part : FiniteSetsᵒᵖ ⥤ InvolutiveCat.{u} :=
  fullDiagram F (pointwise F P) fun _ _ f x h i =>
    (congrArg P (map_map_obj (point i) f.unop x)).mpr (h (f.unop i))

variable {P} {Q : ObjectProperty (F.obj (op ⟨0⟩)).carrier}

/-- The inclusion of a part. -/
def partι : part F P ⟶ F where
  app S := ⟨(pointwise F P S).ι, fun _ => rfl⟩
  naturality _ _ _ := rfl

/-- A part in a larger one. -/
def partMap (h : P ≤ Q) : part F P ⟶ part F Q where
  app S := fullMap (P := pointwise F P S) (Q := pointwise F Q S) (𝟙 (F.obj S))
    fun _ hx i => h _ (hx i)
  naturality _ _ _ := rfl

/-- **The inclusion of a part** on the nerves. -/
theorem isPart_partι (hP : ∀ {x y : (F.obj (op ⟨0⟩)).carrier}, (x ⟶ y) → (P x ↔ P y)) :
    IsPart (nervesMap (partι F (P := P))) where
  isComponentwiseMono S := isComponentwiseMono_nerveMap_ι fun f =>
    forall_congr' fun i => hP ((F.map (point i).op).1.map f)
  mem_range S (x : ComposableArrows (F.obj (op S)).carrier 0) h := by
    refine ⟨(pointwise F P (op S)).lift x fun j i => ?_, rfl⟩
    obtain ⟨z, hz⟩ := h i
    have h₀ := (z.obj 0).2 0
    have e : (z.obj 0).1 = (F.map (point i).op).1.obj (x.obj 0) := congrArg (fun g => g.obj 0) hz
    rw [e, map_map_obj] at h₀
    rw [Subsingleton.elim (α := Fin 1) j 0]
    exact h₀

end FurtherProofs.FiniteSets
