import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.StatementNotions.Supercohomology.InvolutiveParts
import Canon.Lemmas.StatementNotions.Supercohomology.WittCover

/-!
# Components of superspaces of diagrams

Let `F` be a diagram of categories with an involution on finite sets, whose nerves glue up to
homotopy.  A component of the superspace of `F` is the superspace of the part of `F` on some of the
objects, if these are joined by morphisms.

## Main definitions

* `Superspace.componentι`: the inclusion of a component.
* `Superspace.liftComponent`: a map of superspaces into a component.
* `FiniteSets.classOf F x`: the component of an object on one point.

## Main results

* `Superspace.subsingleton_component`: components are connected.
* `FiniteSets.isEquivariantWeakEquivalence_liftComponent`: the part of `F` is the component.
-/

universe u v

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace HigherFusion.Superspace

variable {Y Z : Superspace.{u}}

/-- A map of superspaces into a component. -/
def liftComponent (g : Y ⟶ Z) (c : SSet.π₀ Z.X)
    (h : ∀ y : Y.X _⦋0⦌, SSet.π₀.mk (g.hom.app _ y) = c) : Y ⟶ Z.component c where
  hom :=
    { app := fun n => ↾fun y => ⟨g.hom.app n y, fun f =>
        (congrArg SSet.π₀.mk (NatTrans.naturality_apply g.hom f y).symm).trans (h _)⟩
      naturality := fun n m θ => by
        ext y
        refine Subtype.ext ?_
        exact NatTrans.naturality_apply g.hom θ y }
  isModHom := ⟨by
    ext n x
    exact Subtype.ext (hom_smulApp g x.1 x.2)⟩

theorem mk_component {c : SSet.π₀ Z.X} (x : (Z.component c).X _⦋0⦌) : SSet.π₀.mk x.1 = c :=
  have e : Z.X.map (𝟙 _) x.1 = x.1 := ConcreteCategory.congr_hom (Z.X.map_id _) x.1
  (congrArg SSet.π₀.mk e.symm).trans (x.2 (𝟙 _))

variable (Z) in
/-- The inclusion of a component. -/
noncomputable def componentι (c : SSet.π₀ Z.X) : Z.component c ⟶ Z where
  hom := { app := fun _ => ↾fun y => y.1, naturality := fun _ _ _ => rfl }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => rfl

theorem isComponentwiseMono_componentι (c : SSet.π₀ Z.X) :
    IsComponentwiseMono (Z.componentι c).hom := by
  refine ⟨fun _ _ _ h => Subtype.ext h, fun n s v ⟨t, ht⟩ => ⟨⟨s, fun f => ?_⟩, rfl⟩⟩
  have h₀ : SSet.π₀.mk (Z.X.map v.op s) = c := (congrArg _ ht).symm.trans (mk_component t)
  rw [SimplexCategory.eq_const_of_zero v] at h₀
  refine .trans ?_ h₀
  rw [← Quiver.Hom.op_unop f, SimplexCategory.eq_const_of_zero f.unop]
  exact π₀_mk_vertex_eq s _ _

/-- **Components are connected.** -/
theorem subsingleton_component (c : SSet.π₀ Z.X) : Subsingleton (SSet.π₀ (Z.component c).X) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨r, hr, -⟩ := (isComponentwiseMono_componentι c).exists_retraction a
  have h (x : (Z.component c).X _⦋0⦌) : SSet.π₀.mk x = SSet.mapπ₀ r c :=
    have e : r.app _ x.1 = x := ConcreteCategory.congr_hom (NatTrans.congr_app hr _) x
    (congrArg SSet.π₀.mk e.symm).trans
      ((SSet.mapπ₀_mk r x.1).symm.trans (congrArg _ (mk_component x)))
  exact (h a).trans (h b).symm

end HigherFusion.Superspace

namespace FurtherProofs.FiniteSets

open MultifusionClassification MultifusionClassification.InvolutiveCat

/-- Objects joined by a morphism are in one component of the nerve. -/
theorem π₀_mk_eq_of_hom {C : Type u} [Category.{v} C] {x y : ComposableArrows C 0}
    (f : x.obj 0 ⟶ y.obj 0) : SSet.π₀.mk (X := nerve C) x = SSet.π₀.mk (X := nerve C) y :=
  SSet.π₀.sound (SSet.Edge.mk (X := nerve C) (ComposableArrows.mk₁ f)
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))

/-- A full subcategory on objects that are joined is connected. -/
theorem subsingleton_nerve {C : Type u} [Category.{v} C] {P : ObjectProperty C}
    (hP : ∀ {x y : C}, (x ⟶ y) → (P x ↔ P y)) (h : ∀ x y, P x → P y → Zigzag x y) :
    Subsingleton (SSet.π₀ (nerve P.FullSubcategory)) := by
  have key {x y : C} (hxy : Zigzag x y) (hx : P x) (hy : P y) :
      SSet.π₀.mk (X := nerve P.FullSubcategory) (ComposableArrows.mk₀ ⟨x, hx⟩) =
        SSet.π₀.mk (X := nerve P.FullSubcategory) (ComposableArrows.mk₀ ⟨y, hy⟩) := by
    induction hxy with
    | refl => rfl
    | @tail b c _ h ih =>
      rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact (ih ((hP f).2 hy)).trans (π₀_mk_eq_of_hom (ObjectProperty.homMk f))
      · exact (ih ((hP f).1 hy)).trans (π₀_mk_eq_of_hom (ObjectProperty.homMk f)).symm
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective a
  obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective b
  exact key (h _ _ a.2 b.2) a.2 b.2

variable (F : FiniteSetsᵒᵖ ⥤ InvolutiveCat.{u})

/-- The component of an object. -/
noncomputable def classOf (x : (F.obj (op ⟨0⟩)).carrier) : SSet.π₀ (superspace F).X :=
  SSet.π₀.mk (X := (superspace F).X) (ComposableArrows.mk₀ x)

/-- Joined objects have the same component. -/
theorem classOf_eq_of_hom {x y : (F.obj (op ⟨0⟩)).carrier} (f : x ⟶ y) :
    classOf F x = classOf F y :=
  π₀_mk_eq_of_zero (A := nerves F) (π₀_mk_eq_of_hom (x := ComposableArrows.mk₀ x)
    (y := ComposableArrows.mk₀ y) f)

theorem classOf_eq_of_zigzag {x y : (F.obj (op ⟨0⟩)).carrier} (h : Zigzag x y) :
    classOf F x = classOf F y := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    exact ih.trans
      (h.elim (fun ⟨f⟩ => classOf_eq_of_hom F f) fun ⟨f⟩ => (classOf_eq_of_hom F f).symm)

variable (P : ObjectProperty (F.obj (op ⟨0⟩)).carrier)

/-- The superspace of a part in the superspace. -/
noncomputable def superspaceι : superspace (part F P) ⟶ superspace F :=
  Superspace.diagonal.map (Functor.whiskerLeft ofSimplex.op
    (Functor.whiskerRight (partι F) InvolutiveCat.superspace))

variable {P} {c : SSet.π₀ (superspace F).X}

theorem classOf_eq (hc : ∀ x, P x → classOf F x = c) (y : (superspace (part F P)).X _⦋0⦌) :
    SSet.π₀.mk ((superspaceι F P).hom.app _ y) = c := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := ComposableArrows.mk₀_surjective y
  refine .trans ?_ (hc y ((congrFun (pointwise_zero F P) y).mp hy))
  exact congrArg SSet.π₀.mk (ComposableArrows.ext₀ rfl)

/-- The part of all objects in a component is the component. -/
theorem bijective_liftComponent (n) : Function.Bijective
    ((Superspace.liftComponent (superspaceι F fun x => classOf F x = c) c
      (classOf_eq F fun _ h => h)).hom.app n) := by
  refine ⟨fun x y h => eq_of_comp_ι (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
  change ComposableArrows (F.obj (op ⟨n.unop.len⟩)).carrier n.unop.len at y
  refine ⟨(pointwise F _ _).lift y fun j i => ?_, rfl⟩
  have e : (superspace F).X.map (SimplexCategory.const ⦋0⦌ n.unop i).op y =
      ComposableArrows.mk₀ ((F.map (point i).op).1.obj (y.obj i)) := ComposableArrows.ext₀ rfl
  have h₀ : classOf F ((F.map (point i).op).1.obj (y.obj i)) = c :=
    (congrArg SSet.π₀.mk e).symm.trans (hy _)
  rcases le_total i j with h | h
  · exact (classOf_eq_of_hom F ((F.map (point i).op).1.map (y.map (homOfLE h)))).symm.trans h₀
  · exact (classOf_eq_of_hom F ((F.map (point i).op).1.map (y.map (homOfLE h)))).trans h₀

/-- **A component of a superspace** is its part on some of the objects if these are joined and the
values glue. -/
theorem isEquivariantWeakEquivalence_liftComponent (hF : GluesUpToHomotopy (nerves F))
    (hP : ∀ {x y : (F.obj (op ⟨0⟩)).carrier}, (x ⟶ y) → (P x ↔ P y))
    (hc : ∀ x, P x → classOf F x = c) (h : ∀ x y, P x → P y → Zigzag x y)
    (x : (F.obj (op ⟨0⟩)).carrier) (hx : P x) :
    IsEquivariantWeakEquivalence (Superspace.liftComponent (superspaceι F P) c
      (classOf_eq F hc)) := by
  let Q : ObjectProperty (F.obj (op ⟨0⟩)).carrier := fun x => classOf F x = c
  have hQ {x y : (F.obj (op ⟨0⟩)).carrier} (f : x ⟶ y) : Q x ↔ Q y := by
    rw [show Q x = (classOf F x = c) from rfl, classOf_eq_of_hom F f]
  let u := (Superspace.liftComponent (superspaceι F Q) c (classOf_eq F fun _ h => h)).hom
  have : ∀ n, IsIso (u.app n) := fun n => (isIso_iff_bijective _).2 (bijective_liftComponent F n)
  have : IsIso u := NatIso.isIso_of_isIso_app _
  have hu : IsWeakEquivalence u := isWeakEquivalence_of_isIso _
  have := Superspace.subsingleton_component c
  have : Subsingleton (SSet.π₀ (realisation (nerves (part F Q)))) :=
    hu.bijective_mapπ₀.injective.subsingleton
  have : Subsingleton (SSet.π₀ ((nerves (part F P)).obj (op ⟨0⟩))) :=
    subsingleton_nerve (P := pointwise F P (op ⟨0⟩)) (by rw [pointwise_zero]; exact hP)
      (by rw [pointwise_zero]; exact h)
  have := subsingleton_realisation (A := nerves (part F P))
  have hPQ : IsPart (nervesMap (partMap F hc)) :=
    .of_comp (θ := nervesMap (partι F)) (isPart_partι F hP) (isPart_partι F hQ)
  have hv := hPQ.isWeakEquivalence_realisationMap ((isPart_partι F hQ).gluesUpToHomotopy hF)
    (ComposableArrows.mk₀ (⟨x, (congrFun (pointwise_zero F P) x).mpr hx⟩ :
      (pointwise F P (op ⟨0⟩)).FullSubcategory))
  exact hv.comp hu

end FurtherProofs.FiniteSets
