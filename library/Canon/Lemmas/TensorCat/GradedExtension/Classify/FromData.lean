/-
The extension glued from based data on the category of a group.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Based
import Canon.Lemmas.TensorCat.GradedExtension.GlueRealisation
import Mathlib.CategoryTheory.SingleObj

/-!
# The extension of based data

`TensorCat.Loop G` is the category with one object whose morphisms are the elements of `G`,
composed as in `G` and lifted to the universe of the bimodule categories.  Based data on it are
gluing data, and the glued extension has a chart over them.

* `TensorCat.Loop.loop`, `TensorCat.Loop.degree`: morphisms and elements.
* `TensorCat.exists_extension_chart`: based data are charted by an extension.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

/-- The category with one object whose morphisms are the elements of `G`, in their order of
multiplication, lifted two universes up. -/
abbrev Loop (G : Type w) : Type := SingleObj (ULift.{w + 2} Gᵐᵒᵖ)

namespace Loop

variable {G : Type w} [Group G]

/-- The morphism of an element. -/
abbrev loop (g : G) : SingleObj.star (ULift.{w + 2} Gᵐᵒᵖ) ⟶ SingleObj.star _ :=
  ULift.up (MulOpposite.op g)

/-- The element of a morphism. -/
abbrev degree {a b : Loop G} (f : a ⟶ b) : G :=
  f.down.unop

theorem degree_comp {a b c : Loop G} (f : a ⟶ b) (f' : b ⟶ c) :
    degree (f ≫ f') = degree f * degree f' :=
  rfl

theorem loop_comp {g h m : G} (p : g * h = m) : loop g ≫ loop h = loop m :=
  congrArg loop p

end Loop

open Loop

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  (D : (brauerPicardClass k C).NerveData (Loop G)) (hD : D.IsBasedAt (SingleObj.star _))

namespace BimodClass.NerveData

/-- The categories of the data, indexed by the group. -/
abbrev category (g : G) : FinBimodCat k C C :=
  (brauerPicardClass k C).toBimod (D.obj (loop g))

theorem exists_unitEquivalence {X : (brauerPicardClass k C).Obj}
    (hX : X = (brauerPicardClass k C).unit) :
    ∃ J : FinBimodCat.regular C ⟶ (brauerPicardClass k C).toBimod X,
      J.toFunctor.IsEquivalence := by
  subst hX
  exact ⟨𝟙 (FinBimodCat.regular C), inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩

include hD in
theorem exists_gluingData :
    ∃ Γ : GluingData D.category,
      (∀ {g h m : G} (p : g * h = m), Γ.prod p = D.comp (loop_comp p)) ∧
        ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
          (q' : g * hl = m), HEq (Γ.assoc p q p' q')
            (D.assoc (loop_comp p) (loop_comp q) (loop_comp p') (loop_comp q')) :=
  ⟨{ prod := fun p => D.comp (loop_comp p)
     assoc := fun _ _ _ _ => D.assoc _ _ _ _
     pentagon := fun _ _ _ _ _ _ _ _ _ _ u v r s => D.pentagon _ _ _ _ _ _ _ _ _ _ u v r s
     unit := (exists_unitEquivalence hD.obj_id).choose
     unit_isEquivalence := (exists_unitEquivalence hD.obj_id).choose_spec },
    fun _ => rfl, fun _ _ _ _ => HEq.rfl⟩

end BimodClass.NerveData

variable [Finite G]

namespace GluingData

variable {M : G → FinBimodCat k C C} (Γ : GluingData M) (hC : IsFusion k C.carrier)

theorem includeIso_refl {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) :
    (includeIso (Γ := Γ) p (c := Γ.prod p) (H := 𝟙 (M m)) (fun _ _ => Iso.refl _) x y).hom =
      (Γ.singleTensor p x y).hom := by
  change (Γ.single m).map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The tensor product of concentrated families compares a product with the tensor product. -/
def singleComparison {g h m : G} (p : g * h = m) :
    GradedExtension.Comparison (Γ.prod p) (Γ.singleBimod hC g) (Γ.singleBimod hC h)
      (Γ.singleBimod hC m) where
  iso x y := Γ.singleTensor p x y
  naturality_left {x x'} f y := by
    have h := singleTensor_naturality_left (Γ := Γ) p f y
    change (Γ.single m).map _ ≫ _ = _
    refine Eq.trans ?_ h
    simp [boxMap]
    rfl
  naturality_right x {y y'} f := by
    have h := singleTensor_naturality_right (Γ := Γ) p x f
    change (Γ.single m).map _ ≫ _ = _
    refine Eq.trans ?_ h
    simp [boxMap]
    rfl
  balancing x β y := by
    have h := (includeIso_spec (Γ := Γ) p (Γ.prod p) (𝟙 (M m)) _
      (Γ.prod p).isInducedIso_refl).2.1 x β y
    simp only [includeIso_refl] at h
    exact h
  left d x y := by
    have h := (includeIso_spec (Γ := Γ) p (Γ.prod p) (𝟙 (M m)) _
      (Γ.prod p).isInducedIso_refl).2.2.1 d x y
    simp only [includeIso_refl] at h
    refine Eq.trans ?_ h
    refine congrArg (fun t => _ ≫ t ≫ _) ?_
    erw [BimoduleFunctor.δₗ_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  right x y d := by
    have h := (includeIso_spec (Γ := Γ) p (Γ.prod p) (𝟙 (M m)) _
      (Γ.prod p).isInducedIso_refl).2.2.2 x y d
    simp only [includeIso_refl] at h
    refine Eq.trans ?_ h
    refine congrArg (fun t => _ ≫ t ≫ _) ?_
    erw [BimoduleFunctor.δᵣ_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

instance (g : G) : (GradedExtension.intoTotal (Γ.singleBimod hC g)).Full :=
  inferInstanceAs (Γ.single g).Full

instance (g : G) : (GradedExtension.intoTotal (Γ.singleBimod hC g)).Faithful :=
  inferInstanceAs (Γ.single g).Faithful

theorem assocIso_singleComparison {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl)
    (p' : gh * l = m) (q' : g * hl = m) :
    GradedExtension.Comparison.assocIso (Γ.singleComparison hC p) (Γ.singleComparison hC p')
      (Γ.singleComparison hC q) (Γ.singleComparison hC q') = Γ.assoc p q p' q' :=
  BimodClass.AssocIso.ext' fun x y z => by
    apply (GradedExtension.intoTotal (Γ.singleBimod hC m)).map_injective
    let i := (Γ.singleComparison hC q').iso x (((Γ.prod q).functor.functor.obj y).obj z) ≪≫
      whiskerLeftIso ((GradedExtension.intoTotal (Γ.singleBimod hC g)).obj x)
        ((Γ.singleComparison hC q).iso y z)
    rw [← cancel_mono i.hom]
    exact (GradedExtension.Comparison.map_assocMap _ _ _ _ x y z).trans
      (Γ.singleTensorIso_assoc p q p' q' x y z)

end GluingData

include hD in
/-- Based data on the category of a finite group are charted by an extension. -/
theorem exists_extension_chart (hC : IsFusion k C.carrier) :
    ∃ E : GradedExtension C G, Nonempty (E.Chart Loop.degree D) := by
  obtain ⟨Γ, hprod, hassoc⟩ := BimodClass.NerveData.exists_gluingData D hD
  obtain ⟨prod, assoc, pentagon, unit, hunit⟩ := Γ
  obtain rfl : @prod = fun {g h m : G} (p : g * h = m) => D.comp (loop_comp p) := by
    funext g h m p
    exact hprod p
  let Γ : GluingData D.category := ⟨_, assoc, pentagon, unit, hunit⟩
  refine ⟨Γ.extension hC, ⟨
    { map := fun {a b} f => Γ.singleBimod hC (degree f)
      full := fun f => inferInstanceAs (Γ.single (degree f)).Full
      faithful := fun f => inferInstanceAs (Γ.single (degree f)).Faithful
      essImage := fun f X => GluingData.grading_component_iff (degree f) X
      cmp := fun p => Γ.singleComparison hC (congrArg degree p)
      assoc_eq := fun p q p' q' => (Γ.assocIso_singleComparison hC _ _ _ _).trans
        (eq_of_heq (hassoc (congrArg degree p) (congrArg degree q) (congrArg degree p')
          (congrArg degree q'))) }⟩⟩

end TensorCat

end
