/-
Pairs of locally presentable linear categories and one-member families as pseudofunctors.
-/
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Underlying
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary

/-!
# Pairs and one-member families as pseudofunctors

For a locally presentable linear category `V`, the pair `(C, V)` and the family with `C` as its only
member depend on `C` by normal pseudofunctors.

* `PrTensor.PrOp2.pairPseudofunctor`: the pairs with second member `V`.
* `PrTensor.PrOp2.onePseudofunctor`: the families with a single member.
-/

universe w

open CategoryTheory CategoryTheory.Limits Bicategory InfinityCat

noncomputable section

namespace PrTensor.PrOp2

variable {k : Type w} [Field k] (V : Pr.{w, w, w + 1} k) {C D : Pr.{w, w, w + 1} k}

/-- The object of a pair of categories with given members. -/
def pairObj {V : Pr.{w, w, w + 1} k} (c : C) (v : V) : (pair C V).total
  | 0 => c
  | 1 => v

/-- The morphism of a pair of categories with given members. -/
def pairHom {V : Pr.{w, w, w + 1} k} {x y : (pair C V).total} (f : x (0 : Fin 2) ⟶ y (0 : Fin 2))
    (g : x (1 : Fin 2) ⟶ y (1 : Fin 2)) : x ⟶ y
  | 0 => f
  | 1 => g

/-- A functor on the first member of a pair. -/
def pairMapLeft (F : C ⥤ D) : (pair C V).total ⥤ (pair D V).total where
  obj x := pairObj (F.obj (x (0 : Fin 2))) (x (1 : Fin 2))
  map {x y} f := pairHom (x := pairObj (F.obj (x (0 : Fin 2))) (x (1 : Fin 2)))
    (y := pairObj (F.obj (y (0 : Fin 2))) (y (1 : Fin 2))) (F.map (f (0 : Fin 2))) (f (1 : Fin 2))
  map_id x := funext fun i => by
    fin_cases i
    · exact F.map_id _
    · rfl
  map_comp f g := funext fun i => by
    fin_cases i
    · exact F.map_comp _ _
    · rfl

/-- A cocontinuous linear functor on the first member of a pair is an operation. -/
theorem isHom_pairMapLeft (F : C ⟶ D) :
    IsHom (pair C V) (pair D V) (𝟙 _, pairMapLeft V F.functor) := by
  have key (j : Fin 2) (G : (pair C V).cat j ⥤ (pair D V).cat j)
      (hG : IsCocontinuousLinear k G) (h : pairMapLeft V F.functor ⋙
        Pi.eval (fun i => ((pair D V).cat i : Type (w + 1))) j = Pi.eval _ j ⋙ G) :
      ∃ G : (∀ i : {i : Fin 2 // (𝟙 (FinPtd.of.{w + 2} 2)) i = some j}, (pair C V).cat i.1) ⥤
        (pair D V).cat j, IsCocontinuousMultilinear k G ∧ pairMapLeft V F.functor ⋙ Pi.eval _ j =
          Pi.comap (fun i => (pair C V).cat i) Subtype.val ⋙ G := by
    refine ⟨Pi.eval (fun i : {i : Fin 2 // (𝟙 (FinPtd.of.{w + 2} 2)) i = some j} =>
      ((pair C V).cat i.1 : Type _)) ⟨j, rfl⟩ ⋙ G, fun i x => ?_, h⟩
    obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some_injective _ i.2)
    rw [← Functor.assoc, single_comp_eval_self]
    exact hG
  intro j
  fin_cases j
  · exact key 0 F.functor ⟨F.additive, F.linear, F.preservesColimits⟩ rfl
  · have h : IsCocontinuousLinear k (𝟭 V) := ⟨inferInstance, inferInstance, inferInstance⟩
    exact key 1 (𝟭 V) h rfl

variable (C D) in
/-- The 1-cells between pairs that are cocontinuous linear functors on the first member. -/
def pairLeft : (C ⟶ D) ⥤ (pair C V ⟶ pair D V) where
  obj F := ⟨(𝟙 _, pairMapLeft V F.functor), isHom_pairMapLeft V F⟩
  map {F G} η := ⟨{ app := fun x => pairHom (NatTrans.app η (x (0 : Fin 2))) (𝟙 (x (1 : Fin 2)))
                    naturality := fun x y f => funext fun i => by
                      fin_cases i
                      · exact NatTrans.naturality η _
                      · exact (Category.comp_id _).trans (Category.id_comp _).symm }, rfl⟩
  map_id F := hom₂_ext (NatTrans.ext (funext fun x => funext fun i => by fin_cases i <;> rfl))
  map_comp η θ := hom₂_ext (NatTrans.ext (funext fun x => funext fun i => by
    fin_cases i
    · rfl
    · exact (Category.comp_id _).symm))

/-- A 2-cell to a pair is determined by its components. -/
theorem hom₂_ext_pair {X : PrOp2.{w} k} {f g : X ⟶ pair C D} {η θ : f ⟶ g}
    (h₀ : ∀ x, η.natTrans.app x (0 : Fin 2) = θ.natTrans.app x (0 : Fin 2))
    (h₁ : ∀ x, η.natTrans.app x (1 : Fin 2) = θ.natTrans.app x (1 : Fin 2)) : η = θ :=
  hom₂_ext (NatTrans.ext (funext fun x => funext fun j => by
    fin_cases j
    · exact h₀ x
    · exact h₁ x))

/-- An identity as a composite of identities. -/
private theorem id_eq_comp_map {A B : Type*} [Category A] [Category B] (F : A ⥤ B) (a : A) :
    𝟙 (F.obj a) = 𝟙 (F.obj a) ≫ F.map (𝟙 a) ≫ 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) := by
  simp

/-- The pairs with a fixed second member, as a pseudofunctor of the first one. -/
def pairPseudofunctor : StrictlyUnitaryPseudofunctor (Pr.{w, w, w + 1} k) (PrOp2.{w} k) :=
  .mk'
    { obj C := pair C V
      map F := (pairLeft V _ _).obj F
      map_id C := hom_ext rfl (Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl)
      map₂ η := (pairLeft V _ _).map η
      map₂_id _ := (pairLeft V _ _).map_id _
      map₂_comp _ _ := (pairLeft V _ _).map_comp _ _
      mapComp _ _ := Iso.refl _
      map₂_whisker_left _ _ _ _ := hom₂_ext_pair
        (fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)
        fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right _ _ := hom₂_ext_pair
        (fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)
        fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_left_unitor _ := hom₂_ext_pair
        (fun _ => ((Category.id_comp _).trans (Category.id_comp _)).symm)
        fun _ => ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_right_unitor _ := hom₂_ext_pair
        (fun _ => ((Category.id_comp _).trans (Category.id_comp _)).symm)
        fun _ => ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_associator _ _ H := hom₂_ext_pair
        (fun _ => id_eq_comp_map H.functor _) fun x => id_eq_comp_map (𝟭 V) (x (1 : Fin 2)) }

/-- The families with a single member, as a pseudofunctor of this member. -/
def onePseudofunctor : StrictlyUnitaryPseudofunctor (Pr.{w, w, w + 1} k) (PrOp2.{w} k) :=
  .mk'
    { obj := one
      map F := (oneFunctor _ _).obj F
      map_id _ := rfl
      map₂ η := (oneFunctor _ _).map η
      map₂_id _ := rfl
      map₂_comp _ _ := rfl
      mapComp _ _ := Iso.refl _
      map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_left_unitor _ := ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_right_unitor _ := ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_associator _ _ H := hom₂_ext (NatTrans.ext (funext fun _ => funext fun _ =>
        id_eq_comp_map H.functor _)) }

end PrTensor.PrOp2

end
