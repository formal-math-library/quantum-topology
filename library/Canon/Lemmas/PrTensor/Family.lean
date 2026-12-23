/-
Families of objects of a category indexed by a type: the families concentrated in one
degree, the decomposition of a family as the coproduct of its members, and functors on
families.
-/
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Families of objects indexed by a type

For a type `I` and a category `X`, the functors `Discrete I ⥤ X` are the families of objects
of `X` indexed by `I`. This file is stated over Mathlib alone.

## The families concentrated in one degree

* `PrTensorLemmas.familySingle i`: the functor sending `x` to the family with `x` in degree
  `i` and an initial object in every other degree, Mathlib's left adjoint of the evaluation
  at `i`. It is additive, linear and preserves colimits.
* `PrTensorLemmas.isColimitFamilySingleCofan`: every family `A` is the coproduct of the
  families `familySingle i (A i)`.
* `PrTensorLemmas.natTrans_ext_of_app_familySingle`,
  `PrTensorLemmas.exists_natTrans_app_familySingle`,
  `PrTensorLemmas.nonempty_iso_of_familySingle_iso`: natural transformations out of a
  coproduct preserving functor on families correspond to families of natural transformations
  between the restrictions to the families concentrated in each degree.

## Functors on families

* `PrTensorLemmas.familyDesc G`: the functor `A ↦ ∐ i, G i (A i)` on families given by
  functors `G i`. It is additive, linear and preserves colimits when the `G i` are and do,
  and it restricts to `G i` on the families concentrated in degree `i`
  (`PrTensorLemmas.nonempty_familySingle_comp_familyDesc_iso`).
* `PrTensorLemmas.familyBifunctor I T`: for a functor of two variables `T`, the functor of
  two variables sending a family `(A i)` and an object `n` to the family `(T (A i, n))`;
  when `T` preserves coproducts in the first variable it commutes with the families
  concentrated in one degree (`PrTensorLemmas.compFamilySingleIso`).

## Local presentability, and families of vector spaces

* `PrTensorLemmas.isLocallyPresentable_discrete_functor`: families in a locally presentable
  category with pullbacks form a locally presentable category.
* `PrTensorLemmas.isEmpty_equivalence_discrete_functor_moduleCat`: the category of families
  of vector spaces indexed by a type with two distinct elements is not equivalent to the
  category of vector spaces.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits

universe w v v' v'' u u' u''

section Single

variable {I : Type w} {X : Type u} [Category.{v} X]
  [∀ a b : Discrete I, HasCoproductsOfShape (a ⟶ b) X]

/-- The family with a given object in degree `i` and an initial object in every other
degree, as a functor: the left adjoint of the evaluation at `i`. -/
noncomputable abbrev familySingle (i : I) : X ⥤ Discrete I ⥤ X :=
  evaluationLeftAdjoint X (Discrete.mk i)

/-- The inclusion of the member of degree `i` of a family, placed in degree `i`, into the
family. -/
noncomputable abbrev familySingleι (i : I) (A : Discrete I ⥤ X) :
    (familySingle i).obj (A.obj ⟨i⟩) ⟶ A :=
  (evaluationAdjunctionRight X (Discrete.mk i)).counit.app A

set_option backward.isDefEq.respectTransparency false in
/-- Every family is the coproduct of its members, each placed in its degree. -/
noncomputable def isColimitFamilySingleCofan (A : Discrete I ⥤ X) :
    IsColimit (Cofan.mk A fun i => familySingleι i A) :=
  evaluationJointlyReflectsColimits _ fun ⟨j⟩ =>
    { desc := fun s =>
        Sigma.ι (fun _ : (Discrete.mk j ⟶ Discrete.mk j) => A.obj ⟨j⟩) (𝟙 _) ≫
          s.ι.app ⟨j⟩
      fac := fun s ⟨i⟩ => by
        refine Sigma.hom_ext _ _ fun h => ?_
        obtain rfl : i = j := Discrete.eq_of_hom h
        obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
        simp
      uniq := fun s m hm => by
        rw [← hm ⟨j⟩]
        simp }

end Single

section Restriction

variable {I : Type w} {X : Type u} [Category.{v} X]
  [∀ a b : Discrete I, HasCoproductsOfShape (a ⟶ b) X]
  {D : Type u'} [Category.{v'} D]

/-- The image under a coproduct preserving functor of the decomposition of a family. -/
noncomputable def mapFamilySingleCofanIsColimit (G : (Discrete I ⥤ X) ⥤ D)
    [PreservesColimitsOfShape (Discrete I) G] (A : Discrete I ⥤ X) :
    IsColimit (Cofan.mk (G.obj A) fun i => G.map (familySingleι i A)) :=
  isColimitCofanMkObjOfIsColimit G _ _ (isColimitFamilySingleCofan A)

/-- A natural transformation out of a coproduct preserving functor on families is determined
by its components at the families concentrated in one degree. -/
theorem natTrans_ext_of_app_familySingle {G G' : (Discrete I ⥤ X) ⥤ D}
    [PreservesColimitsOfShape (Discrete I) G] {α β : G ⟶ G'}
    (h : ∀ (i : I) (x : X), α.app ((familySingle i).obj x) = β.app ((familySingle i).obj x)) :
    α = β := by
  ext A
  refine Cofan.IsColimit.hom_ext (mapFamilySingleCofanIsColimit G A) _ _ fun i => ?_
  change G.map _ ≫ α.app A = G.map _ ≫ β.app A
  rw [α.naturality, β.naturality, h]

/-- Natural transformations between the restrictions of two functors on families to the
families concentrated in each degree assemble to a natural transformation, when the first
functor preserves coproducts. -/
theorem exists_natTrans_app_familySingle (G G' : (Discrete I ⥤ X) ⥤ D)
    [PreservesColimitsOfShape (Discrete I) G]
    (β : ∀ i : I, familySingle i ⋙ G ⟶ familySingle i ⋙ G') :
    ∃ α : G ⟶ G', ∀ (i : I) (x : X), α.app ((familySingle i).obj x) = (β i).app x := by
  let app : ∀ A : Discrete I ⥤ X, G.obj A ⟶ G'.obj A := fun A =>
    Cofan.IsColimit.desc (mapFamilySingleCofanIsColimit G A)
      fun i => (β i).app (A.obj ⟨i⟩) ≫ G'.map (familySingleι i A)
  have happ : ∀ (A : Discrete I ⥤ X) (i : I), G.map (familySingleι i A) ≫ app A =
      (β i).app (A.obj ⟨i⟩) ≫ G'.map (familySingleι i A) := fun A i =>
    Cofan.IsColimit.fac (mapFamilySingleCofanIsColimit G A) _ i
  refine ⟨{ app := app, naturality := fun A B φ => ?_ }, fun i x => ?_⟩
  · refine Cofan.IsColimit.hom_ext (mapFamilySingleCofanIsColimit G A) _ _ fun i => ?_
    change G.map (familySingleι i A) ≫ G.map φ ≫ app B =
      G.map (familySingleι i A) ≫ app A ≫ G'.map φ
    have hn : familySingleι i A ≫ φ =
        (familySingle i).map (φ.app ⟨i⟩) ≫ familySingleι i B :=
      ((evaluationAdjunctionRight X (Discrete.mk i)).counit.naturality φ).symm
    rw [← G.map_comp_assoc, hn, G.map_comp_assoc, happ, reassoc_of% (happ A i), ← G'.map_comp,
      hn, G'.map_comp]
    exact (β i).naturality_assoc (φ.app ⟨i⟩) _
  · let η : x ⟶ ((familySingle i).obj x).obj ⟨i⟩ :=
      (evaluationAdjunctionRight X (Discrete.mk i)).unit.app x
    have ht : (familySingle i).map η ≫ familySingleι i ((familySingle i).obj x) = 𝟙 _ :=
      (evaluationAdjunctionRight X (Discrete.mk i)).left_triangle_components x
    have h₁ : G.map ((familySingle i).map η) ≫
        G.map (familySingleι i ((familySingle i).obj x)) = 𝟙 _ := by
      rw [← G.map_comp, ht, G.map_id]
    have h₂ : G'.map ((familySingle i).map η) ≫
        G'.map (familySingleι i ((familySingle i).obj x)) = 𝟙 _ := by
      rw [← G'.map_comp, ht, G'.map_id]
    calc app ((familySingle i).obj x)
        = (G.map ((familySingle i).map η) ≫ G.map (familySingleι i _)) ≫ app _ := by
          rw [h₁, Category.id_comp]
      _ = G.map ((familySingle i).map η) ≫ (β i).app _ ≫ G'.map (familySingleι i _) := by
          rw [Category.assoc, happ]
      _ = (β i).app x ≫ G'.map ((familySingle i).map η) ≫ G'.map (familySingleι i _) :=
          (β i).naturality_assoc η _
      _ = (β i).app x := by
          rw [h₂]
          exact Category.comp_id _

/-- Two coproduct preserving functors on families are isomorphic as soon as their
restrictions to the families concentrated in each degree are. -/
theorem nonempty_iso_of_familySingle_iso (G G' : (Discrete I ⥤ X) ⥤ D)
    [PreservesColimitsOfShape (Discrete I) G] [PreservesColimitsOfShape (Discrete I) G']
    (e : ∀ i : I, familySingle i ⋙ G ≅ familySingle i ⋙ G') : Nonempty (G ≅ G') := by
  obtain ⟨α, hα⟩ := exists_natTrans_app_familySingle G G' fun i => (e i).hom
  obtain ⟨β, hβ⟩ := exists_natTrans_app_familySingle G' G fun i => (e i).inv
  exact ⟨⟨α, β, natTrans_ext_of_app_familySingle fun i x => by simp [hα, hβ],
    natTrans_ext_of_app_familySingle fun i x => by simp [hα, hβ]⟩⟩

end Restriction

section SingleLinear

variable {I : Type w} {X : Type u} [Category.{v} X] [Preadditive X]
  [∀ a b : Discrete I, HasCoproductsOfShape (a ⟶ b) X]

/-- The functor placing an object in degree `i` is additive. -/
instance familySingle_additive (i : I) : (familySingle (X := X) i).Additive :=
  (evaluationAdjunctionRight X (Discrete.mk i)).left_adjoint_additive

set_option backward.isDefEq.respectTransparency false in
/-- The functor placing an object in degree `i` is linear. -/
instance familySingle_linear (R : Type*) [Semiring R] [Linear R X] (i : I) :
    (familySingle (X := X) i).Linear R where
  map_smul f r := by
    ext j
    refine Sigma.hom_ext _ _ fun h => ?_
    simp

/-- The functor placing an object in degree `i` preserves colimits, as a left adjoint. -/
noncomputable instance familySingle_preservesColimitsOfSize (i : I) :
    PreservesColimitsOfSize.{w, w} (familySingle (X := X) i) :=
  (evaluationAdjunctionRight X (Discrete.mk i)).leftAdjoint_preservesColimits

end SingleLinear

section Desc

variable {I : Type w} {X : Type u} [Category.{v} X] {D : Type u'} [Category.{v'} D]

/-- The functor on families that applies the functor `G i` to the member of degree `i`. -/
@[simps]
def familyMap (G : I → X ⥤ D) : (Discrete I ⥤ X) ⥤ Discrete I ⥤ D where
  obj A := Discrete.functor fun i => (G i).obj (A.obj ⟨i⟩)
  map φ := Discrete.natTrans fun i => (G i.as).map (φ.app i)

variable [HasColimitsOfShape (Discrete I) D]

/-- The functor on families `A ↦ ∐ i, G i (A i)` given by a family of functors `G i`. -/
noncomputable def familyDesc (G : I → X ⥤ D) : (Discrete I ⥤ X) ⥤ D :=
  familyMap G ⋙ colim

/-- The inclusion of the summand of degree `i`. -/
noncomputable def familyDescι (G : I → X ⥤ D) (i : I) (A : Discrete I ⥤ X) :
    (G i).obj (A.obj ⟨i⟩) ⟶ (familyDesc G).obj A :=
  colimit.ι ((familyMap G).obj A) ⟨i⟩

@[reassoc]
theorem familyDescι_map (G : I → X ⥤ D) {A B : Discrete I ⥤ X} (φ : A ⟶ B) (i : I) :
    familyDescι G i A ≫ (familyDesc G).map φ =
      (G i).map (φ.app ⟨i⟩) ≫ familyDescι G i B :=
  colimit.ι_map _ _

/-- The value of `familyDesc G` at a family is the coproduct of the values of the `G i`
at its members. -/
noncomputable def isColimitFamilyDescCofan (G : I → X ⥤ D) (A : Discrete I ⥤ X) :
    IsColimit (Cofan.mk ((familyDesc G).obj A) fun i => familyDescι G i A) :=
  (colimit.isColimit ((familyMap G).obj A)).ofIsoColimit
    (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)

/-- The functor `familyDesc G` preserves the colimits that all the `G i` preserve. -/
instance familyDesc_preservesColimitsOfShape (G : I → X ⥤ D) (J : Type*) [Category J]
    [HasColimitsOfShape J X] [∀ i, PreservesColimitsOfShape J (G i)] :
    PreservesColimitsOfShape J (familyDesc G) := by
  have : PreservesColimitsOfShape J (familyMap G) :=
    preservesColimitsOfShape_of_evaluation _ _ fun ⟨i⟩ =>
      (inferInstance : PreservesColimitsOfShape J ((evaluation (Discrete I) X).obj ⟨i⟩ ⋙ G i))
  have : PreservesColimitsOfShape J (colim : (Discrete I ⥤ D) ⥤ D) :=
    (colimConstAdj.leftAdjoint_preservesColimits).preservesColimitsOfShape
  exact inferInstanceAs (PreservesColimitsOfShape J (familyMap G ⋙ colim))

/-- The functor `familyDesc G` is additive when the `G i` are. -/
instance familyDesc_additive [Preadditive X] [Preadditive D] (G : I → X ⥤ D)
    [∀ i, (G i).Additive] : (familyDesc G).Additive where
  map_add {A B f g} := by
    refine Cofan.IsColimit.hom_ext (isColimitFamilyDescCofan G A) _ _ fun i => ?_
    change familyDescι G i A ≫ _ = familyDescι G i A ≫ _
    rw [Preadditive.comp_add, familyDescι_map, familyDescι_map, familyDescι_map,
      NatTrans.app_add, Functor.map_add, Preadditive.add_comp]

/-- The functor `familyDesc G` is linear when the `G i` are. -/
instance familyDesc_linear (R : Type*) [Semiring R] [Preadditive X] [Preadditive D]
    [Linear R X] [Linear R D] (G : I → X ⥤ D) [∀ i, (G i).Linear R] :
    (familyDesc G).Linear R where
  map_smul {A B} f r := by
    refine Cofan.IsColimit.hom_ext (isColimitFamilyDescCofan G A) _ _ fun i => ?_
    change familyDescι G i A ≫ _ = familyDescι G i A ≫ _
    rw [Linear.comp_smul, familyDescι_map, familyDescι_map, NatTrans.app_smul,
      Functor.map_smul, Linear.smul_comp]

end Desc

section DescSingle

variable {I : Type w} {X : Type u} [Category.{v} X] [Preadditive X]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  [∀ a b : Discrete I, HasCoproductsOfShape (a ⟶ b) X] [HasColimitsOfShape (Discrete I) D]

set_option backward.isDefEq.respectTransparency false in
/-- The family concentrated in degree `i` is zero in every other degree. -/
theorem isZero_familySingle_obj_obj {i j : I} (hij : i ≠ j) (x : X) :
    IsZero (((familySingle i).obj x).obj ⟨j⟩) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun h => absurd (Discrete.eq_of_hom h) hij

/-- The inclusion of an object into the member of degree `i` of the family concentrated in
degree `i` at this object. -/
noncomputable abbrev familySingleη (i : I) (x : X) : x ⟶ ((familySingle i).obj x).obj ⟨i⟩ :=
  (evaluationAdjunctionRight X (Discrete.mk i)).unit.app x

set_option backward.isDefEq.respectTransparency false in
/-- The member of degree `i` of the family concentrated in degree `i` at `x` is `x`. -/
instance isIso_familySingleη (i : I) (x : X) : IsIso (familySingleη i x) :=
  ⟨Sigma.desc fun _ => 𝟙 x, by simp [familySingleη], by
    refine Sigma.hom_ext _ _ fun h => ?_
    obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
    simp only [familySingleη, evaluationAdjunctionRight_unit_app, Sigma.ι_desc_assoc,
      Category.id_comp]
    exact (Category.comp_id _).symm⟩

/-- On a family concentrated in degree `i` the summand of degree `i` of `familyDesc G` is
the whole coproduct. -/
theorem isIso_familyDescι_familySingle (G : I → X ⥤ D) [∀ i, (G i).Additive] (i : I)
    (x : X) :
    IsIso (familyDescι G i ((familySingle i).obj x)) := by
  classical
  let c := isColimitFamilyDescCofan G ((familySingle i).obj x)
  let r : (familyDesc G).obj ((familySingle i).obj x) ⟶
      (G i).obj (((familySingle i).obj x).obj ⟨i⟩) :=
    Cofan.IsColimit.desc c fun j => if h : j = i then eqToHom (by rw [h]) else 0
  have hr : ∀ j, familyDescι G j ((familySingle i).obj x) ≫ r =
      if h : j = i then eqToHom (by rw [h]) else 0 := fun j => Cofan.IsColimit.fac c _ j
  refine ⟨r, by simpa using hr i, Cofan.IsColimit.hom_ext c _ _ fun j => ?_⟩
  change familyDescι G j _ ≫ r ≫ familyDescι G i _ = familyDescι G j _ ≫ 𝟙 _
  by_cases h : j = i
  · subst h
    rw [reassoc_of% (hr j)]
    simp
  · exact ((G j).map_isZero (isZero_familySingle_obj_obj (Ne.symm h) x)).eq_of_src _ _

/-- The functor `familyDesc G` restricts to `G i` on the families concentrated in degree
`i`. -/
theorem nonempty_familySingle_comp_familyDesc_iso (G : I → X ⥤ D) [∀ i, (G i).Additive]
    (i : I) :
    Nonempty (familySingle i ⋙ familyDesc G ≅ G i) := by
  let τ : G i ⟶ familySingle i ⋙ familyDesc G :=
    { app := fun x => (G i).map (familySingleη i x) ≫ familyDescι G i ((familySingle i).obj x)
      naturality := fun x y f => by
        have hη : familySingleη i x ≫ ((familySingle i).map f).app ⟨i⟩ =
            f ≫ familySingleη i y :=
          ((evaluationAdjunctionRight X (Discrete.mk i)).unit.naturality f).symm
        change (G i).map f ≫ (G i).map (familySingleη i y) ≫ familyDescι G i _ =
          ((G i).map (familySingleη i x) ≫ familyDescι G i _) ≫
            (familyDesc G).map ((familySingle i).map f)
        rw [Category.assoc, familyDescι_map, ← (G i).map_comp_assoc, ← (G i).map_comp_assoc,
          hη] }
  have : ∀ x, IsIso (τ.app x) := fun x => by
    have := isIso_familyDescι_familySingle G i x
    exact inferInstanceAs
      (IsIso ((G i).map (familySingleη i x) ≫ familyDescι G i ((familySingle i).obj x)))
  have := NatIso.isIso_of_isIso_app τ
  exact ⟨(asIso τ).symm⟩

end DescSingle

section Bifunctor

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v'} N]
  {P : Type u''} [Category.{v''} P]

/-- The functor of two variables on families induced by a functor of two variables `T`: it
sends a family `(A i)` and an object `n` to the family `(T (A i, n))`. -/
def familyBifunctor (I : Type w) (T : M ⥤ N ⥤ P) :
    (Discrete I ⥤ M) ⥤ N ⥤ Discrete I ⥤ P :=
  Functor.whiskeringLeft (Discrete I) M P ⋙
    (Functor.whiskeringLeft N (M ⥤ P) (Discrete I ⥤ P)).obj T.flip

variable {I : Type w}

@[simp]
theorem familyBifunctor_obj_obj_obj (T : M ⥤ N ⥤ P) (A : Discrete I ⥤ M) (n : N)
    (j : Discrete I) :
    (((familyBifunctor I T).obj A).obj n).obj j = (T.obj (A.obj j)).obj n :=
  rfl

variable [∀ a b : Discrete I, HasCoproductsOfShape (a ⟶ b) M]
  [∀ a b : Discrete I, HasCoproductsOfShape (a ⟶ b) P]

set_option backward.isDefEq.respectTransparency false in
/-- A functor of two variables that preserves coproducts in the first variable commutes
with the formation of the families concentrated in one degree. -/
noncomputable def compFamilySingleIso (T : M ⥤ N ⥤ P)
    [∀ (n : N) (a b : Discrete I), PreservesColimitsOfShape (Discrete (a ⟶ b)) (T.flip.obj n)]
    (i : I) :
    T ⋙ (Functor.whiskeringRight N P (Discrete I ⥤ P)).obj (familySingle i) ≅
      familySingle i ⋙ familyBifunctor I T :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun n => NatIso.ofComponents
        (fun j => (PreservesCoproduct.iso (T.flip.obj n)
          (fun _ : (Discrete.mk i ⟶ j) => m)).symm)
        (fun {j j'} g => by
          refine Sigma.hom_ext _ _ fun h => ?_
          have e₁ := ι_comp_sigmaComparison (T.flip.obj n)
            (fun _ : (Discrete.mk i ⟶ j') => m) (h ≫ g)
          have e₂ := ι_comp_sigmaComparison (T.flip.obj n) (fun _ : (Discrete.mk i ⟶ j) => m) h
          dsimp at e₁ e₂
          simp [familyBifunctor, PreservesCoproduct.inv_hom, e₁, reassoc_of% e₂,
            ← NatTrans.comp_app, ← Functor.map_comp]))
      (fun {n n'} g => by
        ext j
        refine Sigma.hom_ext _ _ fun h => ?_
        have e₁ := ι_comp_sigmaComparison (T.flip.obj n') (fun _ : (Discrete.mk i ⟶ j) => m) h
        have e₂ := ι_comp_sigmaComparison (T.flip.obj n) (fun _ : (Discrete.mk i ⟶ j) => m) h
        dsimp at e₁ e₂
        simp [familyBifunctor, PreservesCoproduct.inv_hom, e₁, reassoc_of% e₂]
        rfl))
    (fun {m m'} f => by
      ext n j
      refine Sigma.hom_ext _ _ fun h => ?_
      have e₁ := ι_comp_sigmaComparison (T.flip.obj n) (fun _ : (Discrete.mk i ⟶ j) => m') h
      have e₂ := ι_comp_sigmaComparison (T.flip.obj n) (fun _ : (Discrete.mk i ⟶ j) => m) h
      dsimp at e₁ e₂
      simp [familyBifunctor, PreservesCoproduct.inv_hom, e₁, reassoc_of% e₂]
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← T.map_comp, ← T.map_comp,
        Sigma.ι_desc])

end Bifunctor

section Presentable

/-- The category of families, indexed by a small type, of objects of a locally presentable
category with pullbacks is locally presentable. -/
theorem isLocallyPresentable_discrete_functor (I : Type w) (P : Type u) [Category.{v} P]
    [IsLocallyPresentable.{w} P] [HasPullbacks P] : IsLocallyPresentable.{w} (Discrete I ⥤ P) :=
  ((Discrete.opposite I).congrLeft (E := P)).isLocallyPresentable

end Presentable

section Vect

variable (k : Type u) [Field k]

/-- Between any two nonzero vector spaces there is a nonzero linear map. -/
theorem exists_ne_zero_of_not_isZero_moduleCat {V W : ModuleCat.{u} k} (hV : ¬ IsZero V)
    (hW : ¬ IsZero W) : ∃ f : V ⟶ W, f ≠ 0 := by
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hV hW
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨g, hg⟩ := (LinearMap.toSpanSingleton k V v).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton k hv)
  have hgv : g v = 1 := by simpa using LinearMap.congr_fun hg (1 : k)
  refine ⟨ModuleCat.ofHom ((LinearMap.toSpanSingleton k W w).comp g), fun h => hw ?_⟩
  have := congrArg (fun f : V ⟶ W => f.hom v) h
  simpa [hgv] using this

/-- The category of families of vector spaces indexed by a type with two distinct elements
is not equivalent to the category of vector spaces: the two families with the ground field
in one degree and zero elsewhere are nonzero and have no nonzero morphism between them. -/
theorem isEmpty_equivalence_discrete_functor_moduleCat {I : Type u} {i j : I} (hij : i ≠ j) :
    IsEmpty ((Discrete I ⥤ ModuleCat.{u} k) ≌ ModuleCat.{u} k) := by
  refine ⟨fun e => ?_⟩
  let A : Discrete I ⥤ ModuleCat.{u} k := (familySingle i).obj (ModuleCat.of k k)
  let B : Discrete I ⥤ ModuleCat.{u} k := (familySingle j).obj (ModuleCat.of k k)
  have hAB : Subsingleton (A ⟶ B) := ⟨fun f g =>
    ((evaluationAdjunctionRight _ (Discrete.mk i)).homEquiv _ _).injective
      ((isZero_familySingle_obj_obj (Ne.symm hij) _).eq_of_tgt _ _)⟩
  have hne : ∀ l : I, ¬ IsZero (e.functor.obj ((familySingle l).obj (ModuleCat.of k k))) :=
    fun l hz => by
      have h₁ : 𝟙 ((familySingle l).obj (ModuleCat.of k k)) = 0 :=
        e.functor.map_injective (hz.eq_of_src _ _)
      have h₂ : 𝟙 (((familySingle l).obj (ModuleCat.of k k)).obj ⟨l⟩) = 0 :=
        congrArg (fun τ => τ.app (Discrete.mk l)) h₁
      exact id_moduleCat_unit_ne_zero k ((((IsZero.iff_id_eq_zero _).2 h₂).of_iso
        (asIso (familySingleη l (ModuleCat.of k k)))).eq_of_src _ _)
  obtain ⟨f, hf⟩ := exists_ne_zero_of_not_isZero_moduleCat k (hne i) (hne j)
  have h : e.functor.preimage f = e.functor.preimage 0 := hAB.elim _ _
  exact hf (by simpa using congrArg e.functor.map h)

end Vect

end PrTensorLemmas
