import Canon.Lemmas.CategoryTheory.KaroubiExtension
import Canon.Lemmas.Published5.StringNet.BoxProduct

/-!
# Boundary values on a single circle

A family of one circle has the boundary values of the circle, and the string nets on one annulus as
morphisms. So its completed category of boundary values is that of the circle.

## Main results

* `RefinedNotions.StringNet.renumberIso`: the summands of an object of a completion numbered anew.
* `RefinedNotions.StringNet.exists_oneCircleEquivalence`: the equivalence of the completed categories.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents PiTensorProduct
open Published5.StringNet

universe w v u

namespace RefinedNotions.StringNet

section Renumber

variable {D : Type u} [Category.{v} D] [Preadditive D] (Y : Karoubi (Mat_ D)) {ι : Type}
  [Fintype ι] (e : ι ≃ Y.X.ι)

theorem sum_idem (i j : Y.X.ι) : ∑ l, Y.p i l ≫ Y.p l j = Y.p i j :=
  congrFun (congrFun Y.idem i) j

theorem sum_idem_equiv (i j : Y.X.ι) : ∑ l, Y.p i (e l) ≫ Y.p (e l) j = Y.p i j :=
  (e.sum_comp fun l => Y.p i l ≫ Y.p l j).trans (sum_idem Y i j)

/-- An object of the completion with its summands numbered anew. -/
noncomputable def renumber : Karoubi (Mat_ D) where
  X := ⟨ι, fun i => Y.X.X (e i)⟩
  p := fun i j => Y.p (e i) (e j)
  idem := funext fun _ => funext fun _ => sum_idem_equiv Y e _ _

/-- The numbers of the summands do not matter. -/
noncomputable def renumberIso : Y ≅ renumber Y e where
  hom :=
    { f := fun i j => Y.p i (e j)
      comm := (congrArg (Y.p ≫ ·) (funext fun i => funext fun j => sum_idem_equiv Y e i (e j))).trans
        (funext fun i => funext fun j => sum_idem Y i (e j)) }
  inv :=
    { f := fun i j => Y.p (e i) j
      comm := (congrArg ((renumber Y e).p ≫ ·)
          (funext fun i => funext fun j => sum_idem Y (e i) j)).trans
        (funext fun i => funext fun j => sum_idem_equiv Y e (e i) j) }
  hom_inv_id := Karoubi.hom_ext _ _ (funext fun i => funext fun j => sum_idem_equiv Y e i j)
  inv_hom_id := Karoubi.hom_ext _ _ (funext fun i => funext fun j => sum_idem Y (e i) (e j))

end Renumber

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

/-- A boundary value on the circle as one on a family of one circle. -/
noncomputable def oneCircle : CircleCat k C ⥤ CirclesCat k C Unit where
  obj V := CirclesCat.obj k fun _ => V
  map f := tprod k fun _ => f
  map_id _ := rfl
  map_comp _ _ := (map₂_tprod_tprod ..).symm

variable {k C}

theorem oneCircle_map {V W : CircleCat k C} (f : V ⟶ W) :
    (oneCircle k C).map f = (subsingletonEquiv (R := k) (s := fun _ : Unit => (V ⟶ W)) ()).symm f :=
  (subsingletonEquiv_symm_apply' (R := k) (M := V ⟶ W) () f).symm

instance : (oneCircle k C).Additive where
  map_add {V W f g} := by
    rw [oneCircle_map, oneCircle_map, oneCircle_map]
    exact map_add (subsingletonEquiv (R := k) (s := fun _ : Unit => (V ⟶ W)) ()).symm f g

instance : (oneCircle k C).IsEquivalence where
  faithful := ⟨fun {V W} f g h =>
    (subsingletonEquiv (R := k) (s := fun _ : Unit => (V ⟶ W)) ()).symm.injective
      ((oneCircle_map f).symm.trans (h.trans (oneCircle_map g)))⟩
  full := ⟨fun {V W} f =>
    ⟨subsingletonEquiv (R := k) (s := fun _ : Unit => (V ⟶ W)) () f, (oneCircle_map _).trans
      ((subsingletonEquiv (R := k) (s := fun _ : Unit => (V ⟶ W)) ()).symm_apply_apply f)⟩⟩
  essSurj := ⟨fun V => ⟨V (), ⟨Iso.refl _⟩⟩⟩

instance : (oneCircle k C).mapMat_.IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h => funext fun i => funext fun j =>
    (oneCircle k C).map_injective (congrFun (congrFun h i) j)⟩
  full := ⟨fun {_ _} f => ⟨fun i j => (oneCircle k C).preimage (f i j),
    funext fun _ => funext fun _ => (oneCircle k C).map_preimage _⟩⟩
  essSurj := ⟨fun M => ⟨⟨M.ι, fun i => M.X i ()⟩, ⟨Iso.refl _⟩⟩⟩

theorem isEquivalence_oneCircle :
    ((functorExtension₂ _ _).obj (oneCircle k C).mapMat_).IsEquivalence where
  faithful := functorExtension₂_obj_faithful _
  full := functorExtension₂_obj_full _
  essSurj := functorExtension₂_obj_essSurj _ fun Y =>
    ⟨(oneCircle k C).mapMat_.objPreimage Y, ((oneCircle k C).mapMat_.objObjPreimageIso Y).inv,
      ((oneCircle k C).mapMat_.objObjPreimageIso Y).hom, Iso.inv_hom_id _⟩

variable (k C) in
/-- **The completed category of a family of one circle** is that of the circle. -/
theorem exists_oneCircleEquivalence :
    ∃ U : Karoubi (Mat_ (CircleCat k C)) ≌ Karoubi (Mat_ (CirclesCat k C Unit)),
      ∀ Y, Nonempty (U.functor.obj Y ≅ boxProduct k fun _ : Unit => Y) := by
  have := isEquivalence_oneCircle (k := k) (C := C)
  exact ⟨((functorExtension₂ _ _).obj (oneCircle k C).mapMat_).asEquivalence, fun Y =>
    ⟨@renumberIso _ _ _ (((functorExtension₂ _ _).obj (oneCircle k C).mapMat_).obj Y) _
      (boxProduct k fun _ : Unit => Y).X.fintype (Equiv.funUnique Unit Y.X.ι)⟩⟩

end RefinedNotions.StringNet
