/-
Conjugation of bimodule endofunctors by an equivalence of bimodule categories.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.FinBimodEnd
import Canon.TensorCat.Functor

/-!
# Conjugation by an equivalence of bimodule categories

An equivalence `e : M ≌ N` in the bicategory of finite bimodule categories from `C` to `D`, with
functor `a` and inverse `a'`, gives a monoidal equivalence `G ↦ a' ≫ G ≫ a` between the
categories of bimodule endofunctors.

* `TensorCat.FinBimodCat.hom_map_unit_counit`, `TensorCat.FinBimodCat.unit_inv_map_counit`: the
  two triangle identities at an object.
* `TensorCat.FinBimodCat.conjEnd e`: the monoidal functor, which is linear and an equivalence.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory Bicategory Functor.LaxMonoidal

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}
  (e : M ≌ N)

/-- The value of a composite of bimodule functors at an object. -/
theorem comp₁_obj {P Q R : FinBimodCat k C D} (F : P ⟶ Q) (G : Q ⟶ R) (x : P.carrier) :
    (F ≫ G).toFunctor.obj x = G.toFunctor.obj (F.toFunctor.obj x) :=
  rfl

/-- The value of the identity bimodule functor at an object. -/
theorem id₁_obj {P : FinBimodCat k C D} (x : P.carrier) :
    (𝟙 P : P ⟶ P).toFunctor.obj x = x :=
  rfl

/-- The first triangle identity of an equivalence at an object. -/
@[reassoc]
theorem hom_map_unit_counit (m : M.carrier) :
    e.hom.toFunctor.map (e.unit.hom.1.app m) ≫ e.counit.hom.1.app (e.hom.toFunctor.obj m) =
      𝟙 _ := by
  have h := congrArg (fun t => t.1.app m) e.left_triangle_hom
  simp [leftZigzag, bicategoricalComp, comp₁_obj, id₁_obj] at h
  erw [Category.id_comp] at h
  exact h

/-- The second triangle identity of an equivalence at an object. -/
@[reassoc]
theorem unit_inv_map_counit (n : N.carrier) :
    e.unit.hom.1.app (e.inv.toFunctor.obj n) ≫ e.inv.toFunctor.map (e.counit.hom.1.app n) =
      𝟙 _ := by
  have h := congrArg (fun t => t.1.app n) e.right_triangle_hom
  simp [rightZigzag, bicategoricalComp, comp₁_obj, id₁_obj] at h
  try erw [Category.id_comp] at h
  exact h

/-- The component of an invertible transformation followed by that of its inverse. -/
@[reassoc]
theorem iso₂_hom_inv_app {P Q : FinBimodCat k C D} {F G : P ⟶ Q} (i : F ≅ G) (x : P.carrier) :
    i.hom.1.app x ≫ i.inv.1.app x = 𝟙 _ :=
  congrArg (fun t => t.1.app x) i.hom_inv_id

/-- The component of the inverse of an invertible transformation followed by that of it. -/
@[reassoc]
theorem iso₂_inv_hom_app {P Q : FinBimodCat k C D} {F G : P ⟶ Q} (i : F ≅ G) (x : P.carrier) :
    i.inv.1.app x ≫ i.hom.1.app x = 𝟙 _ :=
  congrArg (fun t => t.1.app x) i.inv_hom_id

/-- At an image the inverse counit is the image of the unit. -/
theorem counit_inv_app_hom (m : M.carrier) :
    e.counit.inv.1.app (e.hom.toFunctor.obj m) = e.hom.toFunctor.map (e.unit.hom.1.app m) := by
  have h := hom_map_unit_counit_assoc e m (e.counit.inv.1.app (e.hom.toFunctor.obj m))
  erw [Category.assoc, iso₂_hom_inv_app, Category.comp_id, Category.id_comp] at h
  exact h.symm

/-- Under the inverse the inverse counit is the unit at an image. -/
theorem inv_map_counit_inv (n : N.carrier) :
    e.inv.toFunctor.map (e.counit.inv.1.app n) = e.unit.hom.1.app (e.inv.toFunctor.obj n) := by
  have h := unit_inv_map_counit_assoc e n (e.inv.toFunctor.map (e.counit.inv.1.app n))
  erw [Category.assoc, ← Functor.map_comp, iso₂_hom_inv_app, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp] at h
  exact h.symm

/-- Conjugation by an equivalence, as a functor. -/
def conjEnd : M.oppositeEndCat ⥤ N.oppositeEndCat where
  obj G := e.inv ≫ G ≫ e.hom
  map η := e.inv ◁ η ▷ e.hom
  map_id _ := BimoduleFunctor.hom_ext (by ext n; exact e.hom.toFunctor.map_id _)
  map_comp _ _ := BimoduleFunctor.hom_ext (by ext n; exact e.hom.toFunctor.map_comp _ _)

/-- The tensorator of conjugation. -/
def conjEndTensorIso (G H : M ⟶ M) :
    (e.inv ≫ G ≫ e.hom) ≫ e.inv ≫ H ≫ e.hom ≅ e.inv ≫ (G ≫ H) ≫ e.hom :=
  α_ _ _ _ ≪≫ whiskerLeftIso e.inv (α_ _ _ _ ≪≫ whiskerLeftIso G ((α_ _ _ _).symm ≪≫
    whiskerRightIso e.unit.symm (H ≫ e.hom) ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm)

/-- The components of the tensorator of conjugation. -/
theorem conjEndTensorIso_hom_app (G H : M ⟶ M) (n : N.carrier) :
    (conjEndTensorIso e G H).hom.1.app n = e.hom.toFunctor.map (H.toFunctor.map
      (e.unit.inv.1.app (G.toFunctor.obj (e.inv.toFunctor.obj n)))) := by
  simp [conjEndTensorIso, comp₁_obj, id₁_obj]

/-- The unit constraint of conjugation. -/
def conjEndUnitIso : 𝟙 N ≅ e.inv ≫ 𝟙 M ≫ e.hom :=
  e.counit.symm ≪≫ whiskerLeftIso e.inv (λ_ e.hom).symm

/-- The components of the unit constraint of conjugation. -/
theorem conjEndUnitIso_hom_app (n : N.carrier) :
    (conjEndUnitIso e).hom.1.app n = e.counit.inv.1.app n := by
  simp [conjEndUnitIso, comp₁_obj, id₁_obj]
  exact Category.comp_id _

/-- Conjugation is monoidal. -/
instance conjEndMonoidal : (conjEnd e).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := conjEndUnitIso e
      μIso := conjEndTensorIso e
      μIso_hom_natural_left := fun {G G' : M ⟶ M} f (H : M ⟶ M) => BimoduleFunctor.hom_ext (by
        ext n
        change (e.inv ≫ H ≫ e.hom).toFunctor.map
            (e.hom.toFunctor.map (f.1.app (e.inv.toFunctor.obj n))) ≫
            (conjEndTensorIso e G' H).hom.1.app n =
          (conjEndTensorIso e G H).hom.1.app n ≫
            e.hom.toFunctor.map (H.toFunctor.map (f.1.app (e.inv.toFunctor.obj n)))
        rw [conjEndTensorIso_hom_app, conjEndTensorIso_hom_app]
        exact ((H ≫ e.hom).toFunctor.map_comp _ _).symm.trans
          ((congrArg (H ≫ e.hom).toFunctor.map
            (e.unit.inv.1.naturality (f.1.app (e.inv.toFunctor.obj n)))).trans
            ((H ≫ e.hom).toFunctor.map_comp _ _)))
      μIso_hom_natural_right := fun {H H' : M ⟶ M} (G : M ⟶ M) f => BimoduleFunctor.hom_ext (by
        ext n
        change e.hom.toFunctor.map (f.1.app (e.inv.toFunctor.obj
            ((e.inv ≫ G ≫ e.hom).toFunctor.obj n))) ≫ (conjEndTensorIso e G H').hom.1.app n =
          (conjEndTensorIso e G H).hom.1.app n ≫
            e.hom.toFunctor.map (f.1.app (G.toFunctor.obj (e.inv.toFunctor.obj n)))
        rw [conjEndTensorIso_hom_app, conjEndTensorIso_hom_app]
        exact (e.hom.toFunctor.map_comp _ _).symm.trans
          ((congrArg e.hom.toFunctor.map
            (f.1.naturality (e.unit.inv.1.app (G.toFunctor.obj (e.inv.toFunctor.obj n)))).symm).trans
            (e.hom.toFunctor.map_comp _ _)))
      associativity := fun (G H L : M ⟶ M) => BimoduleFunctor.hom_ext (by
        ext n
        change (e.inv ≫ L ≫ e.hom).toFunctor.map ((conjEndTensorIso e G H).hom.1.app n) ≫
            (conjEndTensorIso e (G ≫ H) L).hom.1.app n ≫
              e.hom.toFunctor.map (𝟙 _) =
          𝟙 _ ≫ (conjEndTensorIso e H L).hom.1.app ((e.inv ≫ G ≫ e.hom).toFunctor.obj n) ≫
            (conjEndTensorIso e G (H ≫ L)).hom.1.app n
        simp only [conjEndTensorIso_hom_app, CategoryTheory.Functor.map_id, Category.id_comp]
        erw [Category.comp_id]
        exact ((L ≫ e.hom).toFunctor.map_comp _ _).symm.trans
          ((congrArg (L ≫ e.hom).toFunctor.map
            (e.unit.inv.1.naturality (H.toFunctor.map (e.unit.inv.1.app _)))).trans
            ((L ≫ e.hom).toFunctor.map_comp _ _)))
      left_unitality := fun (G : M ⟶ M) => BimoduleFunctor.hom_ext (by
        ext n
        change 𝟙 _ = (e.inv ≫ G ≫ e.hom).toFunctor.map ((conjEndUnitIso e).hom.1.app n) ≫
          (conjEndTensorIso e (𝟙 M) G).hom.1.app n ≫ e.hom.toFunctor.map (𝟙 _)
        rw [conjEndUnitIso_hom_app, conjEndTensorIso_hom_app, CategoryTheory.Functor.map_id]
        erw [Category.comp_id]
        change 𝟙 _ = e.hom.toFunctor.map (G.toFunctor.map (e.inv.toFunctor.map _)) ≫
          e.hom.toFunctor.map (G.toFunctor.map (e.unit.inv.1.app (e.inv.toFunctor.obj n)))
        refine ((((G ≫ e.hom).toFunctor.map_comp _ _).symm.trans
          (congrArg (G ≫ e.hom).toFunctor.map ?_)).trans
          ((G ≫ e.hom).toFunctor.map_id _)).symm
        erw [inv_map_counit_inv]
        exact iso₂_hom_inv_app e.unit _)
      right_unitality := fun (G : M ⟶ M) => BimoduleFunctor.hom_ext (by
        ext n
        change 𝟙 _ = (conjEndUnitIso e).hom.1.app ((e.inv ≫ G ≫ e.hom).toFunctor.obj n) ≫
          (conjEndTensorIso e G (𝟙 M)).hom.1.app n ≫ e.hom.toFunctor.map (𝟙 _)
        rw [conjEndUnitIso_hom_app, conjEndTensorIso_hom_app, CategoryTheory.Functor.map_id]
        erw [Category.comp_id]
        change 𝟙 _ = e.counit.inv.1.app (e.hom.toFunctor.obj _) ≫
          e.hom.toFunctor.map (e.unit.inv.1.app (G.toFunctor.obj (e.inv.toFunctor.obj n)))
        rw [counit_inv_app_hom]
        exact (((e.hom.toFunctor.map_comp _ _).symm.trans
          (congrArg e.hom.toFunctor.map (iso₂_hom_inv_app e.unit _))).trans
          (e.hom.toFunctor.map_id _)).symm) }

/-- Conjugation is additive. -/
instance conjEnd_additive : (conjEnd e).Additive where
  map_add {_ _ f g} := BimoduleFunctor.hom_ext (by
    ext n
    change e.hom.toFunctor.map (f.1.app _ + g.1.app _) = _
    exact (haveI := e.hom.isRightExactLinear.1; e.hom.toFunctor.map_add))

/-- Conjugation is linear. -/
instance conjEnd_linear : (conjEnd e).Linear k where
  map_smul f r := BimoduleFunctor.hom_ext (by
    ext n
    change e.hom.toFunctor.map (r • f.1.app _) = _
    exact (haveI := e.hom.isRightExactLinear.1; haveI := e.hom.isRightExactLinear.2.1
           e.hom.toFunctor.map_smul r _))

/-- Conjugation by the inverse, as a functor. -/
def conjEndInv : N.oppositeEndCat ⥤ M.oppositeEndCat where
  obj G := e.hom ≫ G ≫ e.inv
  map η := e.hom ◁ η ▷ e.inv
  map_id _ := BimoduleFunctor.hom_ext (by ext m; exact e.inv.toFunctor.map_id _)
  map_comp _ _ := BimoduleFunctor.hom_ext (by ext m; exact e.inv.toFunctor.map_comp _ _)

/-- An endofunctor is isomorphic to the conjugate of its conjugate. -/
def conjEndUnitComp (G : M ⟶ M) : G ≅ e.hom ≫ (e.inv ≫ G ≫ e.hom) ≫ e.inv :=
  (λ_ G).symm ≪≫ whiskerRightIso e.unit G ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso e.hom (whiskerLeftIso e.inv ((ρ_ G).symm ≪≫ whiskerLeftIso G e.unit ≪≫
      (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm)

/-- An endofunctor is isomorphic to the conjugate of its conjugate, in the other order. -/
def conjEndCounitComp (G : N ⟶ N) : e.inv ≫ (e.hom ≫ G ≫ e.inv) ≫ e.hom ≅ G :=
  whiskerLeftIso e.inv (α_ _ _ _ ≪≫ whiskerLeftIso e.hom (α_ _ _ _ ≪≫
    whiskerLeftIso G e.counit ≪≫ ρ_ G)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e.counit G ≪≫ λ_ G

/-- The components of the comparison with the conjugate of the conjugate. -/
theorem conjEndUnitComp_hom_app (G : M ⟶ M) (m : M.carrier) :
    (conjEndUnitComp e G).hom.1.app m = G.toFunctor.map (e.unit.hom.1.app m) ≫
      e.unit.hom.1.app (G.toFunctor.obj (e.inv.toFunctor.obj (e.hom.toFunctor.obj m))) := by
  simp [conjEndUnitComp, comp₁_obj, id₁_obj]
  exact congrArg (G.toFunctor.map _ ≫ ·) (Category.comp_id _)

/-- The components of the comparison with the conjugate of the conjugate, in the other
order. -/
theorem conjEndCounitComp_hom_app (G : N ⟶ N) (n : N.carrier) :
    (conjEndCounitComp e G).hom.1.app n =
      e.counit.hom.1.app (G.toFunctor.obj (e.hom.toFunctor.obj (e.inv.toFunctor.obj n))) ≫
        G.toFunctor.map (e.counit.hom.1.app n) := by
  simp [conjEndCounitComp, comp₁_obj, id₁_obj]

/-- Conjugation is an equivalence of categories. -/
instance conjEnd_isEquivalence : (conjEnd e).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (conjEnd e) (conjEndInv e)
    (NatIso.ofComponents (fun G => conjEndUnitComp e G) fun {G G' : M ⟶ M} f => BimoduleFunctor.hom_ext
      (by
        ext m
        change f.1.app m ≫ (conjEndUnitComp e G').hom.1.app m =
          (conjEndUnitComp e G).hom.1.app m ≫ e.inv.toFunctor.map
            (e.hom.toFunctor.map (f.1.app (e.inv.toFunctor.obj (e.hom.toFunctor.obj m))))
        rw [conjEndUnitComp_hom_app, conjEndUnitComp_hom_app]
        erw [← f.1.naturality_assoc, Category.assoc]
        exact congrArg (G.toFunctor.map _ ≫ ·) (e.unit.hom.1.naturality (f.1.app _))))
    (NatIso.ofComponents (fun G => conjEndCounitComp e G) fun {G G' : N ⟶ N} f => BimoduleFunctor.hom_ext
      (by
        ext n
        change e.hom.toFunctor.map (e.inv.toFunctor.map
            (f.1.app (e.hom.toFunctor.obj (e.inv.toFunctor.obj n)))) ≫
            (conjEndCounitComp e G').hom.1.app n =
          (conjEndCounitComp e G).hom.1.app n ≫ f.1.app n
        rw [conjEndCounitComp_hom_app, conjEndCounitComp_hom_app]
        erw [Category.assoc, f.1.naturality, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ G'.toFunctor.map _) (e.counit.hom.1.naturality (f.1.app _))))
      ).isEquivalence_functor

/-- Conjugation is a tensor functor. -/
theorem isTensorFunctor_conjEnd : IsTensorFunctor k (conjEnd e) :=
  IsTensorFunctor.of_isEquivalence (conjEnd e)

end TensorCat.FinBimodCat
