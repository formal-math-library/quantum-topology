import Canon.TensorCat.Picard.BimodClass

namespace Published5

open CategoryTheory MonoidalCategory TensorCat FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C C}
  {U : regular C ⟶ M}

/-- The unit isomorphisms of a product on the left, in terms of objects. -/
theorem isInducedIso_leftUnit_iff {P : Composite M N N}
    (e : ∀ (c : C.carrier) (x : N.carrier),
      c ⊙ₗ x ≅ (P.functor.functor.obj (U.toFunctor.obj c)).obj x) :
    (Composite.leftUnit N).IsInducedIso P U (𝟙 N) (𝟙 N) e ↔
      (∀ {c c' : C.carrier} {x x' : N.carrier} (f : c ⟶ c') (u : x ⟶ x'),
        (f ⊵ₗ x ≫ c' ⊴ₗ u) ≫ (e c' x').hom = (e c x).hom ≫
          (P.functor.functor.map (U.toFunctor.map f)).app x ≫
            (P.functor.functor.obj (U.toFunctor.obj c')).map u) ∧
      (∀ (c b : C.carrier) (x : N.carrier), (αₗ c b x).hom ≫ (e c (b ⊙ₗ x)).hom =
        (e (c ⊗ b) x).hom ≫ (P.functor.functor.map (δᵣ U.toFunctor c b)).app x ≫
          (P.functor.balancing (U.toFunctor.obj c) b x).hom) ∧
      (∀ (a c : C.carrier) (x : N.carrier), (αₗ a c x).hom ≫ a ⊴ₗ (e c x).hom =
        (e (a ⊗ c) x).hom ≫ (P.functor.functor.map (δₗ U.toFunctor a c)).app x ≫
          δₗ (P.functor.functor.flip.obj x) a (U.toFunctor.obj c)) ∧
      ∀ (c : C.carrier) (x : N.carrier) (b : C.carrier),
        (BimoduleCategory.middleAssocIso c x b).inv ≫ (e c x).hom ⊵ᵣ b =
          (e c (x ⊙ᵣ b)).hom ≫ δᵣ (P.functor.functor.obj (U.toFunctor.obj c)) x b := by
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · refine forall₃_congr fun (c b : C.carrier) (x : N.carrier) => ?_
    change (αₗ c b x).hom ≫ (e c (b ⊙ₗ x)).hom ≫
      (P.functor.functor.obj (U.toFunctor.obj c)).map (𝟙 (b ⊙ₗ x)) = _ ↔ _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  · refine forall₃_congr fun (a c : C.carrier) (x : N.carrier) => ?_
    change (αₗ a c x).hom ≫ 𝟙 _ ≫ a ⊴ₗ (e c x).hom = _ ↔ _
    rw [Category.id_comp]
    rfl
  · refine forall₃_congr fun (c : C.carrier) (x : N.carrier) (b : C.carrier) => ?_
    change (BimoduleCategory.middleAssocIso c x b).inv ≫ 𝟙 _ ≫ (e c x).hom ⊵ᵣ b =
      (e c (x ⊙ᵣ b)).hom ≫ (P.functor.functor.obj (U.toFunctor.obj c)).map (𝟙 (x ⊙ᵣ b)) ≫
        δᵣ (P.functor.functor.obj (U.toFunctor.obj c)) x b ↔ _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

/-- The unit isomorphisms of a product on the right, in terms of objects. -/
theorem isInducedIso_rightUnit_iff {P : Composite N M N}
    (e : ∀ (x : N.carrier) (c : C.carrier),
      x ⊙ᵣ c ≅ (P.functor.functor.obj x).obj (U.toFunctor.obj c)) :
    (Composite.rightUnit N).IsInducedIso P (𝟙 N) U (𝟙 N) e ↔
      (∀ {x x' : N.carrier} {c c' : C.carrier} (u : x ⟶ x') (f : c ⟶ c'),
        (u ⊵ᵣ c ≫ x' ⊴ᵣ f) ≫ (e x' c').hom = (e x c).hom ≫
          (P.functor.functor.map u).app (U.toFunctor.obj c) ≫
            (P.functor.functor.obj x').map (U.toFunctor.map f)) ∧
      (∀ (x : N.carrier) (b c : C.carrier),
        (αᵣ x b c).inv ≫ (e x (b ⊗ c)).hom ≫
            (P.functor.functor.obj x).map (δₗ U.toFunctor b c) =
          (e (x ⊙ᵣ b) c).hom ≫ (P.functor.balancing x b (U.toFunctor.obj c)).hom) ∧
      (∀ (a : C.carrier) (x : N.carrier) (c : C.carrier),
        (BimoduleCategory.middleAssocIso a x c).hom ≫ a ⊴ₗ (e x c).hom =
          (e (a ⊙ₗ x) c).hom ≫ δₗ (P.functor.functor.flip.obj (U.toFunctor.obj c)) a x) ∧
      ∀ (x : N.carrier) (c b : C.carrier),
        (αᵣ x c b).hom ≫ (e x c).hom ⊵ᵣ b = (e x (c ⊗ b)).hom ≫
          (P.functor.functor.obj x).map (δᵣ U.toFunctor c b) ≫
            δᵣ (P.functor.functor.obj x) (U.toFunctor.obj c) b := by
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · refine forall₃_congr fun (x : N.carrier) (b c : C.carrier) => ?_
    change (αᵣ x b c).inv ≫ (e x (b ⊗ c)).hom ≫
        (P.functor.functor.obj x).map (δₗ U.toFunctor b c) = (e (x ⊙ᵣ b) c).hom ≫
      (P.functor.functor.map (𝟙 (x ⊙ᵣ b))).app (U.toFunctor.obj c) ≫
        (P.functor.balancing x b (U.toFunctor.obj c)).hom ↔ _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  · refine forall₃_congr fun (a : C.carrier) (x : N.carrier) (c : C.carrier) => ?_
    change (BimoduleCategory.middleAssocIso a x c).hom ≫ 𝟙 _ ≫ a ⊴ₗ (e x c).hom =
      (e (a ⊙ₗ x) c).hom ≫ (P.functor.functor.map (𝟙 (a ⊙ₗ x))).app (U.toFunctor.obj c) ≫
        δₗ (P.functor.functor.flip.obj (U.toFunctor.obj c)) a x ↔ _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.id_comp]
  · refine forall₃_congr fun (x : N.carrier) (c b : C.carrier) => ?_
    change (αᵣ x c b).hom ≫ 𝟙 _ ≫ (e x c).hom ⊵ᵣ b = _ ↔ _
    rw [Category.id_comp]
    rfl

end Published5
