import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses
import Canon.DerivedGeometry.SchemePoints

/-!
# Points of a product of affine schemes

A functor of sets whose values are the products of those of two others gives the product of their
prestacks.  So the points of the spectrum of a tensor product of two algebras are pairs of points.

## Main results

* `MainEquivalence.VacuumUnique.isPointEquivalence_ofFunctor`: pairs of elements.
* `MainEquivalence.VacuumUnique.isPointEquivalence_spec`: the spectrum of a tensor product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory
open scoped TensorProduct

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [CommRing k]

/-- Functors of sets whose values are products give products of prestacks. -/
theorem isPointEquivalence_ofFunctor {F F₁ F₂ : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ F₁) (β : F ⟶ F₂)
    (h : ∀ R, Function.Bijective fun x : F.obj R => (α.app R x, β.app R x)) :
    IsPointEquivalence (prodLift (ofFunctorMap α) (ofFunctorMap β)) where
  bijective_map a b := by
    let a' : F.Elements := a
    let b' : F.Elements := b
    refine ⟨fun f g e => CategoryOfElements.ext F _ _ (congrArg (CategoryOfElements.π F₁).map
      (congrArg FiberProductPoint.Hom.fst e)), fun m => ?_⟩
    let f : (CategoryOfElements.map α).obj a' ⟶ (CategoryOfElements.map α).obj b' :=
      FiberProductPoint.Hom.fst m
    let g : (CategoryOfElements.map β).obj a' ⟶ (CategoryOfElements.map β).obj b' :=
      FiberProductPoint.Hom.snd m
    have w : f.val = g.val :=
      (Category.comp_id _).symm.trans ((FiberProductPoint.Hom.w m).trans (Category.id_comp _))
    refine ⟨CategoryOfElements.homMk a' b' f.val ((h _).1 (Prod.ext ?_ ?_)),
      FiberProductPoint.Hom.ext rfl (CategoryOfElements.ext F₂ _ _ w)⟩
    · exact (NatTrans.naturality_apply α _ _).trans f.2
    · rw [w]
      exact (NatTrans.naturality_apply β _ _).trans g.2
  reachesPoints y := by
    obtain ⟨y₁, y₂, i, hi⟩ := y
    obtain ⟨R, x₁⟩ : F₁.Elements := y₁
    obtain ⟨S, x₂⟩ : F₂.Elements := y₂
    obtain rfl : S = R := FiberProductPoint.base_eq (F := toFinal _) (G := toFinal _) ⟨_, _, i, hi⟩
    obtain ⟨x, hx⟩ := (h S).2 (x₁, x₂)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
    have e := LanglandsTheory.BunPicard.prod_iso_hom_eq ⟨_, _, i, hi⟩
    obtain rfl : i = Iso.refl _ := Iso.ext e
    exact ⟨(⟨S, x⟩ : F.Elements), 𝟙 _, IsHomLift.id rfl⟩

/-- **The spectrum of a tensor product** is the product of the spectra. -/
theorem isPointEquivalence_spec {A A₁ A₂ : CommAlgCat.{u} k} (i : A₁ ⟶ A) (j : A₂ ⟶ A)
    (h : Function.Bijective (Algebra.TensorProduct.productMap i.hom j.hom)) :
    IsPointEquivalence (prodLift
      (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map
        ((algSpec (CommRingCat.of k)).map i.op)))
      (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map
        ((algSpec (CommRingCat.of k)).map j.op)))) :=
  isPointEquivalence_ofFunctor _ _ fun R => by
    let E := algSpec.fullyFaithful (R := CommRingCat.of k)
    let e := AlgEquiv.ofBijective _ h
    refine ⟨fun x y w => ?_, fun p => ?_⟩
    · obtain ⟨f, rfl⟩ := (E.map_bijective (op R) (op A)).2 x
      obtain ⟨g, rfl⟩ := (E.map_bijective (op R) (op A)).2 y
      have w₁ : i ≫ f.unop = i ≫ g.unop := congrArg Quiver.Hom.unop (E.map_injective
        (((algSpec _).map_comp f i.op).trans ((congrArg Prod.fst w).trans
          ((algSpec _).map_comp g i.op).symm)))
      have w₂ : j ≫ f.unop = j ≫ g.unop := congrArg Quiver.Hom.unop (E.map_injective
        (((algSpec _).map_comp f j.op).trans ((congrArg Prod.snd w).trans
          ((algSpec _).map_comp g j.op).symm)))
      refine congrArg _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_))
      refine (AlgHom.cancel_right (f := e.toAlgHom) e.surjective).1
        (Algebra.TensorProduct.ext' fun a b => ?_)
      refine (map_mul f.unop.hom (i.hom a) (j.hom b)).trans (Eq.trans ?_
        (map_mul g.unop.hom (i.hom a) (j.hom b)).symm)
      exact congrArg₂ (· * ·) (ConcreteCategory.congr_hom w₁ a) (ConcreteCategory.congr_hom w₂ b)
    · obtain ⟨x, y⟩ := p
      obtain ⟨f, rfl⟩ := (E.map_bijective (op R) (op A₁)).2 x
      obtain ⟨g, rfl⟩ := (E.map_bijective (op R) (op A₂)).2 y
      let t := Algebra.TensorProduct.productMap f.unop.hom g.unop.hom
      let m : op R ⟶ op A := (CommAlgCat.ofHom (t.comp e.symm.toAlgHom)).op
      have h₁ (a) : e.symm (i.hom a) = a ⊗ₜ 1 :=
        e.symm_apply_eq.2 (Algebra.TensorProduct.productMap_left_apply i.hom j.hom a).symm
      have h₂ (a) : e.symm (j.hom a) = 1 ⊗ₜ a :=
        e.symm_apply_eq.2 (Algebra.TensorProduct.productMap_right_apply i.hom j.hom a).symm
      refine ⟨(algSpec _).map m, Prod.ext ?_ ?_⟩
      · refine ((algSpec _).map_comp m i.op).symm.trans (congrArg _ (Quiver.Hom.unop_inj
          (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))))
        exact (congrArg t (h₁ a)).trans (Algebra.TensorProduct.productMap_left_apply _ _ a)
      · refine ((algSpec _).map_comp m j.op).symm.trans (congrArg _ (Quiver.Hom.unop_inj
          (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))))
        exact (congrArg t (h₂ a)).trans (Algebra.TensorProduct.productMap_right_apply _ _ a)

end MainEquivalence.VacuumUnique

end
