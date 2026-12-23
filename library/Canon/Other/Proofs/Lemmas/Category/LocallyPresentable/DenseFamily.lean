import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearNerve

/-!
# Dense full subcategories and linear nerves

A full subcategory which contains the values of a dense functor is dense, so small dense full
subcategories can be enlarged by any small family of objects. The linear nerve of a dense functor
is fully faithful.
-/

open CategoryTheory Limits Opposite

namespace Canon

universe v u u'

variable {D : Type u} [Category.{v} D]

/-- A full functor which meets all values of a dense functor up to isomorphism is dense. -/
theorem isDense_of_contains {ℬ : Type v} [SmallCategory ℬ] (j : ℬ ⥤ D) [j.IsDense]
    {𝒦 : Type v} [SmallCategory 𝒦] (i : 𝒦 ⥤ D) [i.Full]
    (h : ∀ b, ∃ x, Nonempty (i.obj x ≅ j.obj b)) : i.IsDense := by
  choose φ he using h
  let e b := (he b).some
  have faithful {X Y : D} (f g : X ⟶ Y)
      (hfg : ∀ x (u : i.obj x ⟶ X), u ≫ f = u ≫ g) : f = g := by
    refine (j.denseAt X).hom_ext' fun b p ↦ ?_
    have := hfg (φ b) ((e b).hom ≫ p)
    simp only [Category.assoc, cancel_epi] at this
    simpa [Functor.LeftExtension.mk] using this
  have : (Presheaf.restrictedULiftYoneda.{v} i).Faithful := ⟨fun {X Y f g} hfg ↦
    faithful f g fun x u ↦ congrArg ULift.down
      (ConcreteCategory.congr_hom (congr_app hfg (op x)) (ULift.up u : ULift.{v} (i.obj x ⟶ X)))⟩
  have : (Presheaf.restrictedULiftYoneda.{v} i).Full := ⟨fun {X Y} τ ↦ by
    let t (x : 𝒦) (u : i.obj x ⟶ X) : i.obj x ⟶ Y :=
        (τ.app (op x) (ULift.up u : ULift.{v} (i.obj x ⟶ X))).down
    have ht {x x' : 𝒦} (a : x ⟶ x') (u : i.obj x' ⟶ X) : t x (i.map a ≫ u) = i.map a ≫ t x' u :=
      congrArg ULift.down (τ.naturality_apply a.op (ULift.up u : ULift.{v} (i.obj x' ⟶ X)))
    let t' : (Presheaf.restrictedULiftYoneda.{v} j).obj X ⟶
        (Presheaf.restrictedULiftYoneda.{v} j).obj Y :=
      { app := fun b ↦ ↾fun u ↦ ULift.up ((e b.unop).inv ≫ t _ ((e b.unop).hom ≫ u.down))
        naturality := fun b b' a ↦ by
          ext ⟨u⟩
          obtain ⟨c, hc⟩ := i.map_surjective
            ((e b'.unop).hom ≫ j.map a.unop ≫ (e b.unop).inv)
          refine ULift.down_injective ?_
          change (e b'.unop).inv ≫ t _ ((e b'.unop).hom ≫ j.map a.unop ≫ u) =
            j.map a.unop ≫ (e b.unop).inv ≫ t _ ((e b.unop).hom ≫ u)
          rw [show (e b'.unop).hom ≫ j.map a.unop ≫ u = i.map c ≫ (e b.unop).hom ≫ u by
            simp [hc], ht, hc]
          simp }
    obtain ⟨f, hf⟩ := (Presheaf.restrictedULiftYoneda.{v} j).map_surjective t'
    refine ⟨f, NatTrans.ext (funext fun x ↦ ?_)⟩
    ext ⟨u⟩
    refine ULift.down_injective (?_ : u ≫ f = t x.unop u)
    refine (j.denseAt (i.obj x.unop)).hom_ext' fun b p ↦ ?_
    obtain ⟨c, hc⟩ := i.map_surjective ((e b).hom ≫ p)
    have hf' : (p ≫ u) ≫ f = (e b).inv ≫ t _ ((e b).hom ≫ p ≫ u) :=
      congrArg ULift.down (ConcreteCategory.congr_hom (congr_app hf (op b))
        (ULift.up (p ≫ u) : ULift.{v} (j.obj b ⟶ X)))
    rw [← Category.assoc (e b).hom, ← hc, ht, hc] at hf'
    simpa [Functor.LeftExtension.mk] using hf'⟩
  exact Functor.IsDense.of_fullyFaithful_restrictedULiftYoneda
    (Functor.FullyFaithful.ofFullyFaithful _)

variable (k : Type v) [CommRing k] [Preadditive D] [Linear k D]
  {𝒦 : Type v} [SmallCategory 𝒦] (i : 𝒦 ⥤ D) [i.IsDense]

instance linearNerve_faithful : (linearNerve k i).Faithful :=
  ⟨fun {X Y f g} hfg ↦ (i.denseAt X).hom_ext' fun b p ↦ by
    have h : p ≫ f = p ≫ g := ConcreteCategory.congr_hom (congr_app hfg (op b)) p
    simpa [Functor.LeftExtension.mk] using h⟩

instance linearNerve_full : (linearNerve k i).Full :=
  ⟨fun {X Y} τ ↦ by
    let τ' : (Presheaf.restrictedULiftYoneda.{v} i).obj X ⟶
        (Presheaf.restrictedULiftYoneda.{v} i).obj Y :=
      { app := fun x ↦ ↾fun u ↦ ULift.up ((τ.app x).hom u.down)
        naturality := fun x x' a ↦ by
          ext ⟨u⟩
          exact congrArg ULift.up (τ.naturality_apply a u) }
    obtain ⟨f, hf⟩ := (Presheaf.restrictedULiftYoneda.{v} i).map_surjective τ'
    refine ⟨f, ?_⟩
    ext ⟨x⟩ u
    exact congrArg ULift.down (ConcreteCategory.congr_hom (congr_app hf (op x))
      (ULift.up u : ULift.{v} (i.obj x ⟶ X)))⟩

end Canon
