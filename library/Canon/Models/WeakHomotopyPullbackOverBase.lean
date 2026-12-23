import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Canon.Models.WeakHomotopyPullbackProduct

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet.ProductOverBase

/-- Two equal functors send a morphism to equal arrows. -/
theorem arrow_mk_map_eq {C D : Type*} [Category C] [Category D] {G H : C ⥤ D} (h : G = H)
    {X Y : C} (f : X ⟶ Y) : Arrow.mk (G.map f) = Arrow.mk (H.map f) := by
  subst h
  rfl

/-- Conjugating a morphism by identities `eqToHom` does not change the arrow. -/
theorem arrow_mk_eqToHom_comp {C : Type*} [Category C] {X X' Y Y' : C} (hX : X' = X)
    (f : X ⟶ Y) (hY : Y = Y') : Arrow.mk (eqToHom hX ≫ f ≫ eqToHom hY) = Arrow.mk f := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The functor on homotopy categories of exponentials sends a composite to the composite. -/
theorem hoEHomMap_comp (A : SSet.{u}) {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (hoFunctor.map (eHomWhiskerLeft SSet A (f ≫ g))).toFunctor =
      (hoFunctor.map (eHomWhiskerLeft SSet A f)).toFunctor ⋙
        (hoFunctor.map (eHomWhiskerLeft SSet A g)).toFunctor := by
  simp only [eHomWhiskerLeft_comp, Functor.map_comp, Cat.Hom.comp_toFunctor]

/-- An isomorphism of categories is injective on objects. -/
theorem injective_obj_of_isIso {X Y : Cat.{u, u}} (f : X ⟶ Y) [IsIso f] :
    Function.Injective f.toFunctor.obj := fun a b hab ↦
  (congr($(IsIso.hom_inv_id f).toFunctor.obj a)).symm.trans
    ((congrArg (inv f).toFunctor.obj hab).trans congr($(IsIso.hom_inv_id f).toFunctor.obj b))

variable {E B : SSet.{0}} (F : SSet.{0}) (p : E ⟶ B)

/-- The objects clause: each pair `(x, y)` of objects of `h(E^A)` and `h((B × F)^A)` that agree
in `h(B^A)` has exactly one preimage in `h((E × F)^A)`. -/
theorem bijective_obj (A : SSet.{0}) (x : hoFunctor.obj (sHom A E))
    (y : hoFunctor.obj (sHom A (B ⊗ F)))
    (h : (hoFunctor.map (eHomWhiskerLeft SSet A p)).toFunctor.obj x =
      (hoFunctor.map (eHomWhiskerLeft SSet A (fst B F))).toFunctor.obj y) :
    ∃! z, (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.obj z = x ∧
      (hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor.obj z = y := by
  have := ProductOverPoint.isIso_comparison E F A
  have := ProductOverPoint.isIso_comparison B F A
  have h1 : (hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor ⋙
      (hoFunctor.map (eHomWhiskerLeft SSet A (fst B F))).toFunctor =
      (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor ⋙
        (hoFunctor.map (eHomWhiskerLeft SSet A p)).toFunctor := by
    rw [← hoEHomMap_comp, ← hoEHomMap_comp, whiskerRight_fst]
  have h2 : (hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor ⋙
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd B F))).toFunctor =
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor := by
    rw [← hoEHomMap_comp, whiskerRight_snd]
  let Φ := lift (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F)))
    (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F)))
  let Ψ := lift (hoFunctor.map (eHomWhiskerLeft SSet A (fst B F)))
    (hoFunctor.map (eHomWhiskerLeft SSet A (snd B F)))
  let y₂ := (hoFunctor.map (eHomWhiskerLeft SSet A (snd B F))).toFunctor.obj y
  let z := (inv Φ).toFunctor.obj (x, y₂)
  have hz : Φ.toFunctor.obj z = (x, y₂) := congr($(IsIso.inv_hom_id Φ).toFunctor.obj (x, y₂))
  have hz1 : (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.obj z = x :=
    congrArg Prod.fst hz
  have hz2 : (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor.obj z = y₂ :=
    congrArg Prod.snd hz
  refine ⟨z, ⟨hz1, injective_obj_of_isIso Ψ (Prod.ext ?_ ?_)⟩, fun z' hz' ↦ ?_⟩
  · exact (Functor.congr_obj h1 z).trans
      ((congrArg (hoFunctor.map (eHomWhiskerLeft SSet A p)).toFunctor.obj hz1).trans h)
  · exact (Functor.congr_obj h2 z).trans hz2
  · refine injective_obj_of_isIso Φ (hz.symm ▸ Prod.ext hz'.1 ?_)
    exact (Functor.congr_obj h2 z').symm.trans
      (congrArg (hoFunctor.map (eHomWhiskerLeft SSet A (snd B F))).toFunctor.obj hz'.2)

/-- The fullness clause: a pair of morphisms `(u, v)` of `h(E^A)` and `h((B × F)^A)` between
images of `z`, `z'` that agree in `h(B^A)` lifts to a morphism `z ⟶ z'` of `h((E × F)^A)`. -/
theorem full (A : SSet.{0}) {z z' : hoFunctor.obj (sHom A (E ⊗ F))}
    (u : (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.obj z ⟶
      (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.obj z')
    (v : (hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor.obj z ⟶
      (hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor.obj z')
    (h : Arrow.mk ((hoFunctor.map (eHomWhiskerLeft SSet A p)).toFunctor.map u) =
      Arrow.mk ((hoFunctor.map (eHomWhiskerLeft SSet A (fst B F))).toFunctor.map v)) :
    ∃ w : z ⟶ z', (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.map w = u ∧
      (hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor.map w = v := by
  have := ProductOverPoint.isIso_comparison E F A
  have := ProductOverPoint.isIso_comparison B F A
  have h1 : (hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor ⋙
      (hoFunctor.map (eHomWhiskerLeft SSet A (fst B F))).toFunctor =
      (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor ⋙
        (hoFunctor.map (eHomWhiskerLeft SSet A p)).toFunctor := by
    rw [← hoEHomMap_comp, ← hoEHomMap_comp, whiskerRight_fst]
  have h2 : (hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor ⋙
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd B F))).toFunctor =
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor := by
    rw [← hoEHomMap_comp, whiskerRight_snd]
  let eΦ := Cat.equivOfIso (asIso (lift (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F)))
    (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F)))))
  let eΨ := Cat.equivOfIso (asIso (lift (hoFunctor.map (eHomWhiskerLeft SSet A (fst B F)))
    (hoFunctor.map (eHomWhiskerLeft SSet A (snd B F)))))
  let v' : (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor.obj z ⟶
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor.obj z' :=
    eqToHom (Functor.congr_obj h2 z).symm ≫
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd B F))).toFunctor.map v ≫
        eqToHom (Functor.congr_obj h2 z')
  obtain ⟨w, hw⟩ := eΦ.functor.map_surjective (X := z) (Y := z') (u, v')
  have hw1 : (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.map w = u :=
    congrArg Prod.fst hw
  have hw2 : (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor.map w = v' :=
    congrArg Prod.snd hw
  refine ⟨w, hw1, eΨ.functor.map_injective (Prod.ext ?_ ?_)⟩
  · refine (Arrow.mk_inj _ _).1 ?_
    change Arrow.mk (((hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor ⋙
      (hoFunctor.map (eHomWhiskerLeft SSet A (fst B F))).toFunctor).map w) = _
    rw [arrow_mk_map_eq h1, Functor.comp_map, hw1]
    exact h
  · refine (Arrow.mk_inj _ _).1 ?_
    change Arrow.mk (((hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor ⋙
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd B F))).toFunctor).map w) = _
    rw [arrow_mk_map_eq h2, hw2]
    exact arrow_mk_eqToHom_comp _ _ _

/-- The conservativity clause: a morphism of `h((E × F)^A)` whose images in `h(E^A)` and
`h((B × F)^A)` are isomorphisms is an isomorphism. -/
theorem reflectsIso (A : SSet.{0}) {z z' : hoFunctor.obj (sHom A (E ⊗ F))} (w : z ⟶ z')
    (hu : IsIso ((hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.map w))
    (hv : IsIso ((hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor.map w)) :
    IsIso w := by
  have := ProductOverPoint.isIso_comparison E F A
  have h2 : (hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor ⋙
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd B F))).toFunctor =
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor := by
    rw [← hoEHomMap_comp, whiskerRight_snd]
  have hs : IsIso (((hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor ⋙
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd B F))).toFunctor).map w) :=
    inferInstanceAs (IsIso ((hoFunctor.map (eHomWhiskerLeft SSet A (snd B F))).toFunctor.map
      ((hoFunctor.map (eHomWhiskerLeft SSet A (p ▷ F))).toFunctor.map w)))
  rw [h2] at hs
  let e := Cat.equivOfIso (asIso (lift (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F)))
    (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F)))))
  have : IsIso (e.functor.map w) := (isIso_prod_iff _ _).2 ⟨hu, hs⟩
  exact isIso_of_reflects_iso w e.functor

/-- The monotone surjection `[2] ⟶ [1]` sending `0` to `0` and both `1` and `2` to `1`. -/
def collapse : Fin 3 →o Fin 2 :=
  ⟨fun i ↦ if i = 0 then 0 else 1, by decide⟩

/-- The map of nerves `nerve [2] ⟶ nerve [1]` induced by `collapse`. -/
noncomputable abbrev collapseNerve : nerve (Fin 3) ⟶ nerve (Fin 2) :=
  nerveMap collapse.monotone.functor

end SSet.ProductOverBase

namespace SSet

/-- The object of `h(X^A)` given by a map `A ⟶ X`. -/
noncomputable def hoEHomObj (A X : SSet.{u}) (φ : A ⟶ X) : hoFunctor.obj (sHom A X) :=
  (hoFunctor.obj.equiv _).symm (homEquiv' A X φ)

/-- The map `A ⟶ X` giving an object is unique. -/
theorem hoEHomObj_injective (A X : SSet.{u}) : Function.Injective (hoEHomObj A X) :=
  (hoFunctor.obj.equiv _).symm.injective.comp (homEquiv' A X).injective

/-- Every object of `h(X^A)` is given by a map `A ⟶ X`. -/
theorem hoEHomObj_surjective (A X : SSet.{u}) : Function.Surjective (hoEHomObj A X) :=
  (hoFunctor.obj.equiv _).symm.surjective.comp (homEquiv' A X).surjective

/-- `eHomEquiv f` followed by whiskering with `g` on the left is `eHomEquiv (f ≫ g)`. -/
theorem eHomEquiv_comp_eHomWhiskerLeft_sSet {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet f ≫ eHomWhiskerLeft SSet X g = eHomEquiv SSet (f ≫ g) := by
  rw [eHomWhiskerLeft, eHomEquiv_comp, rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
    unitors_inv_equal]

end SSet
