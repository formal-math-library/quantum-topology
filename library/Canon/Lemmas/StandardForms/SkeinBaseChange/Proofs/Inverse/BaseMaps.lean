/-
Maps at the bases of coupons carried along functors that are strict on objects.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.LegMaps

/-!
# Maps at the bases of coupons along functors

A functor that is a recolouring carries duals of morphisms to duals, so it carries the maps at
the bases of coupons given by maps of colours to those given by the carried maps.

## Main results

* `StandardForms.SkeinBaseChange.map_rightAdjointMate_heq`: duals of morphisms along a functor.
* `StandardForms.SkeinBaseChange.baseMap_map`: the maps at a base of a coupon along a functor.
-/

open CategoryTheory MonoidalCategory RibbonGraphB LatticeConjectures.Skein

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {H : C ⥤ V} [H.Braided] {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}
  (hH : LatticeConjectures.Skein.IsRecolouring H θ θV)

include hH in
/-- A recolouring carries the dual of a morphism to the dual of its image. -/
theorem map_rightAdjointMate_heq {X Y : C} (f : X ⟶ Y) : H.map (rightAdjointMate f) ≍ rightAdjointMate (H.map f) := by
  have hX := hH.obj_dual X
  have hY := hH.obj_dual Y
  have ht : ∀ {A B : C} {A' B' : V}, H.obj A = A' → H.obj B = B' → H.obj (A ⊗ B) = A' ⊗ B' := by
    intro A B A' B' hA hB
    rw [hH.obj_tensor, hA, hB]
  have hid : H.map (𝟙 (Yᘁ : C)) ≍ 𝟙 ((H.obj Y)ᘁ : V) :=
    (heq_of_eq (H.map_id _)).trans (id_heq hY)
  have hid' : H.map (𝟙 (Xᘁ : C)) ≍ 𝟙 ((H.obj X)ᘁ : V) :=
    (heq_of_eq (H.map_id _)).trans (id_heq hX)
  have hl : ∀ {A B : C} {A' B' : V} (g : A ⟶ B) (g' : A' ⟶ B'), H.obj A = A' → H.obj B = B' →
      H.map g ≍ g' → H.map ((Yᘁ : C) ◁ g) ≍ ((H.obj Y)ᘁ : V) ◁ g' := by
    intro A B A' B' g g' hA hB hg
    rw [← id_tensorHom, ← id_tensorHom]
    exact (hH.map_tensorHom _ _).trans (tensorHom_heq hY hY hA hB hid hg)
  have hr : ∀ {A B : C} {A' B' : V} (g : A ⟶ B) (g' : A' ⟶ B'), H.obj A = A' → H.obj B = B' →
      H.map g ≍ g' → H.map (g ▷ (Xᘁ : C)) ≍ g' ▷ ((H.obj X)ᘁ : V) := by
    intro A B A' B' g g' hA hB hg
    rw [← tensorHom_id, ← tensorHom_id]
    exact (hH.map_tensorHom _ _).trans (tensorHom_heq hA hB hX hX hg hid')
  unfold rightAdjointMate
  simp only [Functor.map_comp]
  refine heq_comp hY (ht hY hH.obj_unit) hX ?_ (heq_comp (ht hY hH.obj_unit) (ht hY (ht rfl hX))
    hX (hl _ _ hH.obj_unit (ht rfl hX) (hH.map_coevaluation X)) (heq_comp (ht hY (ht rfl hX))
      (ht hY (ht rfl hX)) hX (hl _ _ (ht rfl hX) (ht rfl hX) (hr _ _ rfl rfl HEq.rfl))
      (heq_comp (ht hY (ht rfl hX)) (ht (ht hY rfl) hX) hX ?_
        (heq_comp (ht (ht hY rfl) hX) (ht hH.obj_unit hX) hX
          (hr _ _ (ht hY rfl) hH.obj_unit (hH.map_evaluation Y)) ?_))))
  · exact inv_heq (H.mapIso (ρ_ _)) (ρ_ _) (ht hY hH.obj_unit) hY
      ((hH.map_rightUnitor _).trans (rightUnitor_heq hY))
  · exact inv_heq (H.mapIso (α_ _ _ _)) (α_ _ _ _) (ht (ht hY rfl) hX) (ht hY (ht rfl hX))
      ((hH.map_associator _ _ _).trans (associator_hom_heq hY rfl hX))
  · exact (hH.map_leftUnitor _).trans (leftUnitor_hom_heq hX)

variable {Γ : RibbonGraphB} {X Y : Fin Γ.ribbons → C} (u : ∀ r, X r ⟶ Y r) (v : ∀ r, Y r ⟶ X r)

include hH in
/-- A recolouring carries the object at a base of a ribbon to that of the carried colours. -/
theorem obj_legColour (col : Fin Γ.ribbons → C) (below : Bool) (b : Fin Γ.ribbons × Bool) :
    H.obj (Γ.legColour col below b) = Γ.legColour (fun r => H.obj (col r)) below b := by
  simp only [legColour]
  split
  · rfl
  · exact hH.obj_dual _

include hH in
/-- A recolouring carries the product along a list of bases to that of the carried colours. -/
theorem obj_legsColour (col : Fin Γ.ribbons → C) (below : Bool)
    (l : List (Fin Γ.ribbons × Bool)) :
    H.obj (tensorList (l.map (Γ.legColour col below))) =
      tensorList (l.map (Γ.legColour (fun r => H.obj (col r)) below)) := by
  rw [hH.obj_tensorList, List.map_map]
  exact congrArg tensorList (List.map_congr_left fun b _ => obj_legColour hH col below b)

include hH in
/-- A recolouring carries the map at a base of a ribbon to that of the carried maps. -/
theorem map_legMap_heq (below : Bool) (b : Fin Γ.ribbons × Bool) :
    H.map (legMap Γ u v below b) ≍
      legMap Γ (fun r => H.map (u r)) (fun r => H.map (v r)) below b := by
  have key : ∀ {A B A' B' : C} (hA : A = A') (f : A' ⟶ B') (hB : B' = B),
      H.map (eqToHom hA ≫ f ≫ eqToHom hB) ≍ H.map f := by
    intro A B A' B' hA f hB
    subst hA hB
    simp
  unfold legMap
  split
  · exact (key _ _ _).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  · exact ((key _ _ _).trans (map_rightAdjointMate_heq hH _)).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

include hH in
/-- A recolouring carries the map along a list of bases to that of the carried maps. -/
theorem map_legsMap_heq (below : Bool) : ∀ l : List (Fin Γ.ribbons × Bool),
    H.map (legsMap Γ u v below l) ≍
      legsMap Γ (fun r => H.map (u r)) (fun r => H.map (v r)) below l
  | [] => (heq_of_eq (H.map_id _)).trans (id_heq hH.obj_unit)
  | [b] => map_legMap_heq hH u v below b
  | b :: b' :: l => (hH.map_tensorHom _ _).trans (tensorHom_heq (obj_legColour hH _ _ b)
      (obj_legColour hH _ _ b) (obj_legsColour hH _ _ (b' :: l)) (obj_legsColour hH _ _ (b' :: l))
      (map_legMap_heq hH u v below b) (map_legsMap_heq below (b' :: l)))

include hH in
/-- **The maps at a base of a coupon along a recolouring.** -/
theorem baseMap_map (c : Fin Γ.coupons) (top : Bool) :
    baseMap Γ (fun r => H.map (u r)) (fun r => H.map (v r)) c top =
      eqToHom (hH.obj_baseColour Γ X c top).symm ≫ H.map (baseMap Γ u v c top) ≫
        eqToHom (hH.obj_baseColour Γ Y c top) := by
  rw [conj_eqToHom_iff_heq']
  exact (map_legsMap_heq hH u v _ _).symm

end StandardForms.SkeinBaseChange

end
