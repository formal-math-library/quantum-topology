import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Endomorphisms of identities commuting with a 1-morphism

A 1-morphism `k : a ⟶ b` commutes with endomorphisms `x` of `𝟙 a` and `y` of `𝟙 b` when whiskering
either of them with `k` gives the same endomorphism of `k`. This is closed under composition and
inverses of equivalences, and preserved by pseudofunctors.
-/

universe w w' v v' u u'

namespace Canon

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]

/-- The endomorphisms `x` and `y` of identities agree on `k`. -/
def CommutesEnd {a b : B} (k : a ⟶ b) (x : 𝟙 a ⟶ 𝟙 a) (y : 𝟙 b ⟶ 𝟙 b) : Prop :=
  (λ_ k).inv ≫ x ▷ k ≫ (λ_ k).hom = (ρ_ k).inv ≫ k ◁ y ≫ (ρ_ k).hom

namespace CommutesEnd

/-- An endomorphism of an identity whiskered with the identity on either side is the same. -/
theorem whiskerLeft_id_eq_whiskerRight_id {a : B} (x : 𝟙 a ⟶ 𝟙 a) : 𝟙 a ◁ x = x ▷ 𝟙 a := by
  simp [id_whiskerLeft, whiskerRight_id, unitors_equal, unitors_inv_equal]

variable {a b c : B}

/-- An identity commutes with an endomorphism and itself. -/
theorem id (x : 𝟙 a ⟶ 𝟙 a) : CommutesEnd (𝟙 a) x x := by
  simp [CommutesEnd, unitors_equal, unitors_inv_equal]

/-- Every 1-morphism commutes with two identities. -/
theorem refl (k : a ⟶ b) : CommutesEnd k (𝟙 _) (𝟙 _) := by
  simp [CommutesEnd]

/-- A natural square between 1-morphisms isomorphic to identities, conjugated onto the
identities. -/
theorem of_conj {k : a ⟶ b} {p : a ⟶ a} {q : b ⟶ b} (U : p ≅ 𝟙 a) (V : q ≅ 𝟙 b) {T : p ⟶ p}
    {S : q ⟶ q}
    (h : T ▷ k ≫ U.hom ▷ k ≫ (λ_ k).hom ≫ (ρ_ k).inv ≫ k ◁ V.inv =
      U.hom ▷ k ≫ (λ_ k).hom ≫ (ρ_ k).inv ≫ k ◁ V.inv ≫ k ◁ S) :
    CommutesEnd k (U.inv ≫ T ≫ U.hom) (V.inv ≫ S ≫ V.hom) := by
  unfold CommutesEnd
  have h' := congrArg (fun x => (λ_ k).inv ≫ U.inv ▷ k ≫ x ≫ k ◁ V.hom ≫ (ρ_ k).hom) h
  simpa using h'

/-- The relation is closed under composition. -/
theorem comp {k : a ⟶ b} {l : b ⟶ c} {x : 𝟙 a ⟶ 𝟙 a} {y : 𝟙 b ⟶ 𝟙 b} {z : 𝟙 c ⟶ 𝟙 c}
    (h : CommutesEnd k x y) (h' : CommutesEnd l y z) : CommutesEnd (k ≫ l) x z := by
  unfold CommutesEnd at *
  calc _ = ((λ_ k).inv ≫ x ▷ k ≫ (λ_ k).hom) ▷ l := by bicategory
    _ = k ◁ ((λ_ l).inv ≫ y ▷ l ≫ (λ_ l).hom) := by rw [h]; bicategory
    _ = _ := by rw [h']; bicategory

/-- The inverse of an equivalence commutes the other way round. -/
theorem inv (e : a ≌ b) {x : 𝟙 a ⟶ 𝟙 a} {y : 𝟙 b ⟶ 𝟙 b} (h : CommutesEnd e.hom x y) :
    CommutesEnd e.inv y x := by
  have h' : x ▷ e.hom = 𝟙 _ ⊗≫ e.hom ◁ y ⊗≫ 𝟙 _ := by
    rw [← cancel_epi (λ_ e.hom).inv, ← cancel_mono (λ_ e.hom).hom, Category.assoc]
    refine h.trans ?_
    bicategory
  unfold CommutesEnd
  symm
  calc _ = 𝟙 _ ⊗≫ rightZigzag e.unit.hom e.counit.hom ⊗≫ e.inv ◁ x ⊗≫ 𝟙 _ := by
        rw [e.right_triangle_hom]; bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ e.unit.hom ⊗≫
          (e.counit.hom ▷ (e.inv ≫ 𝟙 a) ≫ 𝟙 b ◁ (e.inv ◁ x)) ⊗≫ 𝟙 _ := by
        dsimp [rightZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (e.unit.hom ▷ 𝟙 a ≫ (e.hom ≫ e.inv) ◁ x) ⊗≫
          e.counit.hom ▷ e.inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (x ▷ 𝟙 a ≫ 𝟙 a ◁ e.unit.hom) ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, whiskerLeft_id_eq_whiskerRight_id x]; bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ e.unit.hom ⊗≫ e.inv ◁ (x ▷ e.hom) ▷ e.inv ⊗≫
          e.counit.hom ▷ e.inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ e.unit.hom ⊗≫ ((e.inv ≫ e.hom) ◁ y ≫ e.counit.hom ▷ 𝟙 b) ▷ e.inv ⊗≫
          𝟙 _ := by
        rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag e.unit.hom e.counit.hom ⊗≫ y ▷ e.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = _ := by rw [e.right_triangle_hom]; bicategory

/-- Pseudofunctors preserve the relation. -/
theorem map {a b : B} {k : a ⟶ b} {x : 𝟙 a ⟶ 𝟙 a} {y : 𝟙 b ⟶ 𝟙 b} (F : Pseudofunctor B C)
    (h : CommutesEnd k x y) :
    CommutesEnd (F.map k) ((F.mapId a).inv ≫ F.map₂ x ≫ (F.mapId a).hom)
      ((F.mapId b).inv ≫ F.map₂ y ≫ (F.mapId b).hom) := by
  have e := congrArg F.map₂ h
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    F.map₂_left_unitor, F.map₂_right_unitor, F.map₂_iso_inv] at e
  unfold CommutesEnd
  simpa using e

end CommutesEnd

end Canon
