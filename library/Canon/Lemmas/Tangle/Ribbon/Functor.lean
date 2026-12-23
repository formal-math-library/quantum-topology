import Canon.Lemmas.Tangle.Ribbon.Twist
import Canon.Lemmas.Pivotal.Ribbon
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Braided and ribbon functors on the presented ribbon category

A monoidal functor on `TangleB.RibbonCat` to a braided monoidal category is braided as soon as it
is compatible with the crossings of two strands, and it then preserves the twist as soon as it
does so on the two strands. A monoidal functor with these two properties whose value at the
generating object is isomorphic to a given object can be replaced by one whose value there is
that object.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace TangleB

namespace RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Pairs

variable {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
  (F : D ⥤ C) [F.Monoidal]

/-- A monoidal functor is compatible with the braiding of the unit and an object. -/
private theorem braided_unit_left (w : D) :
    μ F (𝟙_ D) w ≫ F.map (β_ (𝟙_ D) w).hom = (β_ (F.obj (𝟙_ D)) (F.obj w)).hom ≫ μ F w (𝟙_ D) := by
  have h1 : μ F (𝟙_ D) w ≫ F.map (λ_ w).hom =
      Functor.OplaxMonoidal.η F ▷ F.obj w ≫ (λ_ (F.obj w)).hom := by
    rw [Functor.Monoidal.map_leftUnitor, Functor.Monoidal.μ_δ_assoc]
  have h2 : (β_ (F.obj (𝟙_ D)) (F.obj w)).hom =
      Functor.OplaxMonoidal.η F ▷ F.obj w ≫ (β_ (𝟙_ C) (F.obj w)).hom ≫ F.obj w ◁ ε F := by
    rw [← BraidedCategory.braiding_naturality_left, Functor.Monoidal.whiskerRight_η_ε_assoc]
  rw [braiding_tensorUnit_left, Functor.map_comp, reassoc_of% h1, h2, braiding_tensorUnit_left,
    Functor.Monoidal.map_rightUnitor_inv]
  simp only [Category.assoc]

/-- A monoidal functor is compatible with the braiding of an object and the unit. -/
private theorem braided_unit_right (v : D) :
    μ F v (𝟙_ D) ≫ F.map (β_ v (𝟙_ D)).hom = (β_ (F.obj v) (F.obj (𝟙_ D))).hom ≫ μ F (𝟙_ D) v := by
  have h1 : μ F v (𝟙_ D) ≫ F.map (ρ_ v).hom =
      F.obj v ◁ Functor.OplaxMonoidal.η F ≫ (ρ_ (F.obj v)).hom := by
    rw [Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc]
  have h2 : (β_ (F.obj v) (F.obj (𝟙_ D))).hom =
      F.obj v ◁ Functor.OplaxMonoidal.η F ≫ (β_ (F.obj v) (𝟙_ C)).hom ≫ ε F ▷ F.obj v := by
    rw [← BraidedCategory.braiding_naturality_right, Functor.Monoidal.whiskerLeft_η_ε_assoc]
  rw [braiding_tensorUnit_right, Functor.map_comp, reassoc_of% h1, h2, braiding_tensorUnit_right,
    Functor.Monoidal.map_leftUnitor_inv]
  simp only [Category.assoc]

/-- Compatibility of a monoidal functor with the braiding is stable under tensor products in
the first variable. -/
private theorem braided_tensor_left {u v w : D}
    (hu : μ F u w ≫ F.map (β_ u w).hom = (β_ (F.obj u) (F.obj w)).hom ≫ μ F w u)
    (hv : μ F v w ≫ F.map (β_ v w).hom = (β_ (F.obj v) (F.obj w)).hom ≫ μ F w v) :
    μ F (u ⊗ v) w ≫ F.map (β_ (u ⊗ v) w).hom =
      (β_ (F.obj (u ⊗ v)) (F.obj w)).hom ≫ μ F w (u ⊗ v) := by
  rw [← cancel_epi (μ F u v ▷ F.obj w)]
  calc μ F u v ▷ F.obj w ≫ μ F (u ⊗ v) w ≫ F.map (β_ (u ⊗ v) w).hom
      = (α_ (F.obj u) (F.obj v) (F.obj w)).hom ≫ F.obj u ◁ (μ F v w ≫ F.map (β_ v w).hom) ≫
          μ F u (w ⊗ v) ≫ F.map (α_ u w v).inv ≫ F.map ((β_ u w).hom ▷ v) ≫
          F.map (α_ w u v).hom := by
        rw [BraidedCategory.braiding_tensor_left_hom]
        simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          associativity_assoc, μ_natural_right_assoc]
    _ = (α_ (F.obj u) (F.obj v) (F.obj w)).hom ≫ F.obj u ◁ (β_ (F.obj v) (F.obj w)).hom ≫
          (α_ (F.obj u) (F.obj w) (F.obj v)).inv ≫ (μ F u w ≫ F.map (β_ u w).hom) ▷ F.obj v ≫
          μ F (w ⊗ u) v ≫ F.map (α_ w u v).hom := by
        rw [hv]
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
          associativity_inv_assoc, μ_natural_left_assoc]
    _ = (β_ (F.obj u ⊗ F.obj v) (F.obj w)).hom ≫ F.obj w ◁ μ F u v ≫ μ F w (u ⊗ v) := by
        rw [hu, BraidedCategory.braiding_tensor_left_hom]
        simp only [comp_whiskerRight, Category.assoc, associativity]
    _ = μ F u v ▷ F.obj w ≫ (β_ (F.obj (u ⊗ v)) (F.obj w)).hom ≫ μ F w (u ⊗ v) := by
        rw [BraidedCategory.braiding_naturality_left_assoc]

/-- Compatibility of a monoidal functor with the braiding is stable under tensor products in
the second variable. -/
private theorem braided_tensor_right {v w w' : D}
    (hw : μ F v w ≫ F.map (β_ v w).hom = (β_ (F.obj v) (F.obj w)).hom ≫ μ F w v)
    (hw' : μ F v w' ≫ F.map (β_ v w').hom = (β_ (F.obj v) (F.obj w')).hom ≫ μ F w' v) :
    μ F v (w ⊗ w') ≫ F.map (β_ v (w ⊗ w')).hom =
      (β_ (F.obj v) (F.obj (w ⊗ w'))).hom ≫ μ F (w ⊗ w') v := by
  rw [← cancel_epi (F.obj v ◁ μ F w w')]
  calc F.obj v ◁ μ F w w' ≫ μ F v (w ⊗ w') ≫ F.map (β_ v (w ⊗ w')).hom
      = (α_ (F.obj v) (F.obj w) (F.obj w')).inv ≫ (μ F v w ≫ F.map (β_ v w).hom) ▷ F.obj w' ≫
          μ F (w ⊗ v) w' ≫ F.map (α_ w v w').hom ≫ F.map (w ◁ (β_ v w').hom) ≫
          F.map (α_ w w' v).inv := by
        rw [BraidedCategory.braiding_tensor_right_hom]
        simp only [Functor.map_comp, comp_whiskerRight, Category.assoc,
          associativity_inv_assoc, μ_natural_left_assoc]
    _ = (α_ (F.obj v) (F.obj w) (F.obj w')).inv ≫ (β_ (F.obj v) (F.obj w)).hom ▷ F.obj w' ≫
          (α_ (F.obj w) (F.obj v) (F.obj w')).hom ≫ F.obj w ◁ (μ F v w' ≫ F.map (β_ v w').hom) ≫
          μ F w (w' ⊗ v) ≫ F.map (α_ w w' v).inv := by
        rw [hw]
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
          associativity_assoc, μ_natural_right_assoc]
    _ = (β_ (F.obj v) (F.obj w ⊗ F.obj w')).hom ≫ μ F w w' ▷ F.obj v ≫ μ F (w ⊗ w') v := by
        rw [hw', BraidedCategory.braiding_tensor_right_hom]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, associativity_inv]
    _ = F.obj v ◁ μ F w w' ≫ (β_ (F.obj v) (F.obj (w ⊗ w'))).hom ≫ μ F (w ⊗ w') v := by
        rw [BraidedCategory.braiding_naturality_right_assoc]

end Pairs

/-- A monoidal functor on the presented ribbon category which is compatible with the crossings
of two strands is compatible with all braidings. -/
theorem braided_of_pt (F : RibbonCat ⥤ C) [F.Monoidal]
    (h : ∀ s t : Bool, μ F (pt s) (pt t) ≫ F.map (X s t).hom =
      (β_ (F.obj (pt s)) (F.obj (pt t))).hom ≫ μ F (pt t) (pt s)) (v w : RibbonCat) :
    μ F v w ≫ F.map (β_ v w).hom = (β_ (F.obj v) (F.obj w)).hom ≫ μ F w v := by
  have hpt : ∀ (s : Bool) (w : RibbonCat), μ F (pt s) w ≫ F.map (β_ (pt s) w).hom =
      (β_ (F.obj (pt s)) (F.obj w)).hom ≫ μ F w (pt s) := by
    intro s w
    induction w using obj_induction with
    | unit => exact braided_unit_right F (pt s)
    | tensor t w ih =>
      refine braided_tensor_right F ?_ ih
      rw [braiding_pt_pt]
      exact h s t
  induction v using obj_induction with
  | unit => exact braided_unit_left F w
  | tensor s v ih => exact braided_tensor_left F (hpt s w) ih

/-- A braided functor on the presented ribbon category which carries the twists of the two
strands to the twists of their images preserves the twist. -/
theorem preservesTwist_of_pt (F : RibbonCat ⥤ C) [F.Braided] {θC : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsTwist θC)
    (h : ∀ s : Bool, F.map (twistPt s).hom = θC.hom.app (F.obj (pt s))) :
    TensorCat.PreservesTwist F twist θC := by
  intro w
  rw [twist_hom_app]
  induction w using obj_induction with
  | unit =>
    have hn : ε F ≫ θC.hom.app (F.obj (𝟙_ RibbonCat)) = θC.hom.app (𝟙_ C) ≫ ε F :=
      θC.hom.naturality (ε F)
    have h1 : F.map (twistApp (𝟙_ RibbonCat)) = 𝟙 (F.obj (𝟙_ RibbonCat)) :=
      (congrArg F.map twistApp_unit).trans (F.map_id _)
    rw [hθ.app_unit] at hn
    rw [h1, ← cancel_epi (ε F), hn, Category.comp_id]
    exact (Category.id_comp _).symm
  | tensor s w ih =>
    have hn : μ F (pt s) w ≫ θC.hom.app (F.obj (pt s ⊗ w)) =
        θC.hom.app (F.obj (pt s) ⊗ F.obj w) ≫ μ F (pt s) w :=
      θC.hom.naturality (μ F (pt s) w)
    rw [← cancel_epi (μ F (pt s) w), hn, hθ, twistApp_tensor, twistApp_pt, Pivotal.monodromy]
    simp only [Functor.map_comp, Functor.map_braiding, Functor.Monoidal.map_tensor, h, ih,
      Category.assoc, Functor.Monoidal.μ_δ_assoc]

/-- A monoidal functor on the presented ribbon category which is compatible with the crossings
and the twists of the strands, and whose value at the generating object is isomorphic to `X`,
gives a braided functor preserving the twist whose value at the generating object is `X`. -/
theorem exists_braided_of_monoidal {θC : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θC) {X₀ : C}
    (F₀ : RibbonCat ⥤ C) [F₀.Monoidal] (e : F₀.obj (pt true) ≅ X₀)
    (hβ : ∀ s t : Bool, μ F₀ (pt s) (pt t) ≫ F₀.map (X s t).hom =
      (β_ (F₀.obj (pt s)) (F₀.obj (pt t))).hom ≫ μ F₀ (pt t) (pt s))
    (hθ' : ∀ s : Bool, F₀.map (twistPt s).hom = θC.hom.app (F₀.obj (pt s))) :
    ∃ (F : RibbonCat ⥤ C) (_ : F.Braided),
      TensorCat.PreservesTwist F twist θC ∧ F.obj (pt true) = X₀ := by
  classical
  let : F₀.Braided := { braided := braided_of_pt F₀ hβ }
  have hrib : TensorCat.PreservesTwist F₀ twist θC := preservesTwist_of_pt F₀ hθ hθ'
  let obj' : RibbonCat → C := fun w => if w = pt true then X₀ else F₀.obj w
  let e' : ∀ w : RibbonCat, F₀.obj w ≅ obj' w := fun w =>
    if hw : w = pt true then by
      subst hw
      exact e ≪≫ eqToIso (if_pos rfl).symm
    else eqToIso (if_neg hw).symm
  let i : F₀ ≅ F₀.copyObj obj' e' := F₀.isoCopyObj obj' e'
  let : (F₀.copyObj obj' e').Monoidal := Functor.Monoidal.transport i
  have : NatTrans.IsMonoidal i.hom := Functor.Monoidal.natTransIsMonoidal_of_transport i
  let : (F₀.copyObj obj' e').Braided :=
    { braided := (Functor.LaxBraided.ofNatIso i).braided }
  refine ⟨F₀.copyObj obj' e', inferInstance, fun w => ?_, if_pos rfl⟩
  have hn : (e' w).hom ≫ θC.hom.app (obj' w) = θC.hom.app (F₀.obj w) ≫ (e' w).hom :=
    θC.hom.naturality (e' w).hom
  change (e' w).inv ≫ F₀.map (twist.hom.app w) ≫ (e' w).hom = θC.hom.app (obj' w)
  rw [hrib w, ← hn, Iso.inv_hom_id_assoc]

end RibbonCat

end TangleB
