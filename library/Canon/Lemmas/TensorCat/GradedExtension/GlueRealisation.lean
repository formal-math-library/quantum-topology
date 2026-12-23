/-
The glued extension realises the lift it is glued from.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueInclusion
import Canon.TensorCat.GradedExtension.Realisation

/-!
# The glued extension realises its lift

The families concentrated in one degree include each category of the gluing data into the glued
extension as bimodule categories.  When the products of the data are those that a lift `T` carries
over from a presentation, these inclusions form a realisation of `T`.

* `TensorCat.GluingData.singleBimod`: the inclusion of a category of the data.
* `TensorCat.GluingData.includeIso_spec`: an isomorphism into a product, included in the glued
  category, is compatible with the tensor product.
* `TensorCat.exists_realisation_of_isPentagonDefect_zero`: a lift of defect zero is realised.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  [Finite G] {M : G → FinBimodCat k C C}

namespace GluingData

variable (Γ : GluingData M)

/-- The left lineator of the inclusion of a category of the data. -/
def singleLeftApp (g : G) (c : C.carrier) (x : (M g).carrier) :
    (Γ.single g).obj (c ⊙ₗ x) ≅ (Γ.single 1).obj (c ⊙ₗ Γ.idem) ⊗ (Γ.single g).obj x :=
  (Γ.single g).mapIso (Γ.leftAct g c x).symm ≪≫ Γ.singleTensor (one_mul g) (c ⊙ₗ Γ.idem) x

/-- The right lineator of the inclusion of a category of the data. -/
def singleRightApp (g : G) (x : (M g).carrier) (d : C.carrier) :
    (Γ.single g).obj (x ⊙ᵣ d) ≅ (Γ.single g).obj x ⊗ (Γ.single 1).obj (d ⊙ₗ Γ.idem) :=
  (Γ.single g).mapIso (Γ.rightAct g x d).symm ≪≫ Γ.singleTensor (mul_one g) x (d ⊙ₗ Γ.idem)

variable {Γ}

/-- A map on the inner pair of a product of three. -/
theorem map_singleTensor_assoc {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl)
    (p' : gh * l = m) (q' : g * hl = m) {x : (M g).carrier} {y : (M h).carrier}
    {z : (M l).carrier} {a : (M gh).carrier} (f : a ⟶ Γ.box p x y) :
    (Γ.singleTensor p' a z).hom ≫
        ((Γ.single gh).map f ≫ (Γ.singleTensor p x y).hom) ▷ (Γ.single l).obj z ≫
          (α_ ((Γ.single g).obj x) ((Γ.single h).obj y) ((Γ.single l).obj z)).hom =
      (Γ.single m).map (Γ.boxMap p' f (𝟙 z) ≫ ((Γ.assoc p q p' q').iso x y z).hom) ≫
        (Γ.singleTensor q' x (Γ.box q y z)).hom ≫
          (Γ.single g).obj x ◁ (Γ.singleTensor q y z).hom := by
  rw [comp_whiskerRight, Category.assoc, ← singleTensor_naturality_left_assoc,
    Γ.singleTensorIso_assoc p q p' q', Functor.map_comp, Category.assoc]

/-- A map on the outer pair of a product of three. -/
theorem map_singleTensor_whisker {g h l hl m : G} (q : h * l = hl) (q' : g * hl = m)
    {x : (M g).carrier} {y : (M h).carrier} {z : (M l).carrier} {b : (M hl).carrier}
    (f : b ⟶ Γ.box q y z) :
    (Γ.singleTensor q' x b).hom ≫
        (Γ.single g).obj x ◁ ((Γ.single hl).map f ≫ (Γ.singleTensor q y z).hom) =
      (Γ.single m).map (Γ.boxMap q' (𝟙 x) f) ≫ (Γ.singleTensor q' x (Γ.box q y z)).hom ≫
        (Γ.single g).obj x ◁ (Γ.singleTensor q y z).hom := by
  rw [MonoidalCategory.whiskerLeft_comp, ← singleTensor_naturality_right_assoc]

theorem singleLeftApp_naturality_left (g : G) {c c' : C.carrier} (f : c ⟶ c') (x : (M g).carrier) :
    (Γ.single g).map (f ⊵ₗ x) ≫ (Γ.singleLeftApp g c' x).hom =
      (Γ.singleLeftApp g c x).hom ≫ (Γ.single 1).map (f ⊵ₗ Γ.idem) ▷ (Γ.single g).obj x := by
  simp only [singleLeftApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← singleTensor_naturality_left, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, leftAct_naturality, MonoidalLeftAction.actionHom_id,
    Iso.inv_hom_id_assoc]

theorem singleLeftApp_naturality_right (g : G) (c : C.carrier) {x x' : (M g).carrier}
    (f : x ⟶ x') :
    (Γ.single g).map (c ⊴ₗ f) ≫ (Γ.singleLeftApp g c x').hom =
      (Γ.singleLeftApp g c x).hom ≫ (Γ.single 1).obj (c ⊙ₗ Γ.idem) ◁ (Γ.single g).map f := by
  simp only [singleLeftApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← singleTensor_naturality_right, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, ← MonoidalLeftAction.id_actionHomLeft, leftAct_naturality,
    MonoidalLeftAction.id_actionHom, Iso.inv_hom_id_assoc]

theorem singleLeftApp_associativity (g : G) (c c' : C.carrier) (x : (M g).carrier) :
    (Γ.singleLeftApp g (c ⊗ c') x).hom ≫ (Γ.inclusionμ c c').inv ▷ (Γ.single g).obj x ≫
        (α_ ((Γ.single 1).obj (c ⊙ₗ Γ.idem)) ((Γ.single 1).obj (c' ⊙ₗ Γ.idem))
          ((Γ.single g).obj x)).hom =
      (Γ.single g).map (αₗ c c' x).hom ≫ (Γ.singleLeftApp g c (c' ⊙ₗ x)).hom ≫
        (Γ.single 1).obj (c ⊙ₗ Γ.idem) ◁ (Γ.singleLeftApp g c' x).hom := by
  simp only [singleLeftApp, inclusionμ, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  rw [map_singleTensor_assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g),
    map_singleTensor_whisker (one_mul g) (one_mul g)]
  simp only [← Functor.map_comp_assoc]
  congr 2
  rw [← cancel_epi (Γ.leftAct g (c ⊗ c') x).hom, Iso.hom_inv_id_assoc]
  rw [← cancel_epi (Γ.boxMap (one_mul g) (Γ.inclusionMul c c').hom (𝟙 x)), boxMap_comp_assoc,
    Iso.hom_inv_id, Category.comp_id, boxMap_id, Category.id_comp, inclusionMul, Iso.trans_hom,
    Iso.symm_hom, ← reassoc_of% leftAct_assoc]
  simp

theorem singleLeftApp_unitality (g : G) (x : (M g).carrier) :
    (Γ.singleLeftApp g (𝟙_ C.carrier) x).hom ≫
        (Γ.single 1).map (λₗ Γ.idem).hom ▷ (Γ.single g).obj x ≫ (λ_ ((Γ.single g).obj x)).hom =
      (Γ.single g).map (λₗ x).hom := by
  simp only [singleLeftApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← singleTensor_naturality_left_assoc, singleTensor_leftUnitor, ← leftAct_unit]
  simp [← Functor.map_comp]

theorem singleRightApp_naturality_right (g : G) (x : (M g).carrier) {d d' : C.carrier}
    (f : d ⟶ d') :
    (Γ.single g).map (x ⊴ᵣ f) ≫ (Γ.singleRightApp g x d').hom =
      (Γ.singleRightApp g x d).hom ≫ (Γ.single g).obj x ◁ (Γ.single 1).map (f ⊵ₗ Γ.idem) := by
  simp only [singleRightApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← singleTensor_naturality_right, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, rightAct_naturality, MonoidalRightAction.id_actionHom,
    Iso.inv_hom_id_assoc]

theorem singleRightApp_naturality_left (g : G) {x x' : (M g).carrier} (f : x ⟶ x')
    (d : C.carrier) :
    (Γ.single g).map (f ⊵ᵣ d) ≫ (Γ.singleRightApp g x' d).hom =
      (Γ.singleRightApp g x d).hom ≫ (Γ.single g).map f ▷ (Γ.single 1).obj (d ⊙ₗ Γ.idem) := by
  simp only [singleRightApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← singleTensor_naturality_left, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, ← MonoidalLeftAction.id_actionHomLeft d Γ.idem,
    rightAct_naturality, MonoidalRightAction.actionHom_id, Iso.inv_hom_id_assoc]

theorem singleRightApp_associativity (g : G) (x : (M g).carrier) (c c' : C.carrier) :
    (Γ.singleRightApp g x (c ⊗ c')).hom ≫ (Γ.single g).obj x ◁ (Γ.inclusionμ c c').inv ≫
        (α_ ((Γ.single g).obj x) ((Γ.single 1).obj (c ⊙ₗ Γ.idem))
          ((Γ.single 1).obj (c' ⊙ₗ Γ.idem))).inv =
      (Γ.single g).map (αᵣ x c c').hom ≫ (Γ.singleRightApp g (x ⊙ᵣ c) c').hom ≫
        (Γ.singleRightApp g x c).hom ▷ (Γ.single 1).obj (c' ⊙ₗ Γ.idem) := by
  rw [← cancel_mono (α_ ((Γ.single g).obj x) ((Γ.single 1).obj (c ⊙ₗ Γ.idem))
    ((Γ.single 1).obj (c' ⊙ₗ Γ.idem))).hom]
  simp only [singleRightApp, inclusionμ, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [map_singleTensor_assoc (mul_one g) (one_mul 1) (mul_one g) (mul_one g),
    map_singleTensor_whisker (one_mul 1) (mul_one g)]
  simp only [← Functor.map_comp_assoc]
  congr 2
  rw [← cancel_epi (Γ.rightAct g x (c ⊗ c')).hom, Iso.hom_inv_id_assoc]
  rw [← cancel_epi (Γ.boxMap (mul_one g) (𝟙 x) (Γ.inclusionMul c c').hom), boxMap_comp,
    Iso.hom_inv_id, Category.comp_id, boxMap_id,
    ← cancel_epi ((Γ.assoc (mul_one g) (one_mul 1) (mul_one g) (mul_one g)).iso
      x (c ⊙ₗ Γ.idem) (c' ⊙ₗ Γ.idem)).hom, Category.comp_id, inclusionMul, Iso.trans_hom,
    Iso.symm_hom, reassoc_of% rightAct_assoc]
  simp

theorem singleRightApp_unitality (g : G) (x : (M g).carrier) :
    (Γ.singleRightApp g x (𝟙_ C.carrier)).hom ≫
        (Γ.single g).obj x ◁ (Γ.single 1).map (λₗ Γ.idem).hom ≫ (ρ_ ((Γ.single g).obj x)).hom =
      (Γ.single g).map (ρᵣ x).hom := by
  simp only [singleRightApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← singleTensor_naturality_right_assoc, singleTensor_rightUnitor, ← rightAct_unit]
  simp [← Functor.map_comp]

theorem singleApp_middle (g : G) (c : C.carrier) (x : (M g).carrier) (d : C.carrier) :
    (Γ.single g).map (BimoduleCategory.middleAssocIso c x d).hom ≫
        (Γ.singleLeftApp g c (x ⊙ᵣ d)).hom ≫
          (Γ.single 1).obj (c ⊙ₗ Γ.idem) ◁ (Γ.singleRightApp g x d).hom =
      (Γ.singleRightApp g (c ⊙ₗ x) d).hom ≫
        (Γ.singleLeftApp g c x).hom ▷ (Γ.single 1).obj (d ⊙ₗ Γ.idem) ≫
          (α_ ((Γ.single 1).obj (c ⊙ₗ Γ.idem)) ((Γ.single g).obj x)
            ((Γ.single 1).obj (d ⊙ₗ Γ.idem))).hom := by
  simp only [singleLeftApp, singleRightApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [map_singleTensor_assoc (one_mul g) (mul_one g) (mul_one g) (one_mul g),
    map_singleTensor_whisker (mul_one g) (one_mul g)]
  simp only [← Functor.map_comp_assoc]
  congr 2
  rw [← cancel_epi (Γ.rightAct g (c ⊙ₗ x) d).hom, Iso.hom_inv_id_assoc,
    ← cancel_epi (Γ.boxMap (mul_one g) (Γ.leftAct g c x).hom (𝟙 (d ⊙ₗ Γ.idem))),
    ← reassoc_of% leftAct_rightAct]
  simp

variable (Γ)

theorem extension_incl_δ (hC : IsFusion k C.carrier) (c c' : C.carrier) :
    Functor.OplaxMonoidal.δ (Γ.extension hC).incl c c' = (Γ.inclusionμ c c').inv := by
  change (Functor.OplaxMonoidal.δ Γ.componentInclusion c c').hom ≫ _ = _
  exact Category.comp_id _

theorem extension_incl_η (hC : IsFusion k C.carrier) :
    Functor.OplaxMonoidal.η (Γ.extension hC).incl = (Γ.single 1).map (λₗ Γ.idem).hom := by
  change (Functor.OplaxMonoidal.η Γ.componentInclusion).hom ≫ _ = _
  exact Category.comp_id _

/-- The inclusion of a category of the data into the glued extension. -/
def singleBimod (hC : IsFusion k C.carrier) (g : G) : M g ⟶ (Γ.extension hC).toBimod where
  toFunctor := Γ.single g
  leftLinear :=
    letI : MonoidalLeftAction C.carrier Γ.Total := (Γ.extension hC).leftAction
    leftLinearOfLineator (Γ.single g) (Γ.singleLeftApp g)
      (fun f x => singleLeftApp_naturality_left g f x)
      (fun c {_ _} f => singleLeftApp_naturality_right g c f)
      (fun c c' x => by
        have h := singleLeftApp_associativity (Γ := Γ) g c c' x
        rw [← Γ.extension_incl_δ hC] at h
        exact h)
      (fun x => by
        have h := singleLeftApp_unitality (Γ := Γ) g x
        rw [← Γ.extension_incl_η hC] at h
        exact h)
  rightLinear :=
    letI : MonoidalRightAction C.carrier Γ.Total := (Γ.extension hC).rightAction
    rightLinearOfLineator (Γ.single g) (Γ.singleRightApp g)
      (fun x {_ _} f => singleRightApp_naturality_right g x f)
      (fun {_ _} f d => singleRightApp_naturality_left g f d)
      (fun x c c' => by
        have h := singleRightApp_associativity (Γ := Γ) g x c c'
        rw [← Γ.extension_incl_δ hC] at h
        exact h)
      (fun x => by
        have h := singleRightApp_unitality (Γ := Γ) g x
        rw [← Γ.extension_incl_η hC] at h
        exact h)
  isRightExactLinear :=
    have := Γ.isSemisimple_comp hC g
    have := Γ.isFiniteAbelian_total hC
    show IsRightExactLinear k (Γ.single g) from
      ⟨inferInstanceAs (Γ.single g).Additive, inferInstanceAs ((Γ.single g).Linear k),
        preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k (Γ.single g)⟩
  middle c x d := singleApp_middle g c x d

variable {Γ}
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {S : BrauerPicardPresentation k C P}

/-- An isomorphism into a product, included in the glued category. -/
def includeIso {g h m : G} (p : g * h = m) {Q : FinBimodCat k C C}
    {c : FinBimodCat.Composite (M g) (M h) Q} {H : Q ⟶ M m}
    (i : ∀ (x : (M g).carrier) (y : (M h).carrier),
      H.toFunctor.obj ((c.functor.functor.obj x).obj y) ≅
        ((Γ.prod p).functor.functor.obj x).obj y)
    (x : (M g).carrier) (y : (M h).carrier) :
    (Γ.single m).obj (H.toFunctor.obj ((c.functor.functor.obj x).obj y)) ≅
      (Γ.single g).obj x ⊗ (Γ.single h).obj y :=
  (Γ.single m).mapIso (i x y) ≪≫ Γ.singleTensor p x y

/-- An isomorphism that exhibits a functor as induced on products gives, included in the glued
category, an isomorphism with the tensor product compatible with the balancing and the actions. -/
theorem includeIso_spec {g h m : G} (p : g * h = m)
    {Q : FinBimodCat k C C} (c : FinBimodCat.Composite (M g) (M h) Q) (H : Q ⟶ M m)
    (i : ∀ (x : (M g).carrier) (y : (M h).carrier),
      H.toFunctor.obj ((c.functor.functor.obj x).obj y) ≅
        ((Γ.prod p).functor.functor.obj x).obj y)
    (hi : c.IsInducedIso (Γ.prod p) (𝟙 _) (𝟙 _) H i) :
      (∀ {x x' : (M g).carrier} {y y' : (M h).carrier} (f : x ⟶ x') (f' : y ⟶ y'),
        (Γ.single m).map (H.toFunctor.map ((c.functor.functor.map f).app y ≫
            (c.functor.functor.obj x').map f')) ≫ (includeIso p i x' y').hom =
          (includeIso p i x y).hom ≫ ((Γ.single g).map f ⊗ₘ (Γ.single h).map f')) ∧
      (∀ (x : (M g).carrier) (β : C.carrier) (y : (M h).carrier),
        (Γ.single m).map (H.toFunctor.map (c.functor.balancing x β y).hom) ≫
            (includeIso p i x (β ⊙ₗ y)).hom ≫ (Γ.single g).obj x ◁ (Γ.singleLeftApp h β y).hom =
          (includeIso p i (x ⊙ᵣ β) y).hom ≫ (Γ.singleRightApp g x β).hom ▷ (Γ.single h).obj y ≫
            (α_ ((Γ.single g).obj x) ((Γ.single 1).obj (β ⊙ₗ Γ.idem))
              ((Γ.single h).obj y)).hom) ∧
      (∀ (a : C.carrier) (x : (M g).carrier) (y : (M h).carrier),
        (Γ.single m).map (H.toFunctor.map (δₗ (c.functor.functor.flip.obj y) a x)) ≫
            ((Γ.single m).map (δₗ H.toFunctor a ((c.functor.functor.obj x).obj y)) ≫
              (Γ.singleLeftApp m a _).hom) ≫
              (Γ.single 1).obj (a ⊙ₗ Γ.idem) ◁ (includeIso p i x y).hom =
          (includeIso p i (a ⊙ₗ x) y).hom ≫ (Γ.singleLeftApp g a x).hom ▷ (Γ.single h).obj y ≫
            (α_ ((Γ.single 1).obj (a ⊙ₗ Γ.idem)) ((Γ.single g).obj x)
              ((Γ.single h).obj y)).hom) ∧
      ∀ (x : (M g).carrier) (y : (M h).carrier) (d : C.carrier),
        (Γ.single m).map (H.toFunctor.map (δᵣ (c.functor.functor.obj x) y d)) ≫
            ((Γ.single m).map (δᵣ H.toFunctor ((c.functor.functor.obj x).obj y) d) ≫
              (Γ.singleRightApp m _ d).hom) ≫
              (includeIso p i x y).hom ▷ (Γ.single 1).obj (d ⊙ₗ Γ.idem) =
          (includeIso p i x (y ⊙ᵣ d)).hom ≫ (Γ.single g).obj x ◁ (Γ.singleRightApp h y d).hom ≫
            (α_ ((Γ.single g).obj x) ((Γ.single h).obj y)
              ((Γ.single 1).obj (d ⊙ₗ Γ.idem))).inv := by
  obtain ⟨hn, hb, hl, hr⟩ := hi
  let j (x : (M g).carrier) (y : (M h).carrier) :
      H.toFunctor.obj ((c.functor.functor.obj x).obj y) ≅ Γ.box p x y := i x y
  have hn' : ∀ {x x' : (M g).carrier} {y y' : (M h).carrier} (f : x ⟶ x') (f' : y ⟶ y'),
      H.toFunctor.map ((c.functor.functor.map f).app y ≫ (c.functor.functor.obj x').map f') ≫
        (j x' y').hom = (j x y).hom ≫ Γ.boxMap p f f' := fun f f' => hn f f'
  have hb' : ∀ (x : (M g).carrier) (β : C.carrier) (y : (M h).carrier),
      H.toFunctor.map (c.functor.balancing x β y).hom ≫ (j x (β ⊙ₗ y)).hom =
        (j (x ⊙ᵣ β) y).hom ≫ (Γ.bal p x β y).hom := by
    intro x β y
    have t : H.toFunctor.map (c.functor.balancing x β y).hom ≫ (j x (β ⊙ₗ y)).hom ≫
        ((Γ.prod p).functor.functor.obj x).map (𝟙 (β ⊙ₗ y)) =
      (j (x ⊙ᵣ β) y).hom ≫ ((Γ.prod p).functor.functor.map (𝟙 (x ⊙ᵣ β))).app y ≫
        ((Γ.prod p).functor.balancing x β y).hom := hb x β y
    simpa [j, bal] using t
  have hl' : ∀ (a : C.carrier) (x : (M g).carrier) (y : (M h).carrier),
      H.toFunctor.map (δₗ (c.functor.functor.flip.obj y) a x) ≫
          δₗ H.toFunctor a ((c.functor.functor.obj x).obj y) ≫ a ⊴ₗ (j x y).hom =
        (j (a ⊙ₗ x) y).hom ≫ (Γ.leftLine p a x y).hom := by
    intro a x y
    have t : H.toFunctor.map (δₗ (c.functor.functor.flip.obj y) a x) ≫
        δₗ H.toFunctor a ((c.functor.functor.obj x).obj y) ≫ a ⊴ₗ (j x y).hom =
      (j (a ⊙ₗ x) y).hom ≫ ((Γ.prod p).functor.functor.map (𝟙 (a ⊙ₗ x))).app y ≫
        δₗ ((Γ.prod p).functor.functor.flip.obj y) a x := hl a x y
    simpa [j, leftLine] using t
  have hr' : ∀ (x : (M g).carrier) (y : (M h).carrier) (d : C.carrier),
      H.toFunctor.map (δᵣ (c.functor.functor.obj x) y d) ≫
          δᵣ H.toFunctor ((c.functor.functor.obj x).obj y) d ≫ (j x y).hom ⊵ᵣ d =
        (j x (y ⊙ᵣ d)).hom ≫ (Γ.rightLine p x y d).hom := by
    intro x y d
    have t : H.toFunctor.map (δᵣ (c.functor.functor.obj x) y d) ≫
        δᵣ H.toFunctor ((c.functor.functor.obj x).obj y) d ≫ (j x y).hom ⊵ᵣ d =
      (j x (y ⊙ᵣ d)).hom ≫ ((Γ.prod p).functor.functor.obj x).map (𝟙 (y ⊙ᵣ d)) ≫
        δᵣ ((Γ.prod p).functor.functor.obj x) y d := hr x y d
    simpa [j, rightLine] using t
  refine ⟨fun {x x' y y'} f f' => ?_, fun x β y => ?_, fun a x y => ?_, fun x y d => ?_⟩ <;>
    simp only [includeIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  · rw [← Functor.map_comp_assoc, hn', Functor.map_comp_assoc]
    exact congrArg _ ((singleTensorIso_naturality p f f').trans rfl)
  · simp only [singleLeftApp, singleRightApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [map_singleTensor_whisker (one_mul h) p, map_singleTensor_assoc (mul_one g) (one_mul h) p p]
    simp only [← Functor.map_comp_assoc]
    congr 2
    rw [← Category.assoc, hb', Category.assoc]
    congr 1
    rw [← cancel_epi (Γ.boxMap p (Γ.rightAct g x β).hom (𝟙 y)), ← Category.assoc,
      rightAct_leftAct_box]
    simp
  · simp only [singleLeftApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [map_singleTensor_whisker p (one_mul m), map_singleTensor_assoc (one_mul g) p p (one_mul m)]
    simp only [← Functor.map_comp_assoc]
    congr 2
    have t : (Γ.leftAct m a _).inv ≫ Γ.boxMap (one_mul m) (𝟙 _) (j x y).hom =
        a ⊴ₗ (j x y).hom ≫ (Γ.leftAct m a (Γ.box p x y)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
        ← MonoidalLeftAction.id_actionHomLeft, leftAct_naturality,
        MonoidalLeftAction.id_actionHom]
    rw [t, reassoc_of% hl']
    congr 1
    rw [← cancel_epi (Γ.boxMap p (Γ.leftAct g a x).hom (𝟙 y)), ← reassoc_of% leftAct_box]
    simp
  · simp only [singleRightApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [← cancel_mono (α_ ((Γ.single g).obj x) ((Γ.single h).obj y)
      ((Γ.single 1).obj (d ⊙ₗ Γ.idem))).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [map_singleTensor_assoc p (mul_one h) (mul_one m) p, map_singleTensor_whisker (mul_one h) p]
    simp only [← Functor.map_comp_assoc]
    congr 2
    have t : (Γ.rightAct m _ d).inv ≫ Γ.boxMap (mul_one m) (j x y).hom (𝟙 _) =
        (j x y).hom ⊵ᵣ d ≫ (Γ.rightAct m (Γ.box p x y) d).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
        ← MonoidalLeftAction.id_actionHomLeft d Γ.idem, rightAct_naturality,
        MonoidalRightAction.actionHom_id]
    rw [reassoc_of% t, reassoc_of% hr']
    congr 1
    rw [← cancel_epi (Γ.boxMap p (𝟙 x) (Γ.rightAct h y d).hom),
      ← cancel_epi ((Γ.assoc p (mul_one h) (mul_one m) p).iso x y (d ⊙ₗ Γ.idem)).hom,
      reassoc_of% rightAct_box]
    simp

/-- The glued extension realises the lift whose products the data carry. -/
theorem nonempty_realisation (hC : IsFusion k C.carrier) (T : MonoidalFunctor (Discrete G) P)
    (Γ : GluingData fun g : G => (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩)))
    (hΓ : ∀ {g h m : G} (p : g * h = m),
      (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)).IsInduced (Γ.prod p) (𝟙 _) (𝟙 _)
        (S.map ((Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom ≫
          eqToHom (congrArg (fun j => T.obj ⟨j⟩) p)))) :
    Nonempty ((Γ.extension hC).Realisation S T) := by
  refine ⟨
    { comp := fun g => Γ.singleBimod hC g
      comp_full := fun g => inferInstanceAs (Γ.single g).Full
      comp_faithful := fun g => inferInstanceAs (Γ.single g).Faithful
      comp_essImage := fun g X => grading_component_iff g X
      exists_tensor := fun g h => ?_ }⟩
  have hf := hΓ (rfl : g * h = g * h)
  simp only [eqToHom_refl, Category.comp_id] at hf
  obtain ⟨i, hi⟩ := hf
  obtain ⟨hn, hb, hl, hr⟩ := includeIso_spec (Γ := Γ) (rfl : g * h = g * h) _ _ i hi
  exact ⟨includeIso (Γ := Γ) rfl i, hn, hb, hl, hr⟩

end GluingData

/-- A lift of pentagon defect zero is realised by an extension. -/
theorem exists_realisation_of_isPentagonDefect_zero {P : Type u₁} [Category.{v₁} P]
    [MonoidalCategory P] (hC : IsFusion k C.carrier) {S : BrauerPicardPresentation k C P}
    {T : MonoidalFunctor (Discrete G) P} (hT : S.IsPentagonDefect T 0) :
    ∃ E : GradedExtension C G, Nonempty (E.Realisation S T) := by
  obtain ⟨Γ, hΓ⟩ := hT.exists_gluingData
  exact ⟨Γ.extension hC, GluingData.nonempty_realisation hC T Γ hΓ⟩

end TensorCat

end
