/-
An idempotent object in the category of degree one of gluing data.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueTensor
import Canon.TensorCat.TC.Adjunction

/-!
# The unit of gluing data

As the category of degree one is `C`, some object `e` of it is idempotent, multiplies every
category of the data by equivalences, and generates the category of degree one under the action
of `C`.

* `TensorCat.GluingData.exists_idempotent`: such an object exists.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {M : G → FinBimodCat k C C}

namespace GluingData

variable (Γ : GluingData M)

/-- Multiplication by an object of degree one on the left. -/
abbrev mulLeftOne (x : (M 1).carrier) (g : G) : (M g).carrier ⥤ (M g).carrier :=
  (Γ.prod (one_mul g)).functor.functor.obj x

/-- Multiplication by an object of degree one on the right. -/
abbrev mulRightOne (x : (M 1).carrier) (g : G) : (M g).carrier ⥤ (M g).carrier :=
  (Γ.prod (mul_one g)).functor.functor.flip.obj x

/-- The identification of `C` with the category of degree one, as a functor. -/
abbrev unitFunctor : C.carrier ⥤ (M 1).carrier :=
  Γ.unit.toFunctor

/-- The image of the unit of `C`. -/
abbrev unitObj : (M 1).carrier :=
  Γ.unitFunctor.obj (𝟙_ C.carrier)

/-- Multiplication on the left by the image of the unit of `C` is an equivalence, and the image
of `c` is the equivalence applied to the action of `c`. -/
theorem exists_left_unit_equivalence (g : G) :
    ∃ H : (M g).carrier ⥤ (M g).carrier, H.IsEquivalence ∧
      Nonempty (H ≅ Γ.mulLeftOne Γ.unitObj g) ∧
      ∀ n : (M g).carrier,
        Nonempty ((MonoidalLeftAction.curriedAction C.carrier (M g).carrier).flip.obj n ⋙ H ≅
          Γ.unitFunctor ⋙ (Γ.prod (one_mul g)).functor.functor.flip.obj n) := by
  obtain ⟨H, ⟨e, he, -, -, -⟩, hH⟩ :=
    (FinBimodCat.Composite.leftUnit (M g)).exists_isInduced_isEquivalence
      (Γ.prod (one_mul g)) Γ.unit (𝟙 _) Γ.unit_isEquivalence
      (inferInstanceAs (𝟭 (M g).carrier).IsEquivalence)
  let e₁ (c : C.carrier) (n : (M g).carrier) :
      H.toFunctor.obj (c ⊙ₗ n) ≅ Γ.box (one_mul g) (Γ.unitFunctor.obj c) n := e c n
  have he₁ : ∀ {c c' : C.carrier} {n n' : (M g).carrier} (f : c ⟶ c') (f' : n ⟶ n'),
      H.toFunctor.map (f ⊵ₗ n ≫ c' ⊴ₗ f') ≫ (e₁ c' n').hom =
        (e₁ c n).hom ≫ Γ.boxMap (one_mul g) (Γ.unitFunctor.map f) f' := fun f f' => he f f'
  refine ⟨H.toFunctor, hH, ⟨NatIso.ofComponents
    (fun n => H.toFunctor.mapIso (λₗ n).symm ≪≫ e₁ (𝟙_ C.carrier) n) fun {n n'} f => ?_⟩,
    fun n => ⟨NatIso.ofComponents (fun c => e₁ c n) fun {c c'} f => ?_⟩⟩
  · have h := he₁ (𝟙 (𝟙_ C.carrier)) f
    simp only [MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
      CategoryTheory.Functor.map_id, boxMap_id_left] at h
    change H.toFunctor.map f ≫ H.toFunctor.map (λₗ n').inv ≫ (e₁ _ n').hom =
      (H.toFunctor.map (λₗ n).inv ≫ (e₁ _ n).hom) ≫ _
    rw [Category.assoc, ← h, ← H.toFunctor.map_comp_assoc, ← H.toFunctor.map_comp_assoc,
      MonoidalLeftAction.actionUnitIso_inv_naturality]
  · have h := he₁ f (𝟙 n)
    simp only [MonoidalLeftAction.actionHomRight_id, Category.comp_id, boxMap_id_right] at h
    exact h

/-- Multiplication on the right by the image of the unit of `C` is an equivalence. -/
theorem isEquivalence_mulRightOne_unitObj (g : G) :
    (Γ.mulRightOne Γ.unitObj g).IsEquivalence := by
  obtain ⟨H, ⟨e, he, -, -, -⟩, hH⟩ :=
    (FinBimodCat.Composite.rightUnit (M g)).exists_isInduced_isEquivalence
      (Γ.prod (mul_one g)) (𝟙 _) Γ.unit
      (inferInstanceAs (𝟭 (M g).carrier).IsEquivalence) Γ.unit_isEquivalence
  let e₁ (n : (M g).carrier) (c : C.carrier) :
      H.toFunctor.obj (n ⊙ᵣ c) ≅ Γ.box (mul_one g) n (Γ.unitFunctor.obj c) := e n c
  have he₁ : ∀ {n n' : (M g).carrier} {c c' : C.carrier} (f : n ⟶ n') (f' : c ⟶ c'),
      H.toFunctor.map (f ⊵ᵣ c ≫ n' ⊴ᵣ f') ≫ (e₁ n' c').hom =
        (e₁ n c).hom ≫ Γ.boxMap (mul_one g) f (Γ.unitFunctor.map f') := fun f f' => he f f'
  refine @Functor.isEquivalence_of_iso _ _ _ _ H.toFunctor _ (NatIso.ofComponents
    (fun n => H.toFunctor.mapIso (ρᵣ n).symm ≪≫ e₁ n (𝟙_ C.carrier)) fun {n n'} f => ?_) hH
  have h := he₁ f (𝟙 (𝟙_ C.carrier))
  simp only [MonoidalRightAction.actionHomRight_id, Category.comp_id,
    CategoryTheory.Functor.map_id, boxMap_id_right] at h
  change H.toFunctor.map f ≫ H.toFunctor.map (ρᵣ n').inv ≫ (e₁ n' _).hom =
    (H.toFunctor.map (ρᵣ n).inv ≫ (e₁ n _).hom) ≫ _
  rw [Category.assoc, Functor.flip_obj_map, ← h, ← H.toFunctor.map_comp_assoc,
    ← H.toFunctor.map_comp_assoc, MonoidalRightAction.actionUnitIso_inv_naturality]

/-- An object absorbed by `u` on the right multiplies on the left as the identity, when
multiplication by `u` on the left is an equivalence. -/
def mulLeftOneIso {x u : (M 1).carrier} (i : Γ.box (one_mul 1) x u ≅ u) (g : G)
    [(Γ.mulLeftOne u g).IsEquivalence] : Γ.mulLeftOne x g ≅ 𝟭 _ := by
  let a : Γ.mulLeftOne u g ⋙ Γ.mulLeftOne x g ≅ Γ.mulLeftOne u g :=
    NatIso.ofComponents
      (fun n => ((Γ.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g)).iso x u n).symm ≪≫
        ((Γ.prod (one_mul g)).functor.functor.flip.obj n).mapIso i)
      (fun {n n'} f => by
        change (Γ.mulLeftOne x g).map ((Γ.mulLeftOne u g).map f) ≫ _ =
          _ ≫ (Γ.mulLeftOne u g).map f
        simp only [← boxMap_id_left, Iso.trans_hom, Functor.mapIso_hom, Functor.flip_obj_map,
          Iso.symm_hom, ← boxMap_id_right, Category.assoc, boxMap_comp, Category.id_comp,
          Category.comp_id]
        rw [← cancel_epi
          ((Γ.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g)).iso x u n).hom,
          ← boxMap_assoc_assoc]
        simp)
  exact (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
    (Γ.mulLeftOne u g).asEquivalence.counitIso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ a ≪≫ (Γ.mulLeftOne u g).asEquivalence.counitIso

/-- An object absorbed by `u` on the left multiplies on the right as the identity, when
multiplication by `u` on the right is an equivalence. -/
def mulRightOneIso {y u : (M 1).carrier} (i : Γ.box (one_mul 1) u y ≅ u) (g : G)
    [(Γ.mulRightOne u g).IsEquivalence] : Γ.mulRightOne y g ≅ 𝟭 _ := by
  let a : Γ.mulRightOne u g ⋙ Γ.mulRightOne y g ≅ Γ.mulRightOne u g :=
    NatIso.ofComponents
      (fun n => (Γ.assoc (mul_one g) (one_mul 1) (mul_one g) (mul_one g)).iso n u y ≪≫
        ((Γ.prod (mul_one g)).functor.functor.obj n).mapIso i)
      (fun {n n'} f => by
        change (Γ.mulRightOne y g).map ((Γ.mulRightOne u g).map f) ≫ _ =
          _ ≫ (Γ.mulRightOne u g).map f
        simp only [Functor.flip_obj_map, ← boxMap_id_left, Iso.trans_hom, Functor.mapIso_hom,
          ← boxMap_id_right, Category.assoc, boxMap_assoc_assoc, boxMap_comp, Category.id_comp,
          Category.comp_id]
        simp)
  exact (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
    (Γ.mulRightOne u g).asEquivalence.counitIso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ a ≪≫ (Γ.mulRightOne u g).asEquivalence.counitIso

/-- Gluing data have an idempotent object of degree one that multiplies every category by
equivalences and generates the category of degree one under `C`. -/
theorem exists_idempotent :
    ∃ e : (M 1).carrier, Nonempty (Γ.box (one_mul 1) e e ≅ e) ∧
      (∀ g, (Γ.mulLeftOne e g).IsEquivalence) ∧ (∀ g, (Γ.mulRightOne e g).IsEquivalence) ∧
        ((MonoidalLeftAction.curriedAction C.carrier (M 1).carrier).flip.obj e).IsEquivalence := by
  choose H hH iH hc using Γ.exists_left_unit_equivalence
  have hL : ∀ g, (Γ.mulLeftOne Γ.unitObj g).IsEquivalence := fun g =>
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (iH g).some (hH g)
  have hR := Γ.isEquivalence_mulRightOne_unitObj
  let e := (Γ.mulRightOne Γ.unitObj 1).objPreimage Γ.unitObj
  let e' := (Γ.mulLeftOne Γ.unitObj 1).objPreimage Γ.unitObj
  have i : Γ.box (one_mul 1) e Γ.unitObj ≅ Γ.unitObj := by
    exact (Γ.mulRightOne Γ.unitObj 1).objObjPreimageIso Γ.unitObj
  have i' : Γ.box (one_mul 1) Γ.unitObj e' ≅ Γ.unitObj :=
    (Γ.mulLeftOne Γ.unitObj 1).objObjPreimageIso Γ.unitObj
  let l (g : G) : Γ.mulLeftOne e g ≅ 𝟭 _ := Γ.mulLeftOneIso i g
  let r (g : G) : Γ.mulRightOne e' g ≅ 𝟭 _ := Γ.mulRightOneIso i' g
  have j : e ≅ e' := ((r 1).app e).symm ≪≫ (l 1).app e'
  let r' (g : G) : Γ.mulRightOne e g ≅ 𝟭 _ :=
    (Γ.prod (mul_one g)).functor.functor.flip.mapIso j ≪≫ r g
  refine ⟨e, ⟨(l 1).app e⟩, fun g => Functor.isEquivalence_of_iso (l g).symm,
    fun g => Functor.isEquivalence_of_iso (r' g).symm, ?_⟩
  have := hH 1
  have : Γ.unitFunctor.IsEquivalence := Γ.unit_isEquivalence
  have : ((MonoidalLeftAction.curriedAction C.carrier (M 1).carrier).flip.obj e ⋙
      H 1).IsEquivalence :=
    Functor.isEquivalence_of_iso ((Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft Γ.unitFunctor (r' 1).symm ≪≫ ((hc 1) e).some.symm)
  exact Functor.isEquivalence_of_comp_right _ (H 1)

end GluingData

end TensorCat

end
