import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralShift

/-!
# Shifting central objects in the action from the left

In the action of pairs of the opposite category and the category by multiplication from both
sides, a braided functor to the centre acts through the opposite as it does through the category,
by its half-braidings. This is the shift between the two sides, read in the other order.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ u₁

attribute [local instance] endofunctorMonoidalCategory

section

variable {L : Type u₁} [Category.{v₁} L] {X X' Y Y' Z W Z' W' : L}

/-- A square for one order of two objects and the naturality at their swap give the square for the
other order. -/
theorem comp_shift {m : X ⟶ Y} {f : Y ⟶ Z} {θ : Z ⟶ W} {t : X ⟶ X'} {m' : X' ⟶ Y'} {g : Y' ⟶ W}
    {s : Z ⟶ Z'} {θ' : Z' ⟶ W'} {s' : W ⟶ W'} {u : Y ⟶ Z'} {v : Y' ⟶ W'}
    (h : m ≫ f ≫ θ = t ≫ m' ≫ g) (hn : s ≫ θ' = θ ≫ s') (hu : f ≫ s = u) (hv : g ≫ s' = v) :
    m ≫ u ≫ θ' = t ≫ m' ≫ v := by
  subst hu hv
  rw [Category.assoc, hn, reassoc_of% h]

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {L : Type u} [Category.{v} L] [MonoidalCategory L]

/-- A crossing by isomorphisms, read backwards. -/
theorem reverse_crossing (T : X ⥤ L) [T.Monoidal] {l r y : X} {θ : T.obj l ⟶ T.obj r}
    (χ : l ⊗ y ≅ y ⊗ l) (χ' : y ⊗ r ≅ r ⊗ y)
    (h : δ T l y ≫ θ ▷ T.obj y ≫ μ T r y =
      T.map χ.hom ≫ (δ T y l ≫ T.obj y ◁ θ ≫ μ T y r) ≫ T.map χ'.hom) :
    δ T y l ≫ T.obj y ◁ θ ≫ μ T y r =
      T.map χ.inv ≫ (δ T l y ≫ θ ▷ T.obj y ≫ μ T r y) ≫ T.map χ'.inv := by
  simp [h]

end

namespace TensorCat

variable {k : Type w} [CommRing k] (C : TensorCat.{w, v, u} k)
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  (F : A ⥤ DrinfeldCenter C.carrier) [F.Braided]

/-- The left action through a braided functor to the centre, moved to the centre of the opposite,
is the left action through it. -/
noncomputable def leftShift :
    ((F ⋙ DrinfeldCenter.mopFunctorInv) ⋙ DrinfeldCenter.forget C.carrierᴹᵒᵖ) ⋙
        inclLeft C.carrierᴹᵒᵖ C.carrier ⋙ C.twoSidedTensorMop ≅
      (F ⋙ DrinfeldCenter.forget C.carrier) ⋙
        inclRight C.carrierᴹᵒᵖ C.carrier ⋙ C.twoSidedTensorMop :=
  NatIso.ofComponents (fun a ↦ (C.centralShift (F.obj a)).mop) fun f ↦
    MonoidalOpposite.hom_ext ((C.rightShift F).hom.naturality f)

/-- The shift is monoidal. -/
instance leftShift_isMonoidal : NatTrans.IsMonoidal (C.leftShift F).hom where
  unit := MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
    have h := (ε F).comm x
    have e₁ : ε (inclLeft C.carrierᴹᵒᵖ C.carrier) = 𝟙 (𝟙_ (C.carrierᴹᵒᵖ × C.carrier)) :=
      Prod.ext (by simp) (by simp; rfl)
    have e₂ : ε (inclRight C.carrierᴹᵒᵖ C.carrier) = 𝟙 (𝟙_ (C.carrierᴹᵒᵖ × C.carrier)) :=
      Prod.ext (by simp; rfl) (by simp)
    simp only [comp_ε, Category.assoc, Functor.map_comp, e₁, e₂]
    change ((λ_ x).inv ≫ (ρ_ _).inv) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ (ε F).f) ≫
          (λ_ x).hom ▷ (F.obj (𝟙_ A)).1 ≫ ((F.obj (𝟙_ A)).2.β x).inv ≫ (ρ_ _).inv =
      ((λ_ x).inv ≫ (ρ_ _).inv) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        ((𝟙 (𝟙_ C.carrier)) ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
          ((ε F).f ▷ x ⊗ₘ 𝟙 (𝟙_ C.carrier))
    simp only [id_whiskerRight, id_tensorHom_id, Category.id_comp]
    exact shift_unit x (ε F).f ((F.obj (𝟙_ A)).2.β x) h)))
  tensor a b := MonoidalOpposite.hom_ext (by
    let T := C.twoSidedTensor
    have h := NatTrans.IsMonoidal.tensor (τ := (C.rightShift F).hom) b a
    have hn := (C.rightShift F).hom.naturality (β_ a b).inv
    have hs : μ F b a ≫ F.map (β_ a b).inv = (β_ (F.obj a) (F.obj b)).inv ≫ μ F a b := by
      have hb := Functor.LaxBraided.braided (F := F) a b
      rw [eq_comm, Iso.inv_comp_eq, ← reassoc_of% hb, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have hβ : (β_ (F.obj a) (F.obj b)).inv.f = ((F.obj a).2.β (F.obj b).1).inv := by
      refine (cancel_epi ((F.obj a).2.β (F.obj b).1).hom).1 (Eq.trans ?_ (Iso.hom_inv_id _).symm)
      exact congrArg Center.Hom.f (β_ (F.obj a) (F.obj b)).hom_inv_id
    have e₁ : μ (inclLeft C.carrier C.carrierᴹᵒᵖ) (F.obj b).1 (F.obj a).1 =
        (𝟙 ((F.obj b).1 ⊗ (F.obj a).1) ×ₘ (λ_ (MonoidalOpposite.mop (𝟙_ C.carrier))).hom) :=
      Prod.ext (by simp) (by simp; rfl)
    have e₂ : μ (inclRight C.carrier C.carrierᴹᵒᵖ) (MonoidalOpposite.mop (F.obj b).1)
          (MonoidalOpposite.mop (F.obj a).1) =
        ((λ_ (𝟙_ C.carrier)).hom ×ₘ
          𝟙 (MonoidalOpposite.mop (F.obj b).1 ⊗ MonoidalOpposite.mop (F.obj a).1)) :=
      Prod.ext (by simp; rfl) (by simp)
    have e₃ : μ (inclLeft C.carrierᴹᵒᵖ C.carrier) (MonoidalOpposite.mop (F.obj a).1)
          (MonoidalOpposite.mop (F.obj b).1) =
        (𝟙 (MonoidalOpposite.mop (F.obj a).1 ⊗ MonoidalOpposite.mop (F.obj b).1) ×ₘ
          (λ_ (𝟙_ C.carrier)).hom) :=
      Prod.ext (by simp) (by simp; rfl)
    have e₄ : μ (inclRight C.carrierᴹᵒᵖ C.carrier) (F.obj a).1 (F.obj b).1 =
        ((λ_ (MonoidalOpposite.mop (𝟙_ C.carrier))).hom ×ₘ 𝟙 ((F.obj a).1 ⊗ (F.obj b).1)) :=
      Prod.ext (by simp; rfl) (by simp)
    simp only [comp_μ, Category.assoc] at h ⊢
    erw [e₁, e₂] at h
    erw [e₃, e₄]
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans (comp_shift
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans h) hn ?_ ?_)
    · refine ((congrArg (· ≫ _) (T.map_comp _ _).symm).trans (T.map_comp _ _).symm).trans
        (((congrArg T.map (Prod.ext ?_ ?_)).trans (T.map_comp
          (𝟙 ((F.obj b).1 ⊗ (F.obj a).1) ×ₘ (λ_ (𝟙_ C.carrier)).hom.mop)
          (((DrinfeldCenter.mopμInvIso (F.obj a) (F.obj b)).hom.f.unmop ≫ (μ F a b).f) ×ₘ
            𝟙 (MonoidalOpposite.mop (𝟙_ C.carrier))))).trans (congrArg (_ ≫ ·)
              (congrArg T.map (Prod.ext (Category.id_comp _).symm rfl))))
      · change (𝟙 _ ≫ 𝟙 _ ≫ (μ F b a).f) ≫ (F.map (β_ a b).inv).f =
          𝟙 _ ≫ (DrinfeldCenter.mopμInvIso (F.obj a) (F.obj b)).hom.f.unmop ≫ (μ F a b).f
        rw [DrinfeldCenter.mopμInvIso_hom, Category.id_comp, Category.id_comp, Category.id_comp]
        exact (congrArg Center.Hom.f hs).trans (congrArg (· ≫ _) hβ)
      · refine MonoidalOpposite.hom_ext ?_
        change ((ρ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _) ≫ 𝟙 _ = (λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _
        simp [MonoidalCategory.unitors_equal]
    · refine ((congrArg (· ≫ _) (T.map_comp _ _).symm).trans (T.map_comp _ _).symm).trans
        (((congrArg T.map (Prod.ext ?_ ?_)).trans (T.map_comp
          ((ρ_ (𝟙_ C.carrier)).hom ×ₘ 𝟙 (MonoidalOpposite.mop ((F.obj a).1 ⊗ (F.obj b).1)))
          (𝟙 (𝟙_ C.carrier) ×ₘ (μ F a b).f.mop))).trans (congrArg (_ ≫ ·)
              (congrArg T.map (Prod.ext rfl (Category.id_comp _).symm))))
      · change ((λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _) ≫ 𝟙 _ = (ρ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _
        simp [MonoidalCategory.unitors_equal]
      · refine MonoidalOpposite.hom_ext ?_
        change (𝟙 _ ≫ 𝟙 _ ≫ ((F.obj a).2.β (F.obj b).1).hom ≫ (μ F b a).f) ≫
            (F.map (β_ a b).inv).f = 𝟙 _ ≫ (μ F a b).f
        rw [Category.id_comp, Category.id_comp, Category.id_comp]
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((congrArg Center.Hom.f hs).trans (congrArg (· ≫ _) hβ))).trans ?_)
        exact Iso.hom_inv_id_assoc _ _)

omit [MonoidalCategory A] [BraidedCategory A] [F.Braided] in
/-- The shift crosses pairs by the half-braidings. -/
theorem leftShift_crossing (a : A) (y : C.carrierᴹᵒᵖ × C.carrier) :
    δ C.twoSidedTensorMop (MonoidalOpposite.mop (F.obj a).1, 𝟙_ C.carrier) y ≫
        (C.centralShift (F.obj a)).mop.hom ▷ C.twoSidedTensorMop.obj y ≫
          μ C.twoSidedTensorMop (MonoidalOpposite.mop (𝟙_ C.carrier), (F.obj a).1) y =
      C.twoSidedTensorMop.map (((DrinfeldCenter.mopFunctorInv.obj (F.obj a)).2.β y.1).hom ×ₘ
          ((𝟙_ (DrinfeldCenter C.carrier)).2.β y.2).hom) ≫
        whiskeredMiddle (l := fun a ↦ (MonoidalOpposite.mop (F.obj a).1, 𝟙_ C.carrier))
          (r := fun a ↦ (MonoidalOpposite.mop (𝟙_ C.carrier), (F.obj a).1)) C.twoSidedTensorMop
          (fun a ↦ (C.centralShift (F.obj a)).mop.hom) y a ≫
        C.twoSidedTensorMop.map (((𝟙_ (DrinfeldCenter C.carrierᴹᵒᵖ)).2.β y.1).inv ×ₘ
          ((F.obj a).2.β y.2).inv) := by
  refine MonoidalOpposite.hom_ext ?_
  exact reverse_crossing C.twoSidedTensor (y := (y.1.unmop, MonoidalOpposite.mop y.2))
    (l := ((F.obj a).1, MonoidalOpposite.mop (𝟙_ C.carrier)))
    (r := (𝟙_ C.carrier, MonoidalOpposite.mop (F.obj a).1)) (θ := (C.centralShift (F.obj a)).hom)
    (Iso.prod ((F.obj a).2.β y.1.unmop)
      ((𝟙_ (DrinfeldCenter C.carrierᴹᵒᵖ)).2.β (MonoidalOpposite.mop y.2)))
    (Iso.prod ((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1.unmop)
      ((DrinfeldCenter.mopFunctor.obj (F.obj a)).2.β (MonoidalOpposite.mop y.2))).symm
    (C.rightShift_crossing F a (y.1.unmop, MonoidalOpposite.mop y.2))

end TensorCat

end Canon
