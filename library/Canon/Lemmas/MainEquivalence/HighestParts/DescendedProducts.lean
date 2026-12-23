import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal structures descend along full and essentially surjective functors

Let `K : 𝒞 ⥤ 𝒟` be a monoidal functor that is full and essentially surjective.  A functor on `𝒟` is
monoidal as soon as its composition with `K` is: the product of two objects of `𝒟` is seen on
objects of `𝒞` above them, and it is natural because `K` is full.

## Main results

* `CategoryTheory.Functor.exists_monoidal_of_comp`: the monoidal structure.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace CategoryTheory.Functor

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
  [MonoidalCategory 𝒟] {ℰ : Type u₃} [Category.{v₃} ℰ] [MonoidalCategory ℰ]

/-- **Monoidal structures descend** along full and essentially surjective monoidal functors. -/
theorem exists_monoidal_of_comp (K : 𝒞 ⥤ 𝒟) [K.Monoidal] [K.Full] [K.EssSurj] (T : 𝒟 ⥤ ℰ)
    (G : 𝒞 ⥤ ℰ) [G.Monoidal] (e : K ⋙ T ≅ G) : ∃ _ : T.Monoidal, NatTrans.IsMonoidal e.hom := by
  let a (X : 𝒟) := K.objObjPreimageIso X
  let b (U V : 𝒞) : T.obj (K.obj U) ⊗ T.obj (K.obj V) ≅ T.obj (K.obj (U ⊗ V)) :=
    (e.app U ⊗ᵢ e.app V) ≪≫ μIso G U V ≪≫ (e.app (U ⊗ V)).symm
  have hb {U U' V V' : 𝒞} (f : U ⟶ U') (g : V ⟶ V') :
      (T.map (K.map f) ⊗ₘ T.map (K.map g)) ≫ (b U' V').hom =
        (b U V).hom ≫ T.map (K.map (f ⊗ₘ g)) := by
    have h₁ := e.hom.naturality f
    have h₂ := e.hom.naturality g
    have h₃ := e.inv.naturality (f ⊗ₘ g)
    simp only [comp_map] at h₁ h₂ h₃
    simp only [b, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, μIso_hom,
      Category.assoc, tensorHom_comp_tensorHom_assoc, h₁, h₂, ← h₃]
    rw [← tensorHom_comp_tensorHom_assoc, μ_natural_assoc]
  let m (X Y : 𝒟) : T.obj X ⊗ T.obj Y ≅ T.obj (X ⊗ Y) :=
    (T.mapIso (a X).symm ⊗ᵢ T.mapIso (a Y).symm) ≪≫ b _ _ ≪≫
      T.mapIso ((μIso K _ _).symm ≪≫ (a X ⊗ᵢ a Y))
  have hm {U V : 𝒞} {X Y : 𝒟} (f : K.obj U ⟶ X) (g : K.obj V ⟶ Y) :
      (T.map f ⊗ₘ T.map g) ≫ (m X Y).hom = (b U V).hom ≫ T.map (δ K U V ≫ (f ⊗ₘ g)) := by
    obtain ⟨f', hf⟩ := K.map_surjective (f ≫ (a X).inv)
    obtain ⟨g', hg⟩ := K.map_surjective (g ≫ (a Y).inv)
    obtain rfl : f = K.map f' ≫ (a X).hom := by simp [hf]
    obtain rfl : g = K.map g' ≫ (a Y).hom := by simp [hg]
    have h₁ : (T.map (K.map f' ≫ (a X).hom) ⊗ₘ T.map (K.map g' ≫ (a Y).hom)) ≫
        (T.map (a X).inv ⊗ₘ T.map (a Y).inv) = T.map (K.map f') ⊗ₘ T.map (K.map g') := by
      rw [tensorHom_comp_tensorHom, ← T.map_comp, ← T.map_comp]
      simp
    refine ((reassoc_of% h₁) _).trans (((reassoc_of% hb f' g') _).trans (congrArg (_ ≫ ·) ?_))
    rw [mapIso_hom, ← T.map_comp]
    refine congrArg T.map (((δ_natural_assoc K f' g' _).symm).trans (congrArg (_ ≫ ·) ?_))
    exact tensorHom_comp_tensorHom _ _ _ _
  have hbe (U V : 𝒞) : (b U V).hom ≫ e.hom.app (U ⊗ V) =
      (e.hom.app U ⊗ₘ e.hom.app V) ≫ μ G U V := by
    simp [b]
  have hα (U V W : 𝒞) : (b U V).hom ▷ T.obj (K.obj W) ≫ (b (U ⊗ V) W).hom ≫
      T.map (K.map (α_ U V W).hom) = (α_ _ _ _).hom ≫ T.obj (K.obj U) ◁ (b V W).hom ≫
        (b U (V ⊗ W)).hom := by
    have h₁ : (b U V).hom ▷ _ ≫ (e.hom.app (U ⊗ V) ⊗ₘ e.hom.app W) =
        ((e.hom.app U ⊗ₘ e.hom.app V) ⊗ₘ e.hom.app W) ≫ μ G U V ▷ _ := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, hbe,
        Category.id_comp, Category.comp_id]
    have h₂ : _ ◁ (b V W).hom ≫ (e.hom.app U ⊗ₘ e.hom.app (V ⊗ W)) =
        (e.hom.app U ⊗ₘ (e.hom.app V ⊗ₘ e.hom.app W)) ≫ _ ◁ μ G V W := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, hbe,
        Category.id_comp, Category.comp_id]
    have h₃ : T.map (K.map (α_ U V W).hom) ≫ e.hom.app _ = e.hom.app _ ≫ G.map (α_ U V W).hom :=
      e.hom.naturality _
    rw [← cancel_mono (e.hom.app _)]
    simp only [Category.assoc]
    rw [h₃, reassoc_of% hbe, reassoc_of% h₁, LaxMonoidal.associativity, hbe, reassoc_of% h₂,
      associator_naturality_assoc]
  have nat {X X' Y Y' : 𝒟} (f : X ⟶ X') (g : Y ⟶ Y') :
      (T.map f ⊗ₘ T.map g) ≫ (m X' Y').hom = (m X Y).hom ≫ T.map (f ⊗ₘ g) := by
    rw [← cancel_epi (T.map (a X).hom ⊗ₘ T.map (a Y).hom), tensorHom_comp_tensorHom_assoc,
      ← T.map_comp, ← T.map_comp, hm, reassoc_of% hm, ← T.map_comp, Category.assoc,
      tensorHom_comp_tensorHom]
  let u : 𝟙_ ℰ ≅ T.obj (K.obj (𝟙_ 𝒞)) := εIso G ≪≫ (e.app _).symm
  have hu : u.hom ≫ e.hom.app _ = ε G := by simp [u]
  have hl (U : 𝒞) : u.hom ▷ _ ≫ (b _ U).hom ≫ T.map (K.map (λ_ U).hom) = (λ_ _).hom := by
    have h : T.map (K.map (λ_ U).hom) ≫ e.hom.app _ = e.hom.app _ ≫ G.map (λ_ U).hom :=
      e.hom.naturality _
    have h₁ : u.hom ▷ _ ≫ (e.hom.app _ ⊗ₘ e.hom.app U) = _ ◁ e.hom.app U ≫ ε G ▷ _ := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, hu, Category.id_comp, tensorHom_def']
    rw [← cancel_mono (e.hom.app _), Category.assoc, Category.assoc, h, reassoc_of% hbe,
      reassoc_of% h₁, ← LaxMonoidal.left_unitality, leftUnitor_naturality]
  have hr (U : 𝒞) : _ ◁ u.hom ≫ (b U _).hom ≫ T.map (K.map (ρ_ U).hom) = (ρ_ _).hom := by
    have h : T.map (K.map (ρ_ U).hom) ≫ e.hom.app _ = e.hom.app _ ≫ G.map (ρ_ U).hom :=
      e.hom.naturality _
    have h₁ : _ ◁ u.hom ≫ (e.hom.app U ⊗ₘ e.hom.app _) = e.hom.app U ▷ _ ≫ _ ◁ ε G := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, hu, Category.id_comp, tensorHom_def]
    rw [← cancel_mono (e.hom.app _), Category.assoc, Category.assoc, h, reassoc_of% hbe,
      reassoc_of% h₁, ← LaxMonoidal.right_unitality, rightUnitor_naturality]
  let c : T.CoreMonoidal :=
    { εIso := u ≪≫ T.mapIso (εIso K).symm
      μIso := m
      μIso_hom_natural_left := fun f X' => by simpa using nat f (𝟙 X')
      μIso_hom_natural_right := fun X' f => by simpa using nat (𝟙 X') f
      associativity := fun X Y Z => by
        rw [← cancel_epi ((T.map (a X).hom ⊗ₘ T.map (a Y).hom) ⊗ₘ T.map (a Z).hom)]
        have h₁ : ((T.map (a X).hom ⊗ₘ T.map (a Y).hom) ⊗ₘ T.map (a Z).hom) ≫
            (m X Y).hom ▷ T.obj Z = (b _ _).hom ▷ _ ≫
              (T.map (δ K _ _ ≫ ((a X).hom ⊗ₘ (a Y).hom)) ⊗ₘ T.map (a Z).hom) := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, hm, Category.comp_id, ← tensorHom_id,
            tensorHom_comp_tensorHom, Category.id_comp]
        have h₂ : (T.map (a X).hom ⊗ₘ (T.map (a Y).hom ⊗ₘ T.map (a Z).hom)) ≫
            T.obj X ◁ (m Y Z).hom = _ ◁ (b _ _).hom ≫
              (T.map (a X).hom ⊗ₘ T.map (δ K _ _ ≫ ((a Y).hom ⊗ₘ (a Z).hom))) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, hm, Category.comp_id, ← id_tensorHom,
            tensorHom_comp_tensorHom, Category.id_comp]
        rw [reassoc_of% h₁, reassoc_of% hm, associator_naturality_assoc, reassoc_of% h₂, hm,
          ← reassoc_of% hα, ← T.map_comp, ← T.map_comp]
        refine congrArg (_ ≫ _ ≫ T.map ·) ?_
        have h := OplaxMonoidal.associativity K (K.objPreimage X) (K.objPreimage Y)
          (K.objPreimage Z)
        have h₃ : (δ K (K.objPreimage X) (K.objPreimage Y) ≫ ((a X).hom ⊗ₘ (a Y).hom) ⊗ₘ
            (a Z).hom) = δ K _ _ ▷ _ ≫ (((a X).hom ⊗ₘ (a Y).hom) ⊗ₘ (a Z).hom) := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
        have h₄ : ((a X).hom ⊗ₘ δ K (K.objPreimage Y) (K.objPreimage Z) ≫
            ((a Y).hom ⊗ₘ (a Z).hom)) = _ ◁ δ K _ _ ≫ ((a X).hom ⊗ₘ ((a Y).hom ⊗ₘ (a Z).hom)) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
        rw [h₃, h₄, Category.assoc, Category.assoc, associator_naturality, reassoc_of% h]
      left_unitality := fun X => by
        have h : _ ◁ T.map (a X).hom ≫ (u ≪≫ T.mapIso (εIso K).symm).hom ▷ T.obj X =
            u.hom ▷ _ ≫ (T.map (η K) ⊗ₘ T.map (a X).hom) := by
          rw [tensorHom_def', Iso.trans_hom, comp_whiskerRight, whisker_exchange_assoc]
          rfl
        rw [← cancel_epi (𝟙_ ℰ ◁ T.map (a X).hom), reassoc_of% h, reassoc_of% hm, ← T.map_comp,
          leftUnitor_naturality, ← hl]
        simp only [Category.assoc, ← T.map_comp]
        refine congrArg (_ ≫ _ ≫ T.map ·) ?_
        rw [tensorHom_def, Category.assoc, leftUnitor_naturality, left_unitality_hom_assoc]
      right_unitality := fun X => by
        have h : T.map (a X).hom ▷ _ ≫ T.obj X ◁ (u ≪≫ T.mapIso (εIso K).symm).hom =
            _ ◁ u.hom ≫ (T.map (a X).hom ⊗ₘ T.map (η K)) := by
          rw [tensorHom_def, Iso.trans_hom, MonoidalCategory.whiskerLeft_comp,
            ← whisker_exchange_assoc]
          rfl
        rw [← cancel_epi (T.map (a X).hom ▷ 𝟙_ ℰ), reassoc_of% h, reassoc_of% hm, ← T.map_comp,
          rightUnitor_naturality, ← hr]
        simp only [Category.assoc, ← T.map_comp]
        refine congrArg (_ ≫ _ ≫ T.map ·) ?_
        rw [tensorHom_def', Category.assoc, rightUnitor_naturality, right_unitality_hom_assoc] }
  let _ := c.toMonoidal
  refine ⟨c.toMonoidal, { unit := ?_, tensor := fun U V => ?_ }⟩
  · have h : ε (K ⋙ T) = (u.hom ≫ T.map (η K)) ≫ T.map (ε K) := rfl
    rw [h, Category.assoc, Category.assoc, ← T.map_comp_assoc, η_ε, T.map_id, Category.id_comp, hu]
  · have h : μ (K ⋙ T) U V = (m _ _).hom ≫ T.map (μ K U V) := rfl
    have h₁ := hm (𝟙 (K.obj U)) (𝟙 (K.obj V))
    rw [T.map_id, T.map_id, id_tensorHom_id, Category.id_comp, id_tensorHom_id,
      Category.comp_id] at h₁
    rw [h, h₁, Category.assoc, Category.assoc, ← T.map_comp_assoc, δ_μ, T.map_id, Category.id_comp,
      hbe]

end CategoryTheory.Functor
