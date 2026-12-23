import Canon.Lemmas.ModularExtension.ChargedTruncation.CutBraidHom
import Canon.Lemmas.ModularExtension.ChargedTruncation.CutPentagon

/-!
# The monoidal structure of the cut category

* `HigherFusion.Truncation.cutAssocHom_pentagon`, `HigherFusion.Truncation.cutAssocHom_triangle`:
  the pentagon and the triangle of the twisted associator between cut products.
* `HigherFusion.Truncation.cutMonoidal`: the cut category with the cut tensor product and the
  twisted associator is monoidal when `lam ^ 2 * τ = 1`.
-/

universe w v u

namespace HigherFusion

open CategoryTheory MonoidalCategory

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z) [IsIdempotentComplete Z]
  {R : Type w} [CommRing R] [Linear R Z] (lam : R)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The twisted associator between cut products is natural. -/
theorem cutAssocHom_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    (T.cutι _ ≫ ((T.cutι _ ≫ (g ⊗ₘ h) ≫ T.cutρ _) ⊗ₘ l) ≫ T.cutρ _) ≫
        T.cutAssocHom lam a' b' c' =
      T.cutAssocHom lam a b c ≫
        T.cutι _ ≫ (g ⊗ₘ (T.cutι _ ≫ (h ⊗ₘ l) ≫ T.cutρ _)) ≫ T.cutρ _ := by
  have e₁ : ((T.cutι _ ≫ (g ⊗ₘ h) ≫ T.cutρ _) ⊗ₘ l) ≫ T.cutι _ ▷ c' =
      T.cutι (a ⊗ b) ▷ c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [← T.cut_comp (g ⊗ₘ h)]
  have e₂ : a ◁ T.cutρ (b ⊗ c) ≫ (g ⊗ₘ (T.cutι _ ≫ (h ⊗ₘ l) ≫ T.cutρ _)) =
      (g ⊗ₘ (h ⊗ₘ l)) ≫ a' ◁ T.cutρ (b' ⊗ c') := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [reassoc_of% T.cut_comp (h ⊗ₘ l)]
  simp only [cutAssocHom, Category.assoc, cutρ_ι_assoc]
  rw [reassoc_of% T.cut_comp (T.cutι (a' ⊗ b') ▷ c'), reassoc_of% e₁,
    ← reassoc_of% T.cut_comp ((g ⊗ₘ h) ⊗ₘ l), ← reassoc_of% T.cut_comp (T.cutι (a ⊗ b) ▷ c),
    cutι_cut_assoc, reassoc_of% T.twistScalar_naturality lam g h l, associator_naturality_assoc,
    reassoc_of% T.cut_comp (g ⊗ₘ (T.cutι _ ≫ (h ⊗ₘ l) ≫ T.cutρ _)), T.cut_cutρ,
    reassoc_of% e₂]

omit [BraidedCategory Z] in
/-- The triangle between cut products. -/
theorem cutAssocHom_triangle [MonoidalLinear R Z] (a b : Z) (hb : T.inCut b) :
    T.cutAssocHom lam a (𝟙_ Z) b ≫ T.cutι _ ≫ a ◁ (T.cutι _ ≫ (λ_ b).hom) ≫ T.cutρ _ =
      T.cutι _ ≫ (T.cutι _ ≫ (ρ_ a).hom) ▷ b ≫ T.cutρ _ := by
  have e : T.cut.app (𝟙_ Z ⊗ b) ≫ (λ_ b).hom = (λ_ b).hom := by
    rw [T.cut_comp (λ_ b).hom, T.cut_eq_id hb]
    simp
  simp only [cutAssocHom, Category.assoc, cutρ_ι_assoc,
    T.twistScalar_inD lam (.inr (.inl T.d_unit)), Category.id_comp]
  rw [reassoc_of% T.cut_comp (a ◁ (T.cutι (𝟙_ Z ⊗ b) ≫ (λ_ b).hom)), T.cut_cutρ,
    ← whiskerLeft_comp_assoc, cutρ_ι_assoc, e]
  simp

variable {τ k : R} (hT : T.IsCoherent τ k) (hlam : lam * lam * τ = 1)
include hT hlam

/-- The twisted associator between cut products and its inverse. -/
theorem cutAssocHom_cutAssocInvHom {a b c : Z} (ha : T.inCut a) (hb : T.inCut b)
    (hc : T.inCut c) :
    T.cutAssocHom lam a b c ≫ T.cutAssocInvHom lam a b c = 𝟙 _ ∧
      T.cutAssocInvHom lam a b c ≫ T.cutAssocHom lam a b c = 𝟙 _ := by
  constructor
  · rw [cutAssocHom_eq, cutAssocInvHom]
    simp only [Category.assoc]
    rw [reassoc_of% T.cutRight_eq' a b c, Iso.hom_inv_id_assoc,
      reassoc_of% T.cutAssoc_cutRight lam a b c]
    have e : T.cutρ (a ⊗ b) ▷ c ≫ T.cutρ _ =
        T.cutLeft a b c ≫ T.cutρ (a ⊗ b) ▷ c ≫ T.cutρ _ := by
      rw [← cutLeft_eq]
      simp [← comp_whiskerRight_assoc]
    rw [e, reassoc_of% T.cutAssoc_cancel lam hT hlam ha hb hc, ← e]
    simp [← comp_whiskerRight_assoc]
  · rw [cutAssocHom_eq, cutAssocInvHom]
    simp only [Category.assoc]
    rw [reassoc_of% T.cutLeft_eq a b c, reassoc_of% T.cutLeft_cutAssoc lam a b c]
    have e : T.cutι _ ≫ a ◁ T.cutι (b ⊗ c) ≫ (α_ a b c).inv =
        T.cutι _ ≫ a ◁ T.cutι (b ⊗ c) ≫ (α_ a b c).inv ≫ T.cutRight a b c := by
      rw [← cutRight_eq]
      simp [← whiskerLeft_comp_assoc]
    rw [reassoc_of% e, reassoc_of% T.cutAssoc_cancel' lam hT hlam ha hb hc, ← reassoc_of% e]
    simp [← whiskerLeft_comp_assoc]

variable [MonoidalLinear R Z]

/-- The pentagon between cut products. -/
theorem cutAssocHom_pentagon {a b c d : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c)
    (hd : T.inCut d) :
    (T.cutι _ ≫ T.cutAssocHom lam a b c ▷ d ≫ T.cutρ _) ≫
        T.cutAssocHom lam a (T.cutObj (b ⊗ c)).obj d ≫
          T.cutι _ ≫ a ◁ T.cutAssocHom lam b c d ≫ T.cutρ _ =
      T.cutAssocHom lam (T.cutObj (a ⊗ b)).obj c d ≫
        T.cutAssocHom lam a b (T.cutObj (c ⊗ d)).obj := by
  have htot : ∀ u v w : Z, T.cut.app ((u ⊗ v) ⊗ w) ≫ T.cutAssoc lam u v w =
      T.cutAssoc lam u v w := fun u v w => by
    rw [← T.cut_commute]
    exact T.cutAssoc_cut_total lam u v w
  have hL : (T.cutι _ ≫ T.cutAssocHom lam a b c ▷ d ≫ T.cutρ _) ≫
      T.cutAssocHom lam a (T.cutObj (b ⊗ c)).obj d ≫
        T.cutι _ ≫ a ◁ T.cutAssocHom lam b c d ≫ T.cutρ _ =
      T.cutι _ ≫ T.cutι _ ▷ d ≫ (T.cutι (a ⊗ b) ▷ c) ▷ d ≫ T.pentRight lam a b c d ≫
        (α_ a b c).hom ▷ d ≫ (α_ a (b ⊗ c) d).hom ≫ a ◁ (α_ b c d).hom ≫
          a ◁ b ◁ T.cutρ (c ⊗ d) ≫ a ◁ T.cutρ _ ≫ T.cutρ _ := by
    -- the first associator, followed by the inclusion of the cut product
    have h₁ : T.cutAssocHom lam a b c ≫ T.cutι _ = T.cutι _ ≫ T.cutι (a ⊗ b) ▷ c ≫
        T.cutAssoc lam a b c ≫ (α_ a b c).hom ≫ a ◁ T.cutρ (b ⊗ c) := by
      rw [cutAssocHom_eq]
      simp only [Category.assoc, cutρ_ι]
      rw [← T.cut_comp (a ◁ T.cutρ (b ⊗ c)), ← reassoc_of% T.cut_comp (α_ a b c).hom,
        reassoc_of% T.cutAssoc_cut_total lam a b c]
    -- the last associator, preceded by the projection to the cut product
    have h₂ : T.cutρ (b ⊗ c) ▷ d ≫ T.cutρ _ ≫ T.cutAssocHom lam b c d =
        T.cutAssoc lam b c d ≫ (α_ b c d).hom ≫ b ◁ T.cutρ (c ⊗ d) ≫ T.cutρ _ := by
      rw [cutAssocHom_eq, reassoc_of% T.cutLeft_eq b c d, reassoc_of% T.cutLeft_cutAssoc lam b c d]
    have h₃ : T.cutι _ ≫ T.cutAssocHom lam a b c ▷ d ≫ T.cutρ _ ≫ T.cutι _ ≫ T.cutι _ ▷ d =
        T.cutι _ ≫ T.cutι _ ▷ d ≫ (T.cutι (a ⊗ b) ▷ c) ▷ d ≫ T.cutAssoc lam a b c ▷ d ≫
          (α_ a b c).hom ▷ d ≫ (a ◁ T.cutρ (b ⊗ c)) ▷ d := by
      rw [cutρ_ι_assoc, ← reassoc_of% T.cut_comp (T.cutAssocHom lam a b c ▷ d), cutι_cut_assoc,
        ← comp_whiskerRight, h₁]
      simp only [comp_whiskerRight]
    rw [T.cutAssocHom_eq lam a (T.cutObj (b ⊗ c)).obj d]
    simp only [Category.assoc]
    rw [reassoc_of% h₃, cutρ_ι_assoc, reassoc_of% T.cut_comp (a ◁ T.cutAssocHom lam b c d),
      T.cut_cutρ]
    have h₄ : (a ◁ T.cutρ (b ⊗ c)) ▷ d ≫ T.cutAssoc lam a (T.cutObj (b ⊗ c)).obj d =
        T.cutAssoc lam a (b ⊗ c) d ≫ (a ◁ T.cutρ (b ⊗ c)) ▷ d := by
      simpa using T.cutAssoc_naturality lam (𝟙 a) (T.cutρ (b ⊗ c)) (𝟙 d)
    rw [reassoc_of% h₄, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc, Category.assoc, h₂, pentRight]
    simp
  have hR : T.cutAssocHom lam (T.cutObj (a ⊗ b)).obj c d ≫
      T.cutAssocHom lam a b (T.cutObj (c ⊗ d)).obj =
      T.cutι _ ≫ T.cutι _ ▷ d ≫ (T.cutι (a ⊗ b) ▷ c) ▷ d ≫ T.pentLeft lam a b c d ≫
        (α_ (a ⊗ b) c d).hom ≫ (α_ a b (c ⊗ d)).hom ≫
          a ◁ b ◁ T.cutρ (c ⊗ d) ≫ a ◁ T.cutρ _ ≫ T.cutρ _ := by
    have h₁ : (T.cutι (a ⊗ b) ▷ c) ▷ d ≫ (T.cut.app (a ⊗ b) ▷ c) ▷ d =
        (T.cutι (a ⊗ b) ▷ c) ▷ d := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, cutι_cut]
    have h₂ : T.cutAssoc lam (T.cutObj (a ⊗ b)).obj c d ≫ (T.cutι (a ⊗ b) ▷ c) ▷ d =
        (T.cutι (a ⊗ b) ▷ c) ▷ d ≫ T.cutAssoc lam (a ⊗ b) c d := by
      simpa using (T.cutAssoc_naturality lam (T.cutι (a ⊗ b)) (𝟙 c) (𝟙 d)).symm
    have h₃ : (a ⊗ b) ◁ T.cutρ (c ⊗ d) ≫ T.cutAssoc lam a b (T.cutObj (c ⊗ d)).obj =
        T.cutAssoc lam a b (c ⊗ d) ≫ (a ⊗ b) ◁ T.cutρ (c ⊗ d) := by
      simpa using T.cutAssoc_naturality lam (𝟙 a) (𝟙 b) (T.cutρ (c ⊗ d))
    rw [cutAssocHom_eq, cutAssocHom_eq, pentLeft]
    simp only [Category.assoc, cutρ_ι_assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% T.cut_comp (T.cutι (a ⊗ b) ▷ (T.cutObj (c ⊗ d)).obj),
      reassoc_of% htot a b (T.cutObj (c ⊗ d)).obj, whisker_exchange_assoc, reassoc_of% h₃,
      ← associator_naturality_left_assoc, reassoc_of% h₂, reassoc_of% h₁]
    simp
  rw [hL, hR, T.cutAssoc_pentagon lam hT hlam ha hb hc hd, pentagon_assoc]

/-- The monoidal structure of the cut category. -/
noncomputable abbrev cutMonoidal : MonoidalCategory T.Cut :=
  letI : MonoidalCategoryStruct T.Cut :=
  { tensorObj := T.cutTensor
    whiskerLeft := fun a _ _ g => InducedCategory.homMk (T.cutι _ ≫ a.obj ◁ g.hom ≫ T.cutρ _)
    whiskerRight := fun g b => InducedCategory.homMk (T.cutι _ ≫ g.hom ▷ b.obj ≫ T.cutρ _)
    tensorHom := T.cutTensorHom
    tensorUnit := T.cutUnit
    associator := fun a b c =>
      ⟨InducedCategory.homMk (T.cutAssocHom lam a.obj b.obj c.obj),
        InducedCategory.homMk (T.cutAssocInvHom lam a.obj b.obj c.obj),
        InducedCategory.hom_ext
          (T.cutAssocHom_cutAssocInvHom lam hT hlam a.property b.property c.property).1,
        InducedCategory.hom_ext
          (T.cutAssocHom_cutAssocInvHom lam hT hlam a.property b.property c.property).2⟩
    leftUnitor := fun a =>
      ⟨InducedCategory.homMk (T.cutι _ ≫ (λ_ a.obj).hom),
        InducedCategory.homMk ((λ_ a.obj).inv ≫ T.cutρ _),
        InducedCategory.hom_ext (show (T.cutι _ ≫ (λ_ a.obj).hom) ≫ (λ_ a.obj).inv ≫ T.cutρ _ =
          𝟙 _ by simp),
        InducedCategory.hom_ext (show ((λ_ a.obj).inv ≫ T.cutρ _) ≫ T.cutι _ ≫ (λ_ a.obj).hom =
          𝟙 _ by
            simp only [Category.assoc, cutρ_ι_assoc]
            rw [T.cut_comp (λ_ a.obj).hom, T.cut_eq_id a.property]
            simp)⟩
    rightUnitor := fun a =>
      ⟨InducedCategory.homMk (T.cutι _ ≫ (ρ_ a.obj).hom),
        InducedCategory.homMk ((ρ_ a.obj).inv ≫ T.cutρ _),
        InducedCategory.hom_ext (show (T.cutι _ ≫ (ρ_ a.obj).hom) ≫ (ρ_ a.obj).inv ≫ T.cutρ _ =
          𝟙 _ by simp),
        InducedCategory.hom_ext (show ((ρ_ a.obj).inv ≫ T.cutρ _) ≫ T.cutι _ ≫ (ρ_ a.obj).hom =
          𝟙 _ by
            simp only [Category.assoc, cutρ_ι_assoc]
            rw [T.cut_comp (ρ_ a.obj).hom, T.cut_eq_id a.property]
            simp)⟩ }
  MonoidalCategory.ofTensorHom (C := T.Cut)
    (id_tensorHom_id := T.cutTensorHom_id)
    (tensorHom_comp_tensorHom := fun g h g' h' => (T.cutTensorHom_comp g g' h h').symm)
    (id_tensorHom := fun a _ _ g => InducedCategory.hom_ext
      (congrArg (fun m => T.cutι _ ≫ m ≫ T.cutρ _) (id_tensorHom a.obj g.hom)))
    (tensorHom_id := fun g b => InducedCategory.hom_ext
      (congrArg (fun m => T.cutι _ ≫ m ≫ T.cutρ _) (tensorHom_id g.hom b.obj)))
    (associator_naturality := fun g h l => InducedCategory.hom_ext
      (T.cutAssocHom_naturality lam g.hom h.hom l.hom))
    (leftUnitor_naturality := fun {a b} g => InducedCategory.hom_ext
      (show (T.cutι _ ≫ (𝟙 (𝟙_ Z) ⊗ₘ g.hom) ≫ T.cutρ _) ≫ T.cutι _ ≫ (λ_ b.obj).hom =
          (T.cutι _ ≫ (λ_ a.obj).hom) ≫ g.hom by
        simp only [Category.assoc, cutρ_ι_assoc]
        rw [← reassoc_of% T.cut_comp (𝟙 (𝟙_ Z) ⊗ₘ g.hom)]
        simp))
    (rightUnitor_naturality := fun {a b} g => InducedCategory.hom_ext
      (show (T.cutι _ ≫ (g.hom ⊗ₘ 𝟙 (𝟙_ Z)) ≫ T.cutρ _) ≫ T.cutι _ ≫ (ρ_ b.obj).hom =
          (T.cutι _ ≫ (ρ_ a.obj).hom) ≫ g.hom by
        simp only [Category.assoc, cutρ_ι_assoc]
        rw [← reassoc_of% T.cut_comp (g.hom ⊗ₘ 𝟙 (𝟙_ Z))]
        simp))
    (pentagon := fun a b c d => InducedCategory.hom_ext
      (show (T.cutι _ ≫ (T.cutAssocHom lam a.obj b.obj c.obj ⊗ₘ 𝟙 d.obj) ≫ T.cutρ _) ≫
          T.cutAssocHom lam a.obj (T.cutObj (b.obj ⊗ c.obj)).obj d.obj ≫
            T.cutι _ ≫ (𝟙 a.obj ⊗ₘ T.cutAssocHom lam b.obj c.obj d.obj) ≫ T.cutρ _ = _ by
        rw [tensorHom_id, id_tensorHom]
        exact T.cutAssocHom_pentagon lam hT hlam a.property b.property c.property d.property))
    (triangle := fun a b => InducedCategory.hom_ext
      (show T.cutAssocHom lam a.obj (𝟙_ Z) b.obj ≫
          T.cutι _ ≫ (𝟙 a.obj ⊗ₘ (T.cutι _ ≫ (λ_ b.obj).hom)) ≫ T.cutρ _ =
        T.cutι _ ≫ ((T.cutι _ ≫ (ρ_ a.obj).hom) ⊗ₘ 𝟙 b.obj) ≫ T.cutρ _ by
        rw [tensorHom_id, id_tensorHom]
        exact T.cutAssocHom_triangle lam a.obj b.obj b.property))

end Truncation

end HigherFusion
