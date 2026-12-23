import Canon.Lemmas.ModularExtension.ChargedTruncation.ScalarLemma

/-!
# Charged truncations are coherent

The families of endomorphisms of products of three objects of `X` made of the two projectors and
the crossings slide, so those absorbed by `p₁₂` are multiples of it.  This gives the relations
between the projectors and the crossings, up to two scalars; these are non-zero when
`p₁₂ p₂₃ p₁₂` is.

* `HigherFusion.Truncation.cross₁₂_naturality`, `HigherFusion.Truncation.cross₂₃_naturality`: the
  crossings are natural.
* `HigherFusion.Truncation.slides_p₁₂`, `HigherFusion.Truncation.slides_p₂₃`,
  `HigherFusion.Truncation.Slides.comp`, `HigherFusion.Truncation.Slides.conj`: sliding families.
* `HigherFusion.Truncation.IsCharged.exists_isCoherent`: coherence.
-/

universe v u

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The projector to `D` commutes with the action of `D`. -/
theorem d_app_tensor_of_inD {e : Z} (he : T.inD e) (v : Z) :
    T.d.app (e ⊗ v) = e ◁ T.d.app v := by
  have h := T.whiskerRight_d_comp_d e v
  unfold inD at he
  rw [he] at h
  simpa using h

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The first projector commutes with morphisms of objects of `X`. -/
theorem p₁₂_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c')
    (ha : T.inX a) (ha' : T.inX a') (hb : T.inX b) (hb' : T.inX b') (hc : T.inX c)
    (hc' : T.inX c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.p₁₂ a' b' c' = T.p₁₂ a b c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
  rw [T.p₁₂_eq ha hb hc, T.p₁₂_eq ha' hb' hc', ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, app_comp]
  simp

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The second projector commutes with morphisms of objects of `X`. -/
theorem p₂₃_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c')
    (ha : T.inX a) (ha' : T.inX a') (hb : T.inX b) (hb' : T.inX b') (hc : T.inX c)
    (hc' : T.inX c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.p₂₃ a' b' c' = T.p₂₃ a b c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
  rw [T.p₂₃_eq ha hb hc, T.p₂₃_eq ha' hb' hc', associator_naturality_assoc, ← id_tensorHom,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, app_comp, Category.comp_id]
  simp only [Category.assoc]
  rw [← associator_inv_naturality, tensorHom_comp_tensorHom_assoc, Category.id_comp]

omit [Preadditive Z] [MonoidalPreadditive Z] in
/-- The first crossing is natural. -/
theorem cross₁₂_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ cross₁₂ a' b' c' = cross₁₂ a b c ≫ ((h ⊗ₘ g) ⊗ₘ l) := by
  rw [cross₁₂, cross₁₂, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, BraidedCategory.braiding_naturality]
  simp

omit [Preadditive Z] [MonoidalPreadditive Z] in
/-- The second crossing is natural. -/
theorem cross₂₃_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ cross₂₃ a' b' c' = cross₂₃ a b c ≫ ((g ⊗ₘ l) ⊗ₘ h) := by
  rw [cross₂₃, cross₂₃, associator_naturality_assoc, ← id_tensorHom, ← id_tensorHom]
  simp only [Category.assoc]
  rw [← associator_inv_naturality, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality]
  simp

omit [MonoidalPreadditive Z] in
/-- The first projector slides. -/
theorem slides_p₁₂ : T.Slides T.p₁₂ where
  naturality g h l ha ha' hb hb' hc hc' := T.p₁₂_naturality g h l ha ha' hb hb' hc hc'
  slide_left e a b c he ha hb hc := by
    rw [T.p₁₂_eq ha hb hc, T.p₁₂_eq (T.inX_tensor_left he ha) hb hc, Category.assoc,
      ← associator_naturality_middle, ← T.d_app_tensor_of_inD he, ← comp_whiskerRight_assoc,
      app_comp, comp_whiskerRight_assoc]
    rfl
  slide_middle e a b c he ha hb hc := by
    rw [T.p₁₂_eq (T.inX_tensor_right he ha) hb hc, T.p₁₂_eq ha (T.inX_tensor_left he hb) hc,
      ← comp_whiskerRight, app_comp, comp_whiskerRight]
  slide_right e a b c he ha hb hc := by
    rw [T.p₁₂_eq ha hb (T.inX_tensor_left he hc), T.p₁₂_eq ha hb hc]
    simp only [Category.assoc]
    rw [← associator_naturality_left, ← comp_whiskerRight_assoc,
      ← BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc]

omit [MonoidalPreadditive Z] in
/-- The second projector slides. -/
theorem slides_p₂₃ : T.Slides T.p₂₃ where
  naturality g h l ha ha' hb hb' hc hc' := T.p₂₃_naturality g h l ha ha' hb hb' hc hc'
  slide_left e a b c he ha hb hc := by
    rw [T.p₂₃_eq ha hb hc, T.p₂₃_eq (T.inX_tensor_left he ha) hb hc]
    monoidal
  slide_middle e a b c he ha hb hc := by
    have h : T.d.app ((e ⊗ b) ⊗ c) =
        (α_ e b c).hom ≫ e ◁ T.d.app (b ⊗ c) ≫ (α_ e b c).inv := by
      rw [← T.d_app_tensor_of_inD he, reassoc_of% (app_comp T.d (α_ e b c).hom)]
      simp
    rw [T.p₂₃_eq ha (T.inX_tensor_left he hb) hc, T.p₂₃_eq (T.inX_tensor_right he ha) hb hc, h]
    monoidal
  slide_right e a b c he ha hb hc := by
    rw [T.p₂₃_eq ha hb (T.inX_tensor_left he hc), T.p₂₃_eq ha hb hc]
    let m : e ⊗ (b ⊗ c) ⟶ b ⊗ (e ⊗ c) :=
      (α_ e b c).inv ≫ (β_ e b).hom ▷ c ≫ (α_ b e c).hom
    calc _ = (((α_ e a b).inv ▷ c ≫ (α_ (e ⊗ a) b c).hom) ≫ (β_ e a).hom ▷ (b ⊗ c)) ≫
          (α_ a e (b ⊗ c)).hom ≫ a ◁ (m ≫ T.d.app (b ⊗ (e ⊗ c))) ≫
            (α_ a b (e ⊗ c)).inv := by
          simp only [m, BraidedCategory.braiding_tensor_right_hom]
          monoidal
      _ = ((α_ e a b).inv ▷ c ≫ (α_ (e ⊗ a) b c).hom) ≫
          ((β_ e a).hom ▷ (b ⊗ c) ≫ (a ⊗ e) ◁ T.d.app (b ⊗ c)) ≫
            (α_ a e (b ⊗ c)).hom ≫ a ◁ m ≫ (α_ a b (e ⊗ c)).inv := by
          rw [app_comp, T.d_app_tensor_of_inD he]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [m, BraidedCategory.braiding_tensor_right_hom]
          monoidal

variable {T}

omit [MonoidalPreadditive Z] in
/-- Composites of sliding families slide. -/
theorem Slides.comp {K L : ∀ a b c : Z, (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c} (hK : T.Slides K)
    (hL : T.Slides L) : T.Slides fun a b c => K a b c ≫ L a b c where
  naturality g h l ha ha' hb hb' hc hc' := by
    rw [reassoc_of% (hK.naturality g h l ha ha' hb hb' hc hc'),
      hL.naturality g h l ha ha' hb hb' hc hc', Category.assoc]
  slide_left e a b c he ha hb hc := by
    have h₁ := hK.slide_left e a b c he ha hb hc
    have h₂ := hL.slide_left e a b c he ha hb hc
    simp only [Category.assoc] at h₁ h₂ ⊢
    rw [whiskerLeft_comp, reassoc_of% h₁, h₂]
  slide_middle e a b c he ha hb hc := by
    rw [reassoc_of% (hK.slide_middle e a b c he ha hb hc), hL.slide_middle e a b c he ha hb hc,
      Category.assoc]
  slide_right e a b c he ha hb hc := by
    have h₁ := hK.slide_right e a b c he ha hb hc
    have h₂ := hL.slide_right e a b c he ha hb hc
    simp only [Category.assoc] at h₁ h₂ ⊢
    rw [reassoc_of% h₁, h₂]
    simp

omit [MonoidalPreadditive Z] in
/-- The conjugate of a sliding family by the crossing of the first two objects slides. -/
theorem Slides.conj {K : ∀ a b c : Z, (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c} (hK : T.Slides K) :
    T.Slides fun a b c => cross₁₂ a b c ≫ K b a c ≫ (β_ a b).inv ▷ c where
  naturality {a a' b b' c c'} g h l ha ha' hb hb' hc hc' := by
    have h₂ : ((h ⊗ₘ g) ⊗ₘ l) ≫ (β_ a' b').inv ▷ c' =
        (β_ a b).inv ▷ c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        BraidedCategory.braiding_inv_naturality]
      simp
    rw [reassoc_of% (cross₁₂_naturality g h l),
      reassoc_of% (hK.naturality h g l hb hb' ha ha' hc hc'), h₂]
    simp
  slide_left e a b c he ha hb hc := by
    let Φ : (b ⊗ (e ⊗ a)) ⊗ c ⟶ e ⊗ ((b ⊗ a) ⊗ c) :=
      (α_ b e a).inv ▷ c ≫ ((β_ e b).inv ▷ a) ▷ c ≫ (α_ e b a).hom ▷ c ≫ (α_ e (b ⊗ a) c).hom
    have hΦ : K b (e ⊗ a) c ≫ Φ = Φ ≫ e ◁ K b a c := by
      have h₁ := hK.slide_middle e b a c he hb ha hc
      have h₂ := hK.naturality (β_ e b).inv (𝟙 a) (𝟙 c) (T.inX_tensor_right he hb)
        (T.inX_tensor_left he hb) ha ha hc hc
      have h₃ := hK.slide_left e b a c he hb ha hc
      simp only [tensorHom_id] at h₂
      simp only [Category.assoc] at h₃
      have h₁' : K b (e ⊗ a) c ≫ (α_ b e a).inv ▷ c =
          (α_ b e a).inv ▷ c ≫ K (b ⊗ e) a c := by
        rw [← cancel_epi ((α_ b e a).hom ▷ c), reassoc_of% h₁]
        simp
      simp only [Φ, Category.assoc]
      rw [reassoc_of% h₁', ← reassoc_of% h₂, h₃]
    have hΨ : cross₁₂ (e ⊗ a) b c ≫ Φ =
        (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom ≫ e ◁ cross₁₂ a b c := by
      have h : (β_ (e ⊗ a) b).hom ≫ (α_ b e a).inv ≫ (β_ e b).inv ▷ a ≫ (α_ e b a).hom =
          (α_ e a b).hom ≫ e ◁ (β_ a b).hom := by
        simp [BraidedCategory.braiding_tensor_left_hom]
      simp only [Φ, cross₁₂]
      rw [← associator_naturality_middle, ← comp_whiskerRight_assoc _ _ c,
        ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      simp only [Category.assoc]
      rw [h]
    have hinv : (β_ (e ⊗ a) b).inv ▷ c ≫ (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom =
        Φ ≫ e ◁ ((β_ a b).inv ▷ c) := by
      rw [← cancel_epi ((β_ (e ⊗ a) b).hom ▷ c), ← cross₁₂, reassoc_of% hΨ]
      simp [cross₁₂]
    simp only [Category.assoc]
    rw [hinv, reassoc_of% hΦ, reassoc_of% hΨ]
    simp
  slide_middle e a b c he ha hb hc := by
    let Φ : (b ⊗ (a ⊗ e)) ⊗ c ⟶ ((e ⊗ b) ⊗ a) ⊗ c :=
      (b ◁ (β_ a e).hom) ▷ c ≫ (α_ b e a).inv ▷ c ≫ ((β_ e b).inv ▷ a) ▷ c
    have hΦ : K b (a ⊗ e) c ≫ Φ = Φ ≫ K (e ⊗ b) a c := by
      have h₁ := hK.naturality (𝟙 b) (β_ a e).hom (𝟙 c) hb hb (T.inX_tensor_right he ha)
        (T.inX_tensor_left he ha) hc hc
      have h₂ := hK.slide_middle e b a c he hb ha hc
      have h₃ := hK.naturality (β_ e b).inv (𝟙 a) (𝟙 c) (T.inX_tensor_right he hb)
        (T.inX_tensor_left he hb) ha ha hc hc
      simp only [tensorHom_id, id_tensorHom] at h₁ h₃
      have h₂' : K b (e ⊗ a) c ≫ (α_ b e a).inv ▷ c =
          (α_ b e a).inv ▷ c ≫ K (b ⊗ e) a c := by
        rw [← cancel_epi ((α_ b e a).hom ▷ c), reassoc_of% h₂]
        simp
      simp only [Φ, Category.assoc]
      rw [← reassoc_of% h₁, reassoc_of% h₂', h₃]
    have hΨ : cross₁₂ (a ⊗ e) b c ≫ Φ = (α_ a e b).hom ▷ c ≫ cross₁₂ a (e ⊗ b) c := by
      have h : (β_ (a ⊗ e) b).hom ≫ b ◁ (β_ a e).hom ≫ (α_ b e a).inv ≫ (β_ e b).inv ▷ a =
          (α_ a e b).hom ≫ (β_ a (e ⊗ b)).hom := by
        rw [← BraidedCategory.braiding_naturality_left_assoc,
          BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
        simp
      simp only [Φ, cross₁₂]
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, h]
    have hinv : (β_ (a ⊗ e) b).inv ▷ c ≫ (α_ a e b).hom ▷ c =
        Φ ≫ (β_ a (e ⊗ b)).inv ▷ c := by
      rw [← cancel_epi ((β_ (a ⊗ e) b).hom ▷ c), ← cross₁₂, reassoc_of% hΨ]
      simp [cross₁₂]
    simp only [Category.assoc]
    rw [hinv, reassoc_of% hΦ, reassoc_of% hΨ]
  slide_right e a b c he ha hb hc := by
    have h := hK.slide_right e b a c he hb ha hc
    simp only [Category.assoc] at h ⊢
    have hn : ∀ {u v : Z} (g : u ⟶ v),
        (β_ e u).hom ▷ c ≫ (α_ u e c).hom ≫ g ▷ (e ⊗ c) =
          (α_ e u c).hom ≫ e ◁ (g ▷ c) ≫ (α_ e v c).inv ≫ (β_ e v).hom ▷ c ≫
            (α_ v e c).hom := fun {u v} g => by
      rw [← associator_naturality_left, ← comp_whiskerRight_assoc,
        ← BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
        associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc]
    rw [cross₁₂, cross₁₂, reassoc_of% hn (β_ a b).hom, reassoc_of% h, hn (β_ a b).inv]
    simp

variable (T)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The first projector is idempotent. -/
theorem p₁₂_comp_p₁₂ {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.p₁₂ a b c ≫ T.p₁₂ a b c = T.p₁₂ a b c := by
  rw [T.p₁₂_eq ha hb hc, ← comp_whiskerRight, T.d_comp_d]

omit [MonoidalPreadditive Z] in
/-- The first projector commutes with the first crossing. -/
theorem p₁₂_cross₁₂ {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.p₁₂ a b c ≫ cross₁₂ a b c = cross₁₂ a b c ≫ T.p₁₂ b a c := by
  rw [T.p₁₂_eq ha hb hc, T.p₁₂_eq hb ha hc, cross₁₂, ← comp_whiskerRight, ← comp_whiskerRight,
    app_comp]

omit [MonoidalPreadditive Z] in
/-- The second projector commutes with the second crossing. -/
theorem p₂₃_cross₂₃ {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.p₂₃ a b c ≫ cross₂₃ a b c = cross₂₃ a b c ≫ T.p₂₃ a c b := by
  rw [T.p₂₃_eq ha hb hc, T.p₂₃_eq ha hc hb, cross₂₃]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, app_comp]

omit [Preadditive Z] [MonoidalPreadditive Z] in
/-- The two crossings that move the first object to the end. -/
theorem cross₁₂_cross₂₃ (a b c : Z) :
    cross₁₂ a b c ≫ cross₂₃ b a c = (α_ a b c).hom ≫ (β_ a (b ⊗ c)).hom := by
  simp [cross₁₂, cross₂₃, BraidedCategory.braiding_tensor_right_hom]

omit [Preadditive Z] [MonoidalPreadditive Z] in
/-- The two crossings that move the last object to the front. -/
theorem cross₂₃_cross₁₂ (a b c : Z) :
    cross₂₃ a b c ≫ cross₁₂ a c b = (β_ (a ⊗ b) c).hom ≫ (α_ c a b).inv := by
  simp [cross₁₂, cross₂₃, BraidedCategory.braiding_tensor_left_hom]

omit [MonoidalPreadditive Z] in
/-- Moving the first object to the end carries `p₂₃` to `p₁₂`. -/
theorem p₂₃_cross₁₂_cross₂₃ {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.p₂₃ a b c ≫ cross₁₂ a b c ≫ cross₂₃ b a c =
      cross₁₂ a b c ≫ cross₂₃ b a c ≫ T.p₁₂ b c a := by
  rw [reassoc_of% (cross₁₂_cross₂₃ a b c), cross₁₂_cross₂₃, T.p₂₃_eq ha hb hc,
    T.p₁₂_eq hb hc ha]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg ((α_ a b c).hom ≫ ·)
    (BraidedCategory.braiding_naturality_right a (T.d.app (b ⊗ c)))

omit [MonoidalPreadditive Z] in
/-- Moving the last object to the front carries `p₁₂` to `p₂₃`. -/
theorem p₁₂_cross₂₃_cross₁₂ {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.p₁₂ a b c ≫ cross₂₃ a b c ≫ cross₁₂ a c b =
      cross₂₃ a b c ≫ cross₁₂ a c b ≫ T.p₂₃ c a b := by
  rw [reassoc_of% (cross₂₃_cross₁₂ a b c), cross₂₃_cross₁₂, T.p₁₂_eq ha hb hc,
    T.p₂₃_eq hc ha hb]
  simp only [Iso.inv_hom_id_assoc]
  exact BraidedCategory.braiding_naturality_left_assoc (T.d.app (a ⊗ b)) c _

omit [MonoidalPreadditive Z] in
/-- The conjugate of `p₂₃` by the first crossing is one of `p₁₂` by the second. -/
theorem cross₂₃_conj {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    cross₂₃ a c b ≫ cross₁₂ a b c ≫ T.p₂₃ b a c ≫ (β_ a b).inv ▷ c =
      T.p₁₂ a c b ≫ cross₂₃ a c b := by
  rw [← reassoc_of% (T.p₁₂_cross₂₃_cross₁₂ ha hc hb)]
  simp [cross₁₂]

section Charged

variable [Linear ℂ Z] [IsFusion ℂ Z] [MonoidalLinear ℂ Z] [RightRigidCategory Z] {T} {f : Z}

/-- The two scalars and the relations on objects of `X`. -/
theorem IsCharged.exists_relations (hT : T.IsCharged f)
    (hne : ∃ a b c, T.inX a ∧ T.inX b ∧ T.inX c ∧
      T.p₁₂ a b c ≫ T.p₂₃ a b c ≫ T.p₁₂ a b c ≠ 0) :
    ∃ τ k : ℂ, τ ≠ 0 ∧ k ≠ 0 ∧ ∀ a b c, T.inX a → T.inX b → T.inX c →
      T.p₁₂ a b c ≫ T.p₂₃ a b c ≫ T.p₁₂ a b c = τ • T.p₁₂ a b c ∧
      T.p₂₃ a b c ≫ T.p₁₂ a b c ≫ T.p₂₃ a b c = τ • T.p₂₃ a b c ∧
      T.p₁₂ a b c ≫ T.p₂₃ a b c ≫ cross₁₂ a b c ≫ T.p₂₃ b a c =
        k • (cross₁₂ a b c ≫ T.p₁₂ b a c ≫ T.p₂₃ b a c) ∧
      T.p₂₃ a b c ≫ T.p₁₂ a b c ≫ cross₂₃ a b c ≫ T.p₁₂ a c b =
        k • (cross₂₃ a b c ≫ T.p₂₃ a c b ≫ T.p₁₂ a c b) := by
  let _ := IsLocallyFinite.toAbelian ℂ Z
  let R : ∀ a b c : Z, (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c :=
    fun a b c => cross₁₂ a b c ≫ T.p₂₃ b a c ≫ (β_ a b).inv ▷ c
  have hR : T.Slides R := T.slides_p₂₃.conj
  obtain ⟨τ, hτ⟩ := hT.exists_eq_smul_p₁₂
    (T.slides_p₁₂.comp (T.slides_p₂₃.comp T.slides_p₁₂))
    (fun a b c ha hb hc => by simp only [← Category.assoc, T.p₁₂_comp_p₁₂ ha hb hc])
    (fun a b c ha hb hc => by simp only [Category.assoc, T.p₁₂_comp_p₁₂ ha hb hc])
  obtain ⟨t, ht⟩ := hT.exists_eq_smul_p₁₂ (T.slides_p₁₂.comp (hR.comp T.slides_p₁₂))
    (fun a b c ha hb hc => by simp only [← Category.assoc, T.p₁₂_comp_p₁₂ ha hb hc])
    (fun a b c ha hb hc => by simp only [Category.assoc, T.p₁₂_comp_p₁₂ ha hb hc])
  obtain ⟨s, hs⟩ := hT.exists_eq_smul_p₁₂
    (T.slides_p₁₂.comp (T.slides_p₂₃.comp (hR.comp T.slides_p₁₂)))
    (fun a b c ha hb hc => by simp only [← Category.assoc, T.p₁₂_comp_p₁₂ ha hb hc])
    (fun a b c ha hb hc => by simp only [Category.assoc, T.p₁₂_comp_p₁₂ ha hb hc])
  have hτ₀ : τ ≠ 0 := by
    obtain ⟨a, b, c, ha, hb, hc, h⟩ := hne
    intro h0
    exact h (by simpa [h0] using hτ a b c ha hb hc)
  -- the mirror relation, with the same scalar
  have hQ (a b c : Z) (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
      T.p₂₃ a b c ≫ T.p₁₂ a b c ≫ T.p₂₃ a b c = t • T.p₂₃ a b c := by
    have : Mono (cross₁₂ a b c ≫ cross₂₃ b a c) := by unfold cross₁₂ cross₂₃; infer_instance
    have hswap : T.p₁₂ a b c ≫ cross₁₂ a b c ≫ cross₂₃ b a c =
        cross₁₂ a b c ≫ cross₂₃ b a c ≫ R b c a := by
      rw [reassoc_of% (T.p₁₂_cross₁₂ ha hb hc)]
      congr 1
      exact (T.cross₂₃_conj hb hc ha).symm
    rw [← cancel_mono (cross₁₂ a b c ≫ cross₂₃ b a c)]
    simp only [Category.assoc, Linear.smul_comp]
    rw [T.p₂₃_cross₁₂_cross₂₃ ha hb hc, reassoc_of% hswap,
      reassoc_of% (T.p₂₃_cross₁₂_cross₂₃ ha hb hc), ht b c a hb hc ha, Linear.comp_smul,
      Linear.comp_smul]
  have htτ : t = τ := by
    obtain ⟨a, b, c, ha, hb, hc, h⟩ := hne
    by_contra hne'
    have h₁ := congrArg (· ≫ T.p₂₃ a b c) (hτ a b c ha hb hc)
    simp only [Category.assoc, hQ a b c ha hb hc, Linear.comp_smul, Linear.smul_comp] at h₁
    rw [← sub_eq_zero, ← sub_smul] at h₁
    have h₂ := (smul_eq_zero.1 h₁).resolve_left (sub_ne_zero.2 hne')
    exact h (by rw [← Category.assoc, h₂, zero_comp])
  subst htτ
  -- the first crossing
  have hfirst (a b c : Z) (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
      T.p₁₂ a b c ≫ T.p₂₃ a b c ≫ cross₁₂ a b c ≫ T.p₂₃ b a c =
        (s / t) • (cross₁₂ a b c ≫ T.p₁₂ b a c ≫ T.p₂₃ b a c) := by
    have h := congrArg (· ≫ cross₁₂ a b c ≫ T.p₂₃ b a c) (hs a b c ha hb hc)
    simp only [R, Category.assoc, Linear.smul_comp] at h
    rw [reassoc_of% (T.p₁₂_cross₁₂ ha hb hc)] at h
    simp only [cross₁₂, inv_hom_whiskerRight_assoc] at h
    rw [← cross₁₂, hQ b a c hb ha hc] at h
    simp only [Linear.comp_smul] at h
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hτ₀, one_smul]
  -- hence relations without crossings
  have hPQR (a b c : Z) (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
      T.p₁₂ a b c ≫ T.p₂₃ a b c ≫ R a b c = (s / t) • (T.p₁₂ a b c ≫ R a b c) := by
    simp only [R]
    rw [reassoc_of% (hfirst a b c ha hb hc), Linear.smul_comp, Category.assoc, Category.assoc,
      ← reassoc_of% (T.p₁₂_cross₁₂ ha hb hc)]
  have hQRP (a b c : Z) (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
      T.p₂₃ a b c ≫ R a b c ≫ T.p₁₂ a b c =
        (s / t) • (T.p₂₃ a b c ≫ T.p₁₂ a b c) := by
    have h := congrArg (fun m => T.p₂₃ a b c ≫ m ≫ T.p₁₂ a b c) (hPQR a b c ha hb hc)
    simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul] at h
    rw [reassoc_of% (hQ a b c ha hb hc)] at h
    simp only [ht a b c ha hb hc, Linear.smul_comp, Linear.comp_smul] at h
    rw [smul_comm] at h
    exact smul_right_injective _ hτ₀ h
  have hsecond (a b c : Z) (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
      T.p₂₃ a b c ≫ T.p₁₂ a b c ≫ cross₂₃ a b c ≫ T.p₁₂ a c b =
        (s / t) • (cross₂₃ a b c ≫ T.p₂₃ a c b ≫ T.p₁₂ a c b) := by
    rw [← reassoc_of% (T.cross₂₃_conj ha hc hb), reassoc_of% (T.p₂₃_cross₂₃ ha hb hc),
      ← Linear.comp_smul, ← hQRP a c b ha hc hb]
    simp [R]
  refine ⟨t, s / t, hτ₀, fun hk => ?_, fun a b c ha hb hc =>
    ⟨hτ a b c ha hb hc, hQ a b c ha hb hc, hfirst a b c ha hb hc, hsecond a b c ha hb hc⟩⟩
  -- non-vanishing of the second scalar, at a simple object and two copies of its dual
  have hzero (u v w : Z) (hu : T.inX u) (hv : T.inX v) (hw : T.inX w) :
      T.p₁₂ u v w ≫ cross₂₃ u v w ≫ T.p₁₂ u w v = 0 := by
    have h := congrArg (T.p₁₂ u v w ≫ ·) (hsecond u v w hu hv hw)
    simp only [hk, zero_smul, comp_zero, reassoc_of% (hτ u v w hu hv hw), Linear.smul_comp] at h
    exact (smul_eq_zero.1 h).resolve_left hτ₀
  obtain ⟨a, _, ha⟩ := hT.exists_simple
  let c : Z := (aᘁ : Z)
  have hc : T.inX c := hT.inX_dual a ha
  have hη : η_ a c ▷ c ≫ T.p₁₂ a c c = η_ a c ▷ c := by
    rw [T.p₁₂_eq ha hc hc, ← comp_whiskerRight, app_comp, T.d_unit]
    simp
  have hε : T.p₁₂ c a c ≫ ε_ a c ▷ c = ε_ a c ▷ c := by
    rw [T.p₁₂_eq hc ha hc, ← comp_whiskerRight, ← app_comp, T.d_unit]
    simp
  have h := congrArg (fun m => η_ a c ▷ c ≫ m ≫ cross₁₂ a c c ≫ ε_ a c ▷ c)
    (hzero a c c ha hc hc)
  simp only [Category.assoc, zero_comp, comp_zero] at h
  rw [reassoc_of% hη, reassoc_of% (T.p₁₂_cross₁₂ ha hc hc), hε,
    reassoc_of% (cross₂₃_cross₁₂ a c c), BraidedCategory.braiding_naturality_left_assoc,
    ExactPairing.coevaluation_evaluation] at h
  have h₀ : 𝟙 c = 0 := by
    rw [← cancel_mono (λ_ c).inv, ← cancel_epi (ρ_ c).hom, ← cancel_epi (β_ (𝟙_ Z) c).hom]
    simpa using h
  apply id_nonzero a
  rw [← cancel_mono (ρ_ a).inv, ← cancel_epi (λ_ a).hom, Category.id_comp,
    ← ExactPairing.evaluation_coevaluation a c, ← Category.comp_id (η_ a c), ← whiskerLeft_id,
    h₀]
  simp

omit [MonoidalPreadditive Z] [BraidedCategory Z] [Linear ℂ Z] [IsFusion ℂ Z] [MonoidalLinear ℂ Z]
  [RightRigidCategory Z] in
/-- The part in `X` of an object. -/
theorem exists_split_x [IsIdempotentComplete Z] (T : Truncation Z) (a : Z) :
    ∃ (y : Z) (i : y ⟶ a) (r : a ⟶ y), T.inX y ∧ i ≫ r = 𝟙 y ∧ r ≫ i = T.x.app a := by
  obtain ⟨y, i, r, hir, hri⟩ :=
    IsIdempotentComplete.idempotents_split a (T.x.app a) (T.x_comp_x a)
  refine ⟨y, i, r, ?_, hir, hri⟩
  calc T.x.app y = (T.x.app y ≫ i) ≫ r := by simp [hir]
    _ = (i ≫ T.x.app a) ≫ r := by rw [app_comp]
    _ = 𝟙 y := by simp [← hri, hir]

/-- A charged truncation in which `p₁₂ p₂₃ p₁₂` does not vanish is coherent, with non-zero
scalars. -/
theorem IsCharged.exists_isCoherent (hT : T.IsCharged f)
    (hne : ∃ a b c, T.inX a ∧ T.inX b ∧ T.inX c ∧
      T.p₁₂ a b c ≫ T.p₂₃ a b c ≫ T.p₁₂ a b c ≠ 0) :
    ∃ τ k : ℂ, τ ≠ 0 ∧ k ≠ 0 ∧ T.IsCoherent τ k := by
  obtain ⟨τ, k, hτ, hk, h⟩ := hT.exists_relations hne
  let _ := IsLocallyFinite.toAbelian ℂ Z
  choose y i r hy hir hri using T.exists_split_x
  let I (a b c : Z) : (y a ⊗ y b) ⊗ y c ⟶ (a ⊗ b) ⊗ c := (i a ⊗ₘ i b) ⊗ₘ i c
  let J (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (y a ⊗ y b) ⊗ y c := (r a ⊗ₘ r b) ⊗ₘ r c
  have hIJ (a b c : Z) : I a b c ≫ J a b c = 𝟙 _ := by simp [I, J, hir]
  have hd (a b : Z) : (r a ⊗ₘ r b) ≫ T.d.app (y a ⊗ y b) ≫ (i a ⊗ₘ i b) =
      (T.x.app a ⊗ₘ T.x.app b) ≫ T.d.app (a ⊗ b) := by
    rw [← app_comp, tensorHom_comp_tensorHom_assoc, hri, hri]
  have hp₁₂ (a b c : Z) : T.p₁₂ a b c = J a b c ≫ T.p₁₂ (y a) (y b) (y c) ≫ I a b c := by
    rw [T.p₁₂_eq (hy a) (hy b) (hy c), p₁₂, p, ← hd, ← hri, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have hp₂₃ (a b c : Z) : T.p₂₃ a b c = J a b c ≫ T.p₂₃ (y a) (y b) (y c) ≫ I a b c := by
    rw [T.p₂₃_eq (hy a) (hy b) (hy c), p₂₃, p, ← hd, ← hri]
    simp only [I, J, Category.assoc]
    rw [associator_naturality_assoc, ← associator_inv_naturality, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp
  have hI₁ (a b c : Z) : I a b c ≫ cross₁₂ a b c = cross₁₂ (y a) (y b) (y c) ≫ I b a c :=
    cross₁₂_naturality ..
  have hI₂ (a b c : Z) : I a b c ≫ cross₂₃ a b c = cross₂₃ (y a) (y b) (y c) ≫ I a c b :=
    cross₂₃_naturality ..
  refine ⟨τ, k, hτ, hk, fun a b c => ?_, fun a b c => ?_, fun a b c => ?_, fun a b c => ?_⟩
  · simp only [hp₁₂ a b c, hp₂₃ a b c, Category.assoc, reassoc_of% hIJ]
    rw [reassoc_of% (h _ _ _ (hy a) (hy b) (hy c)).1]
    simp
  · simp only [hp₁₂ a b c, hp₂₃ a b c, Category.assoc, reassoc_of% hIJ]
    rw [reassoc_of% (h _ _ _ (hy a) (hy b) (hy c)).2.1]
    simp
  · simp only [hp₁₂ a b c, hp₁₂ b a c, hp₂₃ a b c, hp₂₃ b a c, Category.assoc, reassoc_of% hIJ,
      reassoc_of% hI₁]
    rw [reassoc_of% (h _ _ _ (hy a) (hy b) (hy c)).2.2.1,
      ← reassoc_of% (cross₁₂_naturality (r a) (r b) (r c))]
    simp [I, J]
  · simp only [hp₁₂ a b c, hp₁₂ a c b, hp₂₃ a b c, hp₂₃ a c b, Category.assoc, reassoc_of% hIJ,
      reassoc_of% hI₂]
    rw [reassoc_of% (h _ _ _ (hy a) (hy b) (hy c)).2.2.2,
      ← reassoc_of% (cross₂₃_naturality (r a) (r b) (r c))]
    simp [I, J]

end Charged

end Truncation

end HigherFusion
