import Canon.Lemmas.ModularExtension.ChargedTruncation.CutAssociator

/-!
# The pentagon of the twisted cut associator

Both sides are natural in the four objects.  When one of them is in `D` each side is one twisted
composite on three objects; on four objects of `X` the pentagon is
`lam ^ 2 • (p₂₃ p₁₂ p₂₃) = p₂₃` at the last three objects.

* `HigherFusion.Truncation.cutAssoc_pentagon`: the pentagon.
-/

universe w v u

namespace HigherFusion

open CategoryTheory MonoidalCategory

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z)
  {R : Type w} [CommRing R] [Linear R Z] (lam : R)

/-- The side of the pentagon through `(a ⊗ b) ⊗ (c ⊗ d)`. -/
def pentLeft (a b c d : Z) : ((a ⊗ b) ⊗ c) ⊗ d ⟶ ((a ⊗ b) ⊗ c) ⊗ d :=
  (T.cut.app (a ⊗ b) ▷ c) ▷ d ≫ T.cutAssoc lam (a ⊗ b) c d ≫ (α_ (a ⊗ b) c d).hom ≫
    T.cutAssoc lam a b (c ⊗ d) ≫ (α_ (a ⊗ b) c d).inv

/-- The side of the pentagon through `(a ⊗ (b ⊗ c)) ⊗ d`. -/
def pentRight (a b c d : Z) : ((a ⊗ b) ⊗ c) ⊗ d ⟶ ((a ⊗ b) ⊗ c) ⊗ d :=
  T.cutAssoc lam a b c ▷ d ≫ (α_ a b c).hom ▷ d ≫ T.cutAssoc lam a (b ⊗ c) d ≫
    (α_ a (b ⊗ c) d).hom ≫ a ◁ T.cutAssoc lam b c d ≫ (α_ a (b ⊗ c) d).inv ≫
      (α_ a b c).inv ▷ d

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The first side is natural. -/
theorem pentLeft_naturality {a a' b b' c c' d d' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c')
    (m : d ⟶ d') :
    (((g ⊗ₘ h) ⊗ₘ l) ⊗ₘ m) ≫ T.pentLeft lam a' b' c' d' =
      T.pentLeft lam a b c d ≫ (((g ⊗ₘ h) ⊗ₘ l) ⊗ₘ m) := by
  have e : (((g ⊗ₘ h) ⊗ₘ l) ⊗ₘ m) ≫ (T.cut.app (a' ⊗ b') ▷ c') ▷ d' =
      (T.cut.app (a ⊗ b) ▷ c) ▷ d ≫ (((g ⊗ₘ h) ⊗ₘ l) ⊗ₘ m) := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (congrArg₂ (· ⊗ₘ ·) (app_comp T.cut (g ⊗ₘ h)) (by simp)) (by simp)
  simp only [pentLeft, Category.assoc]
  rw [reassoc_of% e, reassoc_of% T.cutAssoc_naturality lam (g ⊗ₘ h) l m,
    associator_naturality_assoc, reassoc_of% T.cutAssoc_naturality lam g h (l ⊗ₘ m),
    associator_inv_naturality]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The second side is natural. -/
theorem pentRight_naturality {a a' b b' c c' d d' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c')
    (m : d ⟶ d') :
    (((g ⊗ₘ h) ⊗ₘ l) ⊗ₘ m) ≫ T.pentRight lam a' b' c' d' =
      T.pentRight lam a b c d ≫ (((g ⊗ₘ h) ⊗ₘ l) ⊗ₘ m) := by
  have e₁ : (((g ⊗ₘ h) ⊗ₘ l) ⊗ₘ m) ≫ T.cutAssoc lam a' b' c' ▷ d' =
      T.cutAssoc lam a b c ▷ d ≫ (((g ⊗ₘ h) ⊗ₘ l) ⊗ₘ m) := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (T.cutAssoc_naturality lam g h l) (by simp)
  have e₂ : (((g ⊗ₘ h) ⊗ₘ l) ⊗ₘ m) ≫ (α_ a' b' c').hom ▷ d' =
      (α_ a b c).hom ▷ d ≫ ((g ⊗ₘ (h ⊗ₘ l)) ⊗ₘ m) := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, associator_naturality]
    simp
  have e₃ : (g ⊗ₘ ((h ⊗ₘ l) ⊗ₘ m)) ≫ a' ◁ T.cutAssoc lam b' c' d' =
      a ◁ T.cutAssoc lam b c d ≫ (g ⊗ₘ ((h ⊗ₘ l) ⊗ₘ m)) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (by simp) (T.cutAssoc_naturality lam h l m)
  have e₄ : ((g ⊗ₘ (h ⊗ₘ l)) ⊗ₘ m) ≫ (α_ a' b' c').inv ▷ d' =
      (α_ a b c).inv ▷ d ≫ (((g ⊗ₘ h) ⊗ₘ l) ⊗ₘ m) := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, associator_inv_naturality]
    simp
  simp only [pentRight, Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% T.cutAssoc_naturality lam g (h ⊗ₘ l) m,
    associator_naturality_assoc, reassoc_of% e₃, associator_inv_naturality_assoc, e₄]

variable [MonoidalLinear R Z]

omit [BraidedCategory Z] in
/-- The pentagon with the first object in `D`. -/
theorem pentagon_inD₁ {a b c d : Z} (ha : T.inD a) (hb : T.inCut b) :
    T.pentLeft lam a b c d = T.pentRight lam a b c d := by
  have hs : T.cutAssoc lam (a ⊗ b) c d =
      (α_ a b c).hom ▷ d ≫ (α_ a (b ⊗ c) d).hom ≫ a ◁ T.cutAssoc lam b c d ≫
        (α_ a (b ⊗ c) d).inv ≫ (α_ a b c).inv ▷ d := by
    rw [← reassoc_of% T.cutAssoc_slide_left lam ha b c d]
    simp
  have hl : T.cut.app (a ⊗ b) = 𝟙 (a ⊗ b) := by
    rw [T.cut_tensor_left ha, T.cut_eq_id hb]
    simp
  have ht : (α_ (a ⊗ b) c d).hom ≫ T.cut.app ((a ⊗ b) ⊗ c ⊗ d) ≫ (α_ (a ⊗ b) c d).inv =
      T.cut.app (((a ⊗ b) ⊗ c) ⊗ d) := T.cut_assoc _ _ _
  have h₁ : T.cutAssoc lam a b c = (α_ a b c).hom ≫ a ◁ T.cut.app (b ⊗ c) ≫ (α_ a b c).inv := by
    rw [T.cutAssoc_inD₁ lam ha hb, ← T.cut_tensor_left ha, T.cut_assoc]
  have h₂ : T.cutAssoc lam a (b ⊗ c) d = (a ◁ T.cut.app (b ⊗ c)) ▷ d ≫ (α_ a (b ⊗ c) d).hom ≫
      a ◁ T.cut.app ((b ⊗ c) ⊗ d) ≫ (α_ a (b ⊗ c) d).inv := by
    have e : T.cut.app ((a ⊗ b ⊗ c) ⊗ d) = (α_ a (b ⊗ c) d).hom ≫
        a ◁ T.cut.app ((b ⊗ c) ⊗ d) ≫ (α_ a (b ⊗ c) d).inv := by
      rw [← T.cut_tensor_left ha, T.cut_assoc]
    rw [T.cutAssoc_inD₁' lam ha, e]
  have htot : T.cut.app ((b ⊗ c) ⊗ d) ≫ T.cutAssoc lam b c d = T.cutAssoc lam b c d := by
    rw [← T.cut_commute]; exact T.cutAssoc_cut_total lam b c d
  have hcc : T.cut.app (b ⊗ c) ≫ T.cut.app (b ⊗ c) = T.cut.app (b ⊗ c) := T.cut_comp_cut _
  calc T.pentLeft lam a b c d = T.cutAssoc lam (a ⊗ b) c d := by
        rw [pentLeft, T.cutAssoc_inD₁ lam ha hb, hl, ht]
        simp only [Functor.id_obj, id_whiskerRight, Category.id_comp]
        exact T.cutAssoc_cut_total lam _ c d
    _ = (α_ a b c).hom ▷ d ≫ (α_ a (b ⊗ c) d).hom ≫
          a ◁ (T.cut.app (b ⊗ c) ▷ d ≫ T.cut.app (b ⊗ c) ▷ d ≫
            T.cut.app ((b ⊗ c) ⊗ d) ≫ T.cutAssoc lam b c d) ≫
          (α_ a (b ⊗ c) d).inv ≫ (α_ a b c).inv ▷ d := by
        rw [htot, ← comp_whiskerRight_assoc]
        simp only [Functor.id_obj] at hcc ⊢
        rw [hcc, T.cut_cutAssoc, hs]
    _ = T.pentRight lam a b c d := by
        rw [pentRight, h₁, h₂]
        simp

omit [MonoidalLinear R Z] in
/-- The pentagon with the second object in `D`. -/
theorem pentagon_inD₂ {a b c d : Z} (ha : T.inCut a) (hb : T.inD b) (hc : T.inCut c) :
    T.pentLeft lam a b c d = T.pentRight lam a b c d := by
  have hs : T.cutAssoc lam (a ⊗ b) c d =
      (α_ a b c).hom ▷ d ≫ T.cutAssoc lam a (b ⊗ c) d ≫ (α_ a b c).inv ▷ d := by
    rw [← reassoc_of% T.cutAssoc_slide_middle lam hb a c d, ← comp_whiskerRight]
    simp
  have hl : T.cut.app (a ⊗ b) = 𝟙 (a ⊗ b) := by
    rw [T.cut_tensor_right hb, T.cut_eq_id ha]
    simp
  have hr : a ◁ T.cut.app ((b ⊗ c) ⊗ d) =
      a ◁ (α_ b c d).hom ≫ a ◁ b ◁ T.cut.app (c ⊗ d) ≫ a ◁ (α_ b c d).inv := by
    rw [← T.cut_tensor_left hb, ← T.cut_assoc, whiskerLeft_comp, whiskerLeft_comp]
  let M := (α_ a b c).hom ▷ d ≫ T.cutAssoc lam a (b ⊗ c) d ≫ (α_ a b c).inv ▷ d
  have hM : T.pentLeft lam a b c d = M := by
    have h₂ : T.cutAssoc lam a b (c ⊗ d) =
        (a ⊗ b) ◁ T.cut.app (c ⊗ d) ≫ T.cut.app ((a ⊗ b) ⊗ c ⊗ d) := by
      rw [T.cutAssoc_inD₂' lam hb, T.cut_eq_id ha]
      simp
    calc T.pentLeft lam a b c d
        = M ≫ ((α_ (a ⊗ b) c d).hom ≫ (a ⊗ b) ◁ T.cut.app (c ⊗ d) ≫ (α_ (a ⊗ b) c d).inv) ≫
            T.cut.app (((a ⊗ b) ⊗ c) ⊗ d) := by
          rw [pentLeft, h₂, hl, hs, ← T.cut_assoc (a ⊗ b) c d]
          simp [M]
      _ = M ≫ T.cut.app (((a ⊗ b) ⊗ c) ⊗ d) := by
          have h := T.cutAssoc_cut lam a (b ⊗ c) d
          rw [hr] at h
          have h' : T.cutAssoc lam a (b ⊗ c) d ≫ ((α_ a b c).inv ▷ d ≫ (α_ (a ⊗ b) c d).hom ≫
              (a ⊗ b) ◁ T.cut.app (c ⊗ d) ≫ (α_ (a ⊗ b) c d).inv) =
              T.cutAssoc lam a (b ⊗ c) d ≫ (α_ a b c).inv ▷ d := by
            have gen : ∀ (u : c ⊗ d ⟶ c ⊗ d), (α_ a b c).inv ▷ d ≫ (α_ (a ⊗ b) c d).hom ≫
                (a ⊗ b) ◁ u ≫ (α_ (a ⊗ b) c d).inv =
                ((α_ a (b ⊗ c) d).hom ≫ a ◁ (α_ b c d).hom ≫ a ◁ b ◁ u ≫ a ◁ (α_ b c d).inv) ≫
                  (α_ a (b ⊗ c) d).inv ≫ (α_ a b c).inv ▷ d := fun u => by monoidal
            refine (congrArg (T.cutAssoc lam a (b ⊗ c) d ≫ ·) (gen _)).trans ?_
            simp only [Category.assoc]
            rw [reassoc_of% h]
            simp
          simp only [M, Category.assoc]
          rw [reassoc_of% h']
      _ = M := by
          simp only [M, Category.assoc]
          rw [← T.cut_comp ((α_ a b c).inv ▷ d), reassoc_of% T.cutAssoc_cut_total lam a (b ⊗ c) d]
  rw [hM, pentRight, T.cutAssoc_inD₂ lam ha hb hc, T.cutAssoc_inD₁' lam hb, T.cut_eq_id hc]
  simp only [Functor.id_obj, whiskerLeft_id, id_whiskerRight, Category.id_comp]
  rw [reassoc_of% T.cutAssoc_cut lam a (b ⊗ c) d]
  have h : T.cut.app ((a ⊗ b) ⊗ c) ▷ d ≫ (α_ a b c).hom ▷ d =
      (α_ a b c).hom ▷ d ≫ T.cut.app (a ⊗ b ⊗ c) ▷ d := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, T.cut_comp]
  rw [reassoc_of% h, reassoc_of% T.cut_cutAssoc lam a (b ⊗ c) d]
  simp [M]

omit [MonoidalLinear R Z] in
/-- The pentagon with the third object in `D`. -/
theorem pentagon_inD₃ {a b c d : Z} (hb : T.inCut b) (hc : T.inD c) (hd : T.inCut d) :
    T.pentLeft lam a b c d = T.pentRight lam a b c d := by
  let N := (α_ (a ⊗ b) c d).hom ≫ T.cutAssoc lam a b (c ⊗ d) ≫ (α_ (a ⊗ b) c d).inv
  have hA : T.cut.app (a ⊗ b) ▷ (c ⊗ d) ≫ T.cutAssoc lam a b (c ⊗ d) =
      T.cutAssoc lam a b (c ⊗ d) := T.cut_cutAssoc lam a b _
  have htot : T.cut.app ((a ⊗ b) ⊗ c ⊗ d) ≫ T.cutAssoc lam a b (c ⊗ d) =
      T.cutAssoc lam a b (c ⊗ d) := by
    rw [← T.cut_commute]; exact T.cutAssoc_cut_total lam a b _
  have hcc : T.cut.app (a ⊗ b) ≫ T.cut.app (a ⊗ b) = T.cut.app (a ⊗ b) := T.cut_comp_cut _
  have hL : T.pentLeft lam a b c d = N := by
    have h : T.cutAssoc lam (a ⊗ b) c d = (α_ (a ⊗ b) c d).hom ≫
        T.cut.app (a ⊗ b) ▷ (c ⊗ d) ≫ T.cut.app ((a ⊗ b) ⊗ c ⊗ d) ≫
        (α_ (a ⊗ b) c d).inv := by
      rw [T.cutAssoc_inD₂' lam hc, T.cut_eq_id hd, ← T.cut_assoc (a ⊗ b) c d]
      simp
    calc T.pentLeft lam a b c d = (α_ (a ⊗ b) c d).hom ≫ T.cut.app (a ⊗ b) ▷ (c ⊗ d) ≫
          T.cut.app (a ⊗ b) ▷ (c ⊗ d) ≫ T.cut.app ((a ⊗ b) ⊗ c ⊗ d) ≫
          T.cutAssoc lam a b (c ⊗ d) ≫ (α_ (a ⊗ b) c d).inv := by
          rw [pentLeft, h]
          simp
      _ = N := by
          rw [reassoc_of% htot, reassoc_of% hA, reassoc_of% hA]
  have hR : T.cutAssoc lam a (b ⊗ c) d =
      ((α_ a (b ⊗ c) d).hom ≫ a ◁ (α_ b c d).hom ≫ (α_ a b (c ⊗ d)).inv) ≫
        T.cutAssoc lam a b (c ⊗ d) ≫
        (α_ a b (c ⊗ d)).hom ≫ a ◁ (α_ b c d).inv ≫ (α_ a (b ⊗ c) d).inv := by
    simp only [Category.assoc]
    rw [← reassoc_of% T.cutAssoc_slide_middle' lam hc a b d]
    simp
  have h₁ : T.cutAssoc lam a b c = T.cut.app (a ⊗ b) ▷ c := by
    rw [T.cutAssoc_inD₃ lam hb hc]; exact T.cut_tensor_right hc _
  have h₂ : T.cutAssoc lam b c d =
      (α_ b c d).hom ≫ T.cut.app (b ⊗ c ⊗ d) ≫ (α_ b c d).inv := by
    rw [T.cutAssoc_inD₂ lam hb hc hd, T.cut_assoc]
  have gen : ∀ (u : a ⊗ b ⟶ a ⊗ b) (A : (a ⊗ b) ⊗ c ⊗ d ⟶ (a ⊗ b) ⊗ c ⊗ d)
      (w : b ⊗ c ⊗ d ⟶ b ⊗ c ⊗ d),
      (u ▷ c) ▷ d ≫ (α_ a b c).hom ▷ d ≫
        (((α_ a (b ⊗ c) d).hom ≫ a ◁ (α_ b c d).hom ≫ (α_ a b (c ⊗ d)).inv) ≫ A ≫
          (α_ a b (c ⊗ d)).hom ≫ a ◁ (α_ b c d).inv ≫ (α_ a (b ⊗ c) d).inv) ≫
        (α_ a (b ⊗ c) d).hom ≫ a ◁ ((α_ b c d).hom ≫ w ≫ (α_ b c d).inv) ≫
          (α_ a (b ⊗ c) d).inv ≫ (α_ a b c).inv ▷ d =
      (α_ (a ⊗ b) c d).hom ≫ u ▷ (c ⊗ d) ≫ A ≫ (α_ a b (c ⊗ d)).hom ≫ a ◁ w ≫
        (α_ a b (c ⊗ d)).inv ≫ (α_ (a ⊗ b) c d).inv := fun u A w => by monoidal
  rw [hL, pentRight, h₁, h₂, hR]
  refine Eq.trans ?_ (gen _ _ _).symm
  rw [reassoc_of% hA, reassoc_of% T.cutAssoc_cut lam a b (c ⊗ d)]
  simp [N]

/-- The pentagon with the last object in `D`. -/
theorem pentagon_inD₄ {a b c d : Z} (hc : T.inCut c) (hd : T.inD d) :
    T.pentLeft lam a b c d = T.pentRight lam a b c d := by
  have htot : T.cut.app ((a ⊗ b) ⊗ c) ≫ T.cutAssoc lam a b c = T.cutAssoc lam a b c := by
    rw [← T.cut_commute]; exact T.cutAssoc_cut_total lam a b c
  have hA := T.cut_cutAssoc lam a b c
  have hL : T.pentLeft lam a b c d = T.cutAssoc lam a b c ▷ d := by
    have h₁ : T.cutAssoc lam (a ⊗ b) c d = T.cut.app ((a ⊗ b) ⊗ c) ▷ d := by
      rw [T.cutAssoc_inD₃ lam hc hd]; exact T.cut_tensor_right hd _
    have h₂ : T.cutAssoc lam a b (c ⊗ d) =
        (α_ (a ⊗ b) c d).inv ≫ T.cutAssoc lam a b c ▷ d ≫ (α_ (a ⊗ b) c d).hom := by
      rw [← reassoc_of% T.cutAssoc_slide_right lam hd a b c]; simp
    rw [pentLeft, h₁, h₂]
    simp [← comp_whiskerRight, htot, hA]
  have h₂ : T.cutAssoc lam a (b ⊗ c) d =
      (a ◁ T.cut.app (b ⊗ c)) ▷ d ≫ T.cut.app (a ⊗ b ⊗ c) ▷ d := by
    rw [T.cutAssoc_inD₃' lam hd]
    exact congrArg (_ ≫ ·) (T.cut_tensor_right hd _)
  have h₃ : T.cutAssoc lam b c d = T.cut.app (b ⊗ c) ▷ d := by
    rw [T.cutAssoc_inD₃ lam hc hd]; exact T.cut_tensor_right hd _
  have h₄ : T.cutAssoc lam a b c ≫ (α_ a b c).hom ≫ a ◁ T.cut.app (b ⊗ c) ≫
      T.cut.app (a ⊗ b ⊗ c) ≫ a ◁ T.cut.app (b ⊗ c) =
      T.cutAssoc lam a b c ≫ (α_ a b c).hom := by
    rw [reassoc_of% T.cutAssoc_cut lam a b c, ← reassoc_of% T.cut_comp (α_ a b c).hom,
      reassoc_of% T.cutAssoc_cut_total lam a b c, T.cutAssoc_cut]
  have gen : ∀ (u : (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c) (v : b ⊗ c ⟶ b ⊗ c)
      (w : a ⊗ b ⊗ c ⟶ a ⊗ b ⊗ c),
      u ▷ d ≫ (α_ a b c).hom ▷ d ≫ ((a ◁ v) ▷ d ≫ w ▷ d) ≫ (α_ a (b ⊗ c) d).hom ≫
        a ◁ (v ▷ d) ≫ (α_ a (b ⊗ c) d).inv ≫ (α_ a b c).inv ▷ d =
      (u ≫ (α_ a b c).hom ≫ a ◁ v ≫ w ≫ a ◁ v) ▷ d ≫ (α_ a b c).inv ▷ d :=
    fun u v w => by monoidal
  rw [hL, pentRight, h₂, h₃]
  refine Eq.trans ?_ (gen _ _ _).symm
  rw [h₄, ← comp_whiskerRight]
  simp

variable [IsIdempotentComplete Z]

omit [BraidedCategory Z] [MonoidalLinear R Z] in
/-- The projector to `D` on the first factor absorbs the twisted composite. -/
theorem d_cutAssoc₁ {v b c : Z} (hb : T.inCut b) :
    (T.d.app v ▷ b) ▷ c ≫ T.cutAssoc lam v b c =
      (T.d.app v ▷ b) ▷ c ≫ T.cut.app ((v ⊗ b) ⊗ c) := by
  obtain ⟨v₀, r, i, h₀, e⟩ := T.exists_d_factor v
  have h := T.cutAssoc_naturality lam i (𝟙 b) (𝟙 c)
  simp only [tensorHom_id] at h
  rw [← e, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, h,
    T.cutAssoc_inD₁ lam h₀ hb, T.cut_comp]

omit [MonoidalLinear R Z] in
/-- The projector to `D` on the middle factor absorbs the twisted composite. -/
theorem d_cutAssoc₂ {a v c : Z} (ha : T.inCut a) (hc : T.inCut c) :
    (a ◁ T.d.app v) ▷ c ≫ T.cutAssoc lam a v c =
      (a ◁ T.d.app v) ▷ c ≫ T.cut.app ((a ⊗ v) ⊗ c) := by
  obtain ⟨v₀, r, i, h₀, e⟩ := T.exists_d_factor v
  have h := T.cutAssoc_naturality lam (𝟙 a) i (𝟙 c)
  simp only [id_tensorHom, tensorHom_id] at h
  rw [← e, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc, h,
    T.cutAssoc_inD₂ lam ha h₀ hc, T.cut_comp]

omit [MonoidalLinear R Z] in
/-- The projector to `D` on the last factor absorbs the twisted composite. -/
theorem d_cutAssoc₃ {a b v : Z} (hb : T.inCut b) :
    (a ⊗ b) ◁ T.d.app v ≫ T.cutAssoc lam a b v =
      (a ⊗ b) ◁ T.d.app v ≫ T.cut.app ((a ⊗ b) ⊗ v) := by
  obtain ⟨v₀, r, i, h₀, e⟩ := T.exists_d_factor v
  have h := T.cutAssoc_naturality lam (𝟙 a) (𝟙 b) i
  rw [id_tensorHom_id, id_tensorHom] at h
  rw [← e, whiskerLeft_comp, Category.assoc, Category.assoc, h,
    T.cutAssoc_inD₃ lam hb h₀, T.cut_comp]

/-- The pentagon on four objects of `X`. -/
theorem pentagon_inX {τ k : R} (hT : T.IsCoherent τ k) (hlam : lam * lam * τ = 1) {a b c d : Z}
    (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) (hd : T.inX d) :
    T.pentLeft lam a b c d = T.pentRight lam a b c d := by
  let P := (α_ a b c).hom ▷ d ≫ (α_ a (b ⊗ c) d).hom
  let P' := (α_ a (b ⊗ c) d).inv ≫ (α_ a b c).inv ▷ d
  let q := (α_ (a ⊗ b) c d).hom ≫ (T.d.app (a ⊗ b) ⊗ₘ T.d.app (c ⊗ d)) ≫ (α_ (a ⊗ b) c d).inv
  have hq : (T.d.app (a ⊗ b) ▷ c) ▷ d ≫ T.cut.app (((a ⊗ b) ⊗ c) ⊗ d) = q := by
    rw [← T.cut_assoc (a ⊗ b) c d]
    have h := T.d_whiskerRight_cut (a ⊗ b) (c ⊗ d)
    rw [T.cut_tensor_inX hc hd] at h
    simp only [q, ← h]
    simp
  have hdd : T.d.app (c ⊗ d) ≫ T.d.app (c ⊗ d) = T.d.app (c ⊗ d) := T.d_comp_d _
  have hL : T.pentLeft lam a b c d = q := by
    have h₁ := T.d_cutAssoc₁ lam (v := a ⊗ b) (c := d) (T.inCut_of_inX hc)
    have h₃ : (a ⊗ b) ◁ T.d.app (c ⊗ d) ≫ T.cut.app ((a ⊗ b) ⊗ c ⊗ d) =
        T.cut.app (a ⊗ b) ⊗ₘ T.d.app (c ⊗ d) := T.d_whiskerLeft_cut _ _
    have h₄ : (T.d.app (a ⊗ b) ⊗ₘ T.d.app (c ⊗ d)) ≫ T.cutAssoc lam a b (c ⊗ d) =
        T.d.app (a ⊗ b) ⊗ₘ T.d.app (c ⊗ d) := by
      have hdef : (T.d.app (a ⊗ b) ⊗ₘ T.d.app (c ⊗ d) : (a ⊗ b) ⊗ c ⊗ d ⟶ (a ⊗ b) ⊗ c ⊗ d) =
          T.d.app (a ⊗ b) ▷ (c ⊗ d) ≫ (a ⊗ b) ◁ T.d.app (c ⊗ d) := tensorHom_def _ _
      rw [hdef, Category.assoc, T.d_cutAssoc₃ lam (T.inCut_of_inX hb), h₃,
        T.cut_tensor_inX ha hb, ← hdef]
      exact (whiskerRight_comp_tensorHom _ _ _).trans
        (congrArg (· ⊗ₘ T.d.app (c ⊗ d)) (T.d_comp_d _))
    rw [pentLeft, T.cut_tensor_inX ha hb, reassoc_of% h₁, reassoc_of% hq]
    simp only [q, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h₄]
  have hC : ∀ u v : (b ⊗ c) ⊗ d ⟶ (b ⊗ c) ⊗ d,
      (P ≫ a ◁ u ≫ P') ≫ (P ≫ a ◁ v ≫ P') = P ≫ a ◁ (u ≫ v) ≫ P' := by
    intro u v
    simp [P, P']
  -- the projectors on the last three objects
  have h12 : T.p₁₂ b c d = T.d.app (b ⊗ c) ▷ d := T.p₁₂_eq hb hc hd
  have h23 : T.p₂₃ b c d = (α_ b c d).hom ≫ b ◁ T.d.app (c ⊗ d) ≫ (α_ b c d).inv :=
    T.p₂₃_eq hb hc hd
  have hq' : q = (T.d.app (a ⊗ b) ▷ c) ▷ d ≫ P ≫ a ◁ T.p₂₃ b c d ≫ P' := by
    have gen : ∀ (u : a ⊗ b ⟶ a ⊗ b) (v : c ⊗ d ⟶ c ⊗ d),
        (α_ (a ⊗ b) c d).hom ≫ (u ⊗ₘ v) ≫ (α_ (a ⊗ b) c d).inv =
          (u ▷ c) ▷ d ≫ P ≫ a ◁ ((α_ b c d).hom ≫ b ◁ v ≫ (α_ b c d).inv) ≫ P' := fun u v => by
      simp only [P, P', tensorHom_def]
      monoidal
    rw [h23]
    exact gen _ _
  have h₂₃ : T.p₂₃ a b c ▷ d = P ≫ a ◁ T.p₁₂ b c d ≫ P' := by
    have gen : ∀ u : b ⊗ c ⟶ b ⊗ c, ((α_ a b c).hom ≫ a ◁ u ≫ (α_ a b c).inv) ▷ d =
        P ≫ a ◁ (u ▷ d) ≫ P' := fun u => by simp only [P, P']; monoidal
    rw [T.p₂₃_eq ha hb hc, h12]
    exact gen _
  have hmid : T.p₂₃ a b c ▷ d ≫ (α_ a b c).hom ▷ d ≫ T.cutAssoc lam a (b ⊗ c) d =
      T.cut.app (((a ⊗ b) ⊗ c) ⊗ d) ≫ T.p₂₃ a b c ▷ d ≫ (α_ a b c).hom ▷ d := by
    have h := T.d_cutAssoc₂ lam (v := b ⊗ c) (T.inCut_of_inX ha) (T.inCut_of_inX hd)
    rw [T.p₂₃_eq ha hb hc]
    simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc,
      inv_hom_whiskerRight, Category.comp_id]
    rw [h, ← Category.assoc ((α_ a b c).hom ▷ d)]
    exact (T.cut_comp ((α_ a b c).hom ▷ d ≫ (a ◁ T.d.app (b ⊗ c)) ▷ d)).symm
  have hp : T.p₂₃ b c d ≫ T.p₁₂ b c d ≫ T.p₂₃ b c d = τ • T.p₂₃ b c d :=
    hT.p₂₃_p₁₂_p₂₃ b c d
  have hpp : T.p₁₂ b c d ≫ T.p₁₂ b c d = T.p₁₂ b c d := by
    rw [h12, ← comp_whiskerRight]
    exact congrArg (· ▷ d) (T.d_comp_d _)
  calc T.pentLeft lam a b c d = q := hL
    _ = (lam * lam) • ((T.d.app (a ⊗ b) ▷ c) ▷ d ≫
          P ≫ a ◁ (T.p₂₃ b c d ≫ T.p₁₂ b c d ≫ T.p₂₃ b c d) ≫ P') := by
      rw [hp]
      simp [smul_smul, hlam, ← hq']
    _ = (lam * lam) • (q ≫ (P ≫ a ◁ T.p₁₂ b c d ≫ P') ≫
          P ≫ a ◁ (T.p₁₂ b c d ≫ T.p₂₃ b c d) ≫ P') := by
      rw [hC, reassoc_of% hpp, hq']
      simp [P, P']
    _ = (lam * lam) • ((T.d.app (a ⊗ b) ▷ c) ▷ d ≫ T.cut.app (((a ⊗ b) ⊗ c) ⊗ d) ≫
          T.p₂₃ a b c ▷ d ≫ P ≫ a ◁ (T.p₁₂ b c d ≫ T.p₂₃ b c d) ≫ P') := by
      rw [reassoc_of% hq, h₂₃]
    _ = T.pentRight lam a b c d := by
      rw [pentRight, T.cutAssoc_inX lam ha hb hc, T.cutAssoc_inX lam hb hc hd,
        T.p₁₂_eq ha hb hc]
      simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        comp_whiskerRight, Category.assoc, Linear.smul_comp, Linear.comp_smul, smul_smul]
      rw [reassoc_of% hmid]
      simp [P, P']

/-- **The pentagon of the twisted cut associator.** -/
theorem cutAssoc_pentagon {τ k : R} (hT : T.IsCoherent τ k) (hlam : lam * lam * τ = 1)
    {a b c d : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c) (hd : T.inCut d) :
    T.pentLeft lam a b c d = T.pentRight lam a b c d := by
  refine T.family_ext (Φ := tensorRight b ⋙ tensorRight c ⋙ tensorRight d)
    (Ψ := tensorRight b ⋙ tensorRight c ⋙ tensorRight d)
    (f := fun a => T.pentLeft lam a b c d) (g := fun a => T.pentRight lam a b c d)
    (fun u => by simpa using T.pentLeft_naturality lam u (𝟙 b) (𝟙 c) (𝟙 d))
    (fun u => by simpa using T.pentRight_naturality lam u (𝟙 b) (𝟙 c) (𝟙 d))
    (fun a h => T.pentagon_inD₁ lam h hb) (fun a hxa => ?_) ha
  refine T.family_ext (Φ := tensorLeft a ⋙ tensorRight c ⋙ tensorRight d)
    (Ψ := tensorLeft a ⋙ tensorRight c ⋙ tensorRight d)
    (f := fun b => T.pentLeft lam a b c d) (g := fun b => T.pentRight lam a b c d)
    (fun v => by simpa using T.pentLeft_naturality lam (𝟙 a) v (𝟙 c) (𝟙 d))
    (fun v => by simpa using T.pentRight_naturality lam (𝟙 a) v (𝟙 c) (𝟙 d))
    (fun b h => T.pentagon_inD₂ lam (T.inCut_of_inX hxa) h hc) (fun b hxb => ?_) hb
  refine T.family_ext (Φ := tensorLeft (a ⊗ b) ⋙ tensorRight d)
    (Ψ := tensorLeft (a ⊗ b) ⋙ tensorRight d)
    (f := fun c => T.pentLeft lam a b c d) (g := fun c => T.pentRight lam a b c d)
    (fun w => by simpa using T.pentLeft_naturality lam (𝟙 a) (𝟙 b) w (𝟙 d))
    (fun w => by simpa using T.pentRight_naturality lam (𝟙 a) (𝟙 b) w (𝟙 d))
    (fun c h => T.pentagon_inD₃ lam (T.inCut_of_inX hxb) h hd) (fun c hxc => ?_) hc
  exact T.family_ext (Φ := tensorLeft ((a ⊗ b) ⊗ c)) (Ψ := tensorLeft ((a ⊗ b) ⊗ c))
    (f := fun d => T.pentLeft lam a b c d) (g := fun d => T.pentRight lam a b c d)
    (fun z => by simpa using T.pentLeft_naturality lam (𝟙 a) (𝟙 b) (𝟙 c) z)
    (fun z => by simpa using T.pentRight_naturality lam (𝟙 a) (𝟙 b) (𝟙 c) z)
    (fun d h => T.pentagon_inD₄ lam (T.inCut_of_inX hxc) h)
    (fun d hxd => T.pentagon_inX lam hT hlam hxa hxb hxc hxd) hd

end Truncation

end HigherFusion
