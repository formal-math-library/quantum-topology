import Canon.Lemmas.ModularExtension.ChargedTruncation.CutAssociator
import Mathlib.Tactic.LinearCombination

/-!
# The hexagons of the twisted cut associator

The braiding, multiplied by a scalar `mu` on two objects of `X`, satisfies both hexagons with the
twisted cut associator when `mu ^ 2 = lam * k`: when an object is in `D` they are the hexagons of
the braided category, on three objects of `X` they are the relations of
`HigherFusion.Truncation.IsCoherent`.

* `HigherFusion.Truncation.cutBraid`: the twisted braiding.
* `HigherFusion.Truncation.cutBraid_hexagon`, `HigherFusion.Truncation.cutBraid_hexagon'`: the
  hexagons.
-/

universe w v u

namespace HigherFusion

open CategoryTheory MonoidalCategory

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z)
  {R : Type w} [CommRing R] [Linear R Z]

/-- The scalar `mu` on the part of two objects of `X`, `1` on the others. -/
def twistPair (mu : R) (a b : Z) : a ⊗ b ⟶ a ⊗ b :=
  𝟙 _ + (mu - 1) • (T.x.app a ⊗ₘ T.x.app b)

/-- The braiding, multiplied by `mu` on the part of two objects of `X`. -/
def cutBraid (mu : R) (a b : Z) : a ⊗ b ⟶ b ⊗ a :=
  T.twistPair mu a b ≫ (β_ a b).hom

/-- The composite of the two cuts in the other order, with the scalar of the associator: on
products of objects of the cut category it is the inverse of the associator. -/
def cutAssocInv (lam : R) (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c :=
  T.cutRight a b c ≫ T.twistScalar lam a b c ≫ T.cutLeft a b c

variable (lam mu : R)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The scalar on two objects of `X` is natural. -/
theorem twistPair_naturality {a a' b b' : Z} (g : a ⟶ a') (h : b ⟶ b') :
    (g ⊗ₘ h) ≫ T.twistPair mu a' b' = T.twistPair mu a b ≫ (g ⊗ₘ h) := by
  have e : (g ⊗ₘ h) ≫ (T.x.app a' ⊗ₘ T.x.app b') = (T.x.app a ⊗ₘ T.x.app b) ≫ (g ⊗ₘ h) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (app_comp T.x g) (app_comp T.x h)
  simp only [twistPair, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
    Linear.smul_comp]
  rw [e]
  simp

omit [MonoidalPreadditive Z] in
/-- The twisted braiding is natural. -/
theorem cutBraid_naturality {a a' b b' : Z} (g : a ⟶ a') (h : b ⟶ b') :
    (g ⊗ₘ h) ≫ T.cutBraid mu a' b' = T.cutBraid mu a b ≫ (h ⊗ₘ g) := by
  rw [cutBraid, cutBraid, reassoc_of% T.twistPair_naturality mu g h,
    BraidedCategory.braiding_naturality]
  simp

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The inverse composite is natural. -/
theorem cutAssocInv_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.cutAssocInv lam a' b' c' =
      T.cutAssocInv lam a b c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
  unfold cutAssocInv
  rw [reassoc_of% T.cutRight_naturality g h l, reassoc_of% T.twistScalar_naturality lam g h l,
    T.cutLeft_naturality g h l]
  simp

/-- The twisted braiding is the braiding when an object is in `D`. -/
theorem cutBraid_inD {a b : Z} (h : T.inD a ∨ T.inD b) : T.cutBraid mu a b = (β_ a b).hom := by
  rcases h with h | h <;> simp [cutBraid, twistPair, T.x_eq_zero h]

omit [MonoidalPreadditive Z] in
/-- The twisted braiding on two objects of `X`. -/
theorem cutBraid_inX {a b : Z} (ha : T.inX a) (hb : T.inX b) :
    T.cutBraid mu a b = mu • (β_ a b).hom := by
  unfold inX at ha hb
  rw [cutBraid, twistPair, ha, hb]
  simp [sub_smul]

/-- The inverse composite is the cut of the product when an object is in `D`. -/
theorem cutAssocInv_inD {a b c : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c)
    (h : T.inD a ∨ T.inD b ∨ T.inD c) :
    T.cutAssocInv lam a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutAssocInv, T.twistScalar_inD lam h, Category.id_comp]
  rcases h with h | h | h
  · rw [T.cutRight_inD₁ h, T.cutLeft_inD₁ h hb]
    exact T.cut_comp_cut _
  · rw [T.cutRight_inD₂ h hc, T.cutLeft_inD₂ ha h]
    exact T.cut_comp_cut _
  · rw [T.cutRight_inD₃ hb h, T.cutLeft_inD₃ h]
    exact T.cut_comp_cut _

/-- The inverse composite on three objects of `X`. -/
theorem cutAssocInv_inX {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.cutAssocInv lam a b c = lam • (T.p₂₃ a b c ≫ T.p₁₂ a b c) := by
  rw [cutAssocInv, T.twistScalar_inX lam ha hb hc, T.cutLeft_inX ha hb hc,
    T.cutRight_inX ha hb hc]
  simp

/-- The side of the first hexagon through `a ⊗ (b ⊗ c)`. -/
def hexLeft (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (b ⊗ c) ⊗ a :=
  T.cutAssoc lam a b c ≫ (α_ a b c).hom ≫ T.cutBraid mu a (b ⊗ c) ≫ T.cutAssoc lam b c a

/-- The side of the first hexagon through `(b ⊗ a) ⊗ c`. -/
def hexRight (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (b ⊗ c) ⊗ a :=
  T.cutBraid mu a b ▷ c ≫ T.cutAssoc lam b a c ≫ (α_ b a c).hom ≫ b ◁ T.cutBraid mu a c ≫
    (α_ b c a).inv

/-- The side of the second hexagon through `(a ⊗ b) ⊗ c`. -/
def hexLeft' (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (c ⊗ a) ⊗ b :=
  T.cutAssocInv lam a b c ≫ T.cutBraid mu (a ⊗ b) c ≫ (α_ c a b).inv ≫ T.cutAssocInv lam c a b

/-- The side of the second hexagon through `a ⊗ (c ⊗ b)`. -/
def hexRight' (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (c ⊗ a) ⊗ b :=
  (α_ a b c).hom ≫ a ◁ T.cutBraid mu b c ≫ (α_ a c b).inv ≫ T.cutAssocInv lam a c b ≫
    T.cutBraid mu a c ▷ b

omit [MonoidalPreadditive Z] in
/-- The first side of the first hexagon is natural. -/
theorem hexLeft_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.hexLeft lam mu a' b' c' =
      T.hexLeft lam mu a b c ≫ ((h ⊗ₘ l) ⊗ₘ g) := by
  simp only [hexLeft, Category.assoc]
  rw [reassoc_of% T.cutAssoc_naturality lam g h l, associator_naturality_assoc,
    reassoc_of% T.cutBraid_naturality mu g (h ⊗ₘ l), T.cutAssoc_naturality lam h l g]

omit [MonoidalPreadditive Z] in
/-- The second side of the first hexagon is natural. -/
theorem hexRight_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.hexRight lam mu a' b' c' =
      T.hexRight lam mu a b c ≫ ((h ⊗ₘ l) ⊗ₘ g) := by
  have e₁ : ((g ⊗ₘ h) ⊗ₘ l) ≫ T.cutBraid mu a' b' ▷ c' =
      T.cutBraid mu a b ▷ c ≫ ((h ⊗ₘ g) ⊗ₘ l) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      T.cutBraid_naturality mu g h]
    simp
  have e₂ : (h ⊗ₘ (g ⊗ₘ l)) ≫ b' ◁ T.cutBraid mu a' c' =
      b ◁ T.cutBraid mu a c ≫ (h ⊗ₘ (l ⊗ₘ g)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      T.cutBraid_naturality mu g l]
    simp
  simp only [hexRight, Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% T.cutAssoc_naturality lam h g l, associator_naturality_assoc,
    reassoc_of% e₂, associator_inv_naturality]

omit [MonoidalPreadditive Z] in
/-- The first side of the second hexagon is natural. -/
theorem hexLeft'_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.hexLeft' lam mu a' b' c' =
      T.hexLeft' lam mu a b c ≫ ((l ⊗ₘ g) ⊗ₘ h) := by
  simp only [hexLeft', Category.assoc]
  rw [reassoc_of% T.cutAssocInv_naturality lam g h l,
    reassoc_of% T.cutBraid_naturality mu (g ⊗ₘ h) l, associator_inv_naturality_assoc,
    T.cutAssocInv_naturality lam l g h]

omit [MonoidalPreadditive Z] in
/-- The second side of the second hexagon is natural. -/
theorem hexRight'_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.hexRight' lam mu a' b' c' =
      T.hexRight' lam mu a b c ≫ ((l ⊗ₘ g) ⊗ₘ h) := by
  have e₁ : (g ⊗ₘ (h ⊗ₘ l)) ≫ a' ◁ T.cutBraid mu b' c' =
      a ◁ T.cutBraid mu b c ≫ (g ⊗ₘ (l ⊗ₘ h)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      T.cutBraid_naturality mu h l]
    simp
  have e₂ : ((g ⊗ₘ l) ⊗ₘ h) ≫ T.cutBraid mu a' c' ▷ b' =
      T.cutBraid mu a c ▷ b ≫ ((l ⊗ₘ g) ⊗ₘ h) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      T.cutBraid_naturality mu g l]
    simp
  simp only [hexRight', Category.assoc]
  rw [associator_naturality_assoc, reassoc_of% e₁, associator_inv_naturality_assoc,
    reassoc_of% T.cutAssocInv_naturality lam g l h, e₂]

omit [Preadditive Z] [MonoidalPreadditive Z] in
/-- The first hexagon of the category with endomorphisms on the three objects. -/
theorem tensorHom_braiding_tensor {a b c : Z} (g : a ⟶ a) (h : b ⟶ b) (l : c ⟶ c) :
    (α_ a b c).hom ≫ (g ⊗ₘ (h ⊗ₘ l)) ≫ (β_ a (b ⊗ c)).hom =
      ((g ⊗ₘ h) ⊗ₘ l) ≫ (β_ a b).hom ▷ c ≫ (α_ b a c).hom ≫ b ◁ (β_ a c).hom ≫
        (α_ b c a).inv := by
  rw [← associator_naturality_assoc, BraidedCategory.braiding_tensor_right_hom]
  simp

omit [Preadditive Z] [MonoidalPreadditive Z] in
/-- The second hexagon of the category with endomorphisms on the three objects. -/
theorem tensorHom_braiding_tensor' {a b c : Z} (g : a ⟶ a) (h : b ⟶ b) (l : c ⟶ c) :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ (β_ (a ⊗ b) c).hom ≫ (α_ c a b).inv =
      (α_ a b c).hom ≫ (g ⊗ₘ (h ⊗ₘ l)) ≫ a ◁ (β_ b c).hom ≫ (α_ a c b).inv ≫
        (β_ a c).hom ▷ b := by
  rw [← associator_naturality_assoc, BraidedCategory.braiding_tensor_left_hom]
  simp

variable [MonoidalLinear R Z]

/-- The first hexagon when an object is in `D`. -/
theorem cutBraid_hexagon_inD {a b c : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c)
    (h : T.inD a ∨ T.inD b ∨ T.inD c) : T.hexLeft lam mu a b c = T.hexRight lam mu a b c := by
  have key : (α_ a b c).hom ≫ T.cutBraid mu a (b ⊗ c) =
      T.cutBraid mu a b ▷ c ≫ (α_ b a c).hom ≫ b ◁ T.cutBraid mu a c ≫ (α_ b c a).inv := by
    have e := tensorHom_braiding_tensor (a := a) (b := b) (c := c)
    rcases h with h | h | h
    · rw [T.cutBraid_inD mu (.inl h), T.cutBraid_inD mu (.inl h), T.cutBraid_inD mu (.inl h),
        BraidedCategory.braiding_tensor_right_hom]
      simp
    · rw [T.cutBraid_inD mu (.inr h), cutBraid, cutBraid, twistPair, twistPair,
        T.x_tensor_left h]
      have e' := e (T.x.app a) (𝟙 b) (T.x.app c)
      simp only [id_tensorHom] at e'
      simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
        whiskerLeft_comp, Functor.id_obj, Category.assoc] at e' ⊢
      rw [BraidedCategory.braiding_tensor_right_hom] at e' ⊢
      rw [e']
      have e'' : ∀ (g : a ⟶ a) (l : c ⟶ c),
          ((g ⊗ₘ 𝟙 b) ⊗ₘ l) ≫ (β_ a b).hom ▷ c ≫ (α_ b a c).hom =
            (β_ a b).hom ▷ c ≫ (α_ b a c).hom ≫ b ◁ (g ⊗ₘ l) := fun g l => by
        rw [← tensorHom_id (β_ a b).hom c, tensorHom_comp_tensorHom_assoc,
          BraidedCategory.braiding_naturality, Category.comp_id, ← id_tensorHom b (g ⊗ₘ l),
          ← associator_naturality, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      have e''' := e'' (T.x.app a) (T.x.app c)
      rw [reassoc_of% e''']
      simp
    · rw [T.cutBraid_inD mu (b := c) (.inr h), cutBraid, cutBraid, twistPair, twistPair,
        T.x_tensor_right h]
      have e' := e (T.x.app a) (T.x.app b) (𝟙 c)
      simp only [tensorHom_id] at e'
      simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
        comp_whiskerRight, Functor.id_obj, Category.assoc] at e' ⊢
      rw [BraidedCategory.braiding_tensor_right_hom] at e' ⊢
      rw [e']
      simp
  have h₁ : T.cutAssoc lam a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
    rcases h with h | h | h
    exacts [T.cutAssoc_inD₁ lam h hb, T.cutAssoc_inD₂ lam ha h hc, T.cutAssoc_inD₃ lam hb h]
  have h₂ : T.cutAssoc lam b a c = T.cut.app ((b ⊗ a) ⊗ c) := by
    rcases h with h | h | h
    exacts [T.cutAssoc_inD₂ lam hb h hc, T.cutAssoc_inD₁ lam h ha, T.cutAssoc_inD₃ lam ha h]
  have h₃ : T.cutAssoc lam b c a = T.cut.app ((b ⊗ c) ⊗ a) := by
    rcases h with h | h | h
    exacts [T.cutAssoc_inD₃ lam hc h, T.cutAssoc_inD₁ lam h hc, T.cutAssoc_inD₂ lam hb h ha]
  rw [hexLeft, hexRight, h₁, h₂, h₃]
  calc _ = T.cut.app ((a ⊗ b) ⊗ c) ≫ T.cut.app ((a ⊗ b) ⊗ c) ≫
        (α_ a b c).hom ≫ T.cutBraid mu a (b ⊗ c) := by
        rw [T.cut_comp ((α_ a b c).hom ≫ T.cutBraid mu a (b ⊗ c))]
        simp
    _ = T.cut.app ((a ⊗ b) ⊗ c) ≫ (α_ a b c).hom ≫ T.cutBraid mu a (b ⊗ c) :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (T.cut_comp_cut _))
    _ = _ := by rw [key, reassoc_of% T.cut_comp (T.cutBraid mu a b ▷ c)]

/-- The second hexagon when an object is in `D`. -/
theorem cutBraid_hexagon'_inD {a b c : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c)
    (h : T.inD a ∨ T.inD b ∨ T.inD c) : T.hexLeft' lam mu a b c = T.hexRight' lam mu a b c := by
  have key : T.cutBraid mu (a ⊗ b) c ≫ (α_ c a b).inv =
      (α_ a b c).hom ≫ a ◁ T.cutBraid mu b c ≫ (α_ a c b).inv ≫ T.cutBraid mu a c ▷ b := by
    have e := tensorHom_braiding_tensor' (a := a) (b := b) (c := c)
    rcases h with h | h | h
    · rw [T.cutBraid_inD mu (b := c) (.inl h), cutBraid, cutBraid, twistPair, twistPair,
        T.x_tensor_left h]
      have e' := e (𝟙 a) (T.x.app b) (T.x.app c)
      simp only [id_tensorHom] at e'
      simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
        whiskerLeft_comp, Functor.id_obj, Category.assoc] at e' ⊢
      rw [BraidedCategory.braiding_tensor_left_hom] at e' ⊢
      rw [e']
      simp
    · rw [T.cutBraid_inD mu (a := b) (.inl h), cutBraid, cutBraid, twistPair, twistPair,
        T.x_tensor_right h]
      have e' := e (T.x.app a) (𝟙 b) (T.x.app c)
      simp only [tensorHom_id, id_tensorHom] at e'
      simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
        comp_whiskerRight, Functor.id_obj, Category.assoc] at e' ⊢
      rw [BraidedCategory.braiding_tensor_left_hom] at e' ⊢
      rw [e']
      have e'' : ∀ (g : a ⟶ a) (l : c ⟶ c),
          (g ⊗ₘ b ◁ l) ≫ a ◁ (β_ b c).hom ≫ (α_ a c b).inv =
            a ◁ (β_ b c).hom ≫ (α_ a c b).inv ≫ (g ⊗ₘ l) ▷ b := fun g l => by
        rw [← id_tensorHom b, ← id_tensorHom a (β_ b c).hom, tensorHom_comp_tensorHom_assoc,
          BraidedCategory.braiding_naturality, Category.comp_id, ← tensorHom_id (g ⊗ₘ l),
          ← associator_inv_naturality, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      have e''' := e'' (T.x.app a) (T.x.app c)
      rw [reassoc_of% e''']
      simp
    · rw [T.cutBraid_inD mu (.inr h), T.cutBraid_inD mu (.inr h), T.cutBraid_inD mu (.inr h),
        BraidedCategory.braiding_tensor_left_hom]
      simp
  have h₁ := T.cutAssocInv_inD lam ha hb hc h
  have h₂ := T.cutAssocInv_inD lam hc ha hb (by tauto)
  have h₃ := T.cutAssocInv_inD lam ha hc hb (by tauto)
  rw [hexLeft', hexRight', h₁, h₂, h₃]
  calc _ = T.cut.app ((a ⊗ b) ⊗ c) ≫ T.cut.app ((a ⊗ b) ⊗ c) ≫
        T.cutBraid mu (a ⊗ b) c ≫ (α_ c a b).inv := by
        rw [T.cut_comp (T.cutBraid mu (a ⊗ b) c ≫ (α_ c a b).inv)]
        simp
    _ = T.cut.app ((a ⊗ b) ⊗ c) ≫ T.cutBraid mu (a ⊗ b) c ≫ (α_ c a b).inv :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (T.cut_comp_cut _))
    _ = _ := by
        rw [key, reassoc_of% T.cut_comp (α_ a b c).hom,
          reassoc_of% T.cut_comp (a ◁ T.cutBraid mu b c),
          reassoc_of% T.cut_comp (α_ a c b).inv]

variable {τ k : R} (hT : T.IsCoherent τ k) (hmu : mu * mu = lam * k)
include hT hmu

/-- The first hexagon on three objects of `X`. -/
theorem cutBraid_hexagon_inX {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.hexLeft lam mu a b c = T.hexRight lam mu a b c := by
  have hA : (α_ a b c).hom ≫ (β_ a (b ⊗ c)).hom = cross₁₂ a b c ≫ cross₂₃ b a c := by
    simp [cross₁₂, cross₂₃, BraidedCategory.braiding_tensor_right_hom]
  have hσ : T.p₂₃ a b c ≫ cross₁₂ a b c ≫ cross₂₃ b a c =
      cross₁₂ a b c ≫ cross₂₃ b a c ≫ T.p₁₂ b c a := by
    rw [← hA, ← reassoc_of% hA, T.p₂₃_eq ha hb hc, T.p₁₂_eq hb hc ha]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, BraidedCategory.braiding_naturality_right,
      Functor.id_obj]
  have h₂₃ : T.p₂₃ b a c ≫ cross₂₃ b a c = cross₂₃ b a c ≫ T.p₂₃ b c a := by
    rw [cross₂₃, T.p₂₃_eq hb ha hc, T.p₂₃_eq hb hc ha]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    rw [app_comp]
  have hidem : T.p₂₃ a b c ≫ T.p₂₃ a b c = T.p₂₃ a b c := by
    rw [T.p₂₃_eq ha hb hc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    exact congrArg (fun m => (α_ a b c).hom ≫ a ◁ m ≫ (α_ a b c).inv) (T.d_comp_d _)
  have hB : T.p₂₃ a b c ≫ (α_ a b c).hom ≫ T.cutBraid mu a (b ⊗ c) =
      T.p₂₃ a b c ≫ cross₁₂ a b c ≫ cross₂₃ b a c := by
    have h0 : a ◁ T.d.app (b ⊗ c) ≫ (T.x.app a ⊗ₘ T.x.app (b ⊗ c)) = 0 := by
      have h := T.d_comp_x (b ⊗ c)
      simp only [Functor.id_obj] at h ⊢
      rw [← id_tensorHom, tensorHom_comp_tensorHom, h]
      simp
    simp only [Functor.id_obj] at h0
    rw [← hA, T.p₂₃_eq ha hb hc, cutBraid, twistPair]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.id_obj]
    rw [reassoc_of% h0]
    simp
  have hL : T.hexLeft lam mu a b c = (lam * lam * k) •
      (cross₁₂ a b c ≫ T.p₁₂ b a c ≫ T.p₂₃ b a c ≫ cross₂₃ b a c) := by
    calc T.hexLeft lam mu a b c = (lam * lam) • (T.p₁₂ a b c ≫ T.p₂₃ a b c ≫
          cross₁₂ a b c ≫ cross₂₃ b a c ≫ T.p₁₂ b c a ≫ T.p₂₃ b c a) := by
          rw [hexLeft, T.cutAssoc_inX lam ha hb hc, T.cutAssoc_inX lam hb hc ha]
          simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
          rw [reassoc_of% hB]
      _ = (lam * lam) • (T.p₁₂ a b c ≫ T.p₂₃ a b c ≫
          cross₁₂ a b c ≫ T.p₂₃ b a c ≫ cross₂₃ b a c) := by
          rw [← reassoc_of% hσ, reassoc_of% hidem, h₂₃]
      _ = _ := by
          rw [reassoc_of% hT.p₁₂_p₂₃_cross₁₂_p₂₃ a b c]
          simp only [Linear.smul_comp, smul_smul, Category.assoc]
  rw [hL, hexRight, T.cutAssoc_inX lam hb ha hc, T.cutBraid_inX mu ha hb,
    T.cutBraid_inX mu ha hc]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
  rw [show lam * lam * k = mu * lam * mu by linear_combination (-lam) * hmu]
  rfl

/-- The second hexagon on three objects of `X`. -/
theorem cutBraid_hexagon'_inX {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.hexLeft' lam mu a b c = T.hexRight' lam mu a b c := by
  have hA : (β_ (a ⊗ b) c).hom ≫ (α_ c a b).inv = cross₂₃ a b c ≫ cross₁₂ a c b := by
    simp [cross₁₂, cross₂₃, BraidedCategory.braiding_tensor_left_hom]
  have hσ : T.p₁₂ a b c ≫ cross₂₃ a b c ≫ cross₁₂ a c b =
      cross₂₃ a b c ≫ cross₁₂ a c b ≫ T.p₂₃ c a b := by
    rw [← hA, ← reassoc_of% hA, T.p₁₂_eq ha hb hc, T.p₂₃_eq hc ha hb]
    simp only [Iso.inv_hom_id_assoc, BraidedCategory.braiding_naturality_left_assoc,
      Functor.id_obj]
  have h₁₂ : T.p₁₂ a c b ≫ cross₁₂ a c b = cross₁₂ a c b ≫ T.p₁₂ c a b := by
    rw [cross₁₂, T.p₁₂_eq ha hc hb, T.p₁₂_eq hc ha hb, ← comp_whiskerRight, ← comp_whiskerRight,
      app_comp]
  have hidem : T.p₁₂ a b c ≫ T.p₁₂ a b c = T.p₁₂ a b c := by
    rw [T.p₁₂_eq ha hb hc, ← comp_whiskerRight]
    exact congrArg (· ▷ c) (T.d_comp_d _)
  have hB : T.p₁₂ a b c ≫ T.cutBraid mu (a ⊗ b) c ≫ (α_ c a b).inv =
      T.p₁₂ a b c ≫ cross₂₃ a b c ≫ cross₁₂ a c b := by
    have h0 : T.d.app (a ⊗ b) ▷ c ≫ (T.x.app (a ⊗ b) ⊗ₘ T.x.app c) = 0 := by
      have h := T.d_comp_x (a ⊗ b)
      simp only [Functor.id_obj] at h ⊢
      rw [← tensorHom_id, tensorHom_comp_tensorHom, h]
      simp
    simp only [Functor.id_obj] at h0
    rw [← hA, T.p₁₂_eq ha hb hc, cutBraid, twistPair]
    simp only [Category.assoc, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.id_obj]
    rw [reassoc_of% h0]
    simp
  have hL : T.hexLeft' lam mu a b c = (lam * lam * k) •
      (cross₂₃ a b c ≫ T.p₂₃ a c b ≫ T.p₁₂ a c b ≫ cross₁₂ a c b) := by
    calc T.hexLeft' lam mu a b c = (lam * lam) • (T.p₂₃ a b c ≫ T.p₁₂ a b c ≫
          cross₂₃ a b c ≫ cross₁₂ a c b ≫ T.p₂₃ c a b ≫ T.p₁₂ c a b) := by
          rw [hexLeft', T.cutAssocInv_inX lam ha hb hc, T.cutAssocInv_inX lam hc ha hb]
          simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
          rw [reassoc_of% hB]
      _ = (lam * lam) • (T.p₂₃ a b c ≫ T.p₁₂ a b c ≫
          cross₂₃ a b c ≫ T.p₁₂ a c b ≫ cross₁₂ a c b) := by
          rw [← reassoc_of% hσ, reassoc_of% hidem, h₁₂]
      _ = _ := by
          rw [reassoc_of% hT.p₂₃_p₁₂_cross₂₃_p₁₂ a b c]
          simp only [Linear.smul_comp, smul_smul, Category.assoc]
  rw [hL, hexRight', T.cutAssocInv_inX lam ha hc hb, T.cutBraid_inX mu hb hc,
    T.cutBraid_inX mu ha hc]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, cross₁₂, cross₂₃]
  rw [show lam * lam * k = mu * lam * mu by linear_combination (-lam) * hmu]

variable [IsIdempotentComplete Z]

/-- **The first hexagon.** -/
theorem cutBraid_hexagon {a b c : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c) :
    T.hexLeft lam mu a b c = T.hexRight lam mu a b c := by
  refine T.family_ext (Φ := tensorRight b ⋙ tensorRight c) (Ψ := tensorLeft (b ⊗ c))
    (f := fun a => T.hexLeft lam mu a b c) (g := fun a => T.hexRight lam mu a b c)
    (fun u => by simpa using T.hexLeft_naturality lam mu u (𝟙 b) (𝟙 c))
    (fun u => by simpa using T.hexRight_naturality lam mu u (𝟙 b) (𝟙 c))
    (fun a h => T.cutBraid_hexagon_inD lam mu (T.inCut_of_inD h) hb hc (.inl h))
    (fun a hxa => ?_) ha
  refine T.family_ext (Φ := tensorLeft a ⋙ tensorRight c) (Ψ := tensorRight c ⋙ tensorRight a)
    (f := fun b => T.hexLeft lam mu a b c) (g := fun b => T.hexRight lam mu a b c)
    (fun v => by simpa using T.hexLeft_naturality lam mu (𝟙 a) v (𝟙 c))
    (fun v => by simpa using T.hexRight_naturality lam mu (𝟙 a) v (𝟙 c))
    (fun b h => T.cutBraid_hexagon_inD lam mu (T.inCut_of_inX hxa) (T.inCut_of_inD h) hc
      (.inr (.inl h))) (fun b hxb => ?_) hb
  exact T.family_ext (Φ := tensorLeft (a ⊗ b)) (Ψ := tensorLeft b ⋙ tensorRight a)
    (f := fun c => T.hexLeft lam mu a b c) (g := fun c => T.hexRight lam mu a b c)
    (fun w => by simpa using T.hexLeft_naturality lam mu (𝟙 a) (𝟙 b) w)
    (fun w => by simpa using T.hexRight_naturality lam mu (𝟙 a) (𝟙 b) w)
    (fun c h => T.cutBraid_hexagon_inD lam mu (T.inCut_of_inX hxa) (T.inCut_of_inX hxb)
      (T.inCut_of_inD h) (.inr (.inr h)))
    (fun c hxc => T.cutBraid_hexagon_inX lam mu hT hmu hxa hxb hxc) hc

/-- **The second hexagon.** -/
theorem cutBraid_hexagon' {a b c : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c) :
    T.hexLeft' lam mu a b c = T.hexRight' lam mu a b c := by
  refine T.family_ext (Φ := tensorRight b ⋙ tensorRight c) (Ψ := tensorLeft c ⋙ tensorRight b)
    (f := fun a => T.hexLeft' lam mu a b c) (g := fun a => T.hexRight' lam mu a b c)
    (fun u => by simpa using T.hexLeft'_naturality lam mu u (𝟙 b) (𝟙 c))
    (fun u => by simpa using T.hexRight'_naturality lam mu u (𝟙 b) (𝟙 c))
    (fun a h => T.cutBraid_hexagon'_inD lam mu (T.inCut_of_inD h) hb hc (.inl h))
    (fun a hxa => ?_) ha
  refine T.family_ext (Φ := tensorLeft a ⋙ tensorRight c) (Ψ := tensorLeft (c ⊗ a))
    (f := fun b => T.hexLeft' lam mu a b c) (g := fun b => T.hexRight' lam mu a b c)
    (fun v => by simpa using T.hexLeft'_naturality lam mu (𝟙 a) v (𝟙 c))
    (fun v => by simpa using T.hexRight'_naturality lam mu (𝟙 a) v (𝟙 c))
    (fun b h => T.cutBraid_hexagon'_inD lam mu (T.inCut_of_inX hxa) (T.inCut_of_inD h) hc
      (.inr (.inl h))) (fun b hxb => ?_) hb
  exact T.family_ext (Φ := tensorLeft (a ⊗ b)) (Ψ := tensorRight a ⋙ tensorRight b)
    (f := fun c => T.hexLeft' lam mu a b c) (g := fun c => T.hexRight' lam mu a b c)
    (fun w => by simpa using T.hexLeft'_naturality lam mu (𝟙 a) (𝟙 b) w)
    (fun w => by simpa using T.hexRight'_naturality lam mu (𝟙 a) (𝟙 b) w)
    (fun c h => T.cutBraid_hexagon'_inD lam mu (T.inCut_of_inX hxa) (T.inCut_of_inX hxb)
      (T.inCut_of_inD h) (.inr (.inr h)))
    (fun c hxc => T.cutBraid_hexagon'_inX lam mu hT hmu hxa hxb hxc) hc

end Truncation

end HigherFusion
