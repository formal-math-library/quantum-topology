import Canon.Lemmas.ModularExtension.ChargedTruncation.Cut
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The twisted cut associator

On a product of three objects the two ways of cutting, `(a ⊗ b) ⊗ c` and `a ⊗ (b ⊗ c)`, give two
idempotents.  Their composite, multiplied by a scalar `lam` on the part of three objects of `X`,
is the associator of the cut tensor product.  It is one idempotent when an object is in `D`, it
commutes with the action of `D`, and so the pentagon reduces to four objects of `X`, where it is
the relation `p₁₂ p₂₃ p₁₂ = τ p₁₂` with `lam ^ 2 * τ = 1`.

* `HigherFusion.Truncation.cutAssoc`: the composite, an endomorphism of `(a ⊗ b) ⊗ c`.
* `HigherFusion.Truncation.cutAssoc_cancel`, `HigherFusion.Truncation.cutAssoc_cancel'`: it is
  invertible between the two cuts.
* `HigherFusion.Truncation.cutAssoc_pentagon`: the pentagon.
-/

universe w v u

namespace HigherFusion

open CategoryTheory MonoidalCategory

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z)

/-- Cutting to `(a ⊗ b) ⊗ c`. -/
def cutLeft (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c :=
  T.cut.app (a ⊗ b) ▷ c ≫ T.cut.app ((a ⊗ b) ⊗ c)

/-- Cutting to `a ⊗ (b ⊗ c)`. -/
def cutRight (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c :=
  (α_ a b c).hom ≫ (a ◁ T.cut.app (b ⊗ c) ≫ T.cut.app (a ⊗ b ⊗ c)) ≫ (α_ a b c).inv

/-- The projector to the part of three objects of `X`. -/
def xTriple (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c :=
  (T.x.app a ⊗ₘ T.x.app b) ⊗ₘ T.x.app c

section Scalar

variable {R : Type w} [CommRing R] [Linear R Z]

/-- The scalar `lam` on the part of three objects of `X`, `1` on the others. -/
def twistScalar (lam : R) (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c :=
  𝟙 _ + (lam - 1) • T.xTriple a b c

/-- The twisted composite of the two cuts of a product of three objects. -/
def cutAssoc (lam : R) (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c :=
  T.cutLeft a b c ≫ T.twistScalar lam a b c ≫ T.cutRight a b c

end Scalar

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- Cutting a product of three objects commutes with the associator. -/
theorem cut_assoc (a b c : Z) :
    (α_ a b c).hom ≫ T.cut.app (a ⊗ b ⊗ c) ≫ (α_ a b c).inv = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [← Category.assoc, app_comp]
  simp

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The first cut is natural. -/
theorem cutLeft_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.cutLeft a' b' c' = T.cutLeft a b c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
  have e : ((g ⊗ₘ h) ⊗ₘ l) ≫ T.cut.app (a' ⊗ b') ▷ c' =
      T.cut.app (a ⊗ b) ▷ c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (app_comp T.cut (g ⊗ₘ h)) (by simp)
  unfold cutLeft
  rw [reassoc_of% e]
  exact ((congrArg (T.cut.app (a ⊗ b) ▷ c ≫ ·) (app_comp T.cut ((g ⊗ₘ h) ⊗ₘ l))).trans
    (Category.assoc _ _ _).symm)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The second cut is natural. -/
theorem cutRight_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.cutRight a' b' c' = T.cutRight a b c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
  have e : (g ⊗ₘ (h ⊗ₘ l)) ≫ a' ◁ T.cut.app (b' ⊗ c') =
      a ◁ T.cut.app (b ⊗ c) ≫ (g ⊗ₘ (h ⊗ₘ l)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (by simp) (app_comp T.cut (h ⊗ₘ l))
  have e' : (g ⊗ₘ (h ⊗ₘ l)) ≫ T.cut.app (a' ⊗ b' ⊗ c') =
      T.cut.app (a ⊗ b ⊗ c) ≫ (g ⊗ₘ (h ⊗ₘ l)) := app_comp T.cut _
  unfold cutRight
  simp only [Category.assoc]
  rw [associator_naturality_assoc, reassoc_of% e, reassoc_of% e', associator_inv_naturality]

section Scalar

variable {R : Type w} [CommRing R] [Linear R Z] (lam : R)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The scalar is natural. -/
theorem twistScalar_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.twistScalar lam a' b' c' =
      T.twistScalar lam a b c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
  have e : ((g ⊗ₘ h) ⊗ₘ l) ≫ T.xTriple a' b' c' = T.xTriple a b c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
    simp only [xTriple, tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (congrArg₂ (· ⊗ₘ ·) (app_comp T.x g) (app_comp T.x h))
      (app_comp T.x l)
  simp only [twistScalar, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
    Linear.smul_comp, Category.comp_id, Category.id_comp]
  rw [e]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The twisted composite is natural. -/
theorem cutAssoc_naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    ((g ⊗ₘ h) ⊗ₘ l) ≫ T.cutAssoc lam a' b' c' = T.cutAssoc lam a b c ≫ ((g ⊗ₘ h) ⊗ₘ l) := by
  unfold cutAssoc
  rw [reassoc_of% T.cutLeft_naturality g h l, reassoc_of% T.twistScalar_naturality lam g h l,
    T.cutRight_naturality g h l]
  simp

end Scalar

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The projector to `X` commutes with an object of `D` on the left. -/
theorem x_tensor_left {e : Z} (he : T.inD e) (v : Z) : T.x.app (e ⊗ v) = e ◁ T.x.app v := by
  have h := T.whiskerRight_d_comp_x e v
  unfold inD at he
  rw [he] at h
  simp only [Functor.id_obj, id_whiskerRight, Category.id_comp, id_tensorHom] at h
  exact h

omit [MonoidalPreadditive Z] in
/-- The projector to `X` commutes with an object of `D` on the right. -/
theorem x_tensor_right {e : Z} (he : T.inD e) (v : Z) : T.x.app (v ⊗ e) = T.x.app v ▷ e := by
  rw [← cancel_mono (β_ v e).hom, ← app_comp, T.x_tensor_left he]
  exact (BraidedCategory.braiding_naturality_left (T.x.app v) e).symm

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The projector to `X` vanishes on `D`. -/
theorem x_eq_zero {a : Z} (ha : T.inD a) : T.x.app a = 0 :=
  calc T.x.app a = T.d.app a ≫ T.x.app a := by rw [ha]; exact (Category.id_comp _).symm
    _ = 0 := T.d_comp_x a

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- An object of `D` in the cut category is fixed by cutting. -/
theorem cut_eq_id {a : Z} (ha : T.inCut a) : T.cut.app a = 𝟙 a :=
  ha

omit [BraidedCategory Z] in
/-- With an object of `D` first, the first cut is the cut of the product. -/
theorem cutLeft_inD₁ {a b c : Z} (ha : T.inD a) (hb : T.inCut b) :
    T.cutLeft a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutLeft, T.cut_tensor_left ha, T.cut_eq_id hb]
  simp

/-- With an object of `D` in the middle, the first cut is the cut of the product. -/
theorem cutLeft_inD₂ {a b c : Z} (ha : T.inCut a) (hb : T.inD b) :
    T.cutLeft a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutLeft, T.cut_tensor_right hb, T.cut_eq_id ha]
  simp

/-- With an object of `D` last, the first cut is the cut of the product. -/
theorem cutLeft_inD₃ {a b c : Z} (hc : T.inD c) :
    T.cutLeft a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutLeft, ← T.cut_tensor_right hc]
  exact T.cut_comp_cut _

omit [BraidedCategory Z] in
/-- With an object of `D` first, the second cut is the cut of the product. -/
theorem cutRight_inD₁ {a b c : Z} (ha : T.inD a) :
    T.cutRight a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutRight, ← T.cut_tensor_left ha, ← T.cut_assoc a b c]
  exact congrArg (fun m => (α_ a b c).hom ≫ m ≫ (α_ a b c).inv) (T.cut_comp_cut _)

omit [BraidedCategory Z] in
/-- With an object of `D` in the middle, the second cut is the cut of the product. -/
theorem cutRight_inD₂ {a b c : Z} (hb : T.inD b) (hc : T.inCut c) :
    T.cutRight a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutRight, T.cut_tensor_left hb, T.cut_eq_id hc, ← T.cut_assoc a b c]
  simp

/-- With an object of `D` last, the second cut is the cut of the product. -/
theorem cutRight_inD₃ {a b c : Z} (hb : T.inCut b) (hc : T.inD c) :
    T.cutRight a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutRight, T.cut_tensor_right hc, T.cut_eq_id hb, ← T.cut_assoc a b c]
  simp

section Scalar

variable {R : Type w} [CommRing R] [Linear R Z] (lam : R)

omit [BraidedCategory Z] in
/-- The scalar is `1` when an object is in `D`. -/
theorem twistScalar_inD {a b c : Z} (h : T.inD a ∨ T.inD b ∨ T.inD c) :
    T.twistScalar lam a b c = 𝟙 _ := by
  rcases h with h | h | h <;> simp [twistScalar, xTriple, T.x_eq_zero h]

omit [BraidedCategory Z] in
/-- The twisted composite is the cut of the product when the first object is in `D`. -/
theorem cutAssoc_inD₁ {a b c : Z} (ha : T.inD a) (hb : T.inCut b) :
    T.cutAssoc lam a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutAssoc, T.twistScalar_inD lam (.inl ha), T.cutLeft_inD₁ ha hb, T.cutRight_inD₁ ha,
    Category.id_comp]
  exact T.cut_comp_cut _

/-- The twisted composite is the cut of the product when the middle object is in `D`. -/
theorem cutAssoc_inD₂ {a b c : Z} (ha : T.inCut a) (hb : T.inD b) (hc : T.inCut c) :
    T.cutAssoc lam a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutAssoc, T.twistScalar_inD lam (.inr (.inl hb)), T.cutLeft_inD₂ ha hb,
    T.cutRight_inD₂ hb hc, Category.id_comp]
  exact T.cut_comp_cut _

/-- The twisted composite is the cut of the product when the last object is in `D`. -/
theorem cutAssoc_inD₃ {a b c : Z} (hb : T.inCut b) (hc : T.inD c) :
    T.cutAssoc lam a b c = T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutAssoc, T.twistScalar_inD lam (.inr (.inr hc)), T.cutLeft_inD₃ hc,
    T.cutRight_inD₃ hb hc, Category.id_comp]
  exact T.cut_comp_cut _

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- Cutting is natural, in composed form. -/
theorem cut_comp {a b : Z} (g : a ⟶ b) : T.cut.app a ≫ g = g ≫ T.cut.app b :=
  (app_comp T.cut g).symm

variable [MonoidalLinear R Z]

omit [BraidedCategory Z] in
/-- The twisted composite commutes with an object of `D` on the left. -/
theorem cutAssoc_slide_left {e : Z} (he : T.inD e) (a b c : Z) :
    T.cutAssoc lam (e ⊗ a) b c ≫ (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom =
      ((α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom) ≫ e ◁ T.cutAssoc lam a b c := by
  have hL : T.cutLeft (e ⊗ a) b c ≫ (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom =
      ((α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom) ≫ e ◁ T.cutLeft a b c := by
    have h : T.cut.app ((e ⊗ a) ⊗ b) ≫ (α_ e a b).hom =
        (α_ e a b).hom ≫ e ◁ T.cut.app (a ⊗ b) := by
      rw [← T.cut_tensor_left he]; exact T.cut_comp _
    simp only [cutLeft, whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% T.cut_comp ((α_ e a b).hom ▷ c), T.cut_comp (α_ e (a ⊗ b) c).hom,
      T.cut_tensor_left he, ← comp_whiskerRight_assoc, h]
    monoidal
  have hR : T.cutRight (e ⊗ a) b c ≫ (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom =
      ((α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom) ≫ e ◁ T.cutRight a b c := by
    simp only [cutRight, whiskerLeft_comp, Category.assoc]
    have h : T.cut.app ((e ⊗ a) ⊗ b ⊗ c) ≫ (α_ e a (b ⊗ c)).hom =
        (α_ e a (b ⊗ c)).hom ≫ e ◁ T.cut.app (a ⊗ b ⊗ c) := by
      rw [← T.cut_tensor_left he]; exact T.cut_comp _
    have h' : T.cut.app ((e ⊗ a) ⊗ b ⊗ c) =
        (α_ e a (b ⊗ c)).hom ≫ e ◁ T.cut.app (a ⊗ b ⊗ c) ≫ (α_ e a (b ⊗ c)).inv := by
      rw [← reassoc_of% h]; simp
    rw [h']
    have gen : ∀ (u : b ⊗ c ⟶ b ⊗ c) (t : a ⊗ b ⊗ c ⟶ a ⊗ b ⊗ c),
        (α_ (e ⊗ a) b c).hom ≫ (e ⊗ a) ◁ u ≫
          ((α_ e a (b ⊗ c)).hom ≫ e ◁ t ≫ (α_ e a (b ⊗ c)).inv) ≫
          (α_ (e ⊗ a) b c).inv ≫ (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom =
        (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom ≫ e ◁ (α_ a b c).hom ≫ e ◁ a ◁ u ≫
          e ◁ t ≫ e ◁ (α_ a b c).inv := fun u t => by monoidal
    exact gen _ _
  have hS : T.twistScalar lam (e ⊗ a) b c ≫ (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom =
      ((α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom) ≫ e ◁ T.twistScalar lam a b c := by
    have hx : T.xTriple (e ⊗ a) b c ≫ (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom =
        ((α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom) ≫ e ◁ T.xTriple a b c := by
      have gen : ∀ (f : a ⟶ a) (g : b ⟶ b) (l : c ⟶ c),
          ((e ◁ f ⊗ₘ g) ⊗ₘ l) ≫ (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom =
            ((α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom) ≫ e ◁ ((f ⊗ₘ g) ⊗ₘ l) :=
        fun f g l => by monoidal
      simp only [xTriple, T.x_tensor_left he]
      exact gen _ _ _
    simp only [twistScalar, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp, hx]
    simp
  simp only [cutAssoc, Category.assoc, whiskerLeft_comp] at hL hR hS ⊢
  rw [hR, reassoc_of% hS, reassoc_of% hL]

omit [MonoidalLinear R Z] in
/-- The twisted composite commutes with an object of `D` between the first two. -/
theorem cutAssoc_slide_middle {e : Z} (he : T.inD e) (a b c : Z) :
    T.cutAssoc lam (a ⊗ e) b c ≫ (α_ a e b).hom ▷ c =
      (α_ a e b).hom ▷ c ≫ T.cutAssoc lam a (e ⊗ b) c := by
  have hL : T.cutLeft (a ⊗ e) b c ≫ (α_ a e b).hom ▷ c =
      (α_ a e b).hom ▷ c ≫ T.cutLeft a (e ⊗ b) c := by
    simp only [cutLeft, Category.assoc]
    rw [T.cut_comp ((α_ a e b).hom ▷ c), ← comp_whiskerRight_assoc, T.cut_comp (α_ a e b).hom,
      comp_whiskerRight_assoc]
  have hR : T.cutRight (a ⊗ e) b c ≫ (α_ a e b).hom ▷ c =
      (α_ a e b).hom ▷ c ≫ T.cutRight a (e ⊗ b) c := by
    have h : a ◁ T.cut.app ((e ⊗ b) ⊗ c) =
        a ◁ (α_ e b c).hom ≫ a ◁ e ◁ T.cut.app (b ⊗ c) ≫ a ◁ (α_ e b c).inv := by
      rw [← T.cut_tensor_left he, ← whiskerLeft_comp, ← whiskerLeft_comp, T.cut_assoc]
    have h' : T.cut.app ((a ⊗ e) ⊗ b ⊗ c) =
        ((α_ (a ⊗ e) b c).inv ≫ (α_ a e b).hom ▷ c ≫ (α_ a (e ⊗ b) c).hom) ≫
          T.cut.app (a ⊗ (e ⊗ b) ⊗ c) ≫
          ((α_ a (e ⊗ b) c).inv ≫ (α_ a e b).inv ▷ c ≫ (α_ (a ⊗ e) b c).hom) := by
      rw [← Category.assoc, ← T.cut_comp]
      simp
    have gen : ∀ (u : b ⊗ c ⟶ b ⊗ c) (t : a ⊗ (e ⊗ b) ⊗ c ⟶ a ⊗ (e ⊗ b) ⊗ c),
        (α_ (a ⊗ e) b c).hom ≫ (a ⊗ e) ◁ u ≫
          (((α_ (a ⊗ e) b c).inv ≫ (α_ a e b).hom ▷ c ≫ (α_ a (e ⊗ b) c).hom) ≫ t ≫
            ((α_ a (e ⊗ b) c).inv ≫ (α_ a e b).inv ▷ c ≫ (α_ (a ⊗ e) b c).hom)) ≫
          (α_ (a ⊗ e) b c).inv ≫ (α_ a e b).hom ▷ c =
        (α_ a e b).hom ▷ c ≫ (α_ a (e ⊗ b) c).hom ≫ a ◁ (α_ e b c).hom ≫ a ◁ e ◁ u ≫
          a ◁ (α_ e b c).inv ≫ t ≫ (α_ a (e ⊗ b) c).inv := fun u t => by monoidal
    simp only [cutRight, Category.assoc, h]
    rw [h']
    exact gen _ _
  have hS : T.twistScalar lam (a ⊗ e) b c ≫ (α_ a e b).hom ▷ c =
      (α_ a e b).hom ▷ c ≫ T.twistScalar lam a (e ⊗ b) c := by
    have hx : T.xTriple (a ⊗ e) b c ≫ (α_ a e b).hom ▷ c =
        (α_ a e b).hom ▷ c ≫ T.xTriple a (e ⊗ b) c := by
      have gen : ∀ (f : a ⟶ a) (g : b ⟶ b) (l : c ⟶ c),
          ((f ▷ e ⊗ₘ g) ⊗ₘ l) ≫ (α_ a e b).hom ▷ c =
            (α_ a e b).hom ▷ c ≫ ((f ⊗ₘ e ◁ g) ⊗ₘ l) := fun f g l => by
        rw [← tensorHom_id f e, ← id_tensorHom e g, ← tensorHom_id (α_ a e b).hom c,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, associator_naturality]
        simp
      simp only [xTriple, T.x_tensor_right he, T.x_tensor_left he]
      exact gen _ _ _
    simp only [twistScalar, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
      Linear.smul_comp, hx]
    simp
  simp only [cutAssoc, Category.assoc]
  rw [hR, reassoc_of% hS, reassoc_of% hL]

omit [MonoidalLinear R Z] in
/-- The twisted composite commutes with an object of `D` between the last two. -/
theorem cutAssoc_slide_middle' {e : Z} (he : T.inD e) (a b c : Z) :
    T.cutAssoc lam a (b ⊗ e) c ≫
        ((α_ a (b ⊗ e) c).hom ≫ a ◁ (α_ b e c).hom ≫ (α_ a b (e ⊗ c)).inv) =
      ((α_ a (b ⊗ e) c).hom ≫ a ◁ (α_ b e c).hom ≫ (α_ a b (e ⊗ c)).inv) ≫
        T.cutAssoc lam a b (e ⊗ c) := by
  let W := (α_ a (b ⊗ e) c).hom ≫ a ◁ (α_ b e c).hom ≫ (α_ a b (e ⊗ c)).inv
  have hL : T.cutLeft a (b ⊗ e) c ≫ W = W ≫ T.cutLeft a b (e ⊗ c) := by
    have h : T.cut.app (a ⊗ b ⊗ e) =
        (α_ a b e).inv ≫ T.cut.app (a ⊗ b) ▷ e ≫ (α_ a b e).hom := by
      rw [← T.cut_tensor_right he, ← T.cut_assoc]; simp
    have gen : ∀ (u : a ⊗ b ⟶ a ⊗ b) (t : (a ⊗ b) ⊗ e ⊗ c ⟶ (a ⊗ b) ⊗ e ⊗ c),
        ((α_ a b e).inv ≫ u ▷ e ≫ (α_ a b e).hom) ▷ c ≫ W ≫ t = W ≫ u ▷ (e ⊗ c) ≫ t :=
      fun u t => by simp only [W]; monoidal
    simp only [cutLeft, Category.assoc]
    rw [T.cut_comp W, h]
    exact gen _ _
  have hR : T.cutRight a (b ⊗ e) c ≫ W = W ≫ T.cutRight a b (e ⊗ c) := by
    have h : T.cut.app ((b ⊗ e) ⊗ c) =
        (α_ b e c).hom ≫ T.cut.app (b ⊗ e ⊗ c) ≫ (α_ b e c).inv := (T.cut_assoc b e c).symm
    have h' : T.cut.app (a ⊗ (b ⊗ e) ⊗ c) =
        a ◁ (α_ b e c).hom ≫ T.cut.app (a ⊗ b ⊗ e ⊗ c) ≫ a ◁ (α_ b e c).inv := by
      rw [← Category.assoc, ← T.cut_comp, Category.assoc, ← whiskerLeft_comp]
      simp
    have gen : ∀ (u : b ⊗ e ⊗ c ⟶ b ⊗ e ⊗ c) (t : a ⊗ b ⊗ e ⊗ c ⟶ a ⊗ b ⊗ e ⊗ c),
        (α_ a (b ⊗ e) c).hom ≫ a ◁ ((α_ b e c).hom ≫ u ≫ (α_ b e c).inv) ≫
          (a ◁ (α_ b e c).hom ≫ t ≫ a ◁ (α_ b e c).inv) ≫ (α_ a (b ⊗ e) c).inv ≫ W =
        W ≫ (α_ a b (e ⊗ c)).hom ≫ a ◁ u ≫ t ≫ (α_ a b (e ⊗ c)).inv :=
      fun u t => by simp only [W]; monoidal
    simp only [cutRight, Category.assoc]
    rw [h, h']
    exact gen _ _
  have hS : T.twistScalar lam a (b ⊗ e) c ≫ W = W ≫ T.twistScalar lam a b (e ⊗ c) := by
    have hx : T.xTriple a (b ⊗ e) c ≫ W = W ≫ T.xTriple a b (e ⊗ c) := by
      have gen : ∀ (f : a ⟶ a) (g : b ⟶ b) (l : c ⟶ c),
          ((f ⊗ₘ g ▷ e) ⊗ₘ l) ≫ W = W ≫ ((f ⊗ₘ g) ⊗ₘ e ◁ l) := fun f g l => by
        simp only [W, ← tensorHom_id g e, ← id_tensorHom e l, ← id_tensorHom a (α_ b e c).hom,
          Category.assoc]
        rw [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, associator_naturality,
          ← associator_inv_naturality]
        simp [-MonoidalCategory.id_tensorHom]
      simp only [xTriple, T.x_tensor_right he, T.x_tensor_left he]
      exact gen _ _ _
    simp only [twistScalar, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
      Linear.smul_comp, hx]
    simp
  change T.cutAssoc lam a (b ⊗ e) c ≫ W = W ≫ T.cutAssoc lam a b (e ⊗ c)
  simp only [cutAssoc, Category.assoc]
  rw [hR, reassoc_of% hS, reassoc_of% hL]

/-- The twisted composite commutes with an object of `D` on the right. -/
theorem cutAssoc_slide_right {e : Z} (he : T.inD e) (a b c : Z) :
    T.cutAssoc lam a b (c ⊗ e) ≫ (α_ (a ⊗ b) c e).inv =
      (α_ (a ⊗ b) c e).inv ≫ T.cutAssoc lam a b c ▷ e := by
  have hL : T.cutLeft a b (c ⊗ e) ≫ (α_ (a ⊗ b) c e).inv =
      (α_ (a ⊗ b) c e).inv ≫ T.cutLeft a b c ▷ e := by
    simp only [cutLeft, Category.assoc, comp_whiskerRight]
    rw [T.cut_comp (α_ (a ⊗ b) c e).inv, T.cut_tensor_right he]
    monoidal
  have hR : T.cutRight a b (c ⊗ e) ≫ (α_ (a ⊗ b) c e).inv =
      (α_ (a ⊗ b) c e).inv ≫ T.cutRight a b c ▷ e := by
    have h : T.cut.app (b ⊗ c ⊗ e) =
        (α_ b c e).inv ≫ T.cut.app (b ⊗ c) ▷ e ≫ (α_ b c e).hom := by
      rw [← T.cut_tensor_right he, ← T.cut_assoc]; simp
    let V := a ◁ (α_ b c e).inv ≫ (α_ a (b ⊗ c) e).inv
    have h' : T.cut.app (a ⊗ b ⊗ c ⊗ e) =
        V ≫ T.cut.app (a ⊗ b ⊗ c) ▷ e ≫ (α_ a (b ⊗ c) e).hom ≫ a ◁ (α_ b c e).hom := by
      rw [← T.cut_tensor_right he, ← Category.assoc V, ← T.cut_comp V]
      simp [V]
    have gen : ∀ (u : b ⊗ c ⟶ b ⊗ c) (t : a ⊗ b ⊗ c ⟶ a ⊗ b ⊗ c),
        (α_ a b (c ⊗ e)).hom ≫ a ◁ ((α_ b c e).inv ≫ u ▷ e ≫ (α_ b c e).hom) ≫
          (V ≫ t ▷ e ≫ (α_ a (b ⊗ c) e).hom ≫ a ◁ (α_ b c e).hom) ≫
          (α_ a b (c ⊗ e)).inv ≫ (α_ (a ⊗ b) c e).inv =
        (α_ (a ⊗ b) c e).inv ≫ (α_ a b c).hom ▷ e ≫ (a ◁ u) ▷ e ≫ t ▷ e ≫
          (α_ a b c).inv ▷ e := fun u t => by simp only [V]; monoidal
    simp only [cutRight, Category.assoc, comp_whiskerRight]
    rw [h, h']
    exact gen _ _
  have hS : T.twistScalar lam a b (c ⊗ e) ≫ (α_ (a ⊗ b) c e).inv =
      (α_ (a ⊗ b) c e).inv ≫ T.twistScalar lam a b c ▷ e := by
    have hx : T.xTriple a b (c ⊗ e) ≫ (α_ (a ⊗ b) c e).inv =
        (α_ (a ⊗ b) c e).inv ≫ T.xTriple a b c ▷ e := by
      have gen : ∀ (f : a ⊗ b ⟶ a ⊗ b) (l : c ⟶ c),
          (f ⊗ₘ l ▷ e) ≫ (α_ (a ⊗ b) c e).inv = (α_ (a ⊗ b) c e).inv ≫ (f ⊗ₘ l) ▷ e :=
        fun f l => by
          rw [← tensorHom_id l e, ← tensorHom_id (f ⊗ₘ l) e, associator_inv_naturality]
      simp only [xTriple, T.x_tensor_right he]
      exact gen _ _
    simp only [twistScalar, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp, hx]
    simp
  simp only [cutAssoc, Category.assoc, comp_whiskerRight]
  rw [hR, reassoc_of% hS, reassoc_of% hL]

end Scalar

omit [BraidedCategory Z] in
/-- The projector to `D` on the first factor turns cutting into cutting the second. -/
theorem d_whiskerRight_cut (v w : Z) :
    T.d.app v ▷ w ≫ T.cut.app (v ⊗ w) = T.d.app v ⊗ₘ T.cut.app w := by
  have h1 := T.whiskerRight_d_comp_d v w
  have h2 := T.whiskerRight_d_comp_x v w
  simp only [cut_app, Functor.id_obj, Preadditive.comp_add, MonoidalPreadditive.tensor_add] at h1 h2 ⊢
  rw [h1, h2]

/-- The projector to `D` on the second factor turns cutting into cutting the first. -/
theorem d_whiskerLeft_cut (v w : Z) :
    v ◁ T.d.app w ≫ T.cut.app (v ⊗ w) = T.cut.app v ⊗ₘ T.d.app w := by
  rw [← cancel_mono (β_ v w).hom, Category.assoc, T.cut_comp]
  exact (BraidedCategory.braiding_naturality_right_assoc v (T.d.app w) _).trans
    ((congrArg ((β_ v w).hom ≫ ·) (T.d_whiskerRight_cut w v)).trans
      (BraidedCategory.braiding_naturality (T.cut.app v) (T.d.app w)).symm)

omit [BraidedCategory Z] in
/-- Three objects of `X`: the first cut is `p₁₂`. -/
theorem cutLeft_inX {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.cutLeft a b c = T.p₁₂ a b c := by
  rw [cutLeft, T.cut_tensor_inX ha hb, T.p₁₂_eq ha hb hc, T.d_whiskerRight_cut,
    T.cut_eq_id (T.inCut_of_inX hc)]
  exact tensorHom_id _ _

/-- Three objects of `X`: the second cut is `p₂₃`. -/
theorem cutRight_inX {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.cutRight a b c = T.p₂₃ a b c := by
  rw [cutRight, T.cut_tensor_inX hb hc, T.p₂₃_eq ha hb hc, T.d_whiskerLeft_cut,
    T.cut_eq_id (T.inCut_of_inX ha)]
  exact congrArg (fun m => (α_ a b c).hom ≫ m ≫ (α_ a b c).inv) (id_tensorHom _ _)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The cut of the product commutes with every family of natural endomorphisms. -/
theorem cut_commute {a : Z} (g : a ⟶ a) : g ≫ T.cut.app a = T.cut.app a ≫ g :=
  app_comp T.cut g

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The first cut starts with the cut of the first two. -/
theorem cut_cutLeft (a b c : Z) :
    T.cut.app (a ⊗ b) ▷ c ≫ T.cutLeft a b c = T.cutLeft a b c := by
  rw [cutLeft, ← Category.assoc, ← comp_whiskerRight]
  exact congrArg (fun m => m ▷ c ≫ T.cut.app ((a ⊗ b) ⊗ c)) (T.cut_comp_cut _)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The second cut ends with the cut of the last two. -/
theorem cutRight_cut (a b c : Z) :
    T.cutRight a b c ≫ (α_ a b c).hom ≫ a ◁ T.cut.app (b ⊗ c) =
      T.cutRight a b c ≫ (α_ a b c).hom := by
  simp only [cutRight, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [T.cut_comp, ← whiskerLeft_comp_assoc]
  exact congrArg (fun m => (α_ a b c).hom ≫ a ◁ m ≫ T.cut.app (a ⊗ b ⊗ c)) (T.cut_comp_cut _)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- Two families that are natural agree on the cut category when they agree on `D` and on
`X`. -/
theorem family_ext [IsIdempotentComplete Z] {Φ Ψ : Z ⥤ Z} [Φ.Additive]
    {f g : ∀ a, Φ.obj a ⟶ Ψ.obj a}
    (hf : ∀ {a a' : Z} (h : a ⟶ a'), Φ.map h ≫ f a' = f a ≫ Ψ.map h)
    (hg : ∀ {a a' : Z} (h : a ⟶ a'), Φ.map h ≫ g a' = g a ≫ Ψ.map h)
    (hD : ∀ a, T.inD a → f a = g a) (hX : ∀ a, T.inX a → f a = g a) {a : Z} (ha : T.inCut a) :
    f a = g a := by
  obtain ⟨a₀, a₁, i₀, r₀, i₁, r₁, h₀, h₁, e⟩ := T.exists_parts ha
  rw [← Category.id_comp (f a), ← Category.id_comp (g a), ← Φ.map_id, ← e, Φ.map_add, Φ.map_comp,
    Φ.map_comp, Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, hf, hf, hg, hg, hD a₀ h₀, hX a₁ h₁]

section Scalar

variable {R : Type w} [CommRing R] [Linear R Z] (lam : R)

omit [BraidedCategory Z] in
/-- The twisted composite with the first object in `D`, the second any. -/
theorem cutAssoc_inD₁' {a : Z} (ha : T.inD a) (b c : Z) :
    T.cutAssoc lam a b c = (a ◁ T.cut.app b) ▷ c ≫ T.cut.app ((a ⊗ b) ⊗ c) := by
  rw [cutAssoc, T.twistScalar_inD lam (.inl ha), T.cutRight_inD₁ ha, cutLeft, T.cut_tensor_left ha,
    Category.id_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (T.cut_comp_cut _)

/-- The twisted composite with the middle object in `D`, the others any. -/
theorem cutAssoc_inD₂' {b : Z} (hb : T.inD b) (a c : Z) :
    T.cutAssoc lam a b c =
      ((T.cut.app a ▷ b) ⊗ₘ T.cut.app c) ≫ T.cut.app ((a ⊗ b) ⊗ c) := by
  have h : T.cutRight a b c = (a ⊗ b) ◁ T.cut.app c ≫ T.cut.app ((a ⊗ b) ⊗ c) := by
    rw [cutRight, T.cut_tensor_left hb, ← T.cut_assoc a b c]
    have gen : ∀ (u : c ⟶ c) (t : a ⊗ b ⊗ c ⟶ a ⊗ b ⊗ c),
        (α_ a b c).hom ≫ (a ◁ b ◁ u ≫ t) ≫ (α_ a b c).inv =
          (a ⊗ b) ◁ u ≫ (α_ a b c).hom ≫ t ≫ (α_ a b c).inv := fun u t => by monoidal
    exact gen _ _
  rw [cutAssoc, T.twistScalar_inD lam (.inr (.inl hb)), h, cutLeft, T.cut_tensor_right hb,
    Category.id_comp, Category.assoc, ← reassoc_of% T.cut_commute ((a ⊗ b) ◁ T.cut.app c),
    tensorHom_def, Category.assoc]
  exact congrArg (fun m => _ ≫ _ ≫ m) (T.cut_comp_cut _)

/-- The twisted composite with the last object in `D`, the second any. -/
theorem cutAssoc_inD₃' {c : Z} (hc : T.inD c) (a b : Z) :
    T.cutAssoc lam a b c = (a ◁ T.cut.app b) ▷ c ≫ T.cut.app ((a ⊗ b) ⊗ c) := by
  have h : T.cutRight a b c = (a ◁ T.cut.app b) ▷ c ≫ T.cut.app ((a ⊗ b) ⊗ c) := by
    rw [cutRight, T.cut_tensor_right hc, ← T.cut_assoc a b c]
    simp
  rw [cutAssoc, T.twistScalar_inD lam (.inr (.inr hc)), T.cutLeft_inD₃ hc, h, Category.id_comp,
    ← reassoc_of% T.cut_commute ((a ◁ T.cut.app b) ▷ c)]
  exact congrArg (_ ≫ ·) (T.cut_comp_cut _)

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The twisted composite starts with the cut of the first two. -/
theorem cut_cutAssoc (a b c : Z) :
    T.cut.app (a ⊗ b) ▷ c ≫ T.cutAssoc lam a b c = T.cutAssoc lam a b c := by
  rw [cutAssoc, reassoc_of% T.cut_cutLeft a b c]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The twisted composite ends with the cut of the last two. -/
theorem cutAssoc_cut (a b c : Z) :
    T.cutAssoc lam a b c ≫ (α_ a b c).hom ≫ a ◁ T.cut.app (b ⊗ c) =
      T.cutAssoc lam a b c ≫ (α_ a b c).hom := by
  simp only [cutAssoc, Category.assoc, T.cutRight_cut]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The twisted composite absorbs the cut of the product. -/
theorem cutAssoc_cut_total (a b c : Z) :
    T.cutAssoc lam a b c ≫ T.cut.app ((a ⊗ b) ⊗ c) = T.cutAssoc lam a b c := by
  have h : T.cutLeft a b c ≫ T.cut.app ((a ⊗ b) ⊗ c) = T.cutLeft a b c := by
    rw [cutLeft, Category.assoc]
    exact congrArg (_ ≫ ·) (T.cut_comp_cut _)
  rw [cutAssoc, T.cut_commute, ← reassoc_of% T.cut_commute (T.cutLeft a b c), reassoc_of% h]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The scalar on three objects of `X`. -/
theorem twistScalar_inX {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.twistScalar lam a b c = lam • 𝟙 _ := by
  unfold inX at ha hb hc
  rw [twistScalar, xTriple, ha, hb, hc]
  simp [sub_smul]

/-- The twisted composite on three objects of `X`. -/
theorem cutAssoc_inX {a b c : Z} (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
    T.cutAssoc lam a b c = lam • (T.p₁₂ a b c ≫ T.p₂₃ a b c) := by
  rw [cutAssoc, T.twistScalar_inX lam ha hb hc, T.cutLeft_inX ha hb hc, T.cutRight_inX ha hb hc]
  simp

variable [IsIdempotentComplete Z]

omit [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- The projector to `D` factors through an object of `D`. -/
theorem exists_d_factor (v : Z) :
    ∃ (v₀ : Z) (r : v ⟶ v₀) (i : v₀ ⟶ v), T.inD v₀ ∧ r ≫ i = T.d.app v := by
  obtain ⟨v₀, i, r, h, e⟩ := IsIdempotentComplete.idempotents_split v _ (T.d_comp_d v)
  refine ⟨v₀, r, i, ?_, e⟩
  calc T.d.app v₀ = (T.d.app v₀ ≫ i) ≫ r := by
        exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h.symm).trans
          (Category.assoc _ _ _).symm)
    _ = i ≫ (r ≫ i) ≫ r := by rw [← app_comp, e, Category.assoc]
    _ = 𝟙 v₀ := by simp [h]

omit [BraidedCategory Z] in
/-- Two natural families on triples agree on the cut category when they agree when an object is
in `D` and on three objects of `X`. -/
theorem family_ext₃ {f g : ∀ a b c : Z, (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c}
    (hf : ∀ {a a' b b' c c' : Z} (u : a ⟶ a') (v : b ⟶ b') (w : c ⟶ c'),
      ((u ⊗ₘ v) ⊗ₘ w) ≫ f a' b' c' = f a b c ≫ ((u ⊗ₘ v) ⊗ₘ w))
    (hg : ∀ {a a' b b' c c' : Z} (u : a ⟶ a') (v : b ⟶ b') (w : c ⟶ c'),
      ((u ⊗ₘ v) ⊗ₘ w) ≫ g a' b' c' = g a b c ≫ ((u ⊗ₘ v) ⊗ₘ w))
    (hD : ∀ a b c, T.inCut a → T.inCut b → T.inCut c → T.inD a ∨ T.inD b ∨ T.inD c →
      f a b c = g a b c)
    (hX : ∀ a b c, T.inX a → T.inX b → T.inX c → f a b c = g a b c)
    {a b c : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c) : f a b c = g a b c := by
  refine T.family_ext (Φ := tensorRight b ⋙ tensorRight c) (Ψ := tensorRight b ⋙ tensorRight c)
    (f := fun a => f a b c) (g := fun a => g a b c)
    (fun u => by simpa using hf u (𝟙 b) (𝟙 c)) (fun u => by simpa using hg u (𝟙 b) (𝟙 c))
    (fun a h => hD a b c (T.inCut_of_inD h) hb hc (.inl h)) (fun a hxa => ?_) ha
  refine T.family_ext (Φ := tensorLeft a ⋙ tensorRight c) (Ψ := tensorLeft a ⋙ tensorRight c)
    (f := fun b => f a b c) (g := fun b => g a b c)
    (fun v => by simpa using hf (𝟙 a) v (𝟙 c)) (fun v => by simpa using hg (𝟙 a) v (𝟙 c))
    (fun b h => hD a b c (T.inCut_of_inX hxa) (T.inCut_of_inD h) hc (.inr (.inl h)))
    (fun b hxb => ?_) hb
  exact T.family_ext (Φ := tensorLeft (a ⊗ b)) (Ψ := tensorLeft (a ⊗ b))
    (f := fun c => f a b c) (g := fun c => g a b c)
    (fun w => by simpa using hf (𝟙 a) (𝟙 b) w) (fun w => by simpa using hg (𝟙 a) (𝟙 b) w)
    (fun c h => hD a b c (T.inCut_of_inX hxa) (T.inCut_of_inX hxb) (T.inCut_of_inD h)
      (.inr (.inr h))) (fun c hxc => hX a b c hxa hxb hxc) hc

variable {τ k : R} (hT : T.IsCoherent τ k) (hlam : lam * lam * τ = 1)
include hT hlam

/-- The twisted composite followed by its inverse is the first cut. -/
theorem cutAssoc_cancel {a b c : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c) :
    T.cutAssoc lam a b c ≫ T.twistScalar lam a b c ≫ T.cutLeft a b c = T.cutLeft a b c := by
  refine T.family_ext₃ (f := fun a b c =>
      T.cutAssoc lam a b c ≫ T.twistScalar lam a b c ≫ T.cutLeft a b c)
    (g := fun a b c => T.cutLeft a b c) ?_ T.cutLeft_naturality ?_ ?_ ha hb hc
  · intro a a' b b' c c' u v w
    rw [reassoc_of% T.cutAssoc_naturality lam u v w,
      reassoc_of% T.twistScalar_naturality lam u v w, T.cutLeft_naturality u v w]
    simp
  · intro a b c ha hb hc h
    rw [T.twistScalar_inD lam h, Category.id_comp]
    rcases h with h | h | h
    · rw [T.cutAssoc_inD₁ lam h hb, T.cutLeft_inD₁ h hb]
      exact T.cut_comp_cut _
    · rw [T.cutAssoc_inD₂ lam ha h hc, T.cutLeft_inD₂ ha h]
      exact T.cut_comp_cut _
    · rw [T.cutAssoc_inD₃ lam hb h, T.cutLeft_inD₃ h]
      exact T.cut_comp_cut _
  · intro a b c ha hb hc
    rw [T.cutAssoc_inX lam ha hb hc, T.twistScalar_inX lam ha hb hc, T.cutLeft_inX ha hb hc]
    simp [hT.p₁₂_p₂₃_p₁₂, smul_smul, ← mul_assoc, hlam]

/-- The inverse followed by the twisted composite is the second cut. -/
theorem cutAssoc_cancel' {a b c : Z} (ha : T.inCut a) (hb : T.inCut b) (hc : T.inCut c) :
    T.cutRight a b c ≫ T.twistScalar lam a b c ≫ T.cutAssoc lam a b c = T.cutRight a b c := by
  refine T.family_ext₃ (f := fun a b c =>
      T.cutRight a b c ≫ T.twistScalar lam a b c ≫ T.cutAssoc lam a b c)
    (g := fun a b c => T.cutRight a b c) ?_ T.cutRight_naturality ?_ ?_ ha hb hc
  · intro a a' b b' c c' u v w
    rw [reassoc_of% T.cutRight_naturality u v w,
      reassoc_of% T.twistScalar_naturality lam u v w, T.cutAssoc_naturality lam u v w]
    simp
  · intro a b c ha hb hc h
    rw [T.twistScalar_inD lam h, Category.id_comp]
    rcases h with h | h | h
    · rw [T.cutAssoc_inD₁ lam h hb, T.cutRight_inD₁ h]
      exact T.cut_comp_cut _
    · rw [T.cutAssoc_inD₂ lam ha h hc, T.cutRight_inD₂ h hc]
      exact T.cut_comp_cut _
    · rw [T.cutAssoc_inD₃ lam hb h, T.cutRight_inD₃ hb h]
      exact T.cut_comp_cut _
  · intro a b c ha hb hc
    rw [T.cutAssoc_inX lam ha hb hc, T.twistScalar_inX lam ha hb hc, T.cutRight_inX ha hb hc]
    simp [hT.p₂₃_p₁₂_p₂₃, smul_smul, hlam]

end Scalar

end Truncation

end HigherFusion
