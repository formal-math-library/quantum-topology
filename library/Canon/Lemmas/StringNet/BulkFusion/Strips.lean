/-
The strings from the two sides of an excitation on the trivial domain wall.
-/
import Canon.StringNet.BulkStrips
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Excitations on the trivial wall

An excitation on the wall `C` is acted on by pairs of strings, one from either side. Its laws,
written in `C`, say that a pair is the string from the left followed by the string from the
right, that the strings from either side are natural, slide and compose, and that strings from
opposite sides commute.

* `StringNet.BulkFusion.pairStrip`: the strip of a pair of strings, read in `C`.
* `StringNet.BulkFusion.pairStrip_eq`: it is `stripRight` after `stripLeft`.
* `StringNet.BulkFusion.stripRight_stripLeft`: strings from opposite sides commute.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

namespace StringNet.BulkFusion

attribute [local instance] twoSidedLeftAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

variable (E : BoundaryExcitation k (C × Cᴹᵒᵖ) C)

/-- The strip of the pair of strings `x` and `y`, with its labels written in `C`. -/
def pairStrip (x y a b : C) : E.obj a b →ₗ[k] E.obj ((x ⊗ a) ⊗ y) ((x ⊗ b) ⊗ y) :=
  E.strip (x, mop y) a b

/-- Two changes of the labels in a row are one. -/
theorem conj_conj {a a' a'' b b' b'' : C} (f : a'' ⟶ a') (g : b' ⟶ b'') (f' : a' ⟶ a)
    (g' : b ⟶ b') (e : E.obj a b) :
    E.mapLeft b'' f (E.mapRight a' g (E.mapLeft b' f' (E.mapRight a g' e))) =
      E.mapLeft b'' (f ≫ f') (E.mapRight a (g' ≫ g) e) := by
  rw [E.mapRight_mapLeft, ← E.mapRight_comp, ← E.mapLeft_comp]

/-- Equal changes of the labels agree. -/
theorem conj_congr {a a' b b' : C} {f f' : a' ⟶ a} {g g' : b ⟶ b'} (hf : f = f') (hg : g = g')
    (e : E.obj a b) :
    E.mapLeft b' f (E.mapRight a g e) = E.mapLeft b' f' (E.mapRight a g' e) := by
  rw [hf, hg]

/-- Changes of the labels by identities do nothing. -/
theorem conj_id {a b : C} (f : a ⟶ a) (g : b ⟶ b) (hf : f = 𝟙 a) (hg : g = 𝟙 b)
    (e : E.obj a b) : E.mapLeft b f (E.mapRight a g e) = e := by
  rw [hf, hg, E.mapRight_id, E.mapLeft_id]

theorem pairStrip_mapLeft (x y : C) {a a' : C} (b : C) (f : a' ⟶ a) (e : E.obj a b) :
    pairStrip E x y a' b (E.mapLeft b f e) =
      E.mapLeft _ ((x ◁ f) ▷ y) (pairStrip E x y a b e) :=
  E.strip_mapLeft (x, mop y) b f e

theorem pairStrip_mapRight (x y a : C) {b b' : C} (g : b ⟶ b') (e : E.obj a b) :
    pairStrip E x y a b' (E.mapRight a g e) =
      E.mapRight _ ((x ◁ g) ▷ y) (pairStrip E x y a b e) :=
  E.strip_mapRight (x, mop y) a g e

theorem pairStrip_slide {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') (a b : C) (e : E.obj a b) :
    E.mapRight ((x ⊗ a) ⊗ y) ((f ▷ b) ⊗ₘ g) (pairStrip E x y a b e) =
      E.mapLeft ((x' ⊗ b) ⊗ y') ((f ▷ a) ⊗ₘ g) (pairStrip E x' y' a b e) :=
  E.strip_slide (x := (x, mop y)) (y := (x', mop y')) (Prod.mkHom f g.mop) a b e

/-- The associativity constraint of the two-sided action, written in `C`. -/
def pairAssoc (x y x' y' a : C) :
    ((x ⊗ x') ⊗ a) ⊗ y' ⊗ y ≅ (x ⊗ (x' ⊗ a) ⊗ y') ⊗ y :=
  (α_ ((x ⊗ x') ⊗ a) y' y).symm ≪≫
    whiskerRightIso (whiskerRightIso (α_ x x' a) y' ≪≫ α_ x (x' ⊗ a) y') y

theorem pairStrip_tensor (x y x' y' a b : C) (e : E.obj a b) :
    pairStrip E (x ⊗ x') (y' ⊗ y) a b e =
      E.mapLeft _ (pairAssoc x y x' y' a).hom (E.mapRight _ (pairAssoc x y x' y' b).inv
        (pairStrip E x y _ _ (pairStrip E x' y' a b e))) :=
  E.strip_tensor (x, mop y) (x', mop y') a b e

theorem pairStrip_unit (a b : C) (e : E.obj a b) :
    pairStrip E (𝟙_ C) (𝟙_ C) a b e =
      E.mapLeft _ ((ρ_ (𝟙_ C ⊗ a)).hom ≫ (λ_ a).hom)
        (E.mapRight a ((λ_ b).inv ≫ (ρ_ (𝟙_ C ⊗ b)).inv) e) :=
  E.strip_unit a b e

/-- A slide, solved for the strip of the source. -/
theorem pairStrip_slide_iso {x x' y y' : C} (i : x ≅ x') (j : y ≅ y') (a b : C)
    (e : E.obj a b) :
    pairStrip E x y a b e = E.mapLeft _ ((i.hom ▷ a) ⊗ₘ j.hom)
      (E.mapRight _ ((i.inv ▷ b) ⊗ₘ j.inv) (pairStrip E x' y' a b e)) := by
  have h := congrArg (E.mapRight ((x ⊗ a) ⊗ y) ((i.inv ▷ b) ⊗ₘ j.inv))
    (pairStrip_slide E i.hom j.hom a b e)
  rw [← E.mapRight_comp, E.mapRight_mapLeft] at h
  rw [← h]
  simp [E.mapRight_id]

theorem stripLeft_apply (x a b : C) (e : E.obj a b) :
    stripLeft E x a b e = E.mapLeft _ (ρ_ (x ⊗ a)).inv
      (E.mapRight _ (ρ_ (x ⊗ b)).hom (pairStrip E x (𝟙_ C) a b e)) :=
  E.mapRight_mapLeft _ _ _

theorem stripRight_apply (y a b : C) (e : E.obj a b) :
    stripRight E y a b e = E.mapLeft _ ((λ_ a).inv ▷ y)
      (E.mapRight _ ((λ_ b).hom ▷ y) (pairStrip E (𝟙_ C) y a b e)) :=
  E.mapRight_mapLeft _ _ _

theorem pairStrip_unit_right (x a b : C) (e : E.obj a b) :
    pairStrip E x (𝟙_ C) a b e = E.mapLeft _ (ρ_ (x ⊗ a)).hom
      (E.mapRight _ (ρ_ (x ⊗ b)).inv (stripLeft E x a b e)) := by
  rw [stripLeft_apply, conj_conj, conj_id E _ _ (Iso.hom_inv_id _) (Iso.hom_inv_id _)]

theorem pairStrip_unit_left (y a b : C) (e : E.obj a b) :
    pairStrip E (𝟙_ C) y a b e = E.mapLeft _ ((λ_ a).hom ▷ y)
      (E.mapRight _ ((λ_ b).inv ▷ y) (stripRight E y a b e)) := by
  rw [stripRight_apply, conj_conj, conj_id E _ _ (by simp) (by simp)]

theorem stripLeft_mapLeft (x : C) {a a' : C} (b : C) (f : a' ⟶ a) (e : E.obj a b) :
    stripLeft E x a' b (E.mapLeft b f e) = E.mapLeft _ (x ◁ f) (stripLeft E x a b e) := by
  simp only [stripLeft_apply, pairStrip_mapLeft, E.mapRight_mapLeft, ← E.mapLeft_comp]
  simp

theorem stripLeft_mapRight (x a : C) {b b' : C} (g : b ⟶ b') (e : E.obj a b) :
    stripLeft E x a b' (E.mapRight a g e) = E.mapRight _ (x ◁ g) (stripLeft E x a b e) := by
  simp only [stripLeft_apply, pairStrip_mapRight, E.mapRight_mapLeft, ← E.mapRight_comp]
  simp

theorem stripRight_mapLeft (y : C) {a a' : C} (b : C) (f : a' ⟶ a) (e : E.obj a b) :
    stripRight E y a' b (E.mapLeft b f e) = E.mapLeft _ (f ▷ y) (stripRight E y a b e) := by
  simp only [stripRight_apply, pairStrip_mapLeft, E.mapRight_mapLeft, ← E.mapLeft_comp]
  exact conj_congr E (by monoidal) (by monoidal) _

theorem stripRight_mapRight (y a : C) {b b' : C} (g : b ⟶ b') (e : E.obj a b) :
    stripRight E y a b' (E.mapRight a g e) = E.mapRight _ (g ▷ y) (stripRight E y a b e) := by
  simp only [stripRight_apply, pairStrip_mapRight, E.mapRight_mapLeft, ← E.mapRight_comp]
  exact conj_congr E (by monoidal) (by monoidal) _

/-- A string from the left slides along a morphism. -/
theorem stripLeft_slide {x x' : C} (f : x ⟶ x') (a b : C) (e : E.obj a b) :
    E.mapRight (x ⊗ a) (f ▷ b) (stripLeft E x a b e) =
      E.mapLeft (x' ⊗ b) (f ▷ a) (stripLeft E x' a b e) := by
  have h := congrArg (fun t => E.mapLeft _ (ρ_ (x ⊗ a)).inv (E.mapRight _ (ρ_ (x' ⊗ b)).hom t))
    (pairStrip_slide E f (𝟙 (𝟙_ C)) a b e)
  simp only [stripLeft_apply, E.mapRight_mapLeft, ← E.mapRight_comp, ← E.mapLeft_comp] at h ⊢
  simpa using h

/-- A string from the right slides along a morphism. -/
theorem stripRight_slide {y y' : C} (g : y ⟶ y') (a b : C) (e : E.obj a b) :
    E.mapRight (a ⊗ y) (b ◁ g) (stripRight E y a b e) =
      E.mapLeft (b ⊗ y') (a ◁ g) (stripRight E y' a b e) := by
  have h := congrArg (fun t => E.mapLeft _ ((λ_ a).inv ▷ y)
    (E.mapRight _ ((λ_ b).hom ▷ y') t)) (pairStrip_slide E (𝟙 (𝟙_ C)) g a b e)
  simp only [stripRight_apply, E.mapRight_mapLeft, ← E.mapRight_comp, ← E.mapLeft_comp] at h ⊢
  simpa [← whisker_exchange, id_tensorHom] using h

/-- A pair of strings is the string from the left followed by the string from the right. -/
theorem pairStrip_eq (x y a b : C) (e : E.obj a b) :
    pairStrip E x y a b e = stripRight E y _ _ (stripLeft E x a b e) := by
  rw [pairStrip_slide_iso E (λ_ x).symm (λ_ y).symm,
    pairStrip_tensor E (𝟙_ C) y x (𝟙_ C), pairStrip_unit_right E x a b e, pairStrip_mapLeft,
    pairStrip_mapRight, pairStrip_unit_left]
  simp only [conj_conj]
  exact conj_id E _ _ (by simp only [pairAssoc, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, tensorHom_def]; monoidal)
    (by simp only [pairAssoc, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, tensorHom_def];
        monoidal) _

/-- Strings from opposite sides commute. -/
theorem stripRight_stripLeft (x y a b : C) (e : E.obj a b) :
    stripRight E y _ _ (stripLeft E x a b e) = E.mapLeft _ (α_ x a y).hom
      (E.mapRight _ (α_ x b y).inv (stripLeft E x _ _ (stripRight E y a b e))) := by
  rw [← pairStrip_eq, pairStrip_slide_iso E (ρ_ x).symm (ρ_ y).symm,
    pairStrip_tensor E x (𝟙_ C) (𝟙_ C) y, pairStrip_unit_left E y a b e, pairStrip_mapLeft,
    pairStrip_mapRight, pairStrip_unit_right]
  simp only [conj_conj]
  refine conj_congr E ?_ ?_ _
  · simp only [pairAssoc, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, tensorHom_def]
    monoidal
  · simp only [pairAssoc, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, tensorHom_def]
    monoidal

/-- The string of a product from the left is the composite of the strings. -/
theorem stripLeft_tensor (x x' a b : C) (e : E.obj a b) :
    stripLeft E (x ⊗ x') a b e = E.mapLeft _ (α_ x x' a).hom
      (E.mapRight _ (α_ x x' b).inv (stripLeft E x _ _ (stripLeft E x' a b e))) := by
  rw [stripLeft_apply, pairStrip_slide_iso E (Iso.refl (x ⊗ x')) (λ_ (𝟙_ C)).symm,
    pairStrip_tensor E x (𝟙_ C) x' (𝟙_ C), pairStrip_unit_right E x' a b e, pairStrip_mapLeft,
    pairStrip_mapRight, pairStrip_unit_right]
  simp only [conj_conj]
  refine conj_congr E ?_ ?_ _
  · simp only [pairAssoc, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, tensorHom_def,
      Iso.refl_hom]
    monoidal
  · simp only [pairAssoc, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, tensorHom_def,
      Iso.refl_inv]
    monoidal

/-- The string of a product from the right is the composite of the strings. -/
theorem stripRight_tensor (y y' a b : C) (e : E.obj a b) :
    stripRight E (y' ⊗ y) a b e = E.mapLeft _ (α_ a y' y).inv
      (E.mapRight _ (α_ b y' y).hom (stripRight E y _ _ (stripRight E y' a b e))) := by
  rw [stripRight_apply, pairStrip_slide_iso E (λ_ (𝟙_ C)).symm (Iso.refl (y' ⊗ y)),
    pairStrip_tensor E (𝟙_ C) y (𝟙_ C) y', pairStrip_unit_left E y' a b e, pairStrip_mapLeft,
    pairStrip_mapRight, pairStrip_unit_left]
  simp only [conj_conj]
  refine conj_congr E ?_ ?_ _
  · simp only [pairAssoc, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, tensorHom_def,
      Iso.refl_hom]
    monoidal
  · simp only [pairAssoc, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, tensorHom_def,
      Iso.refl_inv]
    monoidal

/-- The unit string from the left does nothing. -/
theorem stripLeft_unit (a b : C) (e : E.obj a b) :
    stripLeft E (𝟙_ C) a b e = E.mapLeft _ (λ_ a).hom (E.mapRight _ (λ_ b).inv e) := by
  rw [stripLeft_apply, pairStrip_unit, conj_conj]
  simp

/-- The unit string from the right does nothing. -/
theorem stripRight_unit (a b : C) (e : E.obj a b) :
    stripRight E (𝟙_ C) a b e = E.mapLeft _ (ρ_ a).hom (E.mapRight _ (ρ_ b).inv e) := by
  rw [stripRight_apply, pairStrip_unit, conj_conj]
  exact conj_congr E (by monoidal) (by monoidal) _

end StringNet.BulkFusion
