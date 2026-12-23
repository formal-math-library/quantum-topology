/-
Exchanging two objects that act one after the other from the right.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Exchanging two right actions

Let a monoidal category `X` act on `M` from the right. An isomorphism `s : a ⊗ b ≅ b ⊗ a` acts as
an isomorphism `(m ⊙ᵣ a) ⊙ᵣ b ≅ (m ⊙ᵣ b) ⊙ᵣ a`. It is natural when `s` is, and it is compatible
with tensor products in `a` and in `b` and with the unit when `s` is.

* `Published3.TensorCat.exchangeAct`: this isomorphism.
* `Published3.TensorCat.exchangeAct_natural`: it is natural.
* `Published3.TensorCat.exchangeAct_tensor_left`, `Published3.TensorCat.exchangeAct_tensor_right`:
  its behaviour at tensor products.
* `Published3.TensorCat.exchangeAct_unit_left`, `Published3.TensorCat.exchangeAct_unit_right`: its
  behaviour at the unit.
* `Published3.TensorCat.exchangeAct_merge`: its two sides compared with a third action.
-/

namespace Published3.TensorCat

open CategoryTheory MonoidalCategory MonoidalRightAction

variable {X M : Type*} [Category X] [MonoidalCategory X] [Category M] [MonoidalRightAction X M]
  {a a' b b' c : X}

/-- An isomorphism `a ⊗ b ≅ b ⊗ a`, acting from the right. -/
def exchangeAct (s : a ⊗ b ≅ b ⊗ a) (m : M) : (m ⊙ᵣ a) ⊙ᵣ b ≅ (m ⊙ᵣ b) ⊙ᵣ a :=
  (αᵣ m a b).symm ≪≫ (actionLeft X m).mapIso s ≪≫ αᵣ m b a

/-- The exchange is `s` between the associators. -/
theorem exchangeAct_hom (s : a ⊗ b ≅ b ⊗ a) (m : M) :
    (exchangeAct s m).hom = (αᵣ m a b).inv ≫ m ⊴ᵣ s.hom ≫ (αᵣ m b a).hom :=
  rfl

/-- The image of an associator under the action of a third object, expanded. -/
private theorem assoc_hom_actionHomLeft (m : M) (x y z : X) :
    (αᵣ m x y).hom ⊵ᵣ z = (αᵣ m (x ⊗ y) z).inv ≫ m ⊴ᵣ (α_ x y z).hom ≫
      (αᵣ m x (y ⊗ z)).hom ≫ (αᵣ (m ⊙ᵣ x) y z).hom := by
  simp

/-- The image of an inverse associator under the action of a third object, expanded. -/
private theorem assoc_inv_actionHomLeft (m : M) (x y z : X) :
    (αᵣ m x y).inv ⊵ᵣ z = (αᵣ (m ⊙ᵣ x) y z).inv ≫ (αᵣ m x (y ⊗ z)).inv ≫
      m ⊴ᵣ (α_ x y z).inv ≫ (αᵣ m (x ⊗ y) z).hom := by
  rw [← cancel_mono ((αᵣ m x y).hom ⊵ᵣ z), ← comp_actionHomLeft, Iso.inv_hom_id,
    id_actionHomLeft, assoc_hom_actionHomLeft]
  simp [-actionHom_associator, -actionHom_associator_assoc]

/-- The exchange is natural. -/
theorem exchangeAct_natural (s : a ⊗ b ≅ b ⊗ a) (s' : a' ⊗ b' ≅ b' ⊗ a') {f : a ⟶ a'} {h : b ⟶ b'}
    (e : (f ⊗ₘ h) ≫ s'.hom = s.hom ≫ (h ⊗ₘ f)) {m m' : M} (g : m ⟶ m') :
    ((g ⊙ᵣₘ f) ⊙ᵣₘ h) ≫ (exchangeAct s' m').hom =
      (exchangeAct s m).hom ≫ ((g ⊙ᵣₘ h) ⊙ᵣₘ f) := by
  rw [← cancel_epi (αᵣ m a b).hom]
  simp only [exchangeAct_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% (actionAssocIso_hom_naturality g f h), Iso.hom_inv_id_assoc,
    ← actionAssocIso_hom_naturality g h f]
  simp only [← id_actionHom, ← actionHom_comp_assoc, Category.comp_id, Category.id_comp, e]

/-- The exchange is compatible with a product in the object that acts first. -/
theorem exchangeAct_tensor_left (s : a ⊗ b ≅ b ⊗ a) (s' : a' ⊗ b ≅ b ⊗ a') (s'' : c ⊗ b ≅ b ⊗ c)
    {δ : c ⟶ a ⊗ a'}
    (e : δ ▷ b ≫ (α_ a a' b).hom ≫ a ◁ s'.hom ≫ (α_ a b a').inv ≫ s.hom ▷ a' ≫ (α_ b a a').hom =
      s''.hom ≫ b ◁ δ) (m : M) :
    (m ⊴ᵣ δ ≫ (αᵣ m a a').hom) ⊵ᵣ b ≫ (exchangeAct s' (m ⊙ᵣ a)).hom ≫
        (exchangeAct s m).hom ⊵ᵣ a' =
      (exchangeAct s'' m).hom ≫ (m ⊙ᵣ b) ⊴ᵣ δ ≫ (αᵣ (m ⊙ᵣ b) a a').hom := by
  replace e := congrArg (fun x => m ⊴ᵣ x) e
  simp [-actionHom_associator, -actionHom_associator_assoc] at e
  simp [-actionHom_associator, -actionHom_associator_assoc, exchangeAct_hom,
    assoc_hom_actionHomLeft, assoc_inv_actionHomLeft]
  rw [← reassoc_of% e, Iso.inv_hom_id_assoc]

/-- The exchange is compatible with a product in the object that acts last. -/
theorem exchangeAct_tensor_right (s : a ⊗ b ≅ b ⊗ a) (s' : a ⊗ b' ≅ b' ⊗ a) (s'' : a ⊗ c ≅ c ⊗ a)
    {δ : c ⟶ b ⊗ b'}
    (e : s''.hom ≫ δ ▷ a = a ◁ δ ≫ (α_ a b b').inv ≫ s.hom ▷ b' ≫ (α_ b a b').hom ≫
      b ◁ s'.hom ≫ (α_ b b' a).inv) (m : M) :
    (exchangeAct s'' m).hom ≫ (m ⊴ᵣ δ ≫ (αᵣ m b b').hom) ⊵ᵣ a =
      ((m ⊙ᵣ a) ⊴ᵣ δ ≫ (αᵣ (m ⊙ᵣ a) b b').hom) ≫ (exchangeAct s m).hom ⊵ᵣ b' ≫
        (exchangeAct s' (m ⊙ᵣ b)).hom := by
  replace e := congrArg (fun x => m ⊴ᵣ x) e
  simp [-actionHom_associator, -actionHom_associator_assoc] at e
  simp [-actionHom_associator, -actionHom_associator_assoc, exchangeAct_hom,
    assoc_hom_actionHomLeft, assoc_inv_actionHomLeft]
  rw [reassoc_of% e]
  simp [-actionHom_associator, -actionHom_associator_assoc]

/-- Exchanging with a unit in the first place gives the unitor. -/
theorem exchangeAct_unit_left (s : 𝟙_ X ⊗ b ≅ b ⊗ 𝟙_ X) (e : s.hom ≫ (ρ_ b).hom = (λ_ b).hom)
    (m : M) : (exchangeAct s m).hom ≫ (ρᵣ (m ⊙ᵣ b)).hom = (ρᵣ m).hom ⊵ᵣ b := by
  replace e := congrArg (fun x => m ⊴ᵣ x) e
  simp at e
  rw [exchangeAct_hom, Category.assoc, Category.assoc, Iso.inv_comp_eq]
  exact e

/-- Exchanging with a unit in the last place gives the unitor. -/
theorem exchangeAct_unit_right (s : a ⊗ 𝟙_ X ≅ 𝟙_ X ⊗ a) (e : s.hom ≫ (λ_ a).hom = (ρ_ a).hom)
    (m : M) : (exchangeAct s m).hom ≫ (ρᵣ m).hom ⊵ᵣ a = (ρᵣ (m ⊙ᵣ a)).hom := by
  replace e := congrArg (fun x => m ⊴ᵣ x) e
  simp at e
  rw [exchangeAct_hom, Category.assoc, Category.assoc, Iso.inv_comp_eq]
  exact e

/-- The exchange respects the isomorphisms of both its sides with the action of a third object. -/
theorem exchangeAct_merge (s : a ⊗ b ≅ b ⊗ a) {t : a ⊗ b ⟶ c} {t' : b ⊗ a ⟶ c}
    (e : s.hom ≫ t' = t) (m : M) :
    (exchangeAct s m).hom ≫ (αᵣ m b a).inv ≫ m ⊴ᵣ t' = (αᵣ m a b).inv ≫ m ⊴ᵣ t := by
  rw [exchangeAct_hom, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← actionHomRight_comp,
    e]

end Published3.TensorCat
