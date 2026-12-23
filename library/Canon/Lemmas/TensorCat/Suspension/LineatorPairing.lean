/-
Pairings from balanced functors that commute with the action in the first variable.
-/
import Canon.Lemmas.TensorCat.Suspension.Balanced

/-!
# The second lineator of a balanced functor

A balanced functor of module categories over a braided category with lineators in the first
variable that pass the balancing up to the exchange has lineators in the second variable, the
balancing backwards followed by the first lineator, and is then a crossed pairing.

## Main definitions

* `TensorCat.Suspension.BalancedLineators`: a balanced functor with such lineators.
* `TensorCat.Suspension.BalancedLineators.toPairing`: the crossed pairing.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxRightLinear

noncomputable section

namespace TensorCat.Suspension

open CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction

/-- A balanced functor into a module category, written over the monoidal opposite, with lineators
in the first variable, natural in the second and passing the balancing up to the exchange. -/
structure BalancedLineators (X Y P : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) where
  /-- The functor of two variables. -/
  functor : X.carrier ⥤ Y.carrier ⥤ P.carrier
  isRightExactBilinear : IsRightExactBilinear k functor
  /-- The balancing. -/
  bal (x : X.carrier) (c : Bᴹᵒᵖ) (y : Y.carrier) :
    (functor.obj (x ⊙ᵣ c)).obj y ≅ (functor.obj x).obj (y ⊙ᵣ c)
  bal_natural {x x' : X.carrier} {y y' : Y.carrier} (f : x ⟶ x') (g : y ⟶ y') (c : Bᴹᵒᵖ) :
    (functor.map (f ⊵ᵣ c)).app y ≫ (functor.obj (x' ⊙ᵣ c)).map g ≫ (bal x' c y').hom =
      (bal x c y).hom ≫ (functor.map f).app (y ⊙ᵣ c) ≫ (functor.obj x').map (g ⊵ᵣ c)
  bal_naturalA (x : X.carrier) (y : Y.carrier) {c c' : Bᴹᵒᵖ} (g : c ⟶ c') :
    (functor.map (x ⊴ᵣ g)).app y ≫ (bal x c' y).hom =
      (bal x c y).hom ≫ (functor.obj x).map (y ⊴ᵣ g)
  bal_pentagon (x : X.carrier) (y : Y.carrier) (c c' : Bᴹᵒᵖ) :
    (functor.map (x ⊴ᵣ (β_ c c').hom ≫ (αᵣ x c' c).hom)).app y ≫
        (bal (x ⊙ᵣ c') c y).hom ≫ (bal x c' (y ⊙ᵣ c)).hom =
      (bal x (c ⊗ c') y).hom ≫ (functor.obj x).map (αᵣ y c c').hom
  bal_unit (x : X.carrier) (y : Y.carrier) :
    (bal x (𝟙_ Bᴹᵒᵖ) y).hom ≫ (functor.obj x).map (ρᵣ y).hom =
      (functor.map (ρᵣ x).hom).app y
  /-- The lineators. -/
  lin (x : X.carrier) (y : Y.carrier) (c : Bᴹᵒᵖ) :
    (functor.obj (x ⊙ᵣ c)).obj y ≅ (functor.obj x).obj y ⊙ᵣ c
  lin_natural {x x' : X.carrier} (f : x ⟶ x') (y : Y.carrier) (c : Bᴹᵒᵖ) :
    (functor.map (f ⊵ᵣ c)).app y ≫ (lin x' y c).hom =
      (lin x y c).hom ≫ (functor.map f).app y ⊵ᵣ c
  lin_natural_snd (x : X.carrier) {y y' : Y.carrier} (g : y ⟶ y') (c : Bᴹᵒᵖ) :
    (functor.obj (x ⊙ᵣ c)).map g ≫ (lin x y' c).hom =
      (lin x y c).hom ≫ (functor.obj x).map g ⊵ᵣ c
  lin_naturalA (x : X.carrier) (y : Y.carrier) {c c' : Bᴹᵒᵖ} (g : c ⟶ c') :
    (functor.map (x ⊴ᵣ g)).app y ≫ (lin x y c').hom =
      (lin x y c).hom ≫ (functor.obj x).obj y ⊴ᵣ g
  lin_assoc (x : X.carrier) (y : Y.carrier) (c c' : Bᴹᵒᵖ) :
    (lin x y (c ⊗ c')).hom ≫ (αᵣ ((functor.obj x).obj y) c c').hom =
      (functor.map (αᵣ x c c').hom).app y ≫ (lin (x ⊙ᵣ c) y c').hom ≫
        (lin x y c).hom ⊵ᵣ c'
  lin_unit (x : X.carrier) (y : Y.carrier) :
    (lin x y (𝟙_ Bᴹᵒᵖ)).hom ≫ (ρᵣ ((functor.obj x).obj y)).hom =
      (functor.map (ρᵣ x).hom).app y
  bal_lin (x : X.carrier) (c d : Bᴹᵒᵖ) (y : Y.carrier) :
    (bal (x ⊙ᵣ c) d y).hom ≫ (lin x (y ⊙ᵣ d) c).hom =
      (functor.map (swap x c d).hom).app y ≫
        (lin (x ⊙ᵣ d) y c).hom ≫ (bal x d y).hom ⊵ᵣ c

namespace BalancedLineators

variable {X Y P : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}
  (S : BalancedLineators X Y P)

attribute [reassoc] bal_natural bal_naturalA

/-- The balanced functor with its second variable fixed, as a module functor. -/
def slot (y : Y.carrier) : X ⟶ P :=
  homMk (S.functor.flip.obj y) (fun x c => S.lin x y c) (fun x _ _ g => S.lin_naturalA x y g)
    (fun f c => S.lin_natural f y c) (fun x c c' => S.lin_assoc x y c c')
    (fun x => S.lin_unit x y) fun {_ _} f g r => by
      obtain ⟨_, _, _⟩ := S.isRightExactBilinear.2 y
      rw [Functor.map_add, Functor.map_smul]

/-- The lineator in the second variable. -/
def linSnd (x : X.carrier) (y : Y.carrier) (c : Bᴹᵒᵖ) :
    (S.functor.obj x).obj (y ⊙ᵣ c) ≅ (S.functor.obj x).obj y ⊙ᵣ c :=
  (S.bal x c y).symm ≪≫ S.lin x y c

theorem linSnd_hom (x : X.carrier) (y : Y.carrier) (c : Bᴹᵒᵖ) :
    (S.linSnd x y c).hom = (S.bal x c y).inv ≫ (S.lin x y c).hom := rfl

theorem linSnd_natural {x x' : X.carrier} {y y' : Y.carrier} (f : x ⟶ x') (g : y ⟶ y')
    (c : Bᴹᵒᵖ) :
    ((S.functor.map f).app (y ⊙ᵣ c) ≫ (S.functor.obj x').map (g ⊵ᵣ c)) ≫
        (S.linSnd x' y' c).hom =
      (S.linSnd x y c).hom ≫
        ((S.functor.map f).app y ≫ (S.functor.obj x').map g) ⊵ᵣ c := by
  rw [← cancel_epi (S.bal x c y).hom, linSnd_hom, linSnd_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [← S.bal_natural_assoc, Iso.hom_inv_id_assoc, ← reassoc_of% S.lin_natural f y c,
    ← S.lin_natural_snd x' g c]

theorem linSnd_naturalA (x : X.carrier) (y : Y.carrier) {c c' : Bᴹᵒᵖ} (g : c ⟶ c') :
    (S.functor.obj x).map (y ⊴ᵣ g) ≫ (S.linSnd x y c').hom =
      (S.linSnd x y c).hom ≫ (S.functor.obj x).obj y ⊴ᵣ g := by
  rw [← cancel_epi (S.bal x c y).hom, linSnd_hom, linSnd_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← S.bal_naturalA_assoc, Iso.hom_inv_id_assoc, S.lin_naturalA]

theorem linSnd_assoc (x : X.carrier) (y : Y.carrier) (c c' : Bᴹᵒᵖ) :
    (S.linSnd x y (c ⊗ c')).hom ≫ (αᵣ ((S.functor.obj x).obj y) c c').hom =
      (S.functor.obj x).map (αᵣ y c c').hom ≫ (S.linSnd x (y ⊙ᵣ c) c').hom ≫
        (S.linSnd x y c).hom ⊵ᵣ c' := by
  rw [← cancel_epi (S.bal x (c ⊗ c') y).hom, linSnd_hom, linSnd_hom, linSnd_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [S.lin_assoc, ← reassoc_of% S.bal_pentagon x y c c', Iso.hom_inv_id_assoc,
    reassoc_of% S.bal_lin x c' c y, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, swap_hom]
  simp [← MonoidalRightAction.actionHomRight_comp_assoc]

theorem linSnd_unit (x : X.carrier) (y : Y.carrier) :
    (S.linSnd x y (𝟙_ Bᴹᵒᵖ)).hom ≫ (ρᵣ ((S.functor.obj x).obj y)).hom =
      (S.functor.obj x).map (ρᵣ y).hom := by
  rw [linSnd_hom, Category.assoc, S.lin_unit, Iso.inv_comp_eq, S.bal_unit]

/-- The two lineators cross. -/
theorem linSnd_lin (x : X.carrier) (y : Y.carrier) (c d : Bᴹᵒᵖ) :
    (S.linSnd (x ⊙ᵣ c) y d).hom ≫ (S.lin x y c).hom ⊵ᵣ d ≫
        (swap ((S.functor.obj x).obj y) c d).hom =
      (S.lin x (y ⊙ᵣ d) c).hom ≫ (S.linSnd x y d).hom ⊵ᵣ c := by
  have hs : (S.functor.map (swap x c d).hom).app y ≫
      (S.lin (x ⊙ᵣ d) y c).hom ≫ (S.lin x y d).hom ⊵ᵣ c =
      (S.lin (x ⊙ᵣ c) y d).hom ≫ (S.lin x y c).hom ⊵ᵣ d ≫
        (swap ((S.functor.obj x).obj y) c d).hom :=
    map_swap (S.slot y) x c d
  rw [← cancel_epi (S.bal (x ⊙ᵣ c) d y).hom, linSnd_hom, linSnd_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← hs, reassoc_of% S.bal_lin x c d y, ← MonoidalRightAction.comp_actionHomLeft,
    Iso.hom_inv_id_assoc]

/-- The pairing with the two lineators. -/
def toPairing : Pairing X Y P where
  functor := Functor.uncurry.obj S.functor
  lin s i c := match s with
    | .inl _ => S.lin i.1 i.2 c
    | .inr _ => S.linSnd i.1 i.2 c
  lin_natural := by
    rintro (_ | _) ⟨x, y⟩ ⟨x', y'⟩ ⟨f, g⟩ c
    · change ((S.functor.map (f ⊵ᵣ c)).app y ≫ (S.functor.obj (x' ⊙ᵣ c)).map g) ≫
          (S.lin x' y' c).hom =
        (S.lin x y c).hom ≫
          ((S.functor.map f).app y ≫ (S.functor.obj x').map g) ⊵ᵣ c
      rw [Category.assoc, S.lin_natural_snd, reassoc_of% S.lin_natural f y c,
        MonoidalRightAction.comp_actionHomLeft]
    · exact S.linSnd_natural f g c
  lin_naturalA := by
    rintro (_ | _) ⟨x, y⟩ c c' g
    · change ((S.functor.map (x ⊴ᵣ g)).app y ≫ (S.functor.obj (x ⊙ᵣ c')).map (𝟙 y)) ≫
          (S.lin x y c').hom = (S.lin x y c).hom ≫ (S.functor.obj x).obj y ⊴ᵣ g
      rw [CategoryTheory.Functor.map_id, Category.comp_id, S.lin_naturalA]
    · change ((S.functor.map (𝟙 x)).app (y ⊙ᵣ c) ≫ (S.functor.obj x).map (y ⊴ᵣ g)) ≫
          (S.linSnd x y c').hom = (S.linSnd x y c).hom ≫ (S.functor.obj x).obj y ⊴ᵣ g
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, S.linSnd_naturalA]
  lin_assoc := by
    rintro (_ | _) ⟨x, y⟩ c c'
    · change (S.lin x y (c ⊗ c')).hom ≫ (αᵣ ((S.functor.obj x).obj y) c c').hom =
        ((S.functor.map (αᵣ x c c').hom).app y ≫
            (S.functor.obj ((x ⊙ᵣ c) ⊙ᵣ c')).map (𝟙 y)) ≫
          (S.lin (x ⊙ᵣ c) y c').hom ≫ (S.lin x y c).hom ⊵ᵣ c'
      rw [CategoryTheory.Functor.map_id, Category.comp_id, S.lin_assoc]
    · change (S.linSnd x y (c ⊗ c')).hom ≫ (αᵣ ((S.functor.obj x).obj y) c c').hom =
        ((S.functor.map (𝟙 x)).app (y ⊙ᵣ (c ⊗ c')) ≫
            (S.functor.obj x).map (αᵣ y c c').hom) ≫
          (S.linSnd x (y ⊙ᵣ c) c').hom ≫ (S.linSnd x y c).hom ⊵ᵣ c'
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, S.linSnd_assoc]
  lin_unit := by
    rintro (_ | _) ⟨x, y⟩
    · change (S.lin x y (𝟙_ Bᴹᵒᵖ)).hom ≫ (ρᵣ ((S.functor.obj x).obj y)).hom =
        (S.functor.map (ρᵣ x).hom).app y ≫ (S.functor.obj x).map (𝟙 y)
      rw [CategoryTheory.Functor.map_id, Category.comp_id, S.lin_unit]
    · change (S.linSnd x y (𝟙_ Bᴹᵒᵖ)).hom ≫ (ρᵣ ((S.functor.obj x).obj y)).hom =
        (S.functor.map (𝟙 x)).app (y ⊙ᵣ 𝟙_ Bᴹᵒᵖ) ≫ (S.functor.obj x).map (ρᵣ y).hom
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, S.linSnd_unit]
  map_rel := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨f, f'⟩ ⟨g, g'⟩ ⟨e, e'⟩ r (⟨hr, h₁, h₂⟩ | ⟨hr, h₁, h₂⟩)
    · obtain rfl : f' = g' := h₁
      obtain rfl : f' = e' := h₂
      obtain rfl : e = f + r • g := hr
      obtain ⟨_, _, _⟩ := S.isRightExactBilinear.2 y
      have h : (S.functor.map (f + r • g)).app y =
          (S.functor.map f).app y + r • (S.functor.map g).app y := by
        have h' : (S.functor.flip.obj y).map (f + r • g) =
            (S.functor.flip.obj y).map f + r • (S.functor.flip.obj y).map g := by
          rw [Functor.map_add, Functor.map_smul]
        exact h'
      change ((S.functor.map _).app y ≫ (S.functor.obj x').map f' :
          (S.functor.obj x).obj y ⟶ (S.functor.obj x').obj y') =
        ((S.functor.map f).app y ≫ (S.functor.obj x').map f' :
            (S.functor.obj x).obj y ⟶ (S.functor.obj x').obj y') +
          r • ((S.functor.map g).app y ≫ (S.functor.obj x').map f' :
            (S.functor.obj x).obj y ⟶ (S.functor.obj x').obj y')
      rw [h, Preadditive.add_comp, Linear.smul_comp]
    · obtain rfl : f = g := h₁
      obtain rfl : f = e := h₂
      obtain rfl : e' = f' + r • g' := hr
      obtain ⟨_, _, _⟩ := S.isRightExactBilinear.1 x'
      change ((S.functor.map f).app y ≫ (S.functor.obj x').map _ :
          (S.functor.obj x).obj y ⟶ (S.functor.obj x').obj y') =
        ((S.functor.map f).app y ≫ (S.functor.obj x').map f' :
            (S.functor.obj x).obj y ⟶ (S.functor.obj x').obj y') +
          r • ((S.functor.map f).app y ≫ (S.functor.obj x').map g' :
            (S.functor.obj x).obj y ⟶ (S.functor.obj x').obj y')
      rw [Functor.map_add, Functor.map_smul, Preadditive.comp_add, Linear.comp_smul]

/-- The pairing is crossed. -/
theorem toPairing_crossed : S.toPairing.Crossed := fun _ _ x y c d => S.linSnd_lin x y c d

/-- Moving an object along the two lineators of the pairing is the balancing. -/
theorem balIso_toPairing (x : X.carrier) (c : Bᴹᵒᵖ) (y : Y.carrier) :
    (balIso S.toPairing x c y).hom = (S.bal x c y).hom := by
  change (S.lin x y c).hom ≫ (S.lin x y c).inv ≫ (S.bal x c y).hom = _
  exact (S.lin x y c).hom_inv_id_assoc _

end BalancedLineators

end TensorCat.Suspension

end
