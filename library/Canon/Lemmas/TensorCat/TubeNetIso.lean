import Canon.TensorCat.TubeCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# String nets on the annulus: nets without a strand across the radius, and rotation

* `TensorCat.Tube.ofHom`: a morphism of `C` as a net on the annulus with no strand across the
  radius; this is compatible with composition (`ofHom_comp`, `ofHom_id`).
* `TensorCat.Tube.rotate`, `TensorCat.Tube.rotateInv`: the net that carries the last point `W`
  of `V ⊗ W` once around the circle, to the first place of `W ⊗ V`, and the net that carries
  it back when `W` has a dual; they are inverse to each other (`rotate_comp_rotateInv`,
  `rotateInv_comp_rotate`).
* `TensorCat.Tube.conj`: a net carried to isomorphic boundary values.
-/

universe w v u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace Tube

/-- A morphism of `C` as a net on the annulus with no strand across the radius. -/
def ofHom {V W : C} (f : V ⟶ W) : Hom k V W :=
  mk k (𝟙_ C) ((λ_ V).hom ≫ f ≫ (ρ_ W).inv)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The identity morphism of `V`, as a net on the annulus with no strand across the radius, is the
identity net of `V`. -/
theorem ofHom_id (V : C) : ofHom k (𝟙 V) = id k V := by
  simp [ofHom, id]

/-- A morphism `f` of `C`, as a net with no strand across the radius, followed by the net with the
strand `Y` across the radius and `g` in the rectangle, is the net with the strand `Y` and `Y ◁ f ≫
g` in the rectangle. -/
theorem ofHom_comp_mk {U V W : C} (f : U ⟶ V) (Y : C) (g : Y ⊗ V ⟶ W ⊗ Y) :
    comp k U V W (ofHom k f) (mk k Y g) = mk k Y (Y ◁ f ≫ g) := by
  rw [ofHom, comp_mk_mk, ← mk_conj k (ρ_ Y) _]
  congr 1
  monoidal

/-- Nets on the annulus with no strand across the radius compose as the morphisms of `C` that give
them. -/
theorem ofHom_comp {U V W : C} (f : U ⟶ V) (g : V ⟶ W) :
    comp k U V W (ofHom k f) (ofHom k g) = ofHom k (f ≫ g) := by
  change comp k U V W (ofHom k f) (mk k _ _) = _
  rw [ofHom_comp_mk, ofHom]
  congr 1
  monoidal

/-- The net that carries the last point `W` of `V ⊗ W` once around the circle to the first
place: the strand `W` crosses the radius. -/
def rotate (V W : C) : Hom k (V ⊗ W) (W ⊗ V) :=
  mk k W (α_ W V W).inv

/-- The net that carries the first point `W` of `W ⊗ V` once around the circle to the last
place, when `W'` is a dual of `W`: the strand `W'` crosses the radius, in the opposite
direction. -/
def rotateInv (V W W' : C) [ExactPairing W W'] : Hom k (W ⊗ V) (V ⊗ W) :=
  mk k W' ((α_ W' W V).inv ≫ ε_ W W' ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ η_ W W' ≫
    (α_ V W W').inv)

/-- Carrying the last point `W` of `V ⊗ W` once around the circle and then back is the identity net
of `V ⊗ W`. -/
theorem rotate_comp_rotateInv (V W W' : C) [ExactPairing W W'] :
    comp k _ _ _ (rotate k V W) (rotateInv k V W W') = id k (V ⊗ W) := by
  rw [rotate, rotateInv, comp_mk_mk]
  have h : (α_ W' W (V ⊗ W)).hom ≫ W' ◁ (α_ W V W).inv ≫ (α_ W' (W ⊗ V) W).inv ≫
      ((α_ W' W V).inv ≫ ε_ W W' ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ η_ W W' ≫
        (α_ V W W').inv) ▷ W ≫ (α_ (V ⊗ W) W' W).hom =
      ε_ W W' ▷ (V ⊗ W) ≫ ((λ_ (V ⊗ W)).hom ≫ V ◁ ((λ_ W).inv ≫ η_ W W' ▷ W ≫
        (α_ W W' W).hom) ≫ (α_ V W (W' ⊗ W)).inv) := by
    monoidal
  rw [h, mk_slide, id]
  congr 1
  have h2 : ((λ_ (V ⊗ W)).hom ≫ V ◁ ((λ_ W).inv ≫ η_ W W' ▷ W ≫ (α_ W W' W).hom) ≫
      (α_ V W (W' ⊗ W)).inv) ≫ (V ⊗ W) ◁ ε_ W W' =
      (λ_ (V ⊗ W)).hom ≫ V ◁ ((λ_ W).inv ≫ (η_ W W' ▷ W ≫ (α_ W W' W).hom ≫ W ◁ ε_ W W') ≫
        (ρ_ W).hom) ≫ (ρ_ (V ⊗ W)).inv := by
    monoidal
  rw [h2, ExactPairing.evaluation_coevaluation]
  monoidal

/-- Carrying the first point `W` of `W ⊗ V` once around the circle and then back is the identity net
of `W ⊗ V`. -/
theorem rotateInv_comp_rotate (V W W' : C) [ExactPairing W W'] :
    comp k _ _ _ (rotateInv k V W W') (rotate k V W) = id k (W ⊗ V) := by
  rw [rotate, rotateInv, comp_mk_mk]
  have h : (α_ W W' (W ⊗ V)).hom ≫ W ◁ ((α_ W' W V).inv ≫ ε_ W W' ▷ V ≫ (λ_ V).hom ≫
      (ρ_ V).inv ≫ V ◁ η_ W W' ≫ (α_ V W W').inv) ≫ (α_ W (V ⊗ W) W').inv ≫
        (α_ W V W).inv ▷ W' ≫ (α_ (W ⊗ V) W W').hom =
      ((α_ W W' (W ⊗ V)).hom ≫ W ◁ ((α_ W' W V).inv ≫ ε_ W W' ▷ V ≫ (λ_ V).hom) ≫
        (ρ_ (W ⊗ V)).inv) ≫ (W ⊗ V) ◁ η_ W W' := by
    monoidal
  rw [h, ← mk_slide, id]
  congr 1
  have h2 : η_ W W' ▷ (W ⊗ V) ≫ (α_ W W' (W ⊗ V)).hom ≫
      W ◁ ((α_ W' W V).inv ≫ ε_ W W' ▷ V ≫ (λ_ V).hom) ≫ (ρ_ (W ⊗ V)).inv =
      (λ_ (W ⊗ V)).hom ≫ ((λ_ W).inv ≫ (η_ W W' ▷ W ≫ (α_ W W' W).hom ≫ W ◁ ε_ W W') ≫
        (ρ_ W).hom) ▷ V ≫ (ρ_ (W ⊗ V)).inv := by
    monoidal
  rw [h2, ExactPairing.evaluation_coevaluation]
  monoidal

/-- A net on the annulus between `A` and `B`, carried to isomorphic boundary values. -/
def conj {A A' B B' : C} (a : A' ≅ A) (b : B' ≅ B) (s : Hom k A B) : Hom k A' B' :=
  comp k _ _ _ (ofHom k a.hom) (comp k _ _ _ s (ofHom k b.inv))

/-- The identity net of `A`, carried to an isomorphic boundary value `A'` on both sides, is the
identity net of `A'`. -/
theorem conj_id {A A' : C} (a : A' ≅ A) : conj k a a (id k A) = id k A' := by
  rw [conj, id_comp, ofHom_comp, a.hom_inv_id, ofHom_id]

/-- Carrying nets on the annulus to isomorphic boundary values commutes with composition. -/
theorem conj_comp {A A' B B' D D' : C} (a : A' ≅ A) (b : B' ≅ B) (d : D' ≅ D)
    (s : Hom k A B) (t : Hom k B D) :
    comp k _ _ _ (conj k a b s) (conj k b d t) = conj k a d (comp k _ _ _ s t) := by
  simp only [conj]
  rw [assoc, assoc, ← assoc k (ofHom k b.inv), ofHom_comp, b.inv_hom_id, ofHom_id, id_comp,
    assoc]

end Tube

end TensorCat
