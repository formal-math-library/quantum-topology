import Canon.Lemmas.TensorCat.TubeNetIso
import Canon.TensorCat.TubeCategory

/-!
# The category of cut nets on the annulus: fusion of neighbouring points and rotation

* `TensorCat.CutNetCat.mk`, `TensorCat.CutNetCat.ofHom`: the morphisms of the category of cut
  nets given by a cut net and by a morphism of `C`, with their composition (`mk_comp_mk`,
  `ofHom_comp`).
* `TensorCat.CutNetCat.isoOfIso`, `TensorCat.CutNetCat.fuseIso`, `TensorCat.CutNetCat.rotateIso`:
  isomorphic tensor products give isomorphic families; two neighbouring points fuse into one
  point; a point whose colour has a dual may be carried around the circle.
* `TensorCat.TubeCat.mk`: the morphism of the tube category of a spherical fusion category
  given by a cut net.
-/

universe w v u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

section

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace CutNetCat

open Autonomous

variable {k}

/-- The net on the annulus from the family `L` to the family `L'` with the strand `X` across
the radius and `f` in the rectangle. -/
def mk {L L' : List C} (X : C)
    (f : X ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X) :
    CutNetCat.obj k L ⟶ CutNetCat.obj k L' :=
  Tube.mk k X f

/-- The net on the annulus from `L` to `L'` with no strand across the radius, given by a
morphism of `C` between the tensor products of the two families. -/
def ofHom {L L' : List C}
    (f : listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L') :
    CutNetCat.obj k L ⟶ CutNetCat.obj k L' :=
  Tube.ofHom k f

/-- The composite of the nets with the strands `X` and `Y` across the radius is the net with the
strand `Y ⊗ X` across the radius, with `f` followed by `g` in the rectangle. -/
theorem mk_comp_mk {L L' L'' : List C} (X Y : C)
    (f : X ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X)
    (g : Y ⊗ listObj (fun X : C => X) L' ⟶ listObj (fun X : C => X) L'' ⊗ Y) :
    (mk X f : CutNetCat.obj k L ⟶ CutNetCat.obj k L') ≫ mk Y g =
      mk (Y ⊗ X) ((α_ Y X _).hom ≫ Y ◁ f ≫ (α_ Y _ X).inv ≫ g ▷ X ≫ (α_ _ Y X).hom) :=
  Tube.comp_mk_mk k X Y f g

/-- The identity of a family of coloured points in the category of cut nets is the net with the unit
object across the radius and the unit constraints in the rectangle. -/
theorem id_eq (L : List C) :
    𝟙 (CutNetCat.obj k L) = mk (𝟙_ C) ((λ_ _).hom ≫ (ρ_ _).inv) :=
  rfl

/-- Sliding a morphism `φ : X ⟶ Y` across the radius does not change a morphism of the category of
cut nets. -/
theorem mk_slide {L L' : List C} {X Y : C} (φ : X ⟶ Y)
    (f : Y ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X) :
    (mk X (φ ▷ _ ≫ f) : CutNetCat.obj k L ⟶ CutNetCat.obj k L') = mk Y (f ≫ _ ◁ φ) :=
  Tube.mk_slide k φ f

/-- The net with no strand across the radius given by an identity morphism of `C` is an identity of
the category of cut nets. -/
theorem ofHom_id (L : List C) : ofHom (𝟙 _) = 𝟙 (CutNetCat.obj k L) :=
  Tube.ofHom_id k _

/-- Nets with no strand across the radius compose as the morphisms of `C` that give them. -/
theorem ofHom_comp {L L' L'' : List C}
    (f : listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L')
    (g : listObj (fun X : C => X) L' ⟶ listObj (fun X : C => X) L'') :
    (ofHom f : CutNetCat.obj k L ⟶ CutNetCat.obj k L') ≫ ofHom g = ofHom (f ≫ g) :=
  Tube.ofHom_comp k f g

/-- Two families of coloured points whose tensor products are isomorphic in `C` are
isomorphic objects of the tube category. -/
def isoOfIso {L L' : List C}
    (e : listObj (fun X : C => X) L ≅ listObj (fun X : C => X) L') :
    CutNetCat.obj k L ≅ CutNetCat.obj k L' where
  hom := ofHom e.hom
  inv := ofHom e.inv
  hom_inv_id := by rw [ofHom_comp, e.hom_inv_id, ofHom_id]
  inv_hom_id := by rw [ofHom_comp, e.inv_hom_id, ofHom_id]

/-- Two neighbouring points with colours `V` and `W` may be replaced by one point with colour
`V ⊗ W` (the isomorphism of Figure 13). -/
def fuseIso (V W : C) (L : List C) :
    CutNetCat.obj k (V :: W :: L) ≅ CutNetCat.obj k ((V ⊗ W) :: L) :=
  isoOfIso (α_ V W (listObj (fun X : C => X) L)).symm

/-- The last point of a family of two points may be carried once around the circle to the
first place when its colour has a dual: the families `[V, W]` and `[W, V]` are isomorphic in
the tube category. -/
def rotateIso (V W W' : C) [ExactPairing W W'] :
    CutNetCat.obj k [V, W] ≅ CutNetCat.obj k [W, V] where
  hom := Tube.conj k (whiskerLeftIso V (ρ_ W)) (whiskerLeftIso W (ρ_ V)) (Tube.rotate k V W)
  inv := Tube.conj k (whiskerLeftIso W (ρ_ V)) (whiskerLeftIso V (ρ_ W)) (Tube.rotateInv k V W W')
  hom_inv_id := by
    refine (Tube.conj_comp k (whiskerLeftIso V (ρ_ W)) (whiskerLeftIso W (ρ_ V))
      (whiskerLeftIso V (ρ_ W)) (Tube.rotate k V W) (Tube.rotateInv k V W W')).trans ?_
    rw [Tube.rotate_comp_rotateInv, Tube.conj_id]
    rfl
  inv_hom_id := by
    refine (Tube.conj_comp k (whiskerLeftIso W (ρ_ V)) (whiskerLeftIso V (ρ_ W))
      (whiskerLeftIso W (ρ_ V)) (Tube.rotateInv k V W W') (Tube.rotate k V W)).trans ?_
    rw [Tube.rotateInv_comp_rotate, Tube.conj_id]
    rfl

end CutNetCat

end

namespace TubeCat

open Autonomous

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The morphism of the tube category of a spherical fusion category from the family `L` to
the family `L'` given by the net with the strand `X` across the radius and `f` in the
rectangle. -/
def mk {L L' : List C} (X : C)
    (f : X ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X) :
    TubeCat.obj k L ⟶ TubeCat.obj k L' :=
  Tube.mk k X f

end TubeCat

end TensorCat
