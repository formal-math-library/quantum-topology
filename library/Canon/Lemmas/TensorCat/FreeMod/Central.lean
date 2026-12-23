import Canon.Lemmas.CategoryTheory.KaroubiCenter
import Canon.Lemmas.TensorCat.FreeMod.Fusion
import Canon.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter

/-!
# The central structure of the free module functor

Let `A` be a commutative algebra of a braided monoidal category `C`.  The braiding `β_ X W` of
`C` is natural in `W` for all morphisms of free `A`-modules, so the free module on `X` is an
object of the Drinfeld centre of the category of free modules, and of its idempotent completion
`ProjMod A`: this is the central functor `TensorCat.ProjMod.central A : C ⥤ DrinfeldCenter
(ProjMod A)`, a braided monoidal functor over the free module functor.

When `X` centralizes `A`, the inverse braidings `(β_ W X)⁻¹` are natural as well; they give a
second lift `TensorCat.ProjMod.centralRev`, and the two lifts of two objects centralize each
other in the Drinfeld centre.
-/

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v₁ v u₁ u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

namespace FreeMod

omit [IsCommMonObj A] in
/-- The braiding `β_ X W` of `C` is natural in `W` for all morphisms of free modules. -/
theorem whiskerLeft_comp_inc_braiding (X : C) {W W' : FreeMod A} (g : W ⟶ W') :
    (of X : FreeMod A) ◁ g ≫ inc (β_ X W'.obj).hom =
      (inc (β_ X W.obj).hom : (of X : FreeMod A) ⊗ W ⟶ W ⊗ of X) ≫ g ▷ (of X : FreeMod A) := by
  ext
  simp only [comp_inc_hom, inc_comp_hom, whiskerLeft_hom, whiskerRight_hom, slide,
    tensorObj_obj, Category.assoc]
  rw [← BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

omit [IsCommMonObj A] in
/-- The inverse braiding `(β_ W X)⁻¹` of `C` is natural in `W` for all morphisms of free
modules when `X` centralizes `A`. -/
theorem whiskerLeft_comp_inc_braiding_inv {X : C} (hX : Centralize X A) {W W' : FreeMod A}
    (g : W ⟶ W') :
    (of X : FreeMod A) ◁ g ≫ inc (β_ W'.obj X).inv =
      (inc (β_ W.obj X).inv : (of X : FreeMod A) ⊗ W ⟶ W ⊗ of X) ≫ g ▷ (of X : FreeMod A) := by
  have hc : (β_ A X).inv ≫ (β_ X A).inv = 𝟙 (X ⊗ A) := by
    have h : (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A) := hX
    calc (β_ A X).inv ≫ (β_ X A).inv
        = ((β_ X A).hom ≫ (β_ A X).hom) ≫ (β_ A X).inv ≫ (β_ X A).inv := by
          rw [h, Category.id_comp]
      _ = 𝟙 (X ⊗ A) := by simp
  ext
  simp only [comp_inc_hom, inc_comp_hom, whiskerLeft_hom, whiskerRight_hom, slide,
    tensorObj_obj, Category.assoc]
  rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
    BraidedCategory.braiding_tensor_left_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    hc, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- The half-braiding of the free module on `X` given by the braidings `β_ X W` of `C`. -/
def halfBraiding (X : C) : HalfBraiding (of X : FreeMod A) where
  β W := incIso (β_ X W.obj)
  monoidal U U' := by
    simp only [incIso_hom, associator_eq, incIso_inv, inc_whiskerRight, whiskerLeft_inc,
      ← inc_comp]
    exact congrArg _ (BraidedCategory.braiding_tensor_right_hom X U.obj U'.obj)
  naturality f := whiskerLeft_comp_inc_braiding X f

/-- The half-braiding of the free module on an object `X` that centralizes `A`, given by the
inverse braidings `(β_ W X)⁻¹` of `C`. -/
def halfBraidingRev {X : C} (hX : Centralize X A) : HalfBraiding (of X : FreeMod A) where
  β W := (incIso (β_ W.obj X)).symm
  monoidal U U' := by
    simp only [Iso.symm_hom, incIso_hom, associator_eq, incIso_inv, inc_whiskerRight,
      whiskerLeft_inc, ← inc_comp]
    exact congrArg _ (BraidedCategory.braiding_tensor_left_inv U.obj U'.obj X)
  naturality f := whiskerLeft_comp_inc_braiding_inv hX f

/-- The half-braiding of the free module on `X` with a free module `W` is given by the braiding
`β_ X W` of `C`. -/
@[simp] theorem halfBraiding_β_hom (X : C) (W : FreeMod A) :
    ((halfBraiding X).β W).hom = (inc (β_ X W.obj).hom : (of X : FreeMod A) ⊗ W ⟶ W ⊗ of X) :=
  rfl

/-! ### The two lifts of the free module functor to the centre of the free modules -/

/-- The half-braidings of the free modules are natural in the generating object. -/
private theorem halfBraiding_map {X Y : C} (f : X ⟶ Y) (U : FreeMod A) :
    (free A).map f ▷ U ≫ ((halfBraiding Y).β U).hom =
      ((halfBraiding X).β U).hom ≫ U ◁ (free A).map f := by
  change (inc f : (of X : FreeMod A) ⟶ of Y) ▷ U ≫ inc (β_ Y U.obj).hom =
    inc (β_ X U.obj).hom ≫ U ◁ (inc f : (of X : FreeMod A) ⟶ of Y)
  rw [inc_whiskerRight, whiskerLeft_inc, ← inc_comp, ← inc_comp]
  exact congrArg _ (BraidedCategory.braiding_naturality_left f U.obj)

variable (A) in
/-- The lift of the free module functor to the Drinfeld centre of the category of free
modules: the free module on `X` with the half-braiding given by the braidings `β_ X W`. -/
def centerFunctor : C ⥤ Center (FreeMod A) :=
  Center.liftFunctor (free A) (fun X => halfBraiding X) halfBraiding_map

/-- The half-braiding of the free module on the unit of `C` is the half-braiding of the unit of the
centre, along the unit morphism of the free module functor. -/
private theorem halfBraiding_ε (U : FreeMod A) :
    Functor.LaxMonoidal.ε (free A) ▷ U ≫ ((halfBraiding (𝟙_ C)).β U).hom =
      ((𝟙_ (Center (FreeMod A))).2.β U).hom ≫ U ◁ Functor.LaxMonoidal.ε (free A) := by
  change 𝟙 (𝟙_ (FreeMod A)) ▷ U ≫ inc (β_ (𝟙_ C) U.obj).hom =
    ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ 𝟙 (𝟙_ (FreeMod A))
  erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id]
  rw [leftUnitor_eq, rightUnitor_eq, incIso_hom, incIso_inv, ← inc_comp]
  exact congrArg _ (braiding_tensorUnit_left U.obj)

/-- The half-braiding of the free module on a tensor product `X ⊗ Y` is the half-braiding of the
tensor product in the centre, along the tensor morphism of the free module functor. -/
private theorem halfBraiding_μ (X Y : C) (U : FreeMod A) :
    Functor.LaxMonoidal.μ (free A) X Y ▷ U ≫ ((halfBraiding (X ⊗ Y)).β U).hom =
      ((α_ ((free A).obj X) ((free A).obj Y) U).hom ≫
        (free A).obj X ◁ ((halfBraiding Y).β U).hom ≫
          (α_ ((free A).obj X) U ((free A).obj Y)).inv ≫
            ((halfBraiding X).β U).hom ▷ (free A).obj Y ≫
              (α_ U ((free A).obj X) ((free A).obj Y)).hom) ≫
        U ◁ Functor.LaxMonoidal.μ (free A) X Y := by
  change 𝟙 (of X ⊗ of Y : FreeMod A) ▷ U ≫ inc (β_ (X ⊗ Y) U.obj).hom =
    (inc (α_ X Y U.obj).hom ≫ (of X : FreeMod A) ◁ (inc (β_ Y U.obj).hom : of Y ⊗ U ⟶ U ⊗ of Y) ≫
      inc (α_ X U.obj Y).inv ≫ (inc (β_ X U.obj).hom : (of X : FreeMod A) ⊗ U ⟶ U ⊗ of X) ▷ of Y ≫
        inc (α_ U.obj X Y).hom) ≫ U ◁ 𝟙 (of X ⊗ of Y : FreeMod A)
  erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id]
  rw [whiskerLeft_inc, inc_whiskerRight, ← inc_comp, ← inc_comp, ← inc_comp, ← inc_comp]
  exact congrArg _ (BraidedCategory.braiding_tensor_left_hom X Y U.obj)

/-- The lift of the free module functor to the centre of the free modules is monoidal, with
identity structure morphisms. -/
noncomputable instance centerFunctorMonoidal : (centerFunctor A).Monoidal :=
  Center.liftFunctorMonoidal (free A) (fun X => halfBraiding X) halfBraiding_map halfBraiding_ε
    halfBraiding_μ

/-- The lift of the free module functor to the centre of the free modules is braided. -/
noncomputable instance centerFunctorBraided : (centerFunctor A).Braided :=
  Center.liftFunctorBraided (free A) (fun X => halfBraiding X) halfBraiding_map halfBraiding_ε
    halfBraiding_μ (fun X Y => by
    change 𝟙 (of X ⊗ of Y : FreeMod A) ≫ inc (β_ X Y).hom =
      inc (β_ X Y).hom ≫ 𝟙 (of Y ⊗ of X : FreeMod A)
    erw [Category.id_comp, Category.comp_id])

/-! ### The second lift, along a functor whose values centralize `A` -/

section Rev

variable {D : Type u₁} [Category.{v₁} D] (G : D ⥤ C) (h : ∀ d, Centralize (G.obj d) A)

/-- The half-braidings by the inverse braidings are natural along the morphisms of `D`. -/
private theorem halfBraidingRev_map {p q : D} (f : p ⟶ q) (U : FreeMod A) :
    (G ⋙ free A).map f ▷ U ≫ ((halfBraidingRev (h q)).β U).hom =
      ((halfBraidingRev (h p)).β U).hom ≫ U ◁ (G ⋙ free A).map f := by
  change (inc (G.map f) : (of (G.obj p) : FreeMod A) ⟶ of (G.obj q)) ▷ U ≫
      inc (β_ U.obj (G.obj q)).inv =
    inc (β_ U.obj (G.obj p)).inv ≫ U ◁ (inc (G.map f) : (of (G.obj p) : FreeMod A) ⟶ of (G.obj q))
  rw [inc_whiskerRight, whiskerLeft_inc, ← inc_comp, ← inc_comp]
  exact congrArg _ (BraidedCategory.braiding_inv_naturality_left (G.map f) U.obj)

/-- The second lift of the free module functor to the Drinfeld centre of the category of free
modules, along a functor `G` whose values centralize `A`: the free module on `G d` with the
half-braiding given by the inverse braidings `(β_ W (G d))⁻¹`. -/
def centerFunctorRev : D ⥤ Center (FreeMod A) :=
  Center.liftFunctor (G ⋙ free A) (fun d => halfBraidingRev (h d)) (halfBraidingRev_map G h)

variable [MonoidalCategory D] [G.Monoidal]

/-- The unit morphism of the composite of `G` and the free module functor is given by the unit
morphism of `G`. -/
private theorem comp_free_ε :
    Functor.LaxMonoidal.ε (G ⋙ free A) =
      (inc (Functor.LaxMonoidal.ε G) : (of (𝟙_ C) : FreeMod A) ⟶ of (G.obj (𝟙_ D))) := by
  rw [Functor.LaxMonoidal.comp_ε, free_ε]
  exact Category.id_comp _

/-- The tensor morphism of the composite of `G` and the free module functor is given by the tensor
morphism of `G`. -/
private theorem comp_free_μ (p q : D) :
    Functor.LaxMonoidal.μ (G ⋙ free A) p q =
      (inc (Functor.LaxMonoidal.μ G p q) :
        (of (G.obj p ⊗ G.obj q) : FreeMod A) ⟶ of (G.obj (p ⊗ q))) := by
  rw [Functor.LaxMonoidal.comp_μ, free_μ]
  exact Category.id_comp _

/-- The half-braiding by the inverse braidings at the unit of `D` is the half-braiding of the unit
of the centre, along the unit morphism of the composite functor. -/
private theorem halfBraidingRev_ε (U : FreeMod A) :
    Functor.LaxMonoidal.ε (G ⋙ free A) ▷ U ≫ ((halfBraidingRev (h (𝟙_ D))).β U).hom =
      ((𝟙_ (Center (FreeMod A))).2.β U).hom ≫ U ◁ Functor.LaxMonoidal.ε (G ⋙ free A) := by
  rw [comp_free_ε]
  change (inc (Functor.LaxMonoidal.ε G) : (of (𝟙_ C) : FreeMod A) ⟶ of (G.obj (𝟙_ D))) ▷ U ≫
      inc (β_ U.obj (G.obj (𝟙_ D))).inv =
    ((λ_ U).hom ≫ (ρ_ U).inv) ≫
      U ◁ (inc (Functor.LaxMonoidal.ε G) : (of (𝟙_ C) : FreeMod A) ⟶ of (G.obj (𝟙_ D)))
  rw [inc_whiskerRight, whiskerLeft_inc, leftUnitor_eq, rightUnitor_eq, incIso_hom, incIso_inv,
    ← inc_comp, ← inc_comp, ← inc_comp]
  refine congrArg _ ?_
  rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right,
    Category.assoc]

/-- The half-braiding by the inverse braidings at a tensor product `p ⊗ q` is the half-braiding of
the tensor product in the centre, along the tensor morphism of the composite functor. -/
private theorem halfBraidingRev_μ (p q : D) (U : FreeMod A) :
    Functor.LaxMonoidal.μ (G ⋙ free A) p q ▷ U ≫ ((halfBraidingRev (h (p ⊗ q))).β U).hom =
      ((α_ ((G ⋙ free A).obj p) ((G ⋙ free A).obj q) U).hom ≫
        (G ⋙ free A).obj p ◁ ((halfBraidingRev (h q)).β U).hom ≫
          (α_ ((G ⋙ free A).obj p) U ((G ⋙ free A).obj q)).inv ≫
            ((halfBraidingRev (h p)).β U).hom ▷ (G ⋙ free A).obj q ≫
              (α_ U ((G ⋙ free A).obj p) ((G ⋙ free A).obj q)).hom) ≫
        U ◁ Functor.LaxMonoidal.μ (G ⋙ free A) p q := by
  rw [comp_free_μ]
  change (inc (Functor.LaxMonoidal.μ G p q) :
        (of (G.obj p ⊗ G.obj q) : FreeMod A) ⟶ of (G.obj (p ⊗ q))) ▷ U ≫
      inc (β_ U.obj (G.obj (p ⊗ q))).inv =
    (inc (α_ (G.obj p) (G.obj q) U.obj).hom ≫
      (of (G.obj p) : FreeMod A) ◁
          (inc (β_ U.obj (G.obj q)).inv : of (G.obj q) ⊗ U ⟶ U ⊗ of (G.obj q)) ≫
        inc (α_ (G.obj p) U.obj (G.obj q)).inv ≫
          (inc (β_ U.obj (G.obj p)).inv : (of (G.obj p) : FreeMod A) ⊗ U ⟶ U ⊗ of (G.obj p)) ▷
              of (G.obj q) ≫
            inc (α_ U.obj (G.obj p) (G.obj q)).hom) ≫
      U ◁ (inc (Functor.LaxMonoidal.μ G p q) :
        (of (G.obj p ⊗ G.obj q) : FreeMod A) ⟶ of (G.obj (p ⊗ q)))
  rw [inc_whiskerRight, whiskerLeft_inc, whiskerLeft_inc, inc_whiskerRight, ← inc_comp,
    ← inc_comp, ← inc_comp, ← inc_comp, ← inc_comp, ← inc_comp]
  refine congrArg _ ?_
  rw [BraidedCategory.braiding_inv_naturality_left,
    BraidedCategory.braiding_tensor_right_inv]

/-- The second lift of the free module functor is monoidal when `G` is, with the structure
morphisms of `G`. -/
noncomputable instance centerFunctorRevMonoidal : (centerFunctorRev G h).Monoidal :=
  Center.liftFunctorMonoidal (G ⋙ free A) (fun d => halfBraidingRev (h d))
    (halfBraidingRev_map G h) (halfBraidingRev_ε G h) (halfBraidingRev_μ G h)

end Rev

section RevBraided

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D] (G : D ⥤ C)
  [G.Braided] (h : ∀ d, Centralize (G.obj d) A)

/-- The composite functor takes the inverse braiding of `D` to the half-braiding by the inverse
braidings, along its tensor morphisms. -/
private theorem halfBraidingRev_braided (p q : D) :
    Functor.LaxMonoidal.μ (G ⋙ free A) p q ≫ (G ⋙ free A).map (β_ q p).inv =
      ((halfBraidingRev (h p)).β ((G ⋙ free A).obj q)).hom ≫
        Functor.LaxMonoidal.μ (G ⋙ free A) q p := by
  rw [comp_free_μ, comp_free_μ]
  change inc (Functor.LaxMonoidal.μ G p q) ≫ inc (G.map (β_ q p).inv) =
    inc (β_ (G.obj q) (G.obj p)).inv ≫ inc (Functor.LaxMonoidal.μ G q p)
  rw [← inc_comp, ← inc_comp]
  refine congrArg _ ?_
  have hb := Functor.LaxBraided.braided (F := G) q p
  rw [Iso.eq_inv_comp, ← reassoc_of% hb, ← G.map_comp, Iso.hom_inv_id, G.map_id,
    Category.comp_id]

/-- The second lift of the free module functor is braided for the reverse braiding of its
source, when `G` is braided. -/
@[instance_reducible]
noncomputable def centerFunctorRevBraided :
    @Functor.Braided D _ _ (reverseBraiding D) (Center (FreeMod A)) _ _ _
      (centerFunctorRev G h) :=
  @Center.liftFunctorBraided D _ (FreeMod A) _ _ (G ⋙ free A) (fun d => halfBraidingRev (h d))
    (halfBraidingRev_map G h) _ _ (halfBraidingRev_ε G h) (halfBraidingRev_μ G h)
    (reverseBraiding D) (halfBraidingRev_braided G h)

end RevBraided

end FreeMod

namespace ProjMod

/-! ### The central functor to the centre of the retracts of free modules -/

variable (A) in
/-- The central functor of a commutative algebra `A` of a braided monoidal category `C`: the
free module on `X`, in the Drinfeld centre of the category of retracts of free `A`-modules,
with the half-braiding given by the braidings `β_ X W` of `C`, cut down by the idempotents. -/
noncomputable def central : C ⥤ DrinfeldCenter (ProjMod A) :=
  FreeMod.centerFunctor A ⋙ Karoubi.centerFunctor (FreeMod A)

/-- The central functor is monoidal, with identity structure morphisms. -/
noncomputable instance centralMonoidal : (central A).Monoidal :=
  inferInstanceAs (FreeMod.centerFunctor A ⋙ Karoubi.centerFunctor (FreeMod A)).Monoidal

/-- The central functor is braided. -/
noncomputable instance centralBraided : (central A).Braided :=
  inferInstanceAs (FreeMod.centerFunctor A ⋙ Karoubi.centerFunctor (FreeMod A)).Braided

/-- The inverse of the half-braiding of the image of `X` under the central functor. -/
theorem halfBraiding_central_inv_f (X : C) (U : ProjMod A) :
    (DrinfeldCenter.halfBraiding ((central A).obj X) U).inv.f =
      U.p ▷ (FreeMod.of X : FreeMod A) ≫ FreeMod.inc (β_ X U.X.obj).inv := rfl

section Rev

variable {D : Type u₁} [Category.{v₁} D] (G : D ⥤ C) (h : ∀ d, Centralize (G.obj d) A)

/-- The second central functor, along a functor `G` whose values centralize `A`: the free
module on `G d` with the half-braiding given by the inverse braidings `(β_ W (G d))⁻¹` of `C`,
cut down by the idempotents. -/
noncomputable def centralRev : D ⥤ DrinfeldCenter (ProjMod A) :=
  FreeMod.centerFunctorRev G h ⋙ Karoubi.centerFunctor (FreeMod A)

/-- The second central functor is monoidal when `G` is, with the structure morphisms of `G`. -/
noncomputable instance centralRevMonoidal [MonoidalCategory D] [G.Monoidal] :
    (centralRev G h).Monoidal :=
  inferInstanceAs (FreeMod.centerFunctorRev G h ⋙ Karoubi.centerFunctor (FreeMod A)).Monoidal

/-- The images of the two central functors centralize each other in the Drinfeld centre. -/
theorem centralize_central_centralRev (W : C) (d : D) :
    Centralize ((central A).obj W) ((centralRev G h).obj d) := by
  refine Center.ext _ _ (Karoubi.Hom.ext ?_)
  change ((FreeMod.of W : FreeMod A) ◁ 𝟙 (FreeMod.of (G.obj d)) ≫
      FreeMod.inc (β_ W (G.obj d)).hom) ≫
    ((FreeMod.of (G.obj d) : FreeMod A) ◁ 𝟙 (FreeMod.of W) ≫
      FreeMod.inc (β_ W (G.obj d)).inv) =
    𝟙 (FreeMod.of W : FreeMod A) ⊗ₘ 𝟙 (FreeMod.of (G.obj d))
  erw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.id_comp, ← FreeMod.inc_comp, Iso.hom_inv_id, FreeMod.inc_id,
    MonoidalCategory.id_tensorHom_id]
  rfl

end Rev

section RevBraided

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D] (G : D ⥤ C)
  [G.Braided] (h : ∀ d, Centralize (G.obj d) A)

/-- The second central functor is braided for the reverse braiding of its source, when `G` is
braided: it sends the inverse braiding `(β_ q p)⁻¹` to the braiding of the images of `p` and
`q` in the Drinfeld centre. -/
@[instance_reducible]
noncomputable def centralRevBraided :
    @Functor.Braided D _ _ (reverseBraiding D) (DrinfeldCenter (ProjMod A)) _ _ _
      (centralRev G h) :=
  @Functor.Braided.instComp D _ _ (reverseBraiding D) (Center (FreeMod A)) _ _ _
    (Center (Karoubi (FreeMod A))) _ _ _ (FreeMod.centerFunctorRev G h)
    (Karoubi.centerFunctor (FreeMod A)) (FreeMod.centerFunctorRevBraided G h) _

end RevBraided

/-! ### Additivity, linearity and faithfulness -/

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The central functor is additive. -/
instance central_additive : (central A).Additive where
  map_add {X Y f g} := DrinfeldCenter.hom_ext (by
    change (free A).map (f + g) = (free A).map f + (free A).map g
    exact Functor.map_add _)

/-- The second central functor is additive when `G` is. -/
instance centralRev_additive {D : Type u₁} [Category.{v₁} D] [Preadditive D] (G : D ⥤ C)
    [G.Additive] (h : ∀ d, Centralize (G.obj d) A) : (centralRev G h).Additive where
  map_add {X Y f g} := DrinfeldCenter.hom_ext (by
    change (free A).map (G.map (f + g)) = (free A).map (G.map f) + (free A).map (G.map g)
    rw [Functor.map_add, Functor.map_add])

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The central functor is linear. -/
instance central_linear : (central A).Linear k where
  map_smul {X Y} f c := DrinfeldCenter.hom_ext (by
    change (free A).map (c • f) = c • (free A).map f
    exact Functor.map_smul _ _ _)

/-- The second central functor is linear when `G` is. -/
instance centralRev_linear {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]
    (G : D ⥤ C) [G.Additive] [G.Linear k] (h : ∀ d, Centralize (G.obj d) A) :
    (centralRev G h).Linear k where
  map_smul {X Y} f c := DrinfeldCenter.hom_ext (by
    change (free A).map (G.map (c • f)) = c • (free A).map (G.map f)
    rw [Functor.map_smul, Functor.map_smul])

end Linear

omit [BraidedCategory C] [IsCommMonObj A] in
/-- The free module functor is faithful when the unit of `A` has a retraction. -/
theorem free_faithful {e : A ⟶ 𝟙_ C} (he : η[A] ≫ e = 𝟙 (𝟙_ C)) : (free A).Faithful where
  map_injective {X Y f g} hfg := by
    have h1 : (FreeMod.inc f : (FreeMod.of X : FreeMod A) ⟶ FreeMod.of Y).hom =
        (FreeMod.inc g : (FreeMod.of X : FreeMod A) ⟶ FreeMod.of Y).hom :=
      congrArg (fun φ : (free A).obj X ⟶ (free A).obj Y => φ.f.hom) hfg
    have h2 : ∀ a : X ⟶ Y, (a ≫ FreeMod.unit A Y) ≫ Y ◁ e ≫ (ρ_ Y).hom = a := fun a => by
      rw [FreeMod.unit, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        he, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    rw [← h2 f, ← h2 g]
    exact congrArg (· ≫ Y ◁ e ≫ (ρ_ Y).hom) h1

/-- The central functor is faithful when the unit of `A` has a retraction. -/
theorem central_faithful {e : A ⟶ 𝟙_ C} (he : η[A] ≫ e = 𝟙 (𝟙_ C)) : (central A).Faithful :=
  haveI := free_faithful he
  ⟨fun {_ _ _ _} hfg => (free A).map_injective
    (congrArg (DrinfeldCenter.forget (ProjMod A)).map hfg)⟩

/-- The second central functor is faithful when the free module functor is faithful on the
values of `G`. -/
theorem centralRev_faithful {D : Type u₁} [Category.{v₁} D] (G : D ⥤ C)
    (h : ∀ d, Centralize (G.obj d) A) [(G ⋙ free A).Faithful] : (centralRev G h).Faithful :=
  ⟨fun {_ _ _ _} hfg => (G ⋙ free A).map_injective
    (congrArg (DrinfeldCenter.forget (ProjMod A)).map hfg)⟩

/-- The second central functor is full when the free module functor is full on the values of
`G`: a morphism of `C` commutes with the inverse braidings. -/
theorem centralRev_full {D : Type u₁} [Category.{v₁} D] (G : D ⥤ C)
    (h : ∀ d, Centralize (G.obj d) A) [(G ⋙ free A).Full] : (centralRev G h).Full where
  map_surjective {d d'} φ := by
    obtain ⟨f, hf⟩ := (G ⋙ free A).map_surjective ((DrinfeldCenter.forget (ProjMod A)).map φ)
    exact ⟨f, DrinfeldCenter.hom_ext hf⟩

end ProjMod

end TensorCat
