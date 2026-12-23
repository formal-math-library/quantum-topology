import Canon.Lemmas.DrinfeldCenter.CentralizerForget
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.StringNet.ExtendedCylinderColour
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.FreeMod.Central
import Canon.Lemmas.TensorCat.FreeMod.Projection
import Canon.Lemmas.TensorCat.FreeMod.Retract
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive

/-!
# The unitary model of the centralizer of the central functor

Let `A` be a commutative dagger Frobenius algebra of a unitary braided fusion category `C`.
The retracts of free `A`-modules that are cut out by self-adjoint idempotents have a dagger:
the adjoint of a morphism of retracts is the adjoint of the underlying morphism of free
modules (`TensorCat.ProjMod.daggerHom`).  This file carries that dagger to the part of the
Drinfeld centre of the retracts of free modules that centralizes the image of the central
functor `C ⥤ DrinfeldCenter (ProjMod A)`.

## Main definitions

* `TensorCat.ProjMod.daggerHom`: the adjoint of a morphism between retracts cut out by
  self-adjoint idempotents.
* `TensorCat.ProjMod.IsUnitaryCentral`: a class of objects of the centre over self-adjoint
  idempotents whose underlying morphisms are all central and whose half-braidings at each
  other are unitary; `IsUnitaryCentral.daggerCategory` is the dagger of its full subcategory.
* `TensorCat.ProjMod.unitaryCentralizer`: the objects of the centre that centralize the image
  of the central functor and lie over self-adjoint idempotents.

## Main results

* `TensorCat.ProjMod.IsUnitaryCentral.isUnitaryBraidedFusion`: the full subcategory on a
  unitary class of objects, when it is a fusion category, is a unitary braided fusion
  category.
* `TensorCat.ProjMod.isUnitaryCentral_unitaryCentralizer`: the class `unitaryCentralizer A` is
  unitary; the half-braidings of its objects are cut out of the inverse braidings of `C`.
* `TensorCat.ProjMod.isEquivalence_ιOfLE_unitaryCentralizer`: the inclusion of the full
  subcategory on `unitaryCentralizer A` into the centralizer of the image of the central functor is
  an equivalence.
* `TensorCat.ProjMod.isFusion_unitaryCentralizer`,
  `TensorCat.ProjMod.isUnitaryModular_unitaryCentralizer`: the full subcategory on
  `unitaryCentralizer A` is a fusion category when the centralizer is, and a unitary modular
  category when the centralizer moreover has trivial Müger centre.
-/

open CategoryTheory MonoidalCategory MonObj Idempotents

universe v u

namespace TensorCat

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [BraidedCategory C] [IsUnitaryBraidedFusion C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C} [MonObj A] [IsDaggerFrobenius A]

namespace ProjMod

/-- The adjoint of a morphism between two retracts of free modules that are cut out by
self-adjoint idempotents: the adjoint of the underlying morphism of free modules. -/
def daggerHom {P Q : ProjMod A} (hP : dagger P.p = P.p) (hQ : dagger Q.p = Q.p) (f : P ⟶ Q) :
    Q ⟶ P :=
  ⟨dagger f.f, by
    have h := congrArg (dagger (C := FreeMod A)) f.comm
    rw [dagger_comp, dagger_comp, hP, hQ, Category.assoc] at h
    exact h⟩

section Monoidal

variable [IsCommMonObj A]

/-- The tensor product of two self-adjoint idempotents of free modules is self-adjoint. -/
theorem dagger_tensorObj_p {P Q : ProjMod A} (hP : dagger P.p = P.p) (hQ : dagger Q.p = Q.p) :
    dagger (P ⊗ Q).p = (P ⊗ Q).p := by
  change dagger (P.p ⊗ₘ Q.p) = P.p ⊗ₘ Q.p
  rw [FreeMod.dagger_tensorHom, hP, hQ]

/-- The idempotent of the unit object of the retracts of free modules is self-adjoint. -/
theorem dagger_tensorUnit_p : dagger (𝟙_ (ProjMod A)).p = (𝟙_ (ProjMod A)).p :=
  dagger_id (C := FreeMod A) _

/-- The associator of the retracts cut out by self-adjoint idempotents is unitary. -/
theorem daggerHom_associator_hom {P Q R : ProjMod A} (hP : dagger P.p = P.p)
    (hQ : dagger Q.p = Q.p) (hR : dagger R.p = R.p) :
    daggerHom (dagger_tensorObj_p (dagger_tensorObj_p hP hQ) hR)
      (dagger_tensorObj_p hP (dagger_tensorObj_p hQ hR)) (α_ P Q R).hom = (α_ P Q R).inv := by
  apply Karoubi.Hom.ext
  change dagger (((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom) =
    (P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ P.X Q.X R.X).inv
  rw [dagger_comp, FreeMod.dagger_associator, FreeMod.dagger_tensorHom,
    FreeMod.dagger_tensorHom, hP, hQ, hR, associator_inv_naturality]

/-- The left unitor of the retracts cut out by self-adjoint idempotents is unitary. -/
theorem daggerHom_leftUnitor_hom {P : ProjMod A} (hP : dagger P.p = P.p) :
    daggerHom (dagger_tensorObj_p dagger_tensorUnit_p hP) hP (λ_ P).hom = (λ_ P).inv := by
  apply Karoubi.Hom.ext
  change dagger ((𝟙_ (FreeMod A) ◁ P.p) ≫ (λ_ P.X).hom) = P.p ≫ (λ_ P.X).inv
  rw [dagger_comp, FreeMod.dagger_leftUnitor, FreeMod.dagger_whiskerLeft, hP,
    leftUnitor_inv_naturality]

/-- The right unitor of the retracts cut out by self-adjoint idempotents is unitary. -/
theorem daggerHom_rightUnitor_hom {P : ProjMod A} (hP : dagger P.p = P.p) :
    daggerHom (dagger_tensorObj_p hP dagger_tensorUnit_p) hP (ρ_ P).hom = (ρ_ P).inv := by
  apply Karoubi.Hom.ext
  change dagger ((P.p ▷ 𝟙_ (FreeMod A)) ≫ (ρ_ P.X).hom) = P.p ≫ (ρ_ P.X).inv
  rw [dagger_comp, FreeMod.dagger_rightUnitor, FreeMod.dagger_whiskerRight, hP,
    rightUnitor_inv_naturality]

end Monoidal

section Center

variable [IsCommMonObj A]

/-- A class `Q` of objects of the Drinfeld centre of the retracts of free modules is unitary
when the underlying idempotents of its objects are self-adjoint, every morphism between the
underlying retracts of two of its objects commutes with their half-braidings, and the
half-braiding of one of its objects at the underlying retract of another is unitary. -/
structure IsUnitaryCentral (Q : ObjectProperty (DrinfeldCenter (ProjMod A))) : Prop where
  dagger_p : ∀ Z, Q Z →
    dagger ((DrinfeldCenter.forget (ProjMod A)).obj Z).p =
      ((DrinfeldCenter.forget (ProjMod A)).obj Z).p
  comm : ∀ Z Z', Q Z → Q Z' → ∀ (g : (DrinfeldCenter.forget (ProjMod A)).obj Z ⟶
      (DrinfeldCenter.forget (ProjMod A)).obj Z') (U : ProjMod A),
    g ▷ U ≫ (DrinfeldCenter.halfBraiding Z' U).hom =
      (DrinfeldCenter.halfBraiding Z U).hom ≫ U ◁ g
  dagger_halfBraiding : ∀ Z Z', Q Z → Q Z' →
    dagger (DrinfeldCenter.halfBraiding Z ((DrinfeldCenter.forget (ProjMod A)).obj Z')).hom.f =
      (DrinfeldCenter.halfBraiding Z ((DrinfeldCenter.forget (ProjMod A)).obj Z')).inv.f

namespace IsUnitaryCentral

variable {Q : ObjectProperty (DrinfeldCenter (ProjMod A))} (h : IsUnitaryCentral Q)

/-- The adjoint of a morphism of the full subcategory of the centre on a unitary class of
objects: the adjoint of the underlying morphism of free modules. -/
noncomputable def daggerHom {X Y : Q.FullSubcategory} (f : X ⟶ Y) : Y ⟶ X :=
  ObjectProperty.homMk (DrinfeldCenter.homMk
    (ProjMod.daggerHom (h.dagger_p _ X.2) (h.dagger_p _ Y.2)
      ((DrinfeldCenter.forget (ProjMod A)).map f.hom))
    (h.comm _ _ Y.2 X.2 _))

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsDaggerFrobenius A] in
/-- Two morphisms of a full subcategory of the centre with the same underlying morphism of
free modules are equal. -/
theorem hom_ext_f {X Y : Q.FullSubcategory} {f g : X ⟶ Y}
    (hfg : ((DrinfeldCenter.forget (ProjMod A)).map f.hom).f =
      ((DrinfeldCenter.forget (ProjMod A)).map g.hom).f) : f = g :=
  ObjectProperty.hom_ext _ (DrinfeldCenter.hom_ext (Karoubi.Hom.ext hfg))

/-- The dagger of the full subcategory of the Drinfeld centre of the retracts of free modules
on a unitary class of objects. -/
@[reducible]
noncomputable def daggerCategory : DaggerCategory Q.FullSubcategory where
  dagger :=
    { toFun := h.daggerHom
      map_add' := fun _ _ => hom_ext_f (map_add (dagger (C := FreeMod A)) _ _)
      map_smul' := fun c _ => hom_ext_f (map_smulₛₗ (dagger (C := FreeMod A)) c _) }
  dagger_comp _ _ := hom_ext_f (dagger_comp (C := FreeMod A) _ _)
  dagger_dagger _ := hom_ext_f (dagger_dagger (C := FreeMod A) _)

/-- The dagger of the full subcategory on a unitary class of objects is positive:
`f† ≫ f = 0` only for `f = 0`. -/
theorem eq_zero_of_daggerHom_comp_self {X Y : Q.FullSubcategory} (f : X ⟶ Y)
    (hf : h.daggerHom f ≫ f = 0) : f = 0 :=
  hom_ext_f (FreeMod.eq_zero_of_dagger_comp_self _
    (congrArg (fun g : Y ⟶ Y => ((DrinfeldCenter.forget (ProjMod A)).map g.hom).f) hf))

/-- The dagger of the full subcategory on a unitary class of objects is positive. -/
theorem isPositiveDagger : @IsPositiveDagger Q.FullSubcategory _ _ _ h.daggerCategory :=
  letI := h.daggerCategory
  have hC : IsFusion ℂ C := inferInstance
  have : IsLocallyFinite ℂ C := hC.toIsLocallyFinite
  have : IsSemisimple C := hC.toIsSemisimple
  isPositiveDagger_of_add_eq_zero fun {X _ _} _ _ hab => hom_ext_f <|
    FreeMod.eq_zero_of_comp_dagger_add_comp_dagger _ _
      (congrArg (fun g : X ⟶ X => ((DrinfeldCenter.forget (ProjMod A)).map g.hom).f) hab)

/-- The braiding of the full subcategory on a unitary class of objects is unitary. -/
theorem daggerHom_braiding_hom [Q.IsMonoidal] (X Y : Q.FullSubcategory) :
    h.daggerHom (β_ X Y).hom = (β_ X Y).inv := by
  apply hom_ext_f
  have h1 : (DrinfeldCenter.forget (ProjMod A)).map (β_ X Y).inv.hom =
      (DrinfeldCenter.halfBraiding X.obj ((DrinfeldCenter.forget (ProjMod A)).obj Y.obj)).inv :=
    DrinfeldCenter.forget_map_braiding_inv X.obj Y.obj
  rw [h1]
  exact h.dagger_halfBraiding _ _ X.2 Y.2

/-- The dagger of a tensor product of morphisms of the full subcategory on a unitary class of
objects is the tensor product of the daggers. -/
theorem daggerHom_tensorHom [Q.IsMonoidal] {X X' Y Y' : Q.FullSubcategory} (f : X ⟶ X')
    (g : Y ⟶ Y') : h.daggerHom (f ⊗ₘ g) = h.daggerHom f ⊗ₘ h.daggerHom g :=
  hom_ext_f (FreeMod.dagger_tensorHom _ _)

/-- The associator of the full subcategory on a unitary class of objects is unitary. -/
theorem daggerHom_associator_hom [Q.IsMonoidal] (X Y Z : Q.FullSubcategory) :
    h.daggerHom (α_ X Y Z).hom = (α_ X Y Z).inv := by
  apply hom_ext_f
  have h1 : (DrinfeldCenter.forget (ProjMod A)).map (α_ X Y Z).inv.hom = (α_ _ _ _).inv :=
    DrinfeldCenter.forget_map_associator_inv X.obj Y.obj Z.obj
  rw [h1]
  exact congrArg Karoubi.Hom.f
    (ProjMod.daggerHom_associator_hom (h.dagger_p _ X.2) (h.dagger_p _ Y.2) (h.dagger_p _ Z.2))

/-- The left unitor of the full subcategory on a unitary class of objects is unitary. -/
theorem daggerHom_leftUnitor_hom [Q.IsMonoidal] (X : Q.FullSubcategory) :
    h.daggerHom (λ_ X).hom = (λ_ X).inv := by
  apply hom_ext_f
  have h1 : (DrinfeldCenter.forget (ProjMod A)).map (λ_ X).inv.hom = (λ_ _).inv :=
    DrinfeldCenter.forget_map_leftUnitor_inv X.obj
  rw [h1]
  exact congrArg Karoubi.Hom.f (ProjMod.daggerHom_leftUnitor_hom (h.dagger_p _ X.2))

/-- The right unitor of the full subcategory on a unitary class of objects is unitary. -/
theorem daggerHom_rightUnitor_hom [Q.IsMonoidal] (X : Q.FullSubcategory) :
    h.daggerHom (ρ_ X).hom = (ρ_ X).inv := by
  apply hom_ext_f
  have h1 : (DrinfeldCenter.forget (ProjMod A)).map (ρ_ X).inv.hom = (ρ_ _).inv :=
    DrinfeldCenter.forget_map_rightUnitor_inv X.obj
  rw [h1]
  exact congrArg Karoubi.Hom.f (ProjMod.daggerHom_rightUnitor_hom (h.dagger_p _ X.2))

/-- The full subcategory of the centre on a unitary class of objects, when it is a fusion
category, is a unitary braided fusion category. -/
theorem isUnitaryBraidedFusion [Q.IsMonoidal] [IsFusion ℂ Q.FullSubcategory] :
    @IsUnitaryBraidedFusion Q.FullSubcategory _ _ _ _ _ _ h.daggerCategory :=
  letI := h.daggerCategory
  have : FurtherNotions.IsProperMonoidalDagger Q.FullSubcategory :=
    { eq_zero_of_dagger_comp_self := h.eq_zero_of_daggerHom_comp_self
      dagger_tensorHom := h.daggerHom_tensorHom
      dagger_associator := h.daggerHom_associator_hom
      dagger_leftUnitor := h.daggerHom_leftUnitor_hom
      dagger_rightUnitor := h.daggerHom_rightUnitor_hom }
  { FurtherNotions.isUnitaryFusion_of_isPositiveDagger h.isPositiveDagger with
    dagger_braiding := h.daggerHom_braiding_hom }

end IsUnitaryCentral

/-! ### The unitary model of the centralizer of the central functor -/

variable (A) in
/-- The objects of the Drinfeld centre of the retracts of free modules whose underlying retract
is cut out by a self-adjoint idempotent. -/
def selfAdjointCenter : ObjectProperty (DrinfeldCenter (ProjMod A)) :=
  fun Z => dagger ((DrinfeldCenter.forget (ProjMod A)).obj Z).p =
    ((DrinfeldCenter.forget (ProjMod A)).obj Z).p

variable (A) in
/-- The unitary model of the centralizer of the central functor: the objects of the Drinfeld
centre of the retracts of free `A`-modules that centralize the image of the central functor
and whose underlying retract is cut out by a self-adjoint idempotent. -/
def unitaryCentralizer : ObjectProperty (DrinfeldCenter (ProjMod A)) :=
  centralizer (central A).essImage ⊓ selfAdjointCenter A

/-- The objects of the unitary model centralize the image of the central functor. -/
theorem unitaryCentralizer_le :
    unitaryCentralizer A ≤ centralizer (central A).essImage :=
  inf_le_left

instance unitaryCentralizer_isMonoidal : (unitaryCentralizer A).IsMonoidal where
  prop_unit := ⟨centralizer_unit _, dagger_tensorUnit_p⟩
  prop_tensor _ _ h₁ h₂ := ⟨centralizer_tensor h₁.1 h₂.1, dagger_tensorObj_p h₁.2 h₂.2⟩

/-- If the half-braiding of an object of the centre over a self-adjoint idempotent is unitary at
a retract `V` of a free module, it is unitary at every retract `U` of `V` whose inclusion and
projection are adjoint to each other. -/
theorem dagger_halfBraiding_of_retract {Z : DrinfeldCenter (ProjMod A)}
    (hZ : dagger ((DrinfeldCenter.forget (ProjMod A)).obj Z).p =
      ((DrinfeldCenter.forget (ProjMod A)).obj Z).p)
    {U V : ProjMod A} (r : Retract U V) (hr : dagger r.i.f = r.r.f)
    (hV : dagger (DrinfeldCenter.halfBraiding Z V).hom.f =
      (DrinfeldCenter.halfBraiding Z V).inv.f) :
    dagger (DrinfeldCenter.halfBraiding Z U).hom.f = (DrinfeldCenter.halfBraiding Z U).inv.f := by
  have hr' : dagger r.r.f = r.i.f := by rw [← hr, dagger_dagger]
  have h3 : (DrinfeldCenter.halfBraiding Z U).hom =
      (DrinfeldCenter.forget (ProjMod A)).obj Z ◁ r.i ≫ (DrinfeldCenter.halfBraiding Z V).hom ≫
        r.r ▷ (DrinfeldCenter.forget (ProjMod A)).obj Z := by
    rw [DrinfeldCenter.halfBraiding_naturality_assoc Z r.i, ← comp_whiskerRight, r.retract,
      id_whiskerRight, Category.comp_id]
  have h4 : (DrinfeldCenter.halfBraiding Z U).inv =
      r.i ▷ (DrinfeldCenter.forget (ProjMod A)).obj Z ≫ (DrinfeldCenter.halfBraiding Z V).inv ≫
        (DrinfeldCenter.forget (ProjMod A)).obj Z ◁ r.r := by
    rw [← cancel_mono (DrinfeldCenter.halfBraiding Z U).hom, Iso.inv_hom_id, Category.assoc,
      Category.assoc, DrinfeldCenter.halfBraiding_naturality Z r.r, Iso.inv_hom_id_assoc,
      ← comp_whiskerRight, r.retract, id_whiskerRight]
  have key : ∀ {X X' Y Y' : FreeMod A} (a : X ⟶ X') (m : X' ⟶ Y') (b : Y' ⟶ Y),
      dagger (a ≫ m ≫ b) = dagger b ≫ dagger m ≫ dagger a := fun a m b => by
    rw [dagger_comp, dagger_comp, Category.assoc]
  have e1 : dagger (((DrinfeldCenter.forget (ProjMod A)).obj Z).p ⊗ₘ r.i.f) =
      ((DrinfeldCenter.forget (ProjMod A)).obj Z).p ⊗ₘ r.r.f := by
    rw [FreeMod.dagger_tensorHom, hZ, hr]
  have e2 : dagger (r.r.f ⊗ₘ ((DrinfeldCenter.forget (ProjMod A)).obj Z).p) =
      r.i.f ⊗ₘ ((DrinfeldCenter.forget (ProjMod A)).obj Z).p := by
    rw [FreeMod.dagger_tensorHom, hr', hZ]
  rw [h3, h4]
  exact (key _ _ _).trans (congrArg₂ (· ≫ ·) e2 (congrArg₂ (· ≫ ·) hV e1))

/-- The half-braiding of an object of the centre that centralizes the image of the central
functor and lies over a self-adjoint idempotent is unitary at the free modules: it is the
inverse braiding of `C` cut down by the idempotent. -/
theorem dagger_halfBraiding_forget_central {Z : DrinfeldCenter (ProjMod A)}
    (hZ : unitaryCentralizer A Z) (X : C) :
    dagger (DrinfeldCenter.halfBraiding Z
        ((DrinfeldCenter.forget (ProjMod A)).obj ((central A).obj X))).hom.f =
      (DrinfeldCenter.halfBraiding Z
        ((DrinfeldCenter.forget (ProjMod A)).obj ((central A).obj X))).inv.f := by
  have hP : dagger ((DrinfeldCenter.forget (ProjMod A)).obj Z).p =
    ((DrinfeldCenter.forget (ProjMod A)).obj Z).p := hZ.2
  have h1 := (DrinfeldCenter.centralizer_essImage_iff (central A) Z).1 hZ.1 X
  have h1' : (DrinfeldCenter.halfBraiding Z
      ((DrinfeldCenter.forget (ProjMod A)).obj ((central A).obj X))).inv =
      (DrinfeldCenter.halfBraiding ((central A).obj X)
        ((DrinfeldCenter.forget (ProjMod A)).obj Z)).hom := by
    rw [← cancel_epi (DrinfeldCenter.halfBraiding Z
      ((DrinfeldCenter.forget (ProjMod A)).obj ((central A).obj X))).hom,
      Iso.hom_inv_id, h1, Iso.inv_hom_id]
  rw [h1, h1']
  change dagger (((DrinfeldCenter.forget (ProjMod A)).obj Z).p ▷ (FreeMod.of X : FreeMod A) ≫
      FreeMod.inc (β_ X ((DrinfeldCenter.forget (ProjMod A)).obj Z).X.obj).inv) =
    (FreeMod.of X : FreeMod A) ◁ ((DrinfeldCenter.forget (ProjMod A)).obj Z).p ≫
      FreeMod.inc (β_ X ((DrinfeldCenter.forget (ProjMod A)).obj Z).X.obj).hom
  rw [dagger_comp, FreeMod.dagger_inc, IsUnitaryBraidedFusion.dagger_braiding_inv,
    FreeMod.dagger_whiskerRight, hP]
  exact (FreeMod.whiskerLeft_comp_inc_braiding X _).symm

/-- The objects of the centre that centralize the image of the central functor and lie over
self-adjoint idempotents form a unitary class: their half-braidings at each other are cut out
of the inverse braidings of `C`, which are unitary. -/
theorem isUnitaryCentral_unitaryCentralizer : IsUnitaryCentral (unitaryCentralizer A) where
  dagger_p _ hZ := hZ.2
  comm _ _ hZ hZ' g U :=
    DrinfeldCenter.whiskerRight_comp_halfBraiding_of_centralizer_essImage (central A)
      exists_retract_forget_central hZ.1 hZ'.1 g U
  dagger_halfBraiding _ Z' hZ hZ' :=
    dagger_halfBraiding_of_retract hZ.2
      (V := (DrinfeldCenter.forget (ProjMod A)).obj
        ((central A).obj ((DrinfeldCenter.forget (ProjMod A)).obj Z').X.obj))
      (retractFree ((DrinfeldCenter.forget (ProjMod A)).obj Z')) hZ'.2
      (dagger_halfBraiding_forget_central hZ _)

/-- The dagger of the unitary model of the centralizer of the central functor: the adjoint of
the underlying morphism of free modules. -/
noncomputable instance unitaryCentralizer_daggerCategory :
    DaggerCategory (unitaryCentralizer A).FullSubcategory :=
  isUnitaryCentral_unitaryCentralizer.daggerCategory

/-- Every object of the Drinfeld centre of the retracts of free modules over a dagger
Frobenius algebra of a unitary fusion category is isomorphic to an object over a self-adjoint
idempotent. -/
theorem exists_iso_selfAdjointCenter (Z : DrinfeldCenter (ProjMod A)) :
    ∃ Z' : DrinfeldCenter (ProjMod A), selfAdjointCenter A Z' ∧ Nonempty (Z ≅ Z') := by
  obtain ⟨Q, -, hQ, ⟨φ⟩⟩ :=
    ProjMod.exists_iso_dagger_eq_self ((DrinfeldCenter.forget (ProjMod A)).obj Z)
  exact ⟨DrinfeldCenter.mk Q ((show Center (ProjMod A) from Z).2.ofIso φ), hQ,
    ⟨Center.isoOfIso (show Center (ProjMod A) from Z) φ⟩⟩

/-- Every object of the centralizer of the central functor is isomorphic to an object of its
unitary model. -/
theorem centralizer_le_isoClosure_unitaryCentralizer :
    centralizer (central A).essImage ≤ (unitaryCentralizer A).isoClosure := by
  intro Z hZ
  obtain ⟨Z', hZ', ⟨e⟩⟩ := exists_iso_selfAdjointCenter Z
  exact ⟨Z', ⟨centralizer_of_iso e hZ, hZ'⟩, ⟨e⟩⟩

/-- The inclusion of the unitary model of the centralizer of the central functor into the
centralizer is an equivalence. -/
theorem isEquivalence_ιOfLE_unitaryCentralizer :
    (ObjectProperty.ιOfLE (unitaryCentralizer_le (A := A))).IsEquivalence :=
  (ObjectProperty.isEquivalence_ιOfLE_iff _).2 centralizer_le_isoClosure_unitaryCentralizer

/-- The unitary model of the centralizer of the central functor is a fusion category when the
centralizer is. -/
theorem isFusion_unitaryCentralizer
    [IsFusion ℂ (centralizer (central A).essImage).FullSubcategory] :
    IsFusion ℂ (unitaryCentralizer A).FullSubcategory := by
  have hE := isEquivalence_ιOfLE_unitaryCentralizer (A := A)
  have hadd : (ObjectProperty.ιOfLE (unitaryCentralizer_le (A := A))).Additive := ⟨rfl⟩
  have hlin : (ObjectProperty.ιOfLE (unitaryCentralizer_le (A := A))).Linear ℂ := ⟨fun _ _ => rfl⟩
  have hte : IsTensorEquivalent ℂ (unitaryCentralizer A).FullSubcategory
      (centralizer (central A).essImage).FullSubcategory :=
    ⟨ObjectProperty.ιOfLE unitaryCentralizer_le, inferInstance,
      IsTensorFunctor.of_isEquivalence _, hE⟩
  exact hte.symm.isFusion

/-- The unitary model of the centralizer of the central functor is a unitary braided fusion
category when it is a fusion category. -/
instance isUnitaryBraidedFusion_unitaryCentralizer
    [IsFusion ℂ (unitaryCentralizer A).FullSubcategory] :
    IsUnitaryBraidedFusion (unitaryCentralizer A).FullSubcategory :=
  isUnitaryCentral_unitaryCentralizer.isUnitaryBraidedFusion

/-- The unitary model of the centralizer of the central functor is a unitary modular category
when the centralizer has trivial Müger centre. -/
theorem isUnitaryModular_unitaryCentralizer
    [IsFusion ℂ (unitaryCentralizer A).FullSubcategory]
    (hM : HasTrivialMugerCenter (centralizer (central A).essImage).FullSubcategory) :
    IsUnitaryModular (unitaryCentralizer A).FullSubcategory :=
  have := isEquivalence_ιOfLE_unitaryCentralizer (A := A)
  have : (ObjectProperty.ιOfLE (unitaryCentralizer_le (A := A))).Additive := ⟨rfl⟩
  { isUnitaryBraidedFusion_unitaryCentralizer with
    hasTrivialMugerCenter :=
      HasTrivialMugerCenter.of_essSurj (ObjectProperty.ιOfLE unitaryCentralizer_le) hM }

end Center

end ProjMod

end TensorCat
