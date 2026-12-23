import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingGrayCat
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Delooping

/-!
# Deloopings over a monoid as linear Gray categories

Let the words of a braided fusion category `C` be steps between the elements of a monoid `K`.  These
elements are the objects of a linear Gray monoid: its 1-morphisms are the steps, both of its
compositions of 1-morphisms are the tensor product of words, and the interchange is the braiding.

## Main definitions

* `FurtherProofs.EmergentFermions.StepDelooping.gray`: the linear Gray category, constant on a set
  of objects.
-/

universe w u

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion TensorCat

namespace FurtherProofs.EmergentFermions.StepDelooping

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [MonoidalCategory C]
  [RightRigidCategory C] {K : Type u} [Monoid K] {R : StepRelation (SignedWord C) K}

@[ext]
theorem Hom.ext {x y : StepDelooping R} {f g : Hom x y} (h : f.obj = g.obj) : f = g := by
  cases f; cases g; cases h; rfl

/-- The word of a step. -/
abbrev word {x y : StepDelooping R} (f : x ⟶ y) : SignedWord C := Hom.obj f

/-- The morphism of an equality of steps is that of the equality of their words. -/
theorem eqToHom_eq {x y : StepDelooping R} {f g : x ⟶ y} (h : f = g) :
    (eqToHom h : f ⟶ g) = (eqToHom (congrArg Hom.obj h) : Hom.obj f ⟶ Hom.obj g) := by
  subst h; rfl

instance : Bicategory.Strict (StepDelooping R) where
  id_comp f := Hom.ext (SignedWord.ext (List.nil_append _))
  comp_id f := Hom.ext (SignedWord.ext (List.append_nil _))
  assoc f g h := Hom.ext (SignedWord.ext (List.append_assoc _ _ _))
  leftUnitor_eqToIso f := Iso.ext (by rw [eqToIso.hom, eqToHom_eq]; rfl)
  rightUnitor_eqToIso f := Iso.ext (by rw [eqToIso.hom, eqToHom_eq]; rfl)
  associator_eqToIso f g h := Iso.ext (by rw [eqToIso.hom, eqToHom_eq]; rfl)

/-- Steps may be multiplied on the left. -/
theorem isStep_mul_left (a : K) {x y : K} {V : SignedWord C} (h : R.IsStep x y V) :
    R.IsStep (a * x) (a * y) V :=
  R.tensor (R.unit a) h

/-- Steps may be multiplied on the right. -/
theorem isStep_mul_right (a : K) {x y : K} {V : SignedWord C} (h : R.IsStep x y V) :
    R.IsStep (x * a) (y * a) V := by
  have e : V ⊗ 𝟙_ _ = V := SignedWord.ext (List.append_nil _)
  exact e ▸ R.tensor h (R.unit a)

/-- 2-morphisms between steps with equal words are equal when they are equal as morphisms of
words. -/
theorem cell_heq {x y x' y' : StepDelooping R} {f g : x ⟶ y} {f' g' : x' ⟶ y'} (η : f ⟶ g)
    (η' : f' ⟶ g') (hx : x = x') (hy : y = y') (hf : Hom.obj f = Hom.obj f')
    (hg : Hom.obj g = Hom.obj g')
    (h : HEq (show Hom.obj f ⟶ Hom.obj g from η) (show Hom.obj f' ⟶ Hom.obj g' from η')) :
    HEq η η' := by
  subst hx hy
  obtain rfl : f = f' := Hom.ext hf
  obtain rfl : g = g' := Hom.ext hg
  exact h

/-- A step read between two other elements. -/
abbrev shift {x y x' y' : StepDelooping R}
    (h : ∀ {V}, R.IsStep x.elt y.elt V → R.IsStep x'.elt y'.elt V) : (x ⟶ y) ⥤ (x' ⟶ y') where
  obj f := (⟨Hom.obj f, h (Hom.isStep f)⟩ : Hom x' y')
  map η := η

/-- Reading between the same elements is the identity. -/
theorem shift_heq_id {x y x' y' : StepDelooping R}
    (h : ∀ {V}, R.IsStep x.elt y.elt V → R.IsStep x'.elt y'.elt V) (hx : x' = x) (hy : y' = y) :
    HEq (shift h) (𝟭 (x ⟶ y)) := by
  subst hx hy; rfl

/-- Reading between equal elements gives the same functor. -/
theorem shift_heq {x y x' y' x'' y'' : StepDelooping R}
    (h : ∀ {V}, R.IsStep x.elt y.elt V → R.IsStep x'.elt y'.elt V)
    (h' : ∀ {V}, R.IsStep x.elt y.elt V → R.IsStep x''.elt y''.elt V) (hx : x' = x'')
    (hy : y' = y'') : HEq (shift h) (shift h') := by
  subst hx hy; rfl

theorem ext {x y : StepDelooping R} (h : x.elt = y.elt) : x = y := by
  cases x; cases y; cases h; rfl

variable [Preadditive C] [Linear k C] [IsFusion k C]

instance : Bicategory.LocallyLinear k (StepDelooping R) where
  homFinite _ _ := ⟨fun f g => SignedWord.finiteDimensional_hom k (Hom.obj f) (Hom.obj g)⟩
  whiskerLeft_add f _ _ η θ :=
    (SignedWord.monoidalPreadditive k).whiskerLeft_add (X := Hom.obj f) η θ
  whiskerLeft_smul f _ _ r η :=
    @MonoidalLinear.whiskerLeft_smul k _ (SignedWord C) _ _ _ _ (SignedWord.monoidalPreadditive k)
      (SignedWord.monoidalLinear k) (Hom.obj f) _ _ r η
  add_whiskerRight η θ h :=
    (SignedWord.monoidalPreadditive k).add_whiskerRight (X := Hom.obj h) η θ
  smul_whiskerRight r η h :=
    @MonoidalLinear.smul_whiskerRight k _ (SignedWord C) _ _ _ _ (SignedWord.monoidalPreadditive k)
      (SignedWord.monoidalLinear k) r _ _ η (Hom.obj h)

variable (k R) in
/-- The elements of the monoid as objects of a strict linear 2-category. -/
def twoCat : LinearTwoCat.{w, u} k where
  Obj := StepDelooping R

/-- Multiplying with an element on one side. -/
def shiftFun (t : twoCat k R → twoCat k R)
    (ht : ∀ {x y : twoCat k R} {V}, R.IsStep x.elt y.elt V → R.IsStep (t x).elt (t y).elt V) :
    LinearTwoFun (twoCat k R) (twoCat k R) t where
  map x y := shift (R := R) (ht (x := x) (y := y))
  linear _ _ := ⟨{ map_add := rfl }, { map_smul := fun _ _ => rfl }⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [BraidedCategory C] (ι : Type)

variable (k R) in
/-- The linear Gray category of steps, the same between any two objects of `ι`: words are composed
and multiplied by their tensor product, with the braiding as interchange. -/
noncomputable def gray : LinearGrayCat.{w, u} k ι where
  hom _ _ := twoCat k R
  unit _ := ⟨1⟩
  tensor a b := ⟨a.elt * b.elt⟩
  tensor_assoc _ _ _ := ext (mul_assoc _ _ _)
  unit_tensor _ := ext (one_mul _)
  tensor_unit _ := ext (mul_one _)
  left a := shiftFun (fun b => ⟨a.elt * b.elt⟩) (isStep_mul_left a.elt)
  right b := shiftFun (fun a => ⟨a.elt * b.elt⟩) (isStep_mul_right b.elt)
  left_unit _ _ := shift_heq_id (isStep_mul_left 1) (ext (one_mul _)) (ext (one_mul _))
  right_unit _ _ := shift_heq_id (isStep_mul_right 1) (ext (mul_one _)) (ext (mul_one _))
  left_tensor a b _ _ := shift_heq
    (fun h => isStep_mul_left a.elt (isStep_mul_left b.elt h)) (isStep_mul_left (a.elt * b.elt))
    (ext (mul_assoc _ _ _).symm) (ext (mul_assoc _ _ _).symm)
  right_tensor a b _ _ := shift_heq
    (fun h => isStep_mul_right b.elt (isStep_mul_right a.elt h)) (isStep_mul_right (a.elt * b.elt))
    (ext (mul_assoc _ _ _)) (ext (mul_assoc _ _ _))
  left_right a b _ _ := shift_heq (fun h => isStep_mul_left a.elt (isStep_mul_right b.elt h))
    (fun h => isStep_mul_right b.elt (isStep_mul_left a.elt h))
    (ext (mul_assoc _ _ _).symm) (ext (mul_assoc _ _ _).symm)
  interchange {_ _ _ a a' b b'} f g :=
    homIso ((Delooping.grayCat k C).interchange (i := 0) (j := 0) (l := 0) (a := ⟨⟩) (a' := ⟨⟩)
      (b := ⟨⟩) (b' := ⟨⟩) (word f) (word g))
  interchange_natural_left η g :=
    (Delooping.grayCat k C).interchange_natural_left (i := 0) (j := 0) (l := 0) (a := ⟨⟩)
      (a' := ⟨⟩) (b := ⟨⟩) (b' := ⟨⟩) η (word g)
  interchange_natural_right f _ _ θ :=
    (Delooping.grayCat k C).interchange_natural_right (i := 0) (j := 0) (l := 0) (a := ⟨⟩)
      (a' := ⟨⟩) (b := ⟨⟩) (b' := ⟨⟩) (word f) θ
  interchange_comp_left f f' g := by
    erw [eqToHom_eq, eqToHom_eq]
    exact (Delooping.grayCat k C).interchange_comp_left (i := 0) (j := 0) (l := 0) (a := ⟨⟩)
      (a' := ⟨⟩) (a'' := ⟨⟩) (b := ⟨⟩) (b' := ⟨⟩) (word f) (word f') (word g)
    all_goals rfl
  interchange_comp_right f g g' := by
    erw [eqToHom_eq, eqToHom_eq]
    exact (Delooping.grayCat k C).interchange_comp_right (i := 0) (j := 0) (l := 0) (a := ⟨⟩)
      (a' := ⟨⟩) (b := ⟨⟩) (b' := ⟨⟩) (b'' := ⟨⟩) (word f) (word g) (word g')
    all_goals rfl
  left_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => cell_heq _ _
    (ext (mul_assoc _ _ _).symm) (ext (mul_assoc _ _ _).symm) rfl rfl HEq.rfl
  right_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => cell_heq _ _
    (ext (mul_assoc _ _ _)) (ext (mul_assoc _ _ _)) rfl rfl HEq.rfl
  middle_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => cell_heq _ _
    (ext (mul_assoc _ _ _)) (ext (mul_assoc _ _ _)) rfl rfl HEq.rfl

end FurtherProofs.EmergentFermions.StepDelooping
