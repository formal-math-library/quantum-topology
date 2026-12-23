import Canon.HigherFusion.FusionTwo.Classification.Unit
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingGrayCat
import Canon.Lemmas.ShortProofs.WittVertices.WordEval

/-!
# Strict functors out of a delooping

A braided linear functor from a braided fusion category `C` to the endomorphisms of the unit of a
linear Gray monoid `D` extends to a strict functor from the delooping of `C` to `D`: evaluate
words.  On the endomorphisms of the unit it is the evaluation of words, monoidally.

## Main definitions

* `ShortProofs.HigherFusion.WittVertices.extend F`: the strict functor.
* `ShortProofs.HigherFusion.WittVertices.extendEndIso F`: its value on endomorphisms of the unit.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter HigherFusion
  HigherFusion.LinearTwoCat HigherFusion.Delooping

namespace ShortProofs.HigherFusion.WittVertices

variable {k : Type w} [Field k]

/-- Following a functor by one that equals the identity up to transport changes nothing. -/
theorem comp_heq_of_heq_id {B : LinearTwoCat.{w, u} k} {A : Type*} [Category A] {x y x' y' : B}
    (P : A ⥤ (x ⟶ y)) {L : (x ⟶ y) ⥤ (x' ⟶ y')} (hx : x' = x) (hy : y' = y)
    (h : HEq L (𝟭 (x ⟶ y))) : HEq (P ⋙ L) P := by
  subst hx; subst hy; obtain rfl := eq_of_heq h; exact heq_of_eq P.comp_id

section

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i : ι}

/-- The braiding of the endomorphisms of a unit, inverted, is the interchange. -/
theorem interchange_endUnit_hom (u v : D.EndUnit i) :
    HEq (D.interchange u v).hom (β_ v u).inv :=
  ((D.grayMonoid i).endUnitBraiding_hom u v).symm

/-- Evaluation of words carries the inverse braiding to the inverse braiding. -/
theorem eval_map_braiding_inv {C : Type u} [Category.{u} C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] (F : C ⥤ D.EndUnit i) [F.Braided]
    (u v : SignedWord C) :
    HEq ((eval F).map (β_ v u).inv) (β_ ((eval F).obj v) ((eval F).obj u)).inv := by
  have e : (eval F).mapIso (β_ v u) = eqToIso (evalObj_append F _ _) ≪≫
      β_ _ _ ≪≫ eqToIso (evalObj_append F _ _).symm :=
    Iso.ext (eval_map_braiding F v u)
  refine (heq_of_eq (congrArg Iso.inv e)).trans ?_
  simp only [Iso.trans_inv, eqToIso.inv, Category.assoc]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

end

variable {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [TensorCat.IsFusion k C] [BraidedCategory C]
  {D : LinearGrayCat.{w, u} k (Fin 1)} (F : C ⥤ D.EndUnit 0) [F.Braided] [F.Additive]
  [F.Linear k]

/-- Evaluation of words as a 2-functor from the delooping. -/
noncomputable def extendFun :
    LinearTwoFun (twoCat k C) (D.hom 0 0) (fun _ => D.unit 0) where
  map _ _ := eval F
  linear _ _ := by
    have h : (eval F).Additive := Functor.additive_of_iso (evalIso F)
    refine ⟨h, ⟨fun g r => ?_⟩⟩
    change _ ≫ F.map (r • g.hom) ≫ _ = r • (_ ≫ F.map g.hom ≫ _)
    exact ((congrArg (fun t => _ ≫ t ≫ _) (F.map_smul r g.hom)).trans
      (congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ r _ _))).trans (Linear.comp_smul _ _ _ _ r _)
  map_id _ := rfl
  map_comp p q := evalObj_append F _ _
  map_whiskerLeft p _ _ θ := eval_whiskerLeft F p θ
  map_whiskerRight η q := eval_whiskerRight F η q

/-- A braided linear functor to the endomorphisms of the unit of `D`, extended to a strict functor
from the delooping. -/
noncomputable def extend : grayCat k C ⟶ D where
  obj i j := match i, j with
    | 0, 0 => fun _ => D.unit 0
  fn i j := match i, j with
    | 0, 0 => extendFun F
  obj_unit i := match i with
    | 0 => rfl
  obj_tensor {i j l} _ _ := match i, j, l with
    | 0, 0, 0 => (D.unit_tensor _).symm
  fn_left {i j l} _ _ _ := match i, j, l with
    | 0, 0, 0 => (heq_of_eq (Functor.id_comp _)).trans
        (comp_heq_of_heq_id _ (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _)).symm
  fn_right {i j l} _ _ _ := match i, j, l with
    | 0, 0, 0 => (heq_of_eq (Functor.id_comp _)).trans
        (comp_heq_of_heq_id _ (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _)).symm
  fn_interchange {i j l} _ _ _ _ u v := match i, j, l with
    | 0, 0, 0 => (eval_map_braiding_inv F u v).trans (interchange_endUnit_hom _ _).symm

/-- The extension on the endomorphisms of the unit is the evaluation of words. -/
noncomputable def extendEndIso :
    toEndUnit k C 0 ⋙ (extend F).endMap 0 ≅ eval F :=
  Iso.refl _

instance extendEndIso_isMonoidal : NatTrans.IsMonoidal (extendEndIso F).hom where
  unit := (Category.comp_id _).trans (((congrArg (_ ≫ ·)
    ((LinearGrayCat.Functor.endMap (extend F) 0).map_id _)).trans
      (Category.comp_id _)).trans (eval_ε F).symm)
  tensor u v := (Category.comp_id _).trans (((congrArg (_ ≫ ·)
    ((LinearGrayCat.Functor.endMap (extend F) 0).map_id _)).trans (Category.comp_id _)).trans
      ((eval_μ F u v).symm.trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _).symm))))

end ShortProofs.HigherFusion.WittVertices
