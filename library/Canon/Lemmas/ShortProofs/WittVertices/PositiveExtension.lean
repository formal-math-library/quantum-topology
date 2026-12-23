import Canon.Lemmas.ShortProofs.WittVertices.StrictExtension
import Canon.Lemmas.ShortProofs.WittVertices.WordFunctors

/-!
# Strict functors out of the delooping on positive words

A braided linear functor from a braided multifusion category `C` to the endomorphisms of the unit of
a linear Gray monoid `D` extends in exactly one way to a strict functor from the delooping of `C` on
positive words: evaluate words.

## Main definitions

* `ShortProofs.HigherFusion.WittVertices.positiveToEndUnit k C i`: the positive words as
  endomorphisms of the unit.
* `ShortProofs.HigherFusion.WittVertices.extendPositive F`: the strict functor.
* `ShortProofs.HigherFusion.WittVertices.singleExtendIso F`: its values at words of one letter.

## Main results

* `ShortProofs.HigherFusion.WittVertices.functor_eq_of_endMap_eq`: a strict functor is determined by
  its values at words of one letter.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter HigherFusion
  HigherFusion.LinearTwoCat

namespace ShortProofs.HigherFusion.WittVertices

variable (k : Type w) [Field k] (C : Type u) [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [TensorCat.IsMultifusion k C] [BraidedCategory C]

/-- The positive words as endomorphisms of the unit. -/
def positiveToEndUnit (i : Fin 1) : PositiveWord C ⥤ (positiveGray C k).EndUnit i :=
  𝟭 (PositiveWord C)

noncomputable instance (i : Fin 1) : (positiveToEndUnit k C i).Monoidal :=
  CategoryTheory.Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun u v w => by
        exact (by simp : 𝟙 (u ⊗ v) ▷ w ≫ 𝟙 ((u ⊗ v) ⊗ w) ≫ (α_ u v w).hom =
          (α_ u v w).hom ≫ u ◁ 𝟙 (v ⊗ w) ≫ 𝟙 (u ⊗ (v ⊗ w)))
      left_unitality := fun u => by
        exact (by simp : (λ_ u).hom = 𝟙 (𝟙_ _) ▷ u ≫ 𝟙 (𝟙_ _ ⊗ u) ≫ (λ_ u).hom)
      right_unitality := fun u => by
        exact (by simp : (ρ_ u).hom = u ◁ 𝟙 (𝟙_ _) ≫ 𝟙 (u ⊗ 𝟙_ _) ≫ (ρ_ u).hom) }

/-- The braiding of the endomorphisms of the unit is that of the positive words. -/
noncomputable instance (i : Fin 1) : (positiveToEndUnit k C i).Braided where
  braided u v := by
    refine ((Category.id_comp _).trans ?_).trans (Category.comp_id _).symm
    exact (eq_of_heq (((positiveGray C k).grayMonoid i).endUnitBraiding_inv
      ((positiveToEndUnit k C i).obj v) ((positiveToEndUnit k C i).obj u))).symm

variable {k C} {D : LinearGrayCat.{w, u} k (Fin 1)} (F : C ⥤ D.EndUnit 0) [F.Braided] [F.Additive]
  [F.Linear k]

/-- A braided linear functor to the endomorphisms of the unit of `D`, extended to a strict functor
from the delooping on positive words. -/
noncomputable def extendPositive : positiveGray C k ⟶ D where
  obj i j := match i, j with
    | 0, 0 => fun _ => D.unit 0
  fn i j := match i, j with
    | 0, 0 => wordFun F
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
    | 0, 0, 0 => (eval_map_braiding_inv F u.obj v.obj).trans (interchange_endUnit_hom _ _).symm

/-- On the endomorphisms of the unit it is the evaluation of positive words. -/
noncomputable def extendPositiveEndIso :
    positiveToEndUnit k C 0 ⋙ (extendPositive F).endMap 0 ≅ (positive C).ι ⋙ eval F :=
  Iso.refl _

instance extendPositiveEndIso_isMonoidal : NatTrans.IsMonoidal (extendPositiveEndIso F).hom where
  unit := (Category.comp_id _).trans (((congrArg (_ ≫ ·)
    ((LinearGrayCat.Functor.endMap (extendPositive F) 0).map_id _)).trans
      (Category.comp_id _)).trans ((eval_ε F).symm.trans
        ((congrArg (_ ≫ ·) ((eval F).map_id _)).trans (Category.comp_id _)).symm))
  tensor u v := (Category.comp_id _).trans (((congrArg (_ ≫ ·)
    ((LinearGrayCat.Functor.endMap (extendPositive F) 0).map_id _)).trans
      (Category.comp_id _)).trans
      (((eval_μ F u.obj v.obj).symm.trans
        ((congrArg (_ ≫ ·) ((eval F).map_id _)).trans (Category.comp_id _)).symm).trans
          ((Category.id_comp _).symm.trans
            (congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _).symm))))

/-- The word of one letter is evaluated to the value of the letter. -/
noncomputable def singleExtendIso :
    (single C ⋙ positiveToEndUnit k C 0) ⋙ (extendPositive F).endMap 0 ≅ F :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (single C) (extendPositiveEndIso F) ≪≫
    singleWordIso F

instance singleExtendIso_isMonoidal : NatTrans.IsMonoidal (singleExtendIso F).hom := by
  unfold singleExtendIso
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ inferInstance ?_
  exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ inferInstance inferInstance

/-- The word of one letter is evaluated, on the nose, to the value of the letter. -/
theorem singleExtend_obj (a : C) :
    ((single C ⋙ positiveToEndUnit k C 0) ⋙ (extendPositive F).endMap 0).obj a = F.obj a :=
  Category.comp_id (F.obj a)

/-- The components of the evaluation of a word of one letter are identifications. -/
theorem singleExtendIso_app (a : C) :
    (singleExtendIso F).hom.app a = eqToHom (singleExtend_obj F a) :=
  (Category.id_comp _).trans ((Category.id_comp _).trans (singleWordIso_app F a))

section Uniqueness

/-- Functors equal up to transport are equal. -/
theorem eq_of_comp_castEnd_eq {B : LinearTwoCat.{w, u} k} {W : Type*} [Category W] {a b : B}
    (h : a = b) {P Q : W ⥤ (a ⟶ a)} (e : P ⋙ castEnd h = Q ⋙ castEnd h) : P = Q := by
  subst h
  exact (P.comp_id).symm.trans (e.trans Q.comp_id)

/-- A strict functor out of the delooping on positive words is determined by its functor on the
endomorphisms of the unit. -/
theorem functor_eq_of_endMap_eq {Φ Ψ : positiveGray C k ⟶ D}
    (h : LinearGrayCat.Functor.endMap Φ 0 = LinearGrayCat.Functor.endMap Ψ 0) : Φ = Ψ := by
  obtain ⟨o, F, hu, _, _, _, _⟩ := Φ
  obtain ⟨o', F', hu', _, _, _, _⟩ := Ψ
  obtain rfl : o = o' := funext fun i => funext fun j => funext fun x => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (hu 0).trans (hu' 0).symm
  obtain rfl : F = F' := funext fun i => funext fun j => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have e : (F 0 0).map = (F' 0 0).map := funext fun x => funext fun y =>
      eq_of_comp_castEnd_eq (hu 0) h
    revert e
    generalize F 0 0 = G, F' 0 0 = G'
    intro e
    cases G; cases G'; cases e; rfl
  rfl

variable (Φ Ψ : positiveGray C k ⟶ D)

/-- A strict functor on the positive words. -/
noncomputable abbrev onWords : PositiveWord C ⥤ D.EndUnit 0 :=
  positiveToEndUnit k C 0 ⋙ LinearGrayCat.Functor.endMap Φ 0

variable {Φ Ψ}

/-- A strict functor is a strict monoidal functor on positive words. -/
theorem isStrictFunctor_onWords : IsStrictFunctor (onWords Φ) :=
  ⟨⟨(LinearGrayCat.Functor.endMap_id Φ 0).symm,
    (congrArg (_ ≫ ·) ((LinearGrayCat.Functor.endMap Φ 0).map_id _)).trans (Category.comp_id _)⟩,
    fun _ _ => ⟨(LinearGrayCat.Functor.endMap_comp Φ 0 _ _).symm,
      (congrArg (_ ≫ ·) ((LinearGrayCat.Functor.endMap Φ 0).map_id _)).trans (Category.comp_id _)⟩⟩

/-- Strict functors with monoidally isomorphic values on words of one letter, by identifications,
agree on all positive words. -/
theorem endMap_eq_of_single (θ₀ : single C ⋙ onWords Φ ≅ single C ⋙ onWords Ψ)
    [NatTrans.IsMonoidal θ₀.hom] (h₀ : ∀ a, ∃ p, θ₀.hom.app a = eqToHom p) :
    LinearGrayCat.Functor.endMap Φ 0 = LinearGrayCat.Functor.endMap Ψ 0 :=
  functor_eq_of_single (P := onWords Φ) (Q := onWords Ψ) isStrictFunctor_onWords
    isStrictFunctor_onWords θ₀ h₀

end Uniqueness

end ShortProofs.HigherFusion.WittVertices
