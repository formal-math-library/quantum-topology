import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Representation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.GeneratorMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.EvaluationNaturality
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerPathFunctor

/-!
# Graded towers give representations of presented 2-categories

Let the generators of a presented 2-category go to diagrams of a 2-Kac–Moody algebra, relations to
relations. A graded tower whose action is a representation then makes the categories of graded
modules a representation of the presented 2-category: paths act by their functors, shifts move the
degrees and 2-arrows act by the evaluation of their images.

## Main definitions

* `Canon.TwoKacMoody.Tower.Grading.twoRepresentation`: the representation.
-/

noncomputable section

open CategoryTheory Bicategory
open scoped ModuleCat.Algebra

namespace Canon.TwoKacMoody.Tower.Grading

open SignedIndex TwoPresentation

universe u v z w

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u} {X : Type*}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I} {R : RootDatum D X}
  {Q : I → I → MvPolynomial (Fin 2) k} {Y : Type*} {T : Tower k B R.toGeneralized Q Y}
  (G : T.Grading) [IsNoetherianRing k]
  (hA : T.action.IsRepresentation R.toGeneralized Q T.HasWeight)
  {S : TwoPresentation.{w} k (SignedIndex I) X ℤ}
  {F : GeneratorMap S (TwoKacMoody.presentation R.toGeneralized (Generator.degree R) Q)}
  (hF : F.Respects)
  {x y : X} {c d : SignedSequence I} {n : ℤ}

omit [IsNoetherianRing k] in
include F in
lemma add_seqWeight (f : S.ShiftedPath x y) : x + R.toGeneralized.seqWeight f.path = y :=
  (congrArg (x + ·) (F.pathWeight_eq f.path)).symm.trans f.weight_eq

/-- The map of a 2-arrow at a module. -/
def evalHom (M : G.WeightModules x) (c d : SignedSequence I) (n : ℤ) :
    S.TwoHom x c d n →ₗ[k] (T.action.pathObj c M.module ⟶ T.action.pathObj d M.module) :=
  (S.homogeneousRelations x c d n).liftQ
    (T.action.eval R.toGeneralized (Generator.degree R) x M.module c d ∘ₗ
      (F.onDiagrams x).toLinearMap ∘ₗ
        (S.quiver.homogeneousDiagrams k x c d n).subtype)
    fun _ ha => hA.eval_relations M.isGradedModule.hasWeight (hF.relations ha)

lemma isHomogeneous_evalHom (M : G.WeightModules x) (η : S.TwoHom x c d n) :
    IsHomogeneous (G.pathPiece c x M.piece) (G.pathPiece d x M.piece) n
      (G.evalHom hA hF M c d n η) := by
  induction η using Submodule.Quotient.induction_on with
  | H a => exact G.isHomogeneous_eval hA M.isGradedModule (F.onDiagrams_mem_homogeneous a.2)

/-- The functor of a 1-arrow. -/
abbrev mapFunctor (_ : F.Respects) (f : S.ShiftedPath x y) : G.WeightModules x ⥤ G.WeightModules y :=
  G.pathFunctor hA f.path (add_seqWeight (F := F) f) f.shift

/-- The natural transformation of a 2-arrow. -/
def mapNatTrans {f g : S.ShiftedPath x y} (η : f ⟶ g) :
    G.mapFunctor hA hF f ⟶ G.mapFunctor hA hF g where
  app M := ⟨G.evalHom hA hF M f.path g.path (f.shift - g.shift) η, fun p m hm => by
    have h := G.isHomogeneous_evalHom hA hF M η (p - f.shift) m hm
    rw [sub_add_sub_cancel] at h
    show _ ∈ G.pathPiece g.path x M.piece (p + 0 - g.shift)
    rwa [add_zero]⟩
  naturality M N φ := WeightModules.hom_ext (by
    induction η using Submodule.Quotient.induction_on with
    | H a =>
      exact hA.eval_natural M.isGradedModule.hasWeight N.isGradedModule.hasWeight φ.hom
        (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ (F.onDiagrams_mem_homogeneous a.2)))

omit [IsNoetherianRing k] in
lemma evalHom_castHom {f g : S.ShiftedPath x y} (e : f = g) (M : G.WeightModules x) :
    G.evalHom hA hF M f.path g.path (f.shift - g.shift) (ShiftedPath.castHom e) =
      eqToHom (congrArg (fun h => T.action.pathObj h.path M.module) e) := by
  subst e
  show T.action.eval _ _ x M.module f.path f.path (F.onDiagrams x 1) = _
  rw [map_one, Action.eval_one, eqToHom_refl]

/-- Whiskering a 2-arrow on the right is its map at the module reached by the path on the
right. -/
lemma evalHom_hcompHom_id {z : X} {f g : S.ShiftedPath y z} (h : S.ShiftedPath x y) (η : f ⟶ g)
    (M : G.WeightModules x) :
    G.evalHom hA hF M (f.hcomp h).path (g.hcomp h).path _ (ShiftedPath.hcompHom η (𝟙 h)) =
      eqToHom (T.action.pathObj_append f.path h.path M.module) ≫
        G.evalHom hA hF ((G.mapFunctor hA hF h).obj M) f.path g.path _ η ≫
          eqToHom (T.action.pathObj_append g.path h.path M.module).symm := by
  induction η using Submodule.Quotient.induction_on with
  | H a =>
    show T.action.eval _ _ x M.module _ _ (F.onDiagrams x
      (S.quiver.whisker k [] h.path a.1 * S.quiver.whisker k g.path [] 1)) = _
    rw [map_one, mul_one, F.onDiagrams_whisker, h.weight_eq]
    have ha : F.onDiagrams y a.1 ∈ (quiver R.toGeneralized (Generator.degree R)).diagrams k
        f.path g.path :=
      GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ (F.onDiagrams_mem_homogeneous a.2)
    refine (Action.eval_whisker [] h.path ha).trans ?_
    rw [Action.eval_congr (show x + (quiver R.toGeneralized (Generator.degree R)).pathWeight
      h.path = y from add_seqWeight (F := F) h)]
    rfl

omit [IsNoetherianRing k] in
/-- Whiskering a 2-arrow on the left is the functor of the path on the left at its map. -/
lemma evalHom_id_hcompHom {z : X} {f g : S.ShiftedPath x y} (h : S.ShiftedPath y z) (η : f ⟶ g)
    (M : G.WeightModules x) :
    G.evalHom hA hF M (h.hcomp f).path (h.hcomp g).path _ (ShiftedPath.hcompHom (𝟙 h) η) =
      eqToHom (T.action.pathObj_append h.path f.path M.module) ≫
        T.action.pathMap h.path (G.evalHom hA hF M f.path g.path _ η) ≫
          eqToHom (T.action.pathObj_append h.path g.path M.module).symm := by
  induction η using Submodule.Quotient.induction_on with
  | H a =>
    show T.action.eval _ _ x M.module (h.path ++ f.path) (h.path ++ g.path) (F.onDiagrams x
      (S.quiver.whisker k [] f.path 1 * S.quiver.whisker k h.path [] a.1)) = _
    rw [map_one, one_mul, F.onDiagrams_whisker, GradedTwoQuiver.pathWeight_nil, add_zero]
    have ha : F.onDiagrams x a.1 ∈ (quiver R.toGeneralized (Generator.degree R)).diagrams k
        f.path g.path :=
      GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ (F.onDiagrams_mem_homogeneous a.2)
    rw [Action.eval_cast (List.append_nil (h.path ++ f.path)).symm
      (List.append_nil (h.path ++ g.path)).symm, Action.eval_whisker h.path [] ha,
      Action.eval_congr (show x + (quiver R.toGeneralized (Generator.degree R)).pathWeight [] = x
        from add_zero x)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl

/-- The representation of a presented 2-category on the graded modules over a graded tower. -/
def twoRepresentation : TwoPresentation.Representation.{v, v + 1} S where
  obj a := Cat.of (G.WeightModules a.obj)
  map f := (G.mapFunctor hA hF f).toCatHom
  map₂ η := (G.mapNatTrans hA hF η).toCatHom₂
  map₂_id f := Cat.Hom₂.ext (NatTrans.ext (funext fun M => WeightModules.hom_ext (by
    show T.action.eval _ _ _ _ _ _ (F.onDiagrams _ 1) = 𝟙 _
    rw [map_one, Action.eval_one])))
  map₂_comp η θ := Cat.Hom₂.ext (NatTrans.ext (funext fun M => WeightModules.hom_ext (by
    induction η using Submodule.Quotient.induction_on with
    | H a =>
      induction θ using Submodule.Quotient.induction_on with
      | H b =>
        show T.action.eval _ _ _ _ _ _ (F.onDiagrams _ (a.1 * b.1)) = _
        rw [map_mul]
        exact Action.eval_mul
          (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ (F.onDiagrams_mem_homogeneous a.2))
          (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ (F.onDiagrams_mem_homogeneous b.2)))))
  mapId a := Cat.Hom.isoMk (G.pathFunctorNilIso hA (add_seqWeight (F := F) (𝟙 a)))
  mapComp {_ _ _} f g := Cat.Hom.isoMk (G.pathFunctorCompIso hA g.path f.path
    (add_seqWeight (F := F) f) (add_seqWeight (F := F) g) (add_seqWeight (F := F) (f ≫ g))
    g.shift f.shift)
  map₂_whisker_left {_ _ _} f {_ _} η := Cat.Hom₂.ext (NatTrans.ext
      (funext fun M => WeightModules.hom_ext
    (G.evalHom_hcompHom_id hA hF f η M)))
  map₂_whisker_right {_ _ _ _ _} η h := Cat.Hom₂.ext (NatTrans.ext
      (funext fun M => WeightModules.hom_ext
    (G.evalHom_id_hcompHom hA hF h η M)))
  map₂_associator {_ _ _ _} f g h := Cat.Hom₂.ext (NatTrans.ext
      (funext fun M => WeightModules.hom_ext (by
    show G.evalHom hA hF M _ _ _ (ShiftedPath.castHom (ShiftedPath.hcomp_assoc h g f).symm) =
      eqToHom (T.action.pathObj_append h.path (g.path ++ f.path) M.module) ≫
        T.action.pathMap h.path (eqToHom (T.action.pathObj_append g.path f.path M.module)) ≫
          𝟙 (T.action.pathObj h.path (T.action.pathObj g.path
              (T.action.pathObj f.path M.module))) ≫
            eqToHom (T.action.pathObj_append h.path g.path
              (T.action.pathObj f.path M.module)).symm ≫
              eqToHom (T.action.pathObj_append (h.path ++ g.path) f.path M.module).symm
    refine (G.evalHom_castHom hA hF (ShiftedPath.hcomp_assoc h g f).symm M).trans ?_
    rw [Action.pathMap_eqToHom]
    erw [Category.id_comp, eqToHom_trans, eqToHom_trans, eqToHom_trans]
    rfl)))
  map₂_left_unitor f := Cat.Hom₂.ext (NatTrans.ext (funext fun M => WeightModules.hom_ext (by
    show G.evalHom hA hF M _ _ _ (ShiftedPath.castHom (ShiftedPath.hcomp_identity f)) =
      eqToHom (T.action.pathObj_append f.path [] M.module) ≫
        T.action.pathMap f.path (𝟙 M.module) ≫ 𝟙 (T.action.pathObj f.path M.module)
    refine (G.evalHom_castHom hA hF (ShiftedPath.hcomp_identity f) M).trans ?_
    erw [Action.pathMap_id, Category.comp_id]
    rfl)))
  map₂_right_unitor f := Cat.Hom₂.ext (NatTrans.ext (funext fun M => WeightModules.hom_ext (by
    show G.evalHom hA hF M _ _ _ (ShiftedPath.castHom (ShiftedPath.identity_hcomp f)) =
      eqToHom (T.action.pathObj_append [] f.path M.module) ≫
        𝟙 (T.action.pathObj f.path M.module) ≫ 𝟙 (T.action.pathObj f.path M.module)
    refine (G.evalHom_castHom hA hF (ShiftedPath.identity_hcomp f) M).trans ?_
    erw [Category.comp_id]
    rfl)))
  preadditive a := inferInstanceAs (Preadditive (G.WeightModules a.obj))
  linear a := inferInstanceAs (Linear k (G.WeightModules a.obj))
  map_additive f := inferInstanceAs (G.mapFunctor hA hF f).Additive
  map_linear f := inferInstanceAs (Functor.Linear k (G.mapFunctor hA hF f))
  map₂_add η θ M := WeightModules.hom_ext (map_add (G.evalHom hA hF M _ _ _) η θ)
  map₂_smul r η M := WeightModules.hom_ext (map_smul (G.evalHom hA hF M _ _ _) r η)

end Canon.TwoKacMoody.Tower.Grading

end
