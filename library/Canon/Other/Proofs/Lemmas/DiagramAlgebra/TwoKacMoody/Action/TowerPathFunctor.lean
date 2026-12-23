import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerModules
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The functors of paths between categories of graded modules over a tower

A path of signed colours from weight `x` to weight `y` and a shift `t` give a functor from the
graded modules of weight `x` to those of weight `y`, which lifts the functor of the path on modules
and raises degrees by `t`.

## Main definitions

* `Canon.TwoKacMoody.Tower.Grading.pathFunctor`: the functor of a path with a shift.
* `Canon.TwoKacMoody.Tower.Grading.pathFunctorCompIso`: paths compose and shifts add.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.TwoKacMoody.Tower.Grading

open SignedIndex

universe u v z

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u} {X : Type*}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I} {R : RootDatum D X}
  {Q : I → I → MvPolynomial (Fin 2) k} {Y : Type*} {T : Tower k B R.toGeneralized Q Y}
  (G : T.Grading) {x y z : X}

/-- Pieces moved up by `t` travel along a path. -/
lemma pathPiece_sub {M : ModuleCat.{v} B} (w : SignedSequence I) (x : X)
    (P : ℤ → Submodule k M) (t : ℤ) :
    G.pathPiece w x (fun p => P (p - t)) = fun p => G.pathPiece w x P (p - t) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [pathPiece, ih]
    funext p
    cases s with
    | pos i => rfl
    | neg i =>
      refine Submodule.ext fun f => ?_
      refine (G.mem_stepPiece_neg).trans (Iff.trans ?_ (G.mem_stepPiece_neg).symm)
      refine forall_congr' fun a => forall₂_congr fun b _ => ?_
      rw [show p - coindShift R i (x + R.toGeneralized.seqWeight w) + a - t =
        p - t - coindShift R i (x + R.toGeneralized.seqWeight w) + a by ring]

variable [IsNoetherianRing k] (hA : T.action.IsRepresentation R.toGeneralized Q T.HasWeight)
include hA

/-- The pieces along a path, moved up by `t`, form a graded module. -/
lemma isGradedModule_pathPiece_sub (w : SignedSequence I) (hw : x + R.toGeneralized.seqWeight w = y)
    (t : ℤ) (M : G.WeightModules x) :
    T.IsGradedModule G y (T.action.pathObj w M.module)
      fun p => G.pathPiece w x M.piece (p - t) := by
  subst hw
  obtain ⟨h1, h2, h3, h4, h5⟩ := G.isGradedModule_pathPiece hA M.isGradedModule w
  refine ⟨h1, h2, ?_, h4.comp sub_left_injective, fun {a p b m} hb hm => ?_⟩
  · exact ((Equiv.subRight t).iSup_comp (g := G.pathPiece w x M.piece)).trans h3
  · show b • m ∈ G.pathPiece w x M.piece (a + p - t)
    rw [add_sub_assoc]
    exact h5 hb hm

/-- The functor of a path that raises degrees by `t`. -/
def pathFunctor (w : SignedSequence I) (hw : x + R.toGeneralized.seqWeight w = y) (t : ℤ) :
    G.WeightModules x ⥤ G.WeightModules y where
  obj M := ⟨T.action.pathObj w M.module, fun p => G.pathPiece w x M.piece (p - t),
    G.isGradedModule_pathPiece_sub hA w hw t M⟩
  map f := ⟨T.action.pathMap w f.hom, fun p m hm => by
    show (T.action.pathMap w f.hom).hom m ∈ G.pathPiece w x _ (p + 0 - t)
    rw [add_zero, ← add_zero (p - t)]
    exact f.isHomogeneous.pathMap G w (p - t) m hm⟩
  map_id _ := WeightModules.hom_ext (T.action.pathMap_id w _)
  map_comp _ _ := WeightModules.hom_ext (T.action.pathMap_comp w _ _)

@[simp]
lemma pathFunctor_obj_module (w : SignedSequence I) (hw : x + R.toGeneralized.seqWeight w = y)
    (t : ℤ) (M : G.WeightModules x) :
    ((G.pathFunctor hA w hw t).obj M).module = T.action.pathObj w M.module := rfl

@[simp]
lemma pathFunctor_map_hom (w : SignedSequence I) (hw : x + R.toGeneralized.seqWeight w = y) (t : ℤ)
    {M N : G.WeightModules x} (f : M ⟶ N) :
    ((G.pathFunctor hA w hw t).map f).hom = T.action.pathMap w f.hom := rfl

instance (w : SignedSequence I) (hw : x + R.toGeneralized.seqWeight w = y) (t : ℤ) :
    (G.pathFunctor hA w hw t).Additive where
  map_add := WeightModules.hom_ext (T.action.pathMap_add w _ _)

instance (w : SignedSequence I) (hw : x + R.toGeneralized.seqWeight w = y) (t : ℤ) :
    (G.pathFunctor hA w hw t).Linear k where
  map_smul _ _ := WeightModules.hom_ext (T.action.pathMap_smul w _ _)

/-- The empty path without shift is the identity. -/
def pathFunctorNilIso (hw : x + R.toGeneralized.seqWeight [] = x) :
    G.pathFunctor hA [] hw 0 ≅ 𝟭 (G.WeightModules x) :=
  NatIso.ofComponents
    (fun M => WeightModules.isoMk (Iso.refl M.module) (fun p m hm => by
      show m ∈ M.piece (p + 0)
      rw [add_zero, ← sub_zero p]
      exact hm) fun p m hm => by
      show m ∈ G.pathPiece [] x M.piece (p + 0 - 0)
      rw [sub_zero, add_zero]
      exact hm)
    fun f => WeightModules.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A path followed by a path is the concatenated path; the shifts add. -/
def pathFunctorCompIso (u v : SignedSequence I) (hv : x + R.toGeneralized.seqWeight v = y)
    (hu : y + R.toGeneralized.seqWeight u = z) (huv : x + R.toGeneralized.seqWeight (u ++ v) = z)
    (s t : ℤ) :
    G.pathFunctor hA (u ++ v) huv (s + t) ≅ G.pathFunctor hA v hv t ⋙ G.pathFunctor hA u hu s :=
  NatIso.ofComponents
    (fun M => WeightModules.isoMk (eqToIso (T.action.pathObj_append u v M.module))
      (fun p m hm => by
        have h := (G.isHomogeneous_pathObj_append u v x M.piece).1 (p - (s + t)) m hm
        subst hv
        show _ ∈ G.pathPiece u _ (fun q => G.pathPiece v x M.piece (q - t)) (p + 0 - s)
        rw [G.pathPiece_sub]
        show _ ∈ G.pathPiece u _ _ (p + 0 - s - t)
        rwa [add_zero, sub_sub, ← add_zero (p - (s + t))])
      fun p m hm => by
        subst hv
        change m ∈ G.pathPiece u _ (fun q => G.pathPiece v x M.piece (q - t)) (p - s) at hm
        rw [G.pathPiece_sub] at hm
        have h := (G.isHomogeneous_pathObj_append u v x M.piece).2 (p - s - t) m hm
        show _ ∈ G.pathPiece (u ++ v) x M.piece (p + 0 - (s + t))
        rwa [add_zero, ← sub_sub, ← add_zero (p - s - t)])
    fun {M N} f => WeightModules.hom_ext (by
      show T.action.pathMap (u ++ v) f.hom ≫ eqToHom (T.action.pathObj_append u v N.module) =
        eqToHom (T.action.pathObj_append u v M.module) ≫
          T.action.pathMap u (T.action.pathMap v f.hom)
      rw [Action.pathMap_append, Category.assoc, Category.assoc]
      erw [eqToHom_trans, eqToHom_refl, Category.comp_id])

end Canon.TwoKacMoody.Tower.Grading

end
