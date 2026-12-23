import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Relations

/-!
# Naturality of the evaluation of diagrams

In a representation the morphism of a diagram commutes with the maps between objects of the
weight on its right.

## Main statements

* `Canon.TwoKacMoody.Action.IsRepresentation.eval_natural`: naturality.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  {I : Type u} {X Γ : Type*} [AddCommGroup X] [AddCommGroup Γ] {Ca : GeneralizedCartanMatrix I}
  {R : GeneralizedRootDatum Ca X} {deg : X → Generator I → Γ}

namespace Action

variable {A : Action k C I} {Q : I → I → MvPolynomial (Fin 2) k} {HasWeight : C → X → Prop}
  {lam : X} {M N : C} {x x' y y' : SignedSequence I}

/-- The evaluation between equal paths differs by casts. -/
lemma eval_cast (hx : x = x') (hy : y = y') (a : (quiver R deg).DiagramAlgebra k) :
    A.eval R deg lam M x y a = eqToHom (congrArg (A.pathObj · M) hx) ≫
      A.eval R deg lam M x' y' a ≫ eqToHom (congrArg (A.pathObj · M) hy).symm := by
  subst hx hy
  simp

/-- The evaluation at equal weights and objects. -/
lemma eval_congr {lam' : X} (h : lam = lam') (a : (quiver R deg).DiagramAlgebra k) :
    A.eval R deg lam M x y a = A.eval R deg lam' M x y a := by
  subst h
  rfl

variable (hA : A.IsRepresentation R Q HasWeight) (hM : HasWeight M lam) (hN : HasWeight N lam)
  (f : M ⟶ N)
include hA hM hN

lemma IsRepresentation.sliceApp_natural (s : (quiver R deg).Slice) :
    A.pathMap s.source f ≫ A.sliceApp R deg lam N s =
      A.sliceApp R deg lam M s ≫ A.pathMap s.target f := by
  obtain ⟨l, g, r⟩ := s
  have hg := congrArg (A.pathMap l) (hA.genApp_natural (hA.pathObj_weight deg hM r)
    (hA.pathObj_weight deg hN r) (A.pathMap r f) g)
  rw [pathMap_comp, pathMap_comp] at hg
  simp only [sliceApp, GradedTwoQuiver.Slice.source, GradedTwoQuiver.Slice.target,
    pathMap_append, Category.assoc, eqToHom_trans_assoc]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, eqToHom_refl, Category.id_comp,
    Category.id_comp, reassoc_of% hg]
  simp

/-- The morphism of a combination of diagrams commutes with morphisms of objects of the weight on
its right. -/
theorem IsRepresentation.eval_natural {a : (quiver R deg).DiagramAlgebra k}
    (ha : a ∈ (quiver R deg).diagrams k x y) :
    A.pathMap x f ≫ A.eval R deg lam N x y a = A.eval R deg lam M x y a ≫ A.pathMap y f := by
  rw [GradedTwoQuiver.diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add a a' _ _ h h' => simp [h, h']
  | smul c a _ h => simp [h]
  | mem a ha =>
    obtain ⟨p, hp, rfl⟩ := ha
    rw [eval_single_one, eval_single_one]
    replace hp : GradedTwoQuiver.IsDiagram x (FreeMonoid.toList p) y := hp
    generalize FreeMonoid.toList p = q at hp ⊢
    clear p
    induction q generalizing x with
    | nil =>
      cases hp
      simp [evalList]
    | cons s q ih =>
      obtain ⟨rfl, hq⟩ := hp
      rw [evalList_cons_self, evalList_cons_self, ← Category.assoc,
        hA.sliceApp_natural hM hN f s, Category.assoc, ih hq, Category.assoc]

end Action

end Canon.TwoKacMoody

end
