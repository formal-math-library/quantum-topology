/-
The action of vector spaces on a collage of finite linear categories.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.GradedCopower
import Canon.Lemmas.TensorCat.FiniteCopower
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitProduct
import Canon.TensorCat.FiniteCopower

/-!
# The action of vector spaces on a collage

In the proofs on the Morita 3-category the trivial collage, that of vector spaces, acts on a collage
of finite linear categories from the left and from the right. On each category of the collage these
actions are the official copowers by finite-dimensional vector spaces.

## Main results

* `Published3.Links.UnitCopower.isFiniteCopower_leftProduct`: the left action.
* `Published3.Links.UnitCopower.isFiniteCopower_rightProduct`: the right action.
-/

universe w

namespace Published3.Links.UnitCopower

open CategoryTheory MonoidalCategory Canon.UnitVect

variable {k : Type w} [Field k]

/-- A choice of copowers by the code of vector spaces is a copower by vector spaces. -/
theorem isFiniteCopower_act {C : Type w} [Category.{w} C] [Abelian C] [Linear k C]
    (c : Canon.UnitVect.Copower k C) :
    TensorCat.IsFiniteCopower k ((decode k).inv ⋙ c.act) := by
  have h1 : (decode k).asEquivalence.functor.Additive := inferInstanceAs (decode k).Additive
  have h2 : (decode k).asEquivalence.functor.Linear k := inferInstanceAs ((decode k).Linear k)
  have h3 : (decode k).inv.Additive := (decode k).asEquivalence.inverse_additive
  have h4 : (decode k).inv.Linear k := (decode k).asEquivalence.inverseLinear k
  have h (X : C) : (((decode k).inv ⋙ c.act).flip.obj X).Additive ∧
      (((decode k).inv ⋙ c.act).flip.obj X).Linear k :=
    ⟨inferInstanceAs ((decode k).inv ⋙ c.act.flip.obj X).Additive,
      inferInstanceAs (((decode k).inv ⋙ c.act.flip.obj X).Linear k)⟩
  let ψ : ((decode k).inv ⋙ c.act).obj (FGModuleCat.of k k) ≅ 𝟭 C :=
    c.act.mapIso ((decode k).inv.mapIso (Functor.Monoidal.εIso (decode k)) ≪≫
      ((decode k).asEquivalence.unitIso.app (𝟙_ (code k).Obj)).symm) ≪≫
        (NatIso.ofComponents (fun X => (c.unitIso X).symm) fun g => (c.ι_right _ g _).symm).symm
  obtain ⟨e, hY, hX, hV⟩ := TensorCat.exists_homEquiv_of_unitIso h ψ
  exact ⟨TensorCat.additive_linear_of_unitIso (fun X => (h X).1) ψ, h,
    TensorCat.exists_bicone_of_unitIso (fun X => (h X).1) ψ, ⟨ψ⟩, e, hY, hX, hV,
    FurtherTheory.mem_homDeg_iff_of_homEquiv e hY⟩

variable {P : Type} [Preorder P] (B : Canon.Collage k P)
  (c : ∀ (i j : P) (h : i ≤ j), Canon.UnitVect.Copower k (B.Cell i j h)) {i j : P} (h : i ≤ j)

/-- **The left action** of vector spaces on a category of a collage is the copower. -/
theorem isFiniteCopower_leftProduct :
    TensorCat.IsFiniteCopower k ((decode k).inv ⋙ (leftProduct B c).functor i j h) :=
  isFiniteCopower_act (c i j h)

/-- **The right action** of vector spaces on a category of a collage is the copower. -/
theorem isFiniteCopower_rightProduct :
    TensorCat.IsFiniteCopower k ((decode k).inv ⋙ ((rightProduct B c).functor i j h).flip) :=
  isFiniteCopower_act (c i j h)

end Published3.Links.UnitCopower
