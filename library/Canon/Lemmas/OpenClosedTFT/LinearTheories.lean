/-
Open-closed theories in finite-dimensional vector spaces on all one-manifolds.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.BraidedFunctorLift
import Canon.Lemmas.Frobenius.OpenClosed.FreeEquivalence
import Canon.Lemmas.Frobenius.ModuleCatKnowledgeable
import Canon.Lemmas.OpenClosedTFT.ForgetEquivalence
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Theories in finite-dimensional vector spaces from free categories

Suppose that `2Cob^ext` is free on a knowledgeable Frobenius object `P` whose algebras live on the
circle and the interval.  Then a knowledgeable Frobenius object of vector spaces is the image of
`P` under a theory on all one-manifolds with finite-dimensional values, and two such theories with
isomorphic images are isomorphic.

## Main results

* `OpenClosedWord.finite_obj`: a theory is finite-dimensional if its circle and interval are.
* `OpenClosedWord.exists_curveTheory`: existence.
* `OpenClosedWord.nonempty_iso_of_imageObj`: uniqueness.
-/

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace OpenClosedWord

variable {k : Type u} [Field k]

/-- A theory in vector spaces with finite-dimensional circle and interval has finite-dimensional
values on every sequence. -/
theorem finite_obj (F : OpenClosedWord ⥤ ModuleCat.{u} k) [F.Monoidal]
    (hC : Module.Finite k (F.obj circle)) (hA : Module.Finite k (F.obj interval)) :
    ∀ w, Module.Finite k (F.obj w) := by
  intro w
  induction hl : w.seq generalizing w with
  | nil =>
    obtain rfl : w = 𝟙_ OpenClosedWord := OpenClosedWord.ext hl
    exact Module.Finite.equiv (Functor.Monoidal.εIso F).toLinearEquiv
  | cons x l ih =>
    have hx : Module.Finite k (F.obj ⟨[x]⟩) := by
      match x with
      | 0 => exact hC
      | 1 => exact hA
    have := ih ⟨l⟩ rfl
    obtain rfl : w = (⟨[x]⟩ : OpenClosedWord) ⊗ ⟨l⟩ := OpenClosedWord.ext hl
    have : Module.Finite k ↥(F.obj (⟨[x]⟩ : OpenClosedWord) ⊗ F.obj ⟨l⟩) :=
      Module.Finite.tensorProduct k _ _
    exact Module.Finite.equiv (Functor.Monoidal.μIso F ⟨[x]⟩ ⟨l⟩).toLinearEquiv

/-- The composite of a theory on all one-manifolds with the two forgetful functors. -/
abbrev linearRestrict (Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k)) :
    BraidedFunctor OpenClosedWord (ModuleCat.{u} k) :=
  (BraidedFunctor.precomp _ forget).obj (BraidedFunctor.compι _ Z)

variable {P : KnowledgeableFrobenius OpenClosedWord}

/-- If `2Cob^ext` is free on `P`, every knowledgeable Frobenius object in vector spaces is the
image of `P` under a theory on all one-manifolds with finite-dimensional values. -/
theorem exists_curveTheory (h : IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.{1, 0, u, u + 1} P)
    (hA : P.A = interval) (hC : P.C = circle) (Q : KnowledgeableFrobenius (ModuleCat.{u} k)) :
    ∃ Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k),
      Nonempty ((P.evalFunctor _).obj (linearRestrict Z) ≅ Q) := by
  have := h.isEquivalence_evalFunctor (ModuleCat.{u} k)
  have hp := isEquivalence_precomp_forget (ModuleCat.{u} k)
  have := isEquivalence_forget
  obtain ⟨F, ⟨eF⟩⟩ := Functor.EssSurj.mem_essImage (F := P.evalFunctor (ModuleCat.{u} k)) Q
  obtain ⟨G, ⟨eG⟩⟩ := Functor.EssSurj.mem_essImage
    (F := BraidedFunctor.precomp (ModuleCat.{u} k) forget) F
  let eQ := (P.evalFunctor _).mapIso eG ≪≫ eF
  have hfin : ∀ w, Module.Finite k (G.obj (forget.obj w)) := by
    refine finite_obj ((BraidedFunctor.precomp _ forget).obj G).toFunctor ?_ ?_
    · rw [← hC]
      exact (ModuleCat.finiteDimensional_and_nondegenerate
        ((P.evalFunctor _).obj ((BraidedFunctor.precomp _ forget).obj G)).C).1
    · rw [← hA]
      exact (ModuleCat.finiteDimensional_and_nondegenerate
        ((P.evalFunctor _).obj ((BraidedFunctor.precomp _ forget).obj G)).A).1
  have hG : ∀ X, ModuleCat.isFG k (G.obj X) := fun X => by
    have := hfin (forget.objPreimage X)
    exact Module.Finite.equiv (G.mapIso (forget.objObjPreimageIso X)).toLinearEquiv
  obtain ⟨i⟩ := BraidedFunctor.nonempty_lift_compι_iso G hG
  exact ⟨BraidedFunctor.lift G hG,
    ⟨(P.evalFunctor _).mapIso ((BraidedFunctor.precomp _ forget).mapIso i) ≪≫ eQ⟩⟩

/-- If `2Cob^ext` is free on `P`, two theories on all one-manifolds with finite-dimensional values
and isomorphic images of `P` are isomorphic. -/
theorem nonempty_iso_of_imageObj
    (h : IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.{1, 0, u, u + 1} P)
    (Z Z' : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k))
    (e : (P.evalFunctor _).obj (linearRestrict Z) ≅ (P.evalFunctor _).obj (linearRestrict Z')) :
    Nonempty (Z ≅ Z') := by
  have := h.isEquivalence_evalFunctor (ModuleCat.{u} k)
  have := isEquivalence_precomp_forget (ModuleCat.{u} k)
  exact BraidedFunctor.nonempty_iso_of_comp_ι
    ((BraidedFunctor.precomp _ forget).preimageIso ((P.evalFunctor _).preimageIso e))

end OpenClosedWord
