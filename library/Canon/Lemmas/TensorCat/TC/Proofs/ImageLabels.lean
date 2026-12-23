import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowMaps
import Canon.TensorCat.TC.Presentation.Proofs.Equivalence

/-!
# Images of presentations

A presentation of the 3-category of finite tensor categories goes along a levelwise weak equivalence
and lifts along a levelwise trivial fibration.  The labels of all cells go to each other.

## Main results

* `FusionFieldTheory.exists_isImage`: the image of a presentation.
* `FusionFieldTheory.exists_isImage_of_fibration`: a presentation with a given image.
* `FusionFieldTheory.Transport.IsImage.homSpaceArrow`: the 1-morphisms of bimodule categories.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open BraidedDualizability.Transport
open FusionFieldTheory.Transport (oneMap twoMap IsImage)
open TensorCat (oneHom FinTensorCat FinBimodCat TCPresentation)
open TensorCat.TCPresentation (homSpaceArrow)

namespace FusionFieldTheory

variable {k : Type w} [Field k] [PerfectField k] {A B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  {φ : A ⟶ B}

/-- The 1-morphisms of bimodule categories in the image of a presentation are the images of those in
the presentation. -/
theorem Transport.IsImage.homSpaceArrow {Q : TCPresentation k A} {P : TCPresentation k B}
    (h : IsImage φ Q.obj @Q.one @Q.two @Q.three P.obj @P.one @P.two @P.three)
    {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D) :
    objMap ((curryMap (φ.app (1 : ℕ))).app (op ⦋1⦌))
        (objMap (homSpaceArrow _ (Q.obj C) (Q.obj D)) (Q.one M)) =
      objMap (homSpaceArrow _ (P.obj C) (P.obj D)) (P.one M) := by
  rw [← h.one M]
  exact (congrArg (fun f => objMap f (Q.one M))
    (BraidedDualizability.BrTensModel.homSpaceMapOfEq_homSpaceArrow (φ.app (1 : ℕ)) (h.obj C)
      (h.obj D))).symm

/-- Every presentation of a symmetric monoidal complete 3-fold Segal space has an image along a
levelwise weak equivalence to another one. -/
theorem exists_isImage (hφ : ∀ M, IsWeakEquivalence ((φ.app (1 : ℕ)).app M))
    (hB : IsSymmetricMonoidalComplete B) (Q : TCPresentation k A) :
    ∃ P : TCPresentation k B,
      IsImage φ Q.obj @Q.one @Q.two @Q.three P.obj @P.one @P.two @P.three := by
  obtain ⟨two, three, h⟩ := IsImage.exists_of_one (φ := φ) (obj := Q.obj) (one := @Q.one)
    (two := @Q.two) (three := @Q.three) (fun _ => rfl) fun _ => rfl
  exact ⟨presentationOfImage hφ hB Q h, h⟩

/-- Every presentation is the image of one along a levelwise trivial fibration. -/
theorem exists_isImage_of_fibration (hφ : ∀ m, IsLevelTrivialFibration (φ.app m))
    (hA : IsSymmetricMonoidalComplete A) (P : TCPresentation k B) :
    ∃ Q : TCPresentation k A,
      IsImage φ Q.obj @Q.one @Q.two @Q.three P.obj @P.one @P.two @P.three := by
  choose obj hobj using fun C => (hφ (1 : ℕ)).exists_objMap_eq (P.obj C)
  have t₁ : ∀ C D, IsLevelTrivialFibration (oneMap (φ.app (1 : ℕ)) (hobj C) (hobj D)) :=
    fun C D => (hφ (1 : ℕ)).homSpaceMapOfEq _ _
  obtain ⟨one, hone⟩ : ∃ o : ∀ {C D}, FinBimodCat k C D →
      (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj, ∀ {C D} (M : FinBimodCat k C D),
        objMap (oneMap (φ.app (1 : ℕ)) (hobj C) (hobj D)) (o M) = P.one M :=
    ⟨fun M => ((t₁ _ _).exists_objMap_eq (P.one M)).choose,
      fun M => ((t₁ _ _).exists_objMap_eq (P.one M)).choose_spec⟩
  let R := FinBimodCat.regular (FinTensorCat.vect k)
  have t₂ : IsLevelTrivialFibration (twoMap (φ.app (1 : ℕ)) (hobj _) (hobj _) (hone R) (hone R)) :=
    (t₁ _ _).homSpaceMapOfEq _ _
  obtain ⟨G, hG⟩ := t₂.exists_objMap_eq (P.two (𝟙 R))
  obtain ⟨two, three, h, -⟩ := exists_lifts_two_three (hφ (1 : ℕ)) P hobj hone (𝟙 R) G hG
  exact ⟨presentationOfLifts hφ hA P h, h⟩

end FusionFieldTheory
