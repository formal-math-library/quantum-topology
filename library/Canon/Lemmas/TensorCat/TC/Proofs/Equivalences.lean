import Canon.Lemmas.TensorCat.TC.Witnesses.Recognition
import Canon.TensorCat.TC.Presentation.Proofs.Equivalence

/-!
# Equivalences of presented 3-categories of finite tensor categories

A map from a functor on Segal's category `Γ` that is presented as the 3-category of finite tensor
categories to a symmetric monoidal complete 3-fold Segal space is a weak homotopy equivalence at
every level exactly when it carries the labels of the presentation to those of one of its target.
Presentations of the target of such an equivalence lift, after a replacement of its source.

## Main results

* `TensorCat.TCPresentation.isWeakEquivalence_iff`
* `TensorCat.TCPresentation.exists_preservesLabels_of_fibration`
-/

universe w

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Transport (IsLevelTrivialFibration)
open FusionFieldTheory.Transport (IsImage oneMap twoMap)

namespace TensorCat.TCPresentation

variable {k : Type w} [Field k] [PerfectField k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- **Equivalences are the maps that carry presentations to presentations.** A map from `A`, with a
presentation `P` as the 3-category of finite tensor categories, to a symmetric monoidal complete
3-fold Segal space `A'` is a weak homotopy equivalence at every level exactly when it carries the
labels of `P` to those of some presentation of `A'`. -/
theorem isWeakEquivalence_iff (P : TCPresentation k A) (hA' : IsSymmetricMonoidalComplete A')
    (φ : A ⟶ A') : (∀ m K, IsWeakEquivalence ((φ.app m).app K)) ↔
      ∃ P' : TCPresentation k A', P.PreservesLabels P' φ := by
  refine ⟨fun h => ?_, fun ⟨P', h⟩ => h.isWeakEquivalence⟩
  obtain ⟨obj', h₀⟩ : ∃ o : FinTensorCat.{w, w, w + 1} k → (A'.obj (1 : ℕ)).Obj,
      ∀ C, objMap (φ.app (1 : ℕ)) (P.obj C) = o C := ⟨_, fun _ => rfl⟩
  obtain ⟨one', h₁⟩ : ∃ o : ∀ {C D}, FinBimodCat k C D →
      (oneHom (A'.obj (1 : ℕ)) (obj' C) (obj' D)).Obj, ∀ {C D} (M : FinBimodCat k C D),
      objMap (oneMap (φ.app (1 : ℕ)) (h₀ C) (h₀ D)) (P.one M) = o M := ⟨_, fun _ => rfl⟩
  obtain ⟨two', three', L⟩ := IsImage.exists_of_one (two := @P.two) (three := @P.three) h₀ h₁
  exact ⟨FusionFieldTheory.presentationOfImage (h _) hA' P L, L.obj, L.one, L.two, fun η =>
    congrArg SSet.π₀.mk (L.three η)⟩

/-- A presentation of the target of a levelwise trivial fibration of symmetric monoidal complete
3-fold Segal spaces lifts to one of the source. -/
theorem exists_preservesLabels_of_fibration {φ : A ⟶ A'}
    (hφ : ∀ m, IsLevelTrivialFibration (φ.app m)) (hA : IsSymmetricMonoidalComplete A)
    (P' : TCPresentation k A') : ∃ P : TCPresentation k A, P.PreservesLabels P' φ := by
  choose obj h₀ using fun C => (hφ (1 : ℕ)).exists_objMap_eq (P'.obj C)
  have t₁ : ∀ C D, IsLevelTrivialFibration (oneMap (φ.app (1 : ℕ)) (h₀ C) (h₀ D)) :=
    fun C D => (hφ (1 : ℕ)).homSpaceMapOfEq _ _
  obtain ⟨one, h₁⟩ : ∃ o : ∀ {C D}, FinBimodCat k C D →
      (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj, ∀ {C D} (M : FinBimodCat k C D),
        objMap (oneMap (φ.app (1 : ℕ)) (h₀ C) (h₀ D)) (o M) = P'.one M :=
    ⟨fun M => ((t₁ _ _).exists_objMap_eq (P'.one M)).choose,
      fun M => ((t₁ _ _).exists_objMap_eq (P'.one M)).choose_spec⟩
  let R := FinBimodCat.regular (FinTensorCat.vect k)
  have t₂ : IsLevelTrivialFibration (twoMap (φ.app (1 : ℕ)) (h₀ _) (h₀ _) (h₁ R) (h₁ R)) :=
    (t₁ _ _).homSpaceMapOfEq _ _
  obtain ⟨G, hG⟩ := t₂.exists_objMap_eq (P'.two (𝟙 R))
  obtain ⟨two, three, L, -⟩ :=
    FusionFieldTheory.exists_lifts_two_three (hφ (1 : ℕ)) P' h₀ h₁ (𝟙 R) G hG
  exact ⟨FusionFieldTheory.presentationOfLifts hφ hA P' L, L.obj, L.one, L.two, fun η =>
    congrArg SSet.π₀.mk (L.three η)⟩

end TensorCat.TCPresentation
