import Canon.Lemmas.Supplements.CobordismAction.LiftComposition
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CoherentSupport
import Canon.Lemmas.Supplements.CobordismAction.Proofs.ElementaryFibres

/-!
# Lifts over elementary subdiagrams

Let `α : e₀ ⟶ e₁` be a natural map of functors to the index category of a diagram `X` of spaces.
The spaces of lifts along the map `X e₀ ⟶ X e₁` have countable support.  So those over a subdiagram
onto which countable diagrams retract detect paths in those over `X`, and maps from small spaces to
spaces of lifts come from every subdiagram above a small one.

## Main results

* `Supplements.detectsPaths_liftSpace`
* `Supplements.exists_support_liftSpace`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat CobordismLurie.AnyUniverse

noncomputable section

namespace Supplements

variable {J K : Type} [SmallCategory J] [SmallCategory K] {e₀ e₁ : K ⥤ J} (α : e₀ ⟶ e₁)
  {S A B : K ⥤ SSet.{u}} (i : S ⟶ A)

/-- Restriction of coherent transformations, naturally in the target. -/
def coherentPrecomp : coherentFunctor A ⟶ coherentFunctor S where
  app G := coherentNat.precomp i G
  naturality _ _ β := coherentNat.precomp_postcomp i β

/-- The transformations out of `A`, for the diagrams on `J`. -/
abbrev transformationsAt (e : K ⥤ J) (A : K ⥤ SSet.{u}) : (J ⥤ SSet.{u}) ⥤ SSet.{u} :=
  (Functor.whiskeringLeft K J SSet.{u}).obj e ⋙ coherentFunctor A

/-- The data of lifts, as a construction. -/
abbrev liftDataFunctor : (J ⥤ SSet.{u}) ⥤ SSet.{u} :=
  hoPullbackFunctor
    (Functor.whiskerRight ((Functor.whiskeringLeft K J SSet.{u}).map α) (coherentFunctor S))
    (Functor.whiskerLeft ((Functor.whiskeringLeft K J SSet.{u}).obj e₁) (coherentPrecomp i))

/-- Taking the data of a transformation is natural in the diagram. -/
def liftDataNat : transformationsAt e₀ A ⟶ liftDataFunctor α i where
  app X := liftData (Functor.whiskerRight α X) i
  naturality X X' f := (liftData_postcomp (Functor.whiskerLeft e₀ f) (Functor.whiskerLeft e₁ f)
    (by ext; simp) i).symm

/-- Injective maps of targets are injective on coherent transformations. -/
theorem mono_coherentNat_postcomp {G G' : K ⥤ SSet.{u}} (β : G ⟶ G') [∀ k, Mono (β.app k)] :
    Mono (coherentNat.postcomp A β) := by
  have : ∀ m, Mono ((coherentNat.postcomp A β).app m) := fun m ↦
    (mono_iff_injective _).2 fun φ ψ h ↦ Subtype.ext (funext fun n ↦ funext fun σ ↦
      (cancel_mono (β.app σ.right)).1 (congrFun (congrFun (congrArg Subtype.val h) n) σ))
  exact NatTrans.mono_of_mono_app _

variable {X : J ⥤ SSet.{u}}

/-- The inclusion of a subdiagram is injective on coherent transformations. -/
theorem mono_transformationsAt_map (e : K ⥤ J) (Y : SubDiagram X) :
    Mono ((transformationsAt e A).map Y.incl) := by
  have : ∀ k, Mono ((Functor.whiskerLeft e Y.incl).app k) := fun k ↦ by
    have : ∀ m, Mono ((Y.incl.app (e.obj k)).app m) := fun m ↦
      (mono_iff_injective _).2 (Y.incl_injective _ m)
    exact NatTrans.mono_of_mono_app (Y.incl.app (e.obj k))
  exact mono_coherentNat_postcomp (Functor.whiskerLeft e Y.incl)

variable [CountableCategory J] [CountableCategory K] (r : A ⟶ B) (hS : IsCountableDiagram S)
  (hA : IsCountableDiagram A)

include hS hA in
/-- The data of lifts have countable support. -/
theorem isCountablySupportedSpace_liftDataFunctor :
    IsCountablySupportedSpace (liftDataFunctor α i) :=
  .hoPullback _ _ (isCountablySupportedSpace_coherentFunctor e₀ hS)
    (isCountablySupportedSpace_coherentFunctor e₁ hA)
    (isCountablySupportedSpace_coherentFunctor e₁ hS)

include hS hA in
/-- **Lifts over elementary subdiagrams detect paths.** -/
theorem detectsPaths_liftSpace {Y : SubDiagram X} (hY : RetractsCountable Y)
    {z : (coherentNat B (e₀ ⋙ Y.diagram)) _⦋0⦌} {z' : (coherentNat B (e₀ ⋙ X)) _⦋0⦌}
    (h : Functor.whiskerRight α Y.diagram ≫ Functor.whiskerLeft e₁ Y.incl =
      Functor.whiskerLeft e₀ Y.incl ≫ Functor.whiskerRight α X)
    (hz : (coherentNat.postcomp B (Functor.whiskerLeft e₀ Y.incl)).app _ z = z') :
    DetectsPaths (liftSpace.postcomp (Functor.whiskerLeft e₀ Y.incl) (Functor.whiskerLeft e₁ Y.incl)
      h i r hz) :=
  detectsPaths_fibre (liftDataNat α i) (isCountablySupportedSpace_coherentFunctor e₀ hA)
    (isCountablySupportedSpace_liftDataFunctor α i hS hA) hY _

include hS hA in
/-- **Small support of lifts.** -/
theorem exists_support_liftSpace {z' : (coherentNat B (e₀ ⋙ X)) _⦋0⦌} {L : SSet.{u}}
    (hL : ∀ m, Small.{0} (L.obj m)) (s : L ⟶ liftSpace (Functor.whiskerRight α X) i r z') :
    ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y : SubDiagram X, T ≤ Y →
      ∀ (z : (coherentNat B (e₀ ⋙ Y.diagram)) _⦋0⦌)
        (h : Functor.whiskerRight α Y.diagram ≫ Functor.whiskerLeft e₁ Y.incl =
          Functor.whiskerLeft e₀ Y.incl ≫ Functor.whiskerRight α X)
        (hz : (coherentNat.postcomp B (Functor.whiskerLeft e₀ Y.incl)).app _ z = z'),
        ∃ s' : L ⟶ liftSpace (Functor.whiskerRight α Y.diagram) i r z,
          s' ≫ liftSpace.postcomp (Functor.whiskerLeft e₀ Y.incl) (Functor.whiskerLeft e₁ Y.incl)
            h i r hz = s := by
  have hm : ∀ Y : SubDiagram X, Mono ((liftDataFunctor α i).map Y.incl) := fun Y ↦
    have := mono_transformationsAt_map (A := S) e₀ Y
    have := mono_transformationsAt_map (A := A) e₁ Y
    have := mono_transformationsAt_map (A := S) e₁ Y
    mono_hoPullbackFunctor_map _ _ _
  obtain ⟨T, hT, h⟩ := exists_support_fibre (liftDataNat α i)
    (isCountablySupportedSpace_coherentFunctor e₀ hA)
    (isCountablySupportedSpace_liftDataFunctor α i hS hA)
    (fun Y ↦ mono_transformationsAt_map (A := A) e₀ Y) hm hL s
  exact ⟨T, hT, fun Y hY z _ _ ↦ h Y hY _ _⟩

end Supplements

end
