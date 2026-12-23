import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums
import Canon.Lemmas.InfinityCat.Proofs.StableCoverEquivalence
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.GluedCompact

/-!
# Compact objects of stable categories from localisations

Let finitely many functors of a cocomplete stable category have fully faithful cocontinuous right
adjoints, each preserving what the others kill.  An object with compact images is compact as soon
as the maps from it to the objects that all of them kill are seen by one more cocontinuous functor
that keeps it compact.

## Main results

* `SatakeTheory.isCardinalCompact_of_kernel`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
open InfinityFoundations InfinityCat
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums)
open scoped Cardinal

noncomputable section

namespace SatakeTheory

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

variable {C A : SSet.QCat.{u + 1}} {ι : Type} [Finite ι] {D : ι → SSet.QCat.{u + 1}}

/-- **Compact objects from localisations and a functor that sees what they kill.** -/
theorem isCardinalCompact_of_kernel (hC : IsStableCategory C.obj)
    (hD : ∀ i, IsStableCategory (D i).obj) (hA : IsStableCategory A.obj)
    (hCc : SSet.IsCocomplete.{u} C.obj) (hDc : ∀ i, SSet.IsCocomplete.{u} (D i).obj)
    (hAc : SSet.IsCocomplete.{u} A.obj) {F : ∀ i, C ⟶ D i} {G : ∀ i, D i ⟶ C}
    (adj : ∀ i, InfinityCat.Adjunction (F i) (G i))
    (hG : ∀ i, SSet.PreservesSmallColimits.{u} (G i).hom)
    (hff : ∀ i, Nonempty (hoFunctor.map (G i).hom).toFunctor.FullyFaithful)
    (hcomm : ∀ i j (M : C.obj _⦋0⦌), IsZero (hoObj ((F j).hom.app _ M)) →
      IsZero (hoObj ((F j).hom.app _ ((G i).hom.app _ ((F i).hom.app _ M)))))
    {m : C ⟶ A} (hm : SSet.PreservesSmallColimits.{u} m.hom) {x : C.obj _⦋0⦌}
    (hx : ∀ i, SSet.IsCardinalCompact.{u} ℵ₀ ((F i).hom.app _ x) ∧
      ∀ d : (D i).obj _⦋0⦌, Small.{u} (hoObj ((F i).hom.app _ x) ⟶ hoObj d))
    (hxm : SSet.IsCardinalCompact.{u} ℵ₀ (m.hom.app _ x) ∧
      ∀ d : A.obj _⦋0⦌, Small.{u} (hoObj (m.hom.app _ x) ⟶ hoObj d))
    (hdet : ∀ N : C.obj _⦋0⦌, (∀ i, IsZero (hoObj ((F i).hom.app _ N))) →
      ∀ a b : hoObj x ⟶ hoObj N, (hoFunctor.map m.hom).toFunctor.map a =
        (hoFunctor.map m.hom).toFunctor.map b → a = b) :
    SSet.IsCardinalCompact.{u} ℵ₀ x ∧ ∀ d : C.obj _⦋0⦌, Small.{u} (hoObj x ⟶ hoObj d) := by
  let := hasZeroObject_hoFunctor hC.exists_zero
  let := hasZeroObject_hoFunctor hA.exists_zero
  let := fun i => hasZeroObject_hoFunctor (hD i).exists_zero
  let := hoPreadditive hC
  let := hoPreadditive hA
  let := fun i => hoPreadditive (hD i)
  let := suspensionHasShift hC
  let := suspensionHasShift hA
  let := fun i => suspensionHasShift (hD i)
  let := additive_shiftFunctor_hoFunctor hC
  let := additive_shiftFunctor_hoFunctor hA
  let := fun i => additive_shiftFunctor_hoFunctor (hD i)
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  let := cofiberPretriangulated hA (suspensionShiftIso hA)
  let := fun i => cofiberPretriangulated (hD i) (suspensionShiftIso (hD i))
  have hhorn := hasColimitsOfShape_of_isCocomplete (K := (Λ[2, 0] : SSet.{u + 1})) hCc
    fun _ => inferInstance
  choose hFc hFt using fun i => exists_isTriangulated_suspension.{u, u + 1} hC (hD i)
    (InfinityCat.preservesSmallColimits_of_adjunction (adj i)) hhorn
  obtain ⟨hmc, hmt⟩ := exists_isTriangulated_suspension.{u, u + 1} hC hA hm hhorn
  have : HasCoproducts.{u} (hoFunctor.obj C.obj) := DiscreteDiagram.hasCoproducts.{u, u + 1} hCc
  have : HasCoproducts.{u} (hoFunctor.obj A.obj) := DiscreteDiagram.hasCoproducts.{u, u + 1} hAc
  have : ∀ i, HasCoproducts.{u} (hoFunctor.obj (D i).obj) := fun i =>
    DiscreteDiagram.hasCoproducts.{u, u + 1} (hDc i)
  let l := fun i => (hoFunctor.map (F i).hom).toFunctor
  let r := fun i => (hoFunctor.map (G i).hom).toFunctor
  let m₀ := (hoFunctor.map m.hom).toFunctor
  let adj₀ : ∀ i, l i ⊣ r i := fun i => (adj i).homotopyCategoryAdjunction
  have hr : ∀ i, ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) (r i) := fun i J =>
    DiscreteDiagram.preservesCoproducts.{u, u + 1} (G i).hom (hDc i)
      (fun S hS => (preservesSmallColimits_iff _).1 (hG i) _ fun _ => hS) J
  have hmJ : ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) m₀ := fun J =>
    DiscreteDiagram.preservesCoproducts.{u, u + 1} m.hom hCc
      (fun S hS => (preservesSmallColimits_iff _).1 hm _ fun _ => hS) J
  have : ∀ i, (r i).Full := fun i => (hff i).some.full
  have : ∀ i, (r i).Faithful := fun i => (hff i).some.faithful
  have hker : ∀ i j M, IsZero ((l j).obj M) → IsZero ((l j).obj ((r i).obj ((l i).obj M))) := by
    intro i j M hM
    obtain ⟨M, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
    exact hcomm i j M hM
  have hm₀ : ∀ N, (∀ i, IsZero ((l i).obj N)) → ∀ f : hoObj x ⟶ N, m₀.map f = 0 → f = 0 := by
    intro N hN f hf
    obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
    exact hdet N hN f 0 (hf.trans (m₀.map_zero _ _).symm)
  refine ⟨(isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hC hCc x).2
    (factorsFiniteSums_of_kernel adj₀ hker m₀ hm₀
      (fun i => (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete (hD i) (hDc i) _).1
        (hx i).1)
      ((isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hA hAc _).1 hxm.1)),
    fun d => small_hom_of_kernel adj₀ hker m₀ hm₀ (fun i b => ?_) (fun a => ?_) (hoObj d)⟩
  · obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    exact (hx i).2 b
  · obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    exact hxm.2 a

end SatakeTheory
