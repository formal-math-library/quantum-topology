import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PushforwardBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveWeights
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.CompactSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.LinearFunctors
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedUnits

/-!
# Sections of sheaves on affine prestacks

On an affine prestack every section of the tensor product of two connective sheaves is a sum of
products of sections, and every section of the pullback of a connective sheaf is a combination of
pullbacks of sections.  By base change every function on a product of affine prestacks is a sum of
products of functions.

See more: Lurie, *Higher algebra*, Corollary 7.2.1.23.

## Main results

* `SatakeTheory.CoarseFunctor.exists_sum_tensorSection`: tensor products.
* `SatakeTheory.CoarseFunctor.exists_sum_pulledSection`: pullbacks.

-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet InfinityCat InfinityFoundations
  InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftLeftColours isTriangulatedLeftColours
  commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Z : Prestack k}

/-- Sheaves on a perfect stack have small sets of maps, and the structure sheaf is compact. -/
theorem factorsFiniteSums_unit (hY : IsPerfectArtinStack Y) :
    LocallySmall.{u} (ColoursQCoh hm Y) ∧ factorsFiniteSums.{u} (ColoursQCoh hm Y) (𝟙_ _) := by
  let L := hoToColours hm Y
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let := (chosenColours hm Y).commShift
  have : L.IsTriangulated := (chosenColours hm Y).isTriangulated
  have : L.inv.Additive := Adjunction.right_adjoint_additive (F := L) L.asEquivalence.toAdjunction
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh Y)
  have : LocallySmall.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    locallySmall_hoFunctor hY.2.1.2.2.1
  let : Preadditive ((truncation 2).obj (underlyingSSet (qcohMonoidal hm Y))).HomotopyCategory :=
    preadditive_hoQCoh hm Y
  have : HasZeroObject ((truncation 2).obj (underlyingSSet (qcohMonoidal hm Y))).HomotopyCategory :=
    hasZeroObject_hoQCoh hm Y
  obtain ⟨e⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hm Y)
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf Y))
  exact ⟨locallySmall_of_faithful L.inv, factorsFiniteSums_of_fullyFaithful (F := L.inv)
    ((factorsFiniteSums.{u} _).prop_of_iso (L.asEquivalence.unitIso.app _ ≪≫ L.inv.mapIso e)
      (StableGeneration.factorsFiniteSums_of_isCardinalCompact
        (C := underlyingSSet (qcohMonoidal hm Y)) (isCocomplete_qcoh Y) ((hY.2.2 _).2
          (isDualisable_of_isUnit (sheafClass_structureSheaf Y ▸ isUnit_one)))))⟩

variable {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)

include hy

/-- **Connective sheaves on an affine prestack** are those that have no maps from the negative
shifts of the structure sheaf. -/
theorem toSkeleton_mem_connectiveClasses_iff {W : ColoursQCoh hm Y} :
    toSkeleton W ∈ connectiveClasses Y ↔
      ∀ n : ℤ, n < 0 → Subsingleton ((𝟙_ (ColoursQCoh hm Y))⟦n⟧ ⟶ W) := by
  let L := hoToColours hm Y
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let := (chosenColours hm Y).commShift
  obtain ⟨x, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm Y) W
  obtain ⟨e⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hm Y)
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf Y))
  have h₁ : toSkeleton W ∈ connectiveClasses Y ↔ connectiveHo Y (hoObj x) := by
    rw [show toSkeleton W = sheafClass x from
      CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i.symm⟩]
    refine ⟨fun ⟨K, hK, h⟩ => ?_, fun h => ⟨x, h, rfl⟩⟩
    obtain ⟨j⟩ := sheafClass_eq_iff.1 h
    exact (connectiveHo Y).prop_of_iso (X := hoObj K) j hK
  have h₂ (n : ℤ) : Subsingleton ((𝟙_ (ColoursQCoh hm Y))⟦n⟧ ⟶ W) ↔
      ∀ a, ((valueTuple Y x y).obj a).toDGModule.HomologyVanishes n := by
    obtain ⟨K, hK⟩ := DerivedFoundations.exists_isShift (isStableCategory_qcoh Y) n
      (structureSheaf Y)
    have hK' := (hK K).2 ⟨Iso.refl _⟩
    obtain ⟨j⟩ := (isShift_iff (suspensionHoQCoh hm Y) (isStableCategory_qcoh Y) n _ K).1 hK'
    let t : (𝟙_ (ColoursQCoh hm Y))⟦n⟧ ≅ L.obj (hoObj K) :=
      (shiftFunctor _ n).mapIso e.symm ≪≫ ((L.commShiftIso n).app _).symm ≪≫ L.mapIso j
    exact ((t.homCongr i.symm).trans
      (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.symm).subsingleton_congr.trans
        (subsingleton_hom_iff_homologyVanishes hy hK')
  simp only [h₁, h₂]
  exact ⟨fun h n hn a => h y a n hn, fun h => connectiveHo_of_value hy fun a n hn => h n hn a⟩

/-- **Sections of tensor products** on an affine prestack are sums of products of sections. -/
theorem exists_sum_tensorSection {K K' : ColoursQCoh hm Y}
    (hK : toSkeleton K ∈ connectiveClasses Y) (hK' : toSkeleton K' ∈ connectiveClasses Y)
    (s : 𝟙_ (ColoursQCoh hm Y) ⟶ K ⊗ K') :
    ∃ (n : ℕ) (a : Fin n → (𝟙_ _ ⟶ K)) (a' : Fin n → (𝟙_ _ ⟶ K')),
      s = ∑ i, (λ_ (𝟙_ _)).inv ≫ (a i ⊗ₘ a' i) := by
  have := hasCoproductsColours hm Y
  have := preservesCoproducts_tensorLeft K
  obtain ⟨_, hO⟩ := factorsFiniteSums_unit (hm := hm) (isPerfectArtinStack_of_isStronglyInitial hy)
  have h (X : ColoursQCoh hm Y) := toSkeleton_mem_connectiveClasses_iff hy (W := X)
  obtain ⟨n, c, a, rfl⟩ := exists_sum_comp_map (F := tensorLeft K) hO hO
    ((h _).1 (connectiveClasses Y).one_mem) ((h _).1 hK') (fun X hX => (h _).1
      (Skeleton.toSkeleton_tensorObj K X ▸ mul_mem hK ((h X).2 hX)) _ (by simp)) s
  refine ⟨n, fun i => c i ≫ (ρ_ K).hom, a, Finset.sum_congr rfl fun i _ => ?_⟩
  simp [MonoidalCategory.tensorHom_def, unitors_inv_equal]

variable {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z)

include hz

/-- **Sections of pullbacks** between affine prestacks are combinations of pullbacks of sections. -/
theorem exists_sum_pulledSection (f : Z ⟶ Y) {K : ColoursQCoh hm Y}
    (hK : toSkeleton K ∈ connectiveClasses Y)
    (s : 𝟙_ (ColoursQCoh hm Z) ⟶ (pullbackColourMap hm f).obj K) :
    ∃ (n : ℕ) (c : Fin n → End (𝟙_ (ColoursQCoh hm Z))) (a : Fin n → (𝟙_ _ ⟶ K)),
      s = ∑ i, c i ≫ ε (pullbackColourMap hm f) ≫ (pullbackColourMap hm f).map (a i) := by
  have := hasCoproductsColours hm Y
  have := hasCoproductsColours hm Z
  have := preservesCoproducts_pullbackColourMap (hq := hm) f
  obtain ⟨_, hO⟩ := factorsFiniteSums_unit (hm := hm) (isPerfectArtinStack_of_isStronglyInitial hy)
  have h (X : ColoursQCoh hm Y) := toSkeleton_mem_connectiveClasses_iff hy (W := X)
  obtain ⟨n, c, a, rfl⟩ := exists_sum_comp_map (F := pullbackColourMap hm f) hO
    (factorsFiniteSums_unit (isPerfectArtinStack_of_isStronglyInitial hz)).2
    ((h _).1 (connectiveClasses Y).one_mem) ((h _).1 hK) (fun X hX =>
      (toSkeleton_mem_connectiveClasses_iff hz).1 (toSkeleton_pullbackColourMap hm f X ▸
        pullbackClass_mem_connectiveClasses f ((h X).2 hX)) _ (by simp)) s
  exact ⟨n, fun i => c i ≫ η (pullbackColourMap hm f), a, by simp⟩

end SatakeTheory.CoarseFunctor

end
