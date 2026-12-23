import Canon.Lemmas.Comodule.GradedInjective
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.RegularRepresentation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.TorsorSections
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Generation

/-!
# The trivial torsor generates the sheaves on the classifying stack of a torus

Representations of a torus are sums of characters, so the trivial representation is a direct
summand of the regular one.  The regular representation is the pushforward of the structure sheaf
from the trivial torsor.  So every prestack `W` has a generating map to `W × pt/T`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Proposition 3.21.

## Main results

* `SatakeTheory.exists_isGenerating_classifyingStack`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Λ : Type} [AddCommGroup Λ] {Z : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k Λ) ⟶ Z.obj}

/-- The pushforward of the structure sheaf from the trivial torsor has the unit as a direct
summand. -/
theorem generatesUnit_trivialTorsor (hη : IsClassifyingStack k (AddMonoidAlgebra k Λ) η)
    {S : ColoursQCoh hm (pointSlice Z (η.left.app _ (trivialTorsor k (AddMonoidAlgebra k Λ)))) ⥤
      ColoursQCoh hm Z}
    (adj : pullbackColourMap hm
      (pointSlice.toBase Z (η.left.app _ (trivialTorsor k (AddMonoidAlgebra k Λ)))) ⊣ S) :
    GeneratesUnit fun _ : Unit => S.obj (𝟙_ _) := by
  obtain ⟨s, hs, G, hsη, hG, hGe, hGR⟩ := exists_sectionsEquivalence hm hη
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k _ (isEquivalence_toAnimated (k := k)) η
  obtain ⟨i⟩ := exists_iso_pushforward_regular hm hπ hs hsη hG hGe hGR adj
  obtain ⟨V, ⟨e⟩, ⟨j⟩⟩ :=
    exists_iso_unit_representationColours (isSymMonFunctor_toSections_comp hG)
  let r : Retract V ((Comod.cofree k _).obj (ModuleCat.of k k)) :=
    { i := Comod.coactHom k _ V ≫ (Comod.cofree k _).map e.hom
      r := (Comod.cofree k _).map e.inv ≫ Injective.factorThru (𝟙 V) (Comod.coactHom k _ V)
      retract := by
        rw [Category.assoc, Iso.map_hom_inv_id_assoc, Injective.comp_factorThru] }
  exact generatesUnit_of_retract ⟨⟩ ((Retract.ofIso (j.symm ≪≫
    (representationColoursIso hG).symm.app V)).trans ((r.map _).trans (Retract.ofIso i)))

/-- **The classifying stack of a torus**: every prestack `W` has a generating map to its product
with the classifying stack. -/
theorem exists_isGenerating_classifyingStack [Algebra.FiniteType k (AddMonoidAlgebra k Λ)]
    (hη : IsClassifyingStack k (AddMonoidAlgebra k Λ) η) (W : Prestack k) :
    ∃ c : W ⟶ Prestack.prod W Z, IsGenerating hm fun _ : Unit => c := by
  let z := η.left.app _ (trivialTorsor k (AddMonoidAlgebra k Λ))
  have ha : IsAffineMorphism (Hom.points (pointSlice.toBase Z z)) :=
    isAffineMorphism_forget_points (isEquivalence_toAnimated k)
      (hasAffineDiagonal_of_isClassifyingStack hη) z
  have hz : IsStronglyInitial (Z.proj.app _ z) := by
    refine (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  obtain ⟨S, adj, -⟩ := exists_affineProjection hm _ (pointSlice.leftFibrations_points Z z) ha
  exact exists_isGenerating_prod z hz ha adj (generatesUnit_trivialTorsor hη adj) W

end SatakeTheory

end
