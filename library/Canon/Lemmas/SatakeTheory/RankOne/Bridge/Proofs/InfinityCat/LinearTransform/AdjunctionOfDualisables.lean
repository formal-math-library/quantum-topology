import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleFinal
import Canon.Lemmas.InfinityCat.LinearAdjoint.ColimitMate
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.LinearTransform.PresentableModule
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.LinearAdjoint.RelativeOfMates
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.RelativeTensor.Invariance

/-!
# Right adjoints of maps of monoidal infinity-categories are linear

Let `hC : C ⟶ E` be a monoidal functor under a symmetric monoidal infinity-category `A` that is
generated under small colimits by dualisable objects.  If the functor of underlying
infinity-categories of `hC` has a right adjoint that preserves small colimits, then so has the map
that `hC` induces on infinity-categories tensored over `A`, among linear functors
(Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*, Section 4.1).

## Main results

* `InfinityCat.IsMonoidalFunctor.isLinearFunctor_moduleMap`
* `InfinityCat.IsMonoidalFunctor.exists_isLinearAdjunction_moduleMap`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap coreMap_comp coreMap_id kanComplex_core rlp_coreMap

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

namespace IsMonoidalFunctor

open _root_.InfinityCat.IsMonoidalFunctor

variable {A C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {g : A ⟶ C} {hC : C ⟶ E}
  {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
  (hφ : φ ≫ leftModuleOfFunctor.toAlgebra qE (g ≫ hC) = leftModuleOfFunctor.toAlgebra qC g)
  (hφa : φ ≫ leftModuleOfFunctor.arrow qE (g ≫ hC) =
    leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)

include hφ hφa in
/-- The map of tensored infinity-categories of a monoidal functor is linear. -/
theorem isLinearFunctor_moduleMap (hhC : IsMonoidalFunctor qC qE hC)
    (hg : IsMonoidalFunctor p qC g) (hp : IsCoCartesianFibration p)
    (hqC : IsCoCartesianFibration qC) (hqE : IsCoCartesianFibration qE) :
    IsLinearFunctor p (leftModuleOfFunctor.toAlgebra qC g)
      (leftModuleOfFunctor.toAlgebra qE (g ≫ hC)) φ :=
  ⟨hφ, fun _ he => isCoCartesianEdge_moduleMap hφ hφa hhC hg hp hqC hqE he⟩

open leftModuleOfFunctor in
include hφa in
/-- On underlying infinity-categories the marked sources carry the map of tensored
infinity-categories to the monoidal functor. -/
theorem underlying_moduleMap_fibreSource (hhC : IsMonoidalFunctor qC qE hC)
    (hg : IsMonoidalFunctor p qC g)
    (hφl : IsLinearFunctor p (toAlgebra qC g) (toAlgebra qE (g ≫ hC)) φ) :
    hφl.underlying ≫ fibreSource (hg.comp_proj hhC) 0 =
      fibreSource hg.1 0 ≫ fibreMap hC hhC.1 (NDelta.corolla 1) := by
  refine (cancel_mono (deltaUnderlying 1 qE).ι).1 ?_
  have h₁ : hφl.underlying ≫ (tensoredUnderlying p (toAlgebra qE (g ≫ hC))).ι =
      (tensoredUnderlying p (toAlgebra qC g)).ι ≫ φ := by
    rw [IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
  refine ((Category.assoc _ _ _).trans (congrArg (hφl.underlying ≫ ·) (fibreMapTo_ι _ _ _))).trans
    ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ source qE (g ≫ hC)) h₁)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (moduleMap_source hφa))).trans ?_
  have h₂ : fibreSource hg.1 0 ≫ (fibre qC (NDelta.corolla.{u} 1)).ι =
      (tensoredUnderlying p (toAlgebra qC g)).ι ≫ source qC g := fibreMapTo_ι _ _ _
  refine Eq.trans ?_ (((Category.assoc _ _ _).trans (congrArg (fibreSource hg.1 0 ≫ ·)
    (Subcomplex.lift_ι _ _))).symm)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hC) h₂.symm)).trans (Category.assoc _ _ _)

end IsMonoidalFunctor

variable {A : SymmetricMonoidalInfinityCategory.{u}} {C E : SSet.{u}} {qC : C ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {g : associativeMonoidalTotal A.proj ⟶ C} {hC : C ⟶ E}

open leftModuleOfFunctor in
/-- **The right adjoint of the map of tensored infinity-categories is linear.** -/
theorem IsMonoidalFunctor.exists_isLinearAdjunction_moduleMap
    (hgen : InfinityCat.IsCompactlyGenerated.{w} (underlying A.proj : SSet.{u}))
    (hdual : ∀ x : (underlying A.proj : SSet.{u}) _⦋0⦌,
      IsCardinalCompact.{w} Cardinal.aleph0 x → IsDualisable A.proj x)
    (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    (hg : IsMonoidalFunctor (associativeMonoidal A.proj) qC g)
    (hhC : IsMonoidalFunctor qC qE hC)
    (hC' : IsPresentablyLeftTensored.{w} (associativeMonoidal A.proj) (toAlgebra qC g))
    (hE' : IsPresentablyLeftTensored.{w} (associativeMonoidal A.proj) (toAlgebra qE (g ≫ hC)))
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hφ : φ ≫ toAlgebra qE (g ≫ hC) = toAlgebra qC g)
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN : Quasicategory (leftModuleOfFunctor qE (g ≫ hC))}
    [hC₀ : Quasicategory (deltaUnderlying 1 qC : SSet.{u})]
    [hE₀ : Quasicategory (deltaUnderlying 1 qE : SSet.{u})]
    {G : (⟨_, hE₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩}
    (adj₁ : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap hC hhC.1 (NDelta.corolla 1)) :
      (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hE₀⟩) G)
    (hG : SSet.PreservesSmallColimits.{w} G.hom) :
    ∃ (R : leftModuleOfFunctor qE (g ≫ hC) ⟶ leftModuleOfFunctor qC g)
      (adj : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
        (ObjectProperty.homMk R))
      (hadj : IsLinearAdjunction (associativeMonoidal A.proj) (M := ⟨_, hM⟩) (N := ⟨_, hN⟩)
        (toAlgebra qC g) (toAlgebra qE (g ≫ hC)) adj),
      SSet.PreservesSmallColimits.{w} hadj.2.1.underlying := by
  have := A.isSymmetricMonoidal
  have hp := isDeltaMonoidal_associativeMonoidal A.proj
  have hgE : IsMonoidalFunctor (associativeMonoidal A.proj) qE (g ≫ hC) :=
    ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  have hl := IsMonoidalFunctor.isLinearFunctor_moduleMap hφ hφa hhC hg hp.isCoCartesianFibration
    hqC.isCoCartesianFibration hqE.isCoCartesianFibration
  obtain ⟨hM₀, hMp⟩ := hC'.2.1
  obtain ⟨hN₀, hNp⟩ := hE'.2.1
  let M : QCat.{u} := ⟨_, hM⟩
  let N : QCat.{u} := ⟨_, hN⟩
  let ΦC : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩ := ObjectProperty.homMk (fibreSource hg.1 0)
  let ΦE : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hE₀⟩ := ObjectProperty.homMk (fibreSource hgE.1 0)
  have hΦC : IsEquivalence ΦC.hom := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hqC hg)
  have hΦE : IsEquivalence ΦE.hom := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hqE hgE)
  obtain ⟨G₀, ⟨adj₀⟩, hG₀⟩ := exists_rightAdjoint_square
    (ObjectProperty.homMk hl.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩) adj₁ hΦC hΦE
    (IsMonoidalFunctor.underlying_moduleMap_fibreSource hφa hhC hg hl ▸
      areNaturallyEquivalent_refl _)
  have hCK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      InfinityCat.HasColimitsOfShape K (deltaUnderlying 1 qC : SSet.{u}) := fun K hK =>
    (hΦC.isPresentable_iff.1 hMp).hasColimitsOfShape hK
  have hG₀c : SSet.PreservesSmallColimits.{w} G₀.hom :=
    preservesSmallColimits_of_comp_isEquivalence hΦC
      (preservesSmallColimits_of_areNaturallyEquivalent hCK
        (fun K hK => fun _ _ hc => ((hΦE.preservesSmallColimits) K hK _ _ hc).comp
          fun _ hc' => hG K hK _ _ hc') hG₀.symm)
  obtain ⟨R, adj, hadj, hR', hR⟩ :=
    IsLinearFunctor.exists_linear_rightAdjoint_of_mates (M := M) (N := N)
      (F := ObjectProperty.homMk φ) hC'.1 hE'.1 hl adj₀ fun a _ adj' k =>
        hl.isIso_rightMate hgen hdual hC' hE' adj₀ hG₀c a adj' k
  refine ⟨R.hom, adj, hadj, preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hMp.hasColimitsOfShape hK) hG₀c ?_⟩
  exact (areNaturallyEquivalent_iff_natEquiv.2 hR).symm

end SatakeTheory.RankOne.InfinityCat
