import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Commute.LevelPairs
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Commute.SupportedImage

/-!
# Cup product respects the relations between inverse images

Let `f : P ⟶ X` be smooth, `X` smooth and proper, `M` holonomic and zero off a closed `Z` and `K`
holonomic and zero over the complement of `Z`. If `T` takes cup products with a class of `Z` on the
classes of `M`, then a relation by a class of `K` between the images under classes `f^* M → K` of
the inverse images of two classes of `M` holds for the values of `T`.

## Main results

* `SatakeTheory.gradedComp_eq_of_isCupProduct`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry DerivedCategory
  TopologicalSpace ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsSatake SatakePackage.LanglandsSatake

open scoped DirectSum

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {P X : Over (Spec (CommRingCat.of k))} [Smooth P.hom] [Smooth X.hom] [IsProper X.hom]
  [QuasiCompact X.hom] (hP : smoothSeparated k P) (hX : smoothSeparated k X) (f : P ⟶ X)
  [Smooth f.left] {Z : Set X.left} {hZ : IsClosed Z}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
  (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V)
  {K : SheafOfModules.{u} (differentialOperatorSheaf P)} (hK : IsHolonomicDModule K)
  (hK0 : IsZeroOn K (f.left ⁻¹ᵁ ⟨Zᶜ, hZ.isOpen_compl⟩))
  [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]
  {a : ℕ} {x : Paired.closedCohomology X hZ a}
  (T : (totalPointPushforward X).obj M →ₗ[k] (totalPointPushforward X).obj M)
  (hT : ∀ (e : ℤ) (h : (pointPushforward X e).obj M),
    ∃ h' : (pointPushforward X (e + a)).obj M, Paired.IsCupProduct x h h' ∧
      T (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e h) =
        DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) (e + a) h')
  (ψ : ∀ i, Ext ((modulePullback f).obj M) K i) (τ : Ext K K 2)

variable [∀ S : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf S))]

omit [Smooth P.hom] in
include hM hsupp hT in
/-- The classes of an element and of its value are cup pairs on the components of each dimension,
and the latter vanish below the degree of the class. -/
theorem exists_areCupPairs_part (n : ℕ) :
    ∃ χ : ShiftedHom
          ((singleFunctor _ 0).obj
            ((extendByZero hZ.isLocallyClosed).obj (structureModuleOfDim X n)))
          ((singleFunctor _ 0).obj (structureModuleOfDim X n)) (((2 * n : ℕ) : ℤ) - a) →+
        ShiftedHom ((singleFunctor _ 0).obj (structureModuleOfDim X n))
          ((singleFunctor _ 0).obj (structureModuleOfDim X n)) ((2 * n : ℕ) : ℤ),
      ∀ z : (totalPointPushforward X).obj M,
        AreCupPairs (restrictToClosed (structureModuleOfDim X n) hZ) χ a
          (gradedPre (structureModuleOfDimι X n) (levelClasses X z))
          (gradedPre (structureModuleOfDimι X n) (levelClasses X (T z))) := by
  obtain ⟨χ, hχ⟩ := exists_areCupPairs_levelClasses x n
  refine ⟨χ, areCupPairs_of_lof (R := k) (β := fun e => ((pointPushforward X e).obj M : Type u))
    (structureModuleOfDimι X n) (levelClasses X) T fun e h => ?_⟩
  obtain ⟨h', hcup, hTh⟩ := hT e h
  exact hχ M hM hsupp e h h' hcup _ _ rfl hTh

include hP hX hM hsupp hK hK0 hT in
/-- **Cup product respects the relations by a class of the target between inverse images.** -/
theorem gradedComp_eq_of_isCupProduct {y y' : (totalPointPushforward X).obj M}
    (he : gradedComp (gradedComp (gradedMap (modulePullback f) (levelClasses X y)) ψ)
        (gradedSingle τ) =
      gradedComp (gradedMap (modulePullback f) (levelClasses X y')) ψ) :
    gradedComp (gradedComp (gradedMap (modulePullback f) (levelClasses X (T y))) ψ)
        (gradedSingle τ) =
      gradedComp (gradedMap (modulePullback f) (levelClasses X (T y'))) ψ := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf P)
  let adj₀ : modulePullback f ⊣ (transferBimodule f).sheafHom :=
    (transferBimodule f).sheafTensorAdjunction
  have hY := holonomicComplexes_kInjectiveDerived hP hX f hK
  refine gradedComp_eq_of_parts (modulePullback f) adj₀.mapDerivedCategory ψ τ
    (i := structureModuleOfDimι X) (r := structureModuleRetraction X) (S := occurringDimensions X)
    (p := fun n => restrictToClosed (structureModuleOfDim X n) hZ)
    (s := fun n => ((2 * n : ℕ) : ℤ) - a) (t := fun n => ((2 * n : ℕ) : ℤ)) ?_
    (fun n => sub_add_cancel _ _) (levelClasses X) T (exists_areCupPairs_part hM hsupp T hT)
    (fun n _ => eq_zero_of_restrictToClosed_comp (hZ := hZ) (structureModuleOfDim X n) fun i z hz =>
      isZero_stalk_homology_kInjectiveDerived hP hX f hK (W := ⟨Zᶜ, hZ.isOpen_compl⟩) hK0 i hz)
    (fun n _ => eq_zero_of_comp_eq_zero_of_holonomic n hY) he
  exact (Finset.sum_congr rfl fun n _ => structureModuleRetraction_sectionsSupportedInι n).trans
    (sum_dimensionProjection X fun _ => dimensionLocus_eq_bot_of_notMem X)

end SatakePackage.SatakeTheory

end
