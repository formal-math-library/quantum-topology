import Canon.Lemmas.MainEquivalence.Kernels.FramedProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Parameters
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.AddedAdjoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphFamilies

/-!
# Kernels on the affine Grassmannian

A sheaf `S` on pairs of loops gives a kernel on pairs of points of the affine Grassmannian `Gr`, and
functors on the crystals on `Gr × Z`, for prestacks `Z` of parameters.  These functors compose as
the sheaves on pairs of loops do under convolution.

## Main results

* `SatakeTheory.OneLabel.isUniversallyLeftAdjointable_framedRestrict`: forgetting a point.
* `SatakeTheory.OneLabel.exists_convolutionArrow`: the convolution of two kernels.
* `SatakeTheory.OneLabel.hasKernel_convolution`: the kernel of a composite.
* `SatakeTheory.OneLabel.hasKernel_convolution_timesMap`: the same with parameters.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry HopfAlgebra MonoidalCategory
open Functor.LaxMonoidal Functor.IsUniversalArrowTo
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsSpectral SatakeTheory.MainEquivalence

namespace SatakeTheory.OneLabel

/-- The second of two points and the first one. -/
theorem finSuccEquiv_symm_comp_some : (finSuccEquiv 1).symm ∘ some = ![(1 : Fin 2)] :=
  funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    rfl

section Maps

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Maps that keep one of several points are equal if they keep the same one. -/
theorem framedRestrict_comp_framedRestrict {m n : ℕ} {f g : Fin m → Fin n} {a b : Fin 1 → Fin m}
    (h : f (a 0) = g (b 0)) : (framedRestrict k H f).comp (framedRestrict k H a) =
      (framedRestrict k H g).comp (framedRestrict k H b) := by
  have e : f ∘ a = g ∘ b := funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact h
  exact congrArg (framedRestrict k H) e

variable {m n : ℕ} (e : Option (Fin m) ≃ Fin n) {φ : Fin m → Fin n} (hφ : e ∘ some = φ)

include hφ in
/-- Forgetting a point of the affine Grassmannian is a left fibration. -/
theorem leftFibrations_framedRestrict : SSet.leftFibrations (pointsMap (framedRestrict k H φ)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_pointsToLoops _)
    (leftFibrations_restrict k H e hφ)

/-- The pair of loops of two of three points. -/
theorem deRhamMap_pointsToLoops (i j : Fin 3) :
    deRhamMap (pointsToLoops k H 3) ≫ deRhamMap (bundlePair k H i j) =
      deRhamMap (framedRestrict k H ![i, j]) ≫ deRhamMap (lastPair k H) := by
  rw [lastPair_eq_pointsToLoops]
  exact (deRhamMap_comp' _ _).symm.trans (deRhamMap_comp' _ _)

end Maps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- **Forgetting a point** of the affine Grassmannian has universal left adjoints. -/
theorem isUniversallyLeftAdjointable_framedRestrict {m n : ℕ} (e : Option (Fin m) ≃ Fin n)
    {φ : Fin m → Fin n} (hφ : e ∘ some = φ) (i : Fin m) :
    IsUniversallyLeftAdjointable (deRhamMap (framedRestrict k H φ)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (isUniversallyLeftAdjointable_restrict hH e (congrArg LoopChain.restrict hφ)
    i).of_isPullback (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_restrict k H e hφ)) (ClassicalPrestack.isPullback_points_deRhamMap
        (isPullback_pointsToLoops φ) ((deRhamMap_comp' _ _).symm.trans (deRhamMap_comp' _ _)))

variable {S S' S'' : sheafColours (loopPrestack k H (Fin 2)).deRham}
  {κ : (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj S ⊗
    (colourPullback (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj S' ⟶
      (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj S''}
  (hκ : (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo κ)

include hκ

/-- **The convolution of two kernels** on three points of the affine Grassmannian. -/
theorem exists_convolutionArrow :
    ∃ c : (colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 3), 1]))).obj
          ((colourPullback (deRhamMap (lastPair k H))).obj S) ⊗
        (colourPullback (deRhamMap (framedRestrict k H ![(1 : Fin 3), 2]))).obj
          ((colourPullback (deRhamMap (lastPair k H))).obj S') ⟶
        (colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 3), 2]))).obj
          ((colourPullback (deRhamMap (lastPair k H))).obj S''),
      (colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 3), 2]))).IsUniversalArrowTo c := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have w := deRhamMap_pointsToLoops (k := k) (H := H)
  obtain ⟨e₀, -, -⟩ := exists_colourPullback_square (w 0 1)
  obtain ⟨e₁, -, -⟩ := exists_colourPullback_square (w 1 2)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square (w 0 2)
  have sq := isPullback_pointsToLoops (k := k) (H := H) ![(0 : Fin 3), 2]
  rw [← lastPair_eq_pointsToLoops] at sq
  have h := isUniversalArrowTo_colourPullback_push (w 0 2) (fun η hη =>
    ((isUniversallyLeftAdjointable_restrict hH threePlaces
      (congrArg LoopChain.restrict threePlaces_comp_some) 0).isLeftAdjointableAt_field
        (𝟙 _)).isKeptUniversal_of_isPullback (ClassicalPrestack.leftFibrations_points_deRhamMap _
          (leftFibrations_restrict k H threePlaces threePlaces_comp_some))
          (ClassicalPrestack.isPullback_points_deRhamMap sq (w 0 2)) _ hη) hκ he
  let P := colourPullback (deRhamMap (pointsToLoops k H 3))
  exact ⟨(e₀.inv.app S ⊗ₘ e₁.inv.app S') ≫ μ P _ _ ≫ P.map κ ≫ e.hom.app S'', by
    rw [← Category.assoc]
    exact (precomp_iff _ _).2 h⟩

/-- **The kernel of a composite** is the convolution of the kernels. -/
theorem hasKernel_convolution {Φ Ψ : sheafColours (framedChains k H 1).deRham ⥤
      sheafColours (framedChains k H 1).deRham}
    (hΦ : HasKernel (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
      ((colourPullback (deRhamMap (lastPair k H))).obj S) Φ)
    (hΨ : HasKernel (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
      ((colourPullback (deRhamMap (lastPair k H))).obj S') Ψ) :
    HasKernel (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
      ((colourPullback (deRhamMap (lastPair k H))).obj S'') (Φ ⋙ Ψ) := by
  obtain ⟨κ', hκ'⟩ := exists_convolutionArrow hH hκ
  have w {f g : Fin 2 → Fin 3} {a b : Fin 1 → Fin 2} (h : f (a 0) = g (b 0)) :
      deRhamMap (framedRestrict k H f) ≫ deRhamMap (framedRestrict k H a) =
        deRhamMap (framedRestrict k H g) ≫ deRhamMap (framedRestrict k H b) := by
    rw [← deRhamMap_comp', ← deRhamMap_comp', framedRestrict_comp_framedRestrict h]
  exact HasKernel.comp (m := deRhamMap (framedRestrict k H ![(0 : Fin 3), 2])) hΦ hΨ
    (isUniversallyLeftAdjointable_framedRestrict hH _ finSuccEquiv_symm_comp_some 0)
    (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_framedRestrict _ finSuccEquiv_symm_comp_some))
    (ClassicalPrestack.isPullback_points_deRhamMap isPullback_framedRestrict.flip (w rfl)) (w rfl)
    (w rfl) (isUniversallyLeftAdjointable_framedRestrict hH threePlaces threePlaces_comp_some 0) hκ'

/-- **The kernel of a composite**, with parameters. -/
theorem hasKernel_convolution_timesMap (Z : ClassicalPrestack k)
    {Φ Ψ : sheafColours ((framedChains k H 1).prod Z).deRham ⥤
      sheafColours ((framedChains k H 1).prod Z).deRham}
    (hΦ : HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) Z))
      (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z))
      ((colourPullback (deRhamMap (prodFst _ Z))).obj
        ((colourPullback (deRhamMap (lastPair k H))).obj S)) Φ)
    (hΨ : HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) Z))
      (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z))
      ((colourPullback (deRhamMap (prodFst _ Z))).obj
        ((colourPullback (deRhamMap (lastPair k H))).obj S')) Ψ) :
    HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) Z))
      (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z))
      ((colourPullback (deRhamMap (prodFst _ Z))).obj
        ((colourPullback (deRhamMap (lastPair k H))).obj S'')) (Φ ⋙ Ψ) := by
  obtain ⟨κ', hκ'⟩ := exists_convolutionArrow hH hκ
  exact HasKernel.comp_timesMap (m := framedRestrict k H ![(0 : Fin 3), 2])
    (isUniversallyLeftAdjointable_framedRestrict hH _ finSuccEquiv_symm_comp_some 0)
    (leftFibrations_framedRestrict _ finSuccEquiv_symm_comp_some) isPullback_framedRestrict.flip
    (framedRestrict_comp_framedRestrict rfl) (framedRestrict_comp_framedRestrict rfl)
    (framedRestrict_comp_framedRestrict rfl)
    (isUniversallyLeftAdjointable_framedRestrict hH threePlaces threePlaces_comp_some 0)
    (leftFibrations_framedRestrict _ threePlaces_comp_some) hκ' Z hΦ hΨ

end SatakeTheory.OneLabel

end
