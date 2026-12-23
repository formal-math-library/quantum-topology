import Canon.DerivedGeometry.IntegralTransforms
import Canon.Lemmas.FurtherTheory.IntegralTransform.Pushforward
import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Models.FurtherTheory.SimplicialModules.SheavesTensor

/-!
# Pushforward of sheaves and integral transforms on perfect stacks

On a perfect stack the sheaves are compactly generated and the compact ones are the dualisable ones.
Between such prestacks pullback of sheaves has a right adjoint, and as pullback keeps dualisable
sheaves dualisable, this pushforward preserves small colimits.  So the kernels on a correspondence
between them, such as a fibre product, have an integral transform.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition
3.10 and Section 4.1.

## Main results

* `FurtherTheory.SimplicialModules.exists_isPushforward`.
* `FurtherTheory.SimplicialModules.exists_isIntegralTransform`.
* `FurtherTheory.SimplicialModules.exists_isKernelTransform`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple IntegralKernel
open scoped Cardinal

namespace FurtherTheory.SimplicialModules

variable {k : Type u} [CommRing k] {W W' : Prestack k}

/-- Sheaves on a prestack are monoidal. -/
theorem isDeltaMonoidal_qc (W : Prestack k) : IsDeltaMonoidal 1 (associativeMonoidal (qcProj W)) :=
  have := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) W
  isDeltaMonoidal_associativeMonoidal (qcProj W)

/-- Sheaves on a prestack form an infinity-category. -/
theorem quasicategory_qc (W : Prestack k) :
    Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}) := by
  have := (isDeltaMonoidal_qc W).isCoCartesianFibration.1
  exact quasicategory_fibre _ _

/-- Pullback of sheaves preserves small colimits. -/
theorem preservesSmallColimits_kernelPullback (d : W ⟶ W') :
    SSet.PreservesSmallColimits.{u} (kernelPullback d) :=
  preservesSmallColimits_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
    hasColimitsOfShape_modulesOver (fun L _ _ _ φ => exists_baseChange_preservesColimits L φ) d

/-- The two infinity-categories of sheaves are equivalent. -/
theorem isEquivalence_associativeUnderlying_qc (W : Prestack k) :
    InfinityCat.IsEquivalence (associativeUnderlying (qcProj W)) := by
  have := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) W
  have := quasicategory_qc W
  have := (isStableCategory_qc W).quasicategory
  have := isIso_associativeUnderlying (qcProj W)
  exact isEquivalence_of_isIso _

/-- Pullback of kernels is pullback of sheaves. -/
theorem kernelPullback_associativeUnderlying (d : W ⟶ W') :
    kernelPullback d ≫ associativeUnderlying (qcProj W) = associativeUnderlying (qcProj W') ≫
      InfinityCat.underlyingMap (qcPullback d) (qcPullback_proj d) := by
  refine (cancel_mono (underlying (qcProj W)).ι).1 ?_
  simp only [kernelPullback, associativeUnderlying, fibreMap, InfinityCat.underlyingMap,
    Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  rw [qcMonoidalPullback, Limits.pullback.lift_fst]

/-- **Pushforward.**  If on both prestacks the sheaves are compactly generated and the compact ones
are the dualisable ones, then there is a pushforward, and it preserves small colimits. -/
theorem exists_isPushforward
    (hW : InfinityCat.IsCompactlyGenerated.{u} (QC W : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj W) x)
    (hW' : InfinityCat.IsCompactlyGenerated.{u} (QC W' : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj W') x) (d : W ⟶ W') :
    ∃ G, IsPushforward d G ∧ SSet.PreservesSmallColimits.{u} G := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := hW.1.1
  have := hW'.1.1
  have := quasicategory_qc W
  have := quasicategory_qc W'
  let X : PresentableObj.{u, u + 1} := ⟨_, hW'.1.1, hW'.1.isPresentable⟩
  let Y : PresentableObj.{u, u + 1} := ⟨_, hW.1.1, hW.1.isPresentable⟩
  obtain ⟨G, ⟨adj⟩⟩ := (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction
    (X := X) (Y := Y) (InfinityCat.underlyingMap (qcPullback d) (qcPullback_proj d))).1
      (preservesSmallColimits_qcPullback hq hasColimitsOfShape_modulesOver
        (fun L _ _ _ φ => exists_baseChange_preservesColimits L φ) d)
  obtain ⟨S, -, hS, hSdet⟩ := hW'.1.exists_detectsInvertible
  obtain ⟨T, _, hT, hTdet⟩ := hW.1.exists_detectsInvertible
  have hG := adj.preservesSmallColimits_of_detectsInvertible (isStableCategory_qc W')
    (isStableCategory_qc W) hW'.1.2.1 hW.1.2.1 hW'.1.2.2.1 hW.1.2.2.1 hS
    (fun s hs => (hW.2 _).2 (Operators.isDualisable_map
      (C := ⟨_, qcProj W', isSymmetricMonoidal_qcProj hq W'⟩)
      (D := ⟨_, qcProj W, isSymmetricMonoidal_qcProj hq W⟩) (isSymMonFunctor_qcPullback hq d)
      ((hW'.2 s).1 (hS s hs)))) hSdet T hT hTdet
  obtain ⟨R, hR, hR'⟩ := exists_rightAdjoint_square
    (ObjectProperty.homMk (kernelPullback d) : (⟨_, quasicategory_qc W'⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨_, quasicategory_qc W⟩) adj
    (ΦC := ObjectProperty.homMk (associativeUnderlying (qcProj W')))
    (ΦD := ObjectProperty.homMk (associativeUnderlying (qcProj W)))
    (isEquivalence_associativeUnderlying_qc W') (isEquivalence_associativeUnderlying_qc W)
    (kernelPullback_associativeUnderlying d ▸ areNaturallyEquivalent_refl _)
  exact ⟨R.hom, ⟨_, _, hR⟩,
    ModuleAlong.preservesSmallColimits_of_comp (isEquivalence_associativeUnderlying_qc W')
      ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent.{u} hR').2
        (PresentableObj.preservesSmallColimits_comp
          (isEquivalence_associativeUnderlying_qc W).preservesSmallColimits hG))⟩

variable {X U V : Prestack k} {f : X ⟶ V} {g : U ⟶ V}

/-- **Correspondences.**  A correspondence `X ⟵ W ⟶ U` over `V` has an integral transform if on
`V`, `U` and `W` the sheaves are compactly generated and the compact ones are the dualisable
ones. -/
theorem exists_isIntegralTransform
    (hV : InfinityCat.IsCompactlyGenerated.{u} (QC V : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj V) x)
    (hU : InfinityCat.IsCompactlyGenerated.{u} (QC U : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj U) x)
    (hW : InfinityCat.IsCompactlyGenerated.{u} (QC W : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj W) x)
    {p : W ⟶ X} {q : W ⟶ U} (h : p ≫ f = q ≫ g) :
    ∃ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj V)) (associativeMonoidal (qcProj X))
      (qcMonoidalPullback f) (qcMonoidalPullback g) (qcMonoidalPullback p) (qcMonoidalPullback q)
      (qcMonoidalPullback_proj q) Φ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨G, ⟨_, _, ⟨adj⟩⟩, hG⟩ := exists_isPushforward hW hU q
  have key : ∀ (Y : Prestack k) (y : Y ⟶ V), InfinityCat.IsCompactlyGenerated.{u}
      (QC Y : SSet.{u + 1}) → ∀ m, m = qcMonoidalPullback y →
        IsPresentablyLeftTensored.{u} (associativeMonoidal (qcProj V))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj Y)) m) := by
    rintro Y y hY _ rfl
    have := hY.1
    have := quasicategory_qc Y
    exact IntegralTransform.isPresentablyLeftTensored_module (isDeltaMonoidal_qc V)
      (isDeltaMonoidal_qc Y) (isMonoidalFunctor_qcMonoidalPullback hq y)
      ((isEquivalence_associativeUnderlying_qc Y).isPresentable_iff.2 hY.isPresentable)
      (preservesSmallColimits_kernelPullback y)
      fun T hT => preservesColimitsInEachVariable_associativeMonoidal_qc _ hT
  exact IntegralTransform.exists_isIntegralTransform_of_adjunction
    (A := ⟨_, qcProj V, isSymmetricMonoidal_qcProj hq V⟩) hV.1 (fun x => (hV.2 x).1)
    (isDeltaMonoidal_qc X) (isDeltaMonoidal_qc U) (isDeltaMonoidal_qc W)
    (isMonoidalFunctor_qcMonoidalPullback hq f) (isMonoidalFunctor_qcMonoidalPullback hq g)
    (isMonoidalFunctor_qcMonoidalPullback hq p) (isMonoidalFunctor_qcMonoidalPullback hq q)
    (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, h])
    (key _ _ hU.1 _ rfl) (key _ _ hW.1 _ (qcMonoidalPullback_comp _ _).symm) adj hG
    fun P hP K => PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_kernelPullback _)
        ((preservesColimitsInEachVariable_associativeMonoidal_qc _ hP).1 K)

variable (f g)

/-- **Existence of integral transforms.**  It suffices that on the base, the second factor and the
fibre product the sheaves are compactly generated and the compact ones are the dualisable ones. -/
theorem exists_isKernelTransform
    (hV : InfinityCat.IsCompactlyGenerated.{u} (QC V : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj V) x)
    (hU : InfinityCat.IsCompactlyGenerated.{u} (QC (pathReplacement g) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj (pathReplacement g)) x)
    (hW : InfinityCat.IsCompactlyGenerated.{u} (QC (fibreProduct f g) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj (fibreProduct f g)) x) :
    ∃ Φ, IsKernelTransform f g Φ :=
  exists_isIntegralTransform hV hU hW (fibreProduct.toPathReplacement_proj f g).symm

end FurtherTheory.SimplicialModules
