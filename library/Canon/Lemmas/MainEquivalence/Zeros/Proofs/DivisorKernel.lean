import Canon.Lemmas.MainEquivalence.Kernels.Proofs.RelativeTransforms
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorClasses
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.GroupTensor
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusEquivalence

/-!
# The Poincaré kernel at the lines of divisors

The kernel of geometric class field theory is a sheaf `K` on the product of the stack of local
systems of rank one on a curve with the de Rham prestack of its `𝔾ₘ`-torsors. It is invertible, its
value at the line of a divisor is the product of the values at the points of the universal local
system, and over every base it has an invertible transform.

## Main results

* `SatakeTheory.MainEquivalence.exists_divisorKernel`: there is such a kernel.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial Opposite SSet ClassicalLanglands
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.BunPicard
open LanglandsSpectral LanglandsStatement SatakeTheory.Tori MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] {Z : Prestack k}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- **The Poincaré kernel at the lines of divisors**: there is an invertible sheaf `K` on the
product of the local systems with the de Rham prestack of the `𝔾ₘ`-torsors, whose value at the line
of the points `x i` is the product of the values at the `x i` of the universal local system, and
which has invertible transforms over every base. -/
theorem exists_divisorKernel (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L) :
    ∃ K : sheafColours (prod (localSystems X Z) (bunStack X (lineUnits k)).deRham),
      IsUnit (toSkeleton K) ∧ (∀ (κ : Type u) [Fintype κ],
        pullbackClass (prod.map (𝟙 _) (divisorOfTuple X κ)) (toSkeleton K) =
          valuesClass (universalMap X Z) fun _ => sheafClass L) ∧
      ∀ {T V : Prestack k} (q : V ⟶ T) (r : V ⟶ (bunStack X (lineUnits k)).deRham)
        [IsIso (prod.lift q r)] {K₁ : sheafColours (prod (localSystems X Z) V)},
        toSkeleton K₁ = pullbackClass (prod.map (𝟙 _) r) (toSkeleton K) →
          ∃ Φ : sheafColours (prod (localSystems X Z) T) ⥤ sheafColours V,
            Φ.IsEquivalence ∧
              HasTransform (prod.map (𝟙 _) q) (prod.snd (localSystems X Z) V) K₁ Φ := by
  have := quasicategory_dgAlgebra k
  let hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨m, hm, hm'⟩ := exists_isGroupTensorMap X
  obtain ⟨hW, P, hP, h⟩ := exists_isTransformKernel hq hζ hL (hasPointValues_divisorMap X) hm
  obtain ⟨-, w, -⟩ := exists_trivialLocalSystem X ζ
  let u := ClassicalPrestack.deRhamMap (bunLineMap X)
  have hu : InfinityCat.IsEquivalence (underlyingPullback u) := by
    have := innerFibration_moduleFamilyProj k
    have := quasicategory_moduleFamily k
    have := bunLineMap_full X
    have := bunLineMap_faithful X
    exact ClassicalPrestack.isEquivalence_pullback_deRhamMap (bunLineMap X)
      fun R _ => isEquivalence_fibre_of_fullyFaithful _ (reachesPoints_bunLineMap X) R
  let P' := (underlyingPullback (prod.map (𝟙 (localSystems X Z)) u)).app (op ⦋0⦌) P
  have hP' : sheafClass P' = pullbackClass (prod.map (𝟙 _) u) (sheafClass P) :=
    (pullbackClass_sheafClass _ P).symm
  have h' : IsTransformKernel hq P' :=
    h.pullback hq hW hW (isEquivalence_underlyingPullback_of_isIso hq (𝟙 _)) hu hP.1 hP'
  refine ⟨(toSheafColours _).obj (hoObj P'), (hP.1.pullback _).isUnit_toSkeleton
    (isSymmetricMonoidal_qcoh _), fun κ _ => ?_, fun q r _ _ hK₁ =>
      exists_relativeTransform hq hW w (hP.1.pullback _) h' q r hK₁⟩
  refine (congrArg (pullbackClass _) hP').trans ((pullbackClass_pullbackClass _ _ _).trans
    (Eq.trans ?_ (pullbackClass_divisorOfTuple hP hm' κ)))
  rw [prod.map_map, Category.id_comp]

end SatakeTheory.MainEquivalence

end
