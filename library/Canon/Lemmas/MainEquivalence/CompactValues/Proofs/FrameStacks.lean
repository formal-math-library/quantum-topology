import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinearlyReductive
import Canon.Lemmas.MainEquivalence.CompactValues.FrameSystems
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ProductEquivalences

/-!
# Points of a classifying stack with a frame

Let `G' ⟶ G` be a homomorphism of groups.  The points of the classifying stack of `G'` with a path
from their image in that of `G` are a classifying stack of `G'` again.  The end of the path makes
them affine over the classifying stack of `G`, if `G'` is a reductive subgroup.

## Main results

* `SatakeTheory.MainEquivalence.isClassifyingStack_constantFrame`: the classifying stack.
* `SatakeTheory.MainEquivalence.isAffineMorphism_frames`: it is affine.
-/

noncomputable section

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack HopfAlgebra

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] {BM BL : Prestack k} {v : BM ⟶ BL} {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {φ : H →ₐc[k] H'}
  {ηL : classifyingPoints k H ⟶ BL.obj} {ηM : classifyingPoints k H' ⟶ BM.obj}

/-- **Points with a path from their image** are a classifying stack. -/
theorem isClassifyingStack_constantFrame (hηL : IsClassifyingStack k H ηL)
    (hηM : IsClassifyingStack k H' ηM) : IsClassifyingStack k H' (ηM ≫ (constantFrame v).hom) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations BM.property
  have := quasicategory_of_leftFibrations (fibreProduct v (𝟙 BL)).property
  have h := (isPointwiseEquivalence_id BL).rlp_monomorphisms_fst v
  refine ⟨(fibreProduct v (𝟙 BL)).property,
    isDerivedStack_fibreProduct _ _ hηM.2.1 hηL.2.1 hηL.2.1, fun W hW hPW => ?_⟩
  refine IsLocalAlong.of_comp_right (isLocalAlong_of_isEquivalence (fibreProduct.fst v (𝟙 BL)).hom
    (isEquivalence_of_trivialFibration _ fun n => h _
      (MorphismProperty.monomorphisms.infer_property _)) hW) ?_
  rw [show (ηM ≫ (constantFrame v).hom) ≫ (fibreProduct.fst v (𝟙 BL)).hom = ηM from
    (Category.assoc _ _ _).trans ((congrArg (fun f => ηM ≫ f.hom)
      (fibreProduct.lift_fst _ _ _)).trans (Category.comp_id ηM))]
  exact hηM.2.2 W hW hPW

/-- The end of the path is induced by the homomorphism. -/
theorem isInducedClassifyingMap_constantFrame (hv : IsInducedClassifyingMap φ ηM ηL v) :
    IsInducedClassifyingMap φ (ηM ≫ (constantFrame v).hom) ηL (fibreProduct.snd v (𝟙 BL)) := by
  have e : (ηM ≫ (constantFrame v).hom).left ≫ (fibreProduct.snd v (𝟙 BL)).hom.left =
      ηM.left ≫ v.hom.left :=
    (Category.assoc _ _ _).trans (congrArg (fun f => ηM.left ≫ f.hom.left) (constantFrame_snd v))
  unfold IsInducedClassifyingMap
  rwa [e]

/-- **Points with a path from their image are affine** over the classifying stack of the group. -/
theorem isAffineMorphism_frames [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H')] (hH' : HopfAlgebra.IsReductive k H')
    (hφ : Function.Surjective φ) (hηL : IsClassifyingStack k H ηL)
    (hηM : IsClassifyingStack k H' ηM) (hv : IsInducedClassifyingMap φ ηM ηL v) :
    IsAffineMorphism (Hom.points (fibreProduct.snd v (𝟙 BL))) := by
  have : Algebra.Smooth k H' := hH'.1
  obtain ⟨μ, hμ⟩ := hH'.exists_isNormalizedIntegral
  exact _root_.MainEquivalence.isAffineMorphism_of_isNormalizedIntegral hηL
    (isClassifyingStack_constantFrame hηL hηM) hφ hμ (isInducedClassifyingMap_constantFrame hv)

end SatakeTheory.MainEquivalence
