import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.StratumPush
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Generation

/-!
# Tuples of distinct points with fewer labels

Labels of tuples of distinct points can be left out.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions

* `MainEquivalence.distinctSpreadForget`: the map of the prestacks of maps near the points.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor AlgebraicGeometry

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {V : Prestack k} {κ μ : Type u} {i : μ → κ} (hi : Function.Injective i)

/-- The diagonal of a map of labels keeps the tuple. -/
theorem spreadDiagonal_proj (φ : μ → κ) : spreadDiagonal X W φ ≫ spreadProj X W μ =
    spreadProj X W κ ≫ tuplesDiagonal X φ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (InfinityCat.mappingFibration.pushBase
    (isDiscreteLeftFibration_tuplesDiagonal X φ) (incidenceRestrict X φ) (targetRestrict X W φ))))

/-- Labels of tuples of distinct points are left out. -/
def distinctSpreadForget : distinctSpread X W κ ⟶ distinctSpread X W μ :=
  subprestack.map (subprestack.preimage_closed distinctPoints_closed (spreadProj X W μ))
    (spreadDiagonal X W i) (subprestack.preimage_closed distinctPoints_closed (spreadProj X W κ))
    fun x hx => by
      have h := congrArg (fun g : spreadPrestack X W κ ⟶ tuplesDeRham X μ =>
        (Hom.points g).app (op (SimplexCategory.mk 0)) x) (spreadDiagonal_proj X W i)
      exact Eq.mpr (congrArg (· ∈ distinctPoints X μ) h) (tuplesDiagonal_mem_distinctPoints X hi hx)

theorem distinctSpreadForget_inclusion :
    distinctSpreadForget X W hi ≫ distinctSpreadInclusion X W μ =
      distinctSpreadInclusion X W κ ≫ spreadDiagonal X W i :=
  subprestack.map_ι _ _ _ _

/-- Leaving out labels commutes with maps of targets. -/
theorem distinctSpreadForget_map (g : W ⟶ V) :
    distinctSpreadForget X W hi ≫ distinctSpreadMap X g μ =
      distinctSpreadMap X g κ ≫ distinctSpreadForget X V hi := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((cancel_mono
    (InfinityCat.fullSubcomplex (spreadPrestack X V μ).points _).ι).1 ?_))
  refine congrArg Hom.points (?_ : (distinctSpreadForget X W hi ≫ distinctSpreadMap X g μ) ≫
    distinctSpreadInclusion X V μ = (distinctSpreadMap X g κ ≫ distinctSpreadForget X V hi) ≫
      distinctSpreadInclusion X V μ)
  rw [Category.assoc, distinctSpreadMap_inclusion, ← Category.assoc, distinctSpreadForget_inclusion,
    Category.assoc, Category.assoc, distinctSpreadForget_inclusion, spreadDiagonal_spreadMap,
    ← Category.assoc, ← Category.assoc, distinctSpreadMap_inclusion]

end MainEquivalence
