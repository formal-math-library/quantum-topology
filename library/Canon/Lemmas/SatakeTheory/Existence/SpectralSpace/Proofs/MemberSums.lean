import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.SheafSums
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Fibration
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.KeptPoints

/-!
# Sums of sheaves on the tuples with a bundle for each class of labels

The points over an operation of tuples with a bundle for each class of labels are those at the
output.  So the pushes to the outputs are equivalences, and sums of sheaves are kept in the members
of tuples.

## Main results

* `DerivedGeometry.Prestack.IsPointwiseEquivalence.isUniversallyLeftAdjointable`
* `SatakeTheory.keepsSums_spectralSheaves`
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X V : Prestack k}

/-- **Pointwise equivalences are universally left adjointable.** -/
theorem IsPointwiseEquivalence.isUniversallyLeftAdjointable {f : X ⟶ V}
    (hf : IsPointwiseEquivalence f) : IsUniversallyLeftAdjointable f := by
  have he : ∀ {U : Prestack k} (t : U ⟶ V),
      (sheafPullback (fibreProduct.toPathReplacement f t)).IsEquivalence := fun t => by
    have hi : fibreProduct.toPathReplacement (𝟙 V) t = 𝟙 _ := fibreProduct.hom_ext
      (by simp [fibreProduct.toPathReplacement_fst]) (by simp [fibreProduct.toPathReplacement_snd])
      (by simp [fibreProduct.toPathReplacement_path])
    have key : ∀ (q : X ⟶ V) (e : f ≫ 𝟙 V = q),
        (sheafPullback (fibreProduct.toPathReplacement q t)).IsEquivalence := by
      rintro _ rfl
      have e : fibreProduct.toPathReplacement (f ≫ 𝟙 V) t = fibreProduct.mapLeft f rfl := by
        rw [← fibreProduct.mapLeft_toPathReplacement, hi]
        exact Category.comp_id _
      rw [e]
      exact hf.isEquivalence_qcohHo_map_mapLeft (𝟙 V) t
    exact key f (Category.comp_id f)
  have hu : ∀ {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D] (G : D ⥤ C)
      [G.IsEquivalence] {M : C} {N : D} (η : M ⟶ G.obj N) [IsIso η], G.IsUniversalArrowTo η :=
    fun G _ _ _ η _ W => (asIso η).homFromEquiv.symm.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _)
  exact isUniversallyLeftAdjointable_iff_forall.2 fun A t M =>
    ⟨(sheafPullback (fibreProduct.toPathReplacement f t)).objPreimage M,
      ((sheafPullback (fibreProduct.toPathReplacement f t)).objObjPreimageIso M).inv,
      hu _ _, fun A' r t' h => hu _ _⟩

end DerivedGeometry.Prestack

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The pushes to the outputs are equivalences. -/
theorem hasAdjointablePush_spectralSpace {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z)
    (c : Fin Z.index.card) : HasAdjointablePush (leftFibrations_lift_spectralSpace X W)
      (toOutputPosition (π := FactorisationOperad.toFinPtd) f c) := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hf : KeepsLabelsAt (toOutputPosition (π := FactorisationOperad.toFinPtd) f c).post
      (toOutputPosition (π := FactorisationOperad.toFinPtd) f c).map_root := keepsLabelsAt_id Z _
  obtain ⟨h, ⟨L, hω, ha, h₀, h₁⟩, he⟩ :=
    exists_spectralTransport hf W (leftFibrations_lift_spectralSpace X W)
  exact ⟨h, L, hω, ha, h₀, h₁, he.isUniversallyLeftAdjointable⟩

/-- **The sheaves over a tuple of colours** are families of sheaves over the single colours. -/
theorem hasSheafTuples_spectralSheaves :
    HasSheafTuples (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) where
  leftFibrations := leftFibrations_lift_spectralSpace X W
  liftsAlongParts S b := liftsAlongParts_spectralPoints X W (keepsColours_positionMap S b)
  isCoCartesianFibration := isCoCartesianFibration_spectralSheaves X W

variable {X W} {Λ : Type w} [Small.{u} Λ]

/-- **Sums of sheaves are kept in the members of tuples.** -/
theorem keepsSums_spectralSheaves
    {E : Λ → ((truncation 2).obj (sheafFamily (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))).HomotopyCategory} {K : _} {κ : ∀ l, E l ⟶ K}
    (hκ : ∀ l, (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))).IsHomLift (𝟙 (steps 1)) (κ l))
    (hK : IsFiberSum (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))) (steps 1) κ) :
    KeepsSums (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))) κ :=
  (hasSheafTuples_spectralSheaves X W).keepsSums (hasAdjointablePush_spectralSpace X W) hκ hK

end SatakeTheory

end
