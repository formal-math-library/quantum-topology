import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ClassifyingPairs
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.TrivialTwists
import Canon.Lemmas.SatakeTheory.Unique.Proofs.InverseTwist

/-!
# Twists by local systems of a trivial centre

Let the centre `Z` of `G` have only the trivial points.  Then `pt/G × pt/Z` is a classifying stack
of `G`, and on trivial torsors the action of `pt/Z` on `pt/G` is the projection.  So the action is
homotopic to the projection, and twists by local systems of `Z` are equivalent to the identity.

## Main results

* `MainEquivalence.areNaturallyEquivalentOver_action`: the action.
* `MainEquivalence.areNaturallyEquivalentOver_twist_of_points`: the twists.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsTheory
open SatakeTheory (groupPoints groupPoints_comp pairHom pairHom_fst)

noncomputable section

namespace MainEquivalence

variable {k H Hz : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing Hz]
  [HopfAlgebra k Hz] {i : H →ₐc[k] Hz} {hi : IsCentreInclusion i}
  (hz : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k Hz R), z = 1)
  {BG BZ : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {ηZ : classifyingPoints k Hz ⟶ BZ.obj}
  (hη : IsClassifyingStack k H η) (hηZ : IsClassifyingStack k Hz ηZ)
  {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
  (hm : IsCentralAction η ηZ hi m)

include hz hη hηZ hm

/-- A trivial centre acts as nothing, up to homotopy. -/
theorem areNaturallyEquivalentOver_action :
    AreNaturallyEquivalentOver BG.proj (pullback.fst BG.proj BZ.proj) m.left := by
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory BG.points := quasicategory_of_innerFibration BG.proj
  let π : Hz →ₐc[k] H := (Bialgebra.unitBialgHom k H).comp (Bialgebra.counitBialgHom k Hz)
  have hp := isClassifyingStack_lift (π₁ := .id k H) (π₂ := π) hη hηZ fun R =>
    ⟨fun p q h => congrArg Prod.fst h, fun p => ⟨p.1, Prod.ext rfl ((hz R _).trans (hz R _).symm)⟩⟩
  refine (hp.2.2 BG.obj hη.1 hη.2.1).areNaturallyEquivalentOver hη.1
    (f := Over.homMk (pullback.fst _ _) pullback.condition)
    (f' := Over.homMk m.left ((Over.w m).trans pullback.condition)) ?_
  let s : affineGroupFunctor k H ⟶ groupProd (affineGroupFunctor k H) (affineGroupFunctor k Hz) :=
    pairHom (𝟙 _)
      { app := fun R => GrpCat.ofHom (pointsPrecomp π R)
        naturality := fun _ _ _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl) }
  have hs : (baseProd.lift (classifyingPointsMap (.id k H) ≫ η)
      (classifyingPointsMap π ≫ ηZ)).left = (groupPoints s).left ≫ classifyingPair η ηZ := by
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [SatakeTheory.classifyingPair_fst]
      rfl
    · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [SatakeTheory.classifyingPair_snd]
      rfl
  have hs' : s ≫ centreMultiplication hi = 𝟙 _ :=
    NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun p : HopfAlgebra.Points k H R =>
      show p * restrictPoints k i R (pointsPrecomp π R p) = p by
        rw [hz R (pointsPrecomp π R p), map_one, mul_one]))
  have e : (groupPoints s).left ≫ (groupPoints productFst).left ≫ η.left =
      (groupPoints s).left ≫ (groupPoints (centreMultiplication hi)).left ≫ η.left := by
    rw [← Category.assoc, ← groupPoints_comp, ← Category.assoc, ← groupPoints_comp, hs',
      pairHom_fst]
  refine LanglandsSpectral.areNaturallyEquivalentOver_symm ?_
  change AreNaturallyEquivalentOver BG.proj ((baseProd.lift _ _).left ≫ m.left)
    ((baseProd.lift _ _).left ≫ pullback.fst BG.proj BZ.proj)
  rw [hs, Category.assoc, Category.assoc, SatakeTheory.classifyingPair_fst, e]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left (groupPoints s).left hm.2.2

/-- **Twists by local systems of a trivial centre** do nothing. -/
theorem areNaturallyEquivalentOver_twist_of_points {X : Over (Spec (CommRingCat.of k))}
    (τ : LanglandsStatement.schemeDeRham X ⟶ BZ) :
    AreNaturallyEquivalentOver (representationFamily.proj X BG) (𝟙 _)
      (representationFamily.twist X m τ) := by
  obtain ⟨K, hK₀, hK₁, hK, -⟩ := (CatTransfer.areNaturallyEquivalentOver_comp_left (pullback.lift
    (pullback.fst BG.proj (LanglandsStatement.schemeDeRham X).proj)
      (pullback.snd _ _ ≫ Prestack.Hom.points τ)
        (by rw [Category.assoc, Prestack.Hom.points_proj, pullback.condition]))
    (areNaturallyEquivalentOver_action hz hη hηZ hm)).exists_invertibleTransformation
  exact areNaturallyEquivalentOver_twist m τ K
    (hK.trans (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·)
      ((Category.assoc _ _ _).trans (pullback.lift_fst_assoc _ _ _ _))))
    (hK₀.trans (pullback.lift_fst _ _ _)) hK₁

end MainEquivalence

end
