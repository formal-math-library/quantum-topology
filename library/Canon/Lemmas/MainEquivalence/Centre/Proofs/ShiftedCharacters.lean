import Canon.Lemmas.MainEquivalence.Centre.Proofs.CrystalShift
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearShifts

/-!
# Shifts of half-twisted crystals on which a central point acts by a scalar

## Main results

* `SatakeTheory.MainEquivalence.centralAction_app_shift`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry ClassicalLanglands
  LanglandsStatement InfinityCat AlgebraicGeometry.SchemeTorsor
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X F G : Over (Spec (CommRingCat.of k))}
  [GrpObj F] [GrpObj G] {j : F ⟶ G} [IsMonHom j] (hj : IsCentralPoint j)
  {L : StackLine (bunStack X G)} (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L)

/-- If a central point acts on a half-twisted crystal by a scalar, it acts on the shifts by this
scalar. -/
theorem centralAction_app_shift {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F}
    {N : StableHomotopy (isStableCategory_halfTwisted L)} {c : k}
    (hN : (centralAction hj hL z).app N = c • 𝟙 N) (i : ℤ) :
    (centralAction hj hL z).app (N⟦i⟧) = c • 𝟙 (N⟦i⟧) := by
  let J := ofHalfTwisted L
  let e := (J.commShiftIso i).app N
  let β : lineStabiliser L := ⟨bunCentre hj z, hL z⟩
  have h : (crystalAction _ (rootCentre L β)).app (J.obj N) = c • 𝟙 _ := by
    refine (map_crystalCentre_app β N).symm.trans ((congrArg J.map hN).trans ?_)
    rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
  refine J.map_injective ((map_crystalCentre_app β (N⟦i⟧)).trans ((cancel_mono e.hom).1 ?_))
  refine ((crystalAction _ (rootCentre L β)).naturality e.hom).symm.trans ?_
  refine (congrArg (e.hom ≫ ·) ((crystalAction_app_shift _ _ i).trans
    (congrArg (fun f => f⟦i⟧' ) h))).trans ?_
  rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_smul,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp]
  exact congrArg (c • ·) (Category.comp_id e.hom)

end SatakeTheory.MainEquivalence
