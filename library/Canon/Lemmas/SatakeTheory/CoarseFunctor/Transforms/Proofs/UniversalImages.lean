import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothUnits
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush

/-!
# Direct images of crystals along smooth affine maps

Pullback of crystals along a smooth affine map of prestacks in groupoids has a right adjoint, which
commutes with base change and satisfies the projection formula.

## Main results

* `SatakeTheory.Transforms.HasUniversalPoints.isLeftAdjoint_pull`: direct images.
* `SatakeTheory.Transforms.HasUniversalPoints.nonempty_tensorRight_iso`: the projection formula.
* `SatakeTheory.Transforms.HasUniversalPoints.exists_baseChange`: base change.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open InfinityCat.Operators (isIso_projectionMap isLeftAdjoint_colourFunctor)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {E X P W : ClassicalPrestack k}
  {q : E.toBasedCategory ⥤ᵇ X.toBasedCategory}

namespace HasUniversalPoints

section Smooth

variable (hq : HasUniversalPoints (smoothMaps k) q)
include hq

omit [CharZero k] in
/-- The map of de Rham prestacks is a left fibration on dg points. -/
theorem leftFibrations_dgPointsMap_deRhamMap :
    SSet.leftFibrations (dgPointsMap (deRhamMap q)) :=
  leftFibrations_dgPointsMap _ (leftFibrations_points_deRhamMap q hq.leftFibrations)

/-- **Direct images** along smooth affine maps. -/
theorem isLeftAdjoint_pull : (Crystals.pull q).IsLeftAdjoint := by
  have := quasicategory_dgAlgebra k
  obtain ⟨-, G, adj, -⟩ := exists_pushforward_of_hasCompactUnits _
    hq.leftFibrations_dgPointsMap_deRhamMap hq.hasCompactUnits
  exact isLeftAdjoint_colourFunctor _ adj

variable {Γ : Crystals E ⥤ Crystals X} (adj : Crystals.pull q ⊣ Γ)
include adj

/-- **The projection formula.** -/
theorem nonempty_tensorRight_iso (M : Crystals E) :
    Nonempty (Crystals.pull q ⋙ tensorRight M ⋙ Γ ≅ tensorRight (Γ.obj M)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨-, G, a, -, h⟩ := exists_pushforward_of_hasCompactUnits _
    hq.leftFibrations_dgPointsMap_deRhamMap hq.hasCompactUnits
  have (K : Crystals X) : IsIso ((adj.projectionNatTrans M).app K) :=
    isIso_projectionMap _ a h adj K M
  have := NatIso.isIso_of_isIso_app (adj.projectionNatTrans M)
  exact ⟨(asIso (adj.projectionNatTrans M)).symm⟩

/-- **Base change**, with the units. -/
theorem exists_baseChange {t : W.toBasedCategory ⥤ᵇ E.toBasedCategory}
    {a : W.toBasedCategory ⥤ᵇ P.toBasedCategory} {s : P.toBasedCategory ⥤ᵇ X.toBasedCategory}
    (sq : IsCartesian t a q s) {Γ' : Crystals W ⥤ Crystals P} (adj' : Crystals.pull a ⊣ Γ') :
    ∃ (e : Γ ⋙ Crystals.pull s ≅ Crystals.pull t ⋙ Γ')
      (e' : Crystals.pull s ⋙ Crystals.pull a ≅ Crystals.pull q ⋙ Crystals.pull t),
      ∀ V, (Crystals.pull s).map (adj.unit.app V) ≫ e.hom.app ((Crystals.pull q).obj V) =
        adj'.unit.app ((Crystals.pull s).obj V) ≫ Γ'.map (e'.hom.app V) := by
  have := quasicategory_dgAlgebra k
  have hq' := hq.of_isCartesian sq
  obtain ⟨h, G, b, -⟩ := exists_pushforward_of_hasCompactUnits _
    hq.leftFibrations_dgPointsMap_deRhamMap hq.hasCompactUnits
  obtain ⟨-, G', b', -⟩ := exists_pushforward_of_hasCompactUnits _
    hq'.leftFibrations_dgPointsMap_deRhamMap hq'.hasCompactUnits
  have hw := sq.deRhamMap_comp
  obtain ⟨e', he⟩ := exists_colourSquare_isIso_exchangeMap (isCoCartesianFamily_moduleFamilyProj k)
    (leftFibrations_points_deRhamMap q hq.leftFibrations) h hw
    (isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap sq hw) hw) b b' adj adj'
  exact ⟨NatIso.ofComponents (fun N => @asIso _ _ _ _ _ (he N))
    fun f => adj.exchangeMap_naturality adj' e'.hom f, e',
      fun V => adj.map_unit_exchangeMap adj' e' V⟩

end Smooth

end HasUniversalPoints

end SatakeTheory.Transforms

end
