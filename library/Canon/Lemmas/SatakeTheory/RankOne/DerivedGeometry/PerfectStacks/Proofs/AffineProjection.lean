import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.DerivedGeometry.IndProper.PullbackConservative
import Canon.Lemmas.InfinityCat.Operators.ProjectionPointwise
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence

/-!
# The projection formula for affine left fibrations of prestacks

Let `q : Y ⟶ Z` be an affine left fibration of prestacks over a field of characteristic zero, as
the atlas of a quotient stack by an affine group.  Over the slice of `Z` under each dg point
pushforward commutes with pullback, and the slice being affine it satisfies the projection
formula there.  As pullbacks to the slices jointly detect isomorphisms, the projection formula
holds for `q`, although neither `Y` nor `Z` need be perfect: in homotopy categories `q_* q^*` is
tensoring with `q_* 𝟙` (Ben-Zvi, Francis and Nadler, Proposition 3.10 and Proposition 3.21).

## Main definitions and results

* `DerivedGeometry.Prestack.pullbackColourMap`: pullback on monoidal homotopy categories.
* `DerivedGeometry.Prestack.exists_affineProjection`: the adjunction and the projection formula.
* `DerivedGeometry.Prestack.exists_iso_tensorRight_of_affine`: `q_* q^* M = M ⊗ q_* 𝟙`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Y Z : Prestack k} (q : Y ⟶ Z)

/-- Pullback along `q` on monoidal homotopy categories. -/
noncomputable abbrev pullbackColourMap :=
  colourFunctor (isOperatorCategory_homotopyIndex (qcohMonoidal hq Z))
    (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y))
    (ofSymMon (C := qcohMonoidal hq Z) (D := qcohMonoidal hq Y) (isSymMonFunctor_pullback hq q))

/-- **The projection formula for an affine left fibration.** -/
theorem exists_affineProjection (hql : leftFibrations (Hom.points q))
    (ha : IsAffineMorphism (Hom.points q)) :
    ∃ (Γ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y)) ⥤
        Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Z)))
      (adj : pullbackColourMap hq q ⊣ Γ), ∀ B A, IsIso (adj.projectionMap B A) := by
  have hT := isEquivalence_toAnimated (k := k)
  have hqd := leftFibrations_dgPointsMap q hql
  have had := isAffineMorphism_dgPointsMap q hql hT ha
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  obtain ⟨G, adj, -, hP, -⟩ := exists_affinePushforward q hqd had
    (underlyingQCat (qcohMonoidal hq Z)).property (underlyingQCat (qcohMonoidal hq Y)).property
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq Z) (D := qcohMonoidal hq Y)
    (isSymMonFunctor_pullback hq q) adj
  refine ⟨_, CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq q), fun B A => ?_⟩
  let u := fun y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ => pointSlice.toBase Z y.1.1
  let a := fun y => strictPullback.fst (u y) q hql
  let v := fun y => strictPullback.snd (u y) q hql
  refine isIso_projectionMap_of_pointwise (Y := qcohMonoidal hq Z) (X₁ := qcohMonoidal hq Y)
    (isSymMonFunctor_pullback hq q)
    (C' := fun y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ => qcohMonoidal hq (pointSlice Z y.1.1))
    (D' := fun y => qcohMonoidal hq (strictPullback (u y) q hql))
    (p := fun y => pullback (u y)) (fun y => isSymMonFunctor_pullback hq (u y))
    (p' := fun y => pullback (v y)) (fun y => isSymMonFunctor_pullback hq (v y))
    (f' := fun y => pullback (a y)) (fun y => isSymMonFunctor_pullback hq (a y))
    adj (fun y => by
      rw [← pullback_comp, ← pullback_comp, strictPullback.condition])
    (fun d hd => isIso_of_forall_pullback hq u
      (fun y => ⟨y, _, pointSlice.dgPointsMap_identityDGPoint Z y⟩) d hd)
    (fun y => ?_) (CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq q)) B A
  have hul := pointSlice.leftFibrations_dgPointsMap Z y.1.1
  have hsq := strictPullback.isPullback_dgPointsMap (u y) q hql
  have := quasicategory_dgPoints Z
  have := quasicategory_dgPoints (pointSlice Z y.1.1)
  obtain ⟨G', adj', -, -, hG', -⟩ := exists_affinePushforward (a y)
    (strictPullback.leftFibrations_dgPointsMap_fst (u y) q hql)
    (had.of_isPullback hsq.flip hul)
    (underlyingQCat (qcohMonoidal hq (pointSlice Z y.1.1))).property
    (underlyingQCat (qcohMonoidal hq (strictPullback (u y) q hql))).property
  have hQ : underlyingPullback q ≫ underlyingPullback (v y) =
      underlyingPullback (u y) ≫ underlyingPullback (a y) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, strictPullback.condition]
  exact ⟨G', adj', Adjunction.isExchangeEquivalence_of_isStronglyFinal adj adj'
      (ObjectProperty.homMk (underlyingPullback (u y)))
      (ObjectProperty.homMk (underlyingPullback (v y))) hQ
      fun d => isStronglyFinal_mapSquare_counitObject hq.1 q rfl hq₁ hP adj hul hsq.flip hQ d,
    satisfiesProjectionFormula_underlyingPullback_of_affine hq
      (pointSlice.isEquivalence_underlyingEvaluation Z y hT hq.1) (a y) adj' hG'⟩

/-- **Pullback along an affine left fibration followed by pushforward is tensoring with the
pushforward of the unit.** -/
theorem exists_iso_tensorRight_of_affine (hql : leftFibrations (Hom.points q))
    (ha : IsAffineMorphism (Hom.points q)) :
    ∃ (Γ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y)) ⥤
        Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Z)))
      (_ : pullbackColourMap hq q ⊣ Γ),
      Nonempty (pullbackColourMap hq q ⋙ Γ ≅ MonoidalCategory.tensorRight (Γ.obj (𝟙_ _))) := by
  obtain ⟨Γ, adj, h⟩ := exists_affineProjection hq q hql ha
  exact ⟨Γ, adj, ⟨(NatIso.ofComponents
    (fun B => @asIso _ _ _ _ (adj.projectionMap B (𝟙_ _)) (h B _) ≪≫
      Γ.mapIso (ρ_ ((pullbackColourMap hq q).obj B)))
    fun f => by
      dsimp
      rw [reassoc_of% (adj.projectionMap_naturality_left f (𝟙_ _)), Category.assoc,
        ← Γ.map_comp, ← Γ.map_comp, rightUnitor_naturality]).symm⟩⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack
