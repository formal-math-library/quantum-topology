import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartCover
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.LanglandsStatement.TuplesPower
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.CrystalDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.ValueHomology

/-!
# The t-structure of crystals on tuples of points

The connective sheaves on the tuples of points `X^K_dR` of a smooth scheme are the connective part
of a t-structure.  Its other half is cut out by homological functors to abelian groups that preserve
countable coproducts: the homology of the values at the smooth charts of `X^K` in degrees at least
zero.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tStructure_tuples`: the statement.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint LanglandsStatement
  LanglandsSpectral Triangulated
open BeilinsonDrinfeld (power property_power_hom)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsSeparated X.hom] [QuasiCompact X.hom] (K : Type u) [Finite K]

/-- **The t-structure of crystals on tuples of points.** -/
theorem exists_tStructure_tuples :
    ∃ (t : TStructure (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X K))))
      (J : Type (u + 1))
      (h : J → StableHomotopy (isStableCategory_qcoh (tuplesDeRham X K)) ⥤ AddCommGrpCat.{u + 1}),
      (∀ N, t.le 0 N ↔ connectiveHo _ N) ∧ (∀ N, t.ge 1 N ↔ ∀ j, IsZero ((h j).obj N)) ∧
        ∀ j, (h j).IsHomological ∧ PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (h j) := by
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  have : Smooth (power X K).hom := property_power_hom @Smooth inferInstance K
  have : IsSeparated (power X K).hom := property_power_hom @IsSeparated inferInstance K
  have : QuasiCompact (power X K).hom := property_power_hom @QuasiCompact inferInstance K
  let Y : (smoothSeparatedFiniteType k).FullSubcategory := ⟨power X K, ‹_›, ‹_›, ‹_›⟩
  let f : tuplesDeRham X K ⟶ (schemePrestack Y.obj).deRham := tuplesToPower X K
  have : IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f) := isIso_points_tuplesToPower X K
  have : IsIso f := isIso_of_reflects_iso f (ObjectProperty.ι _ ⋙ Over.forget _)
  obtain ⟨t₀, ht₀⟩ := exists_tStructure_crystals Y
  let E : StableHomotopy (isStableCategory_qcoh (schemePrestack Y.obj).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (tuplesDeRham X K)) :=
    StableHomotopy.map _ _ (underlyingPullback f)
  have hE (N : qcohHo.obj (op (tuplesDeRham X K))) : E.obj ((sheafPullback (inv f)).obj N) = N :=
    (congrArg (fun F : _ ⥤ _ => F.obj N) (sheafPullback_comp f (inv f))).symm.trans (by
      rw [IsIso.hom_inv_id, sheafPullback_id]
      rfl)
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have : E.IsEquivalence := (isPointwiseEquivalence_tuplesToPower X K).isEquivalence_qcohHo_map
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh (schemePrestack Y.obj).deRham)
    (hD := isStableCategory_qcoh (tuplesDeRham X K))
    (preservesSmallColimits_underlyingPullback_field f)
  obtain ⟨t, ht⟩ := exists_tStructure_of_equivalence t₀ E fun M n => ⟨(E.commShiftIso n).app M⟩
  let I := {c : ReductionPoint Y.obj // Algebra.Smooth k c.1.obj ∧ IsOpenImmersion c.2.left} × ℕ
  choose h h₁ h₂ h₃ using fun i : I => exists_valueHomology
    ((dgPointsMap (inv f)).app _ (dgPoint ((ofReductionPoint Y.obj).obj i.1.1))) (i.2 : ℤ)
  refine ⟨t, I, h, fun N => ?_, fun N => ?_, fun i => ⟨h₁ i, h₂ i⟩⟩
  · rw [← hE N]
    refine (ht _ 0).1.trans ((ht₀ _).1.trans ⟨fun h => ?_, fun h n hn c _ _ a => ?_⟩)
    · exact connectiveHo_pullback f (isConnectiveSheaf_of_chartsVanish Y h)
    · rw [hE N] at h
      exact connectiveHo_pullback (inv f) h _ a n hn
  · conv_lhs => rw [← hE N]
    refine (ht _ 1).2.trans ((ht₀ _).2.trans ⟨fun h i => ?_, fun h n hn c hs hc => ?_⟩)
    · have h' := h i.2 (Int.natCast_nonneg _) i.1.1 i.1.2.1 i.1.2.2
      exact (h₃ i N.as.as).2 ((congrArg (fun T : SemifreeTuple k => ∀ a,
        (T.obj a).toDGModule.HomologyVanishes i.2) (valueTuple_pullback (inv f) N.as.as _)).mp h')
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes m)
        (valueTuple_pullback (inv f) N.as.as _)).mpr ((h₃ ⟨⟨c, hs, hc⟩, m⟩ N.as.as).1 (h _))

end SatakeTheory.CoarseFunctor

end
