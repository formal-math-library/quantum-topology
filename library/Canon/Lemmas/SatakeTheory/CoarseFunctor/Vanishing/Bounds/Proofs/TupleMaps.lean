import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartCover
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.DetectChart
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.LanglandsStatement.TuplesPower
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.CrystalDegrees

/-!
# No maps of negative degree between crystals on tuples of points

On a smooth scheme, and on the tuples of points of a smooth scheme, a connective crystal has no maps
to a crystal whose values at field points have no homology in degrees at least zero.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_crystals`: crystals on a scheme.
* `SatakeTheory.CoarseFunctor.subsingleton_hom_tuples`: crystals on tuples of points.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint LanglandsStatement
  LanglandsSpectral
open BeilinsonDrinfeld (power property_power_hom)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- The resolution of a Noetherian algebra is Noetherian in degree zero. -/
theorem isNoetherianRing_resolvedObj (A : CommAlgCat.{u} k) [IsNoetherianRing A] :
    IsNoetherianRing (resolvedObj k A).1.zeroHomology :=
  isNoetherianRing_of_ringEquiv A
    (RingEquiv.ofBijective (resolvedZeroProj A) (bijective_resolvedZeroProj A)).symm

/-- A bound at field points holds at the smooth charts. -/
theorem chartsVanish_of_fieldBound {X : Over (Spec (CommRingCat.of k))}
    {F : (QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌} {m : ℤ}
    (hF : fieldBound _ m (hoObj F)) {n : ℤ} (hn : m < n) : ChartsVanish F n := by
  intro c hc _
  have : IsNoetherianRing c.1.obj := Algebra.FiniteType.isNoetherianRing k _
  have := isNoetherianRing_resolvedObj c.1.obj
  exact forall_homologyVanishes_of_fieldBound (R := resolvedObj k c.1.obj) hF
    (fun q hq => subsingleton_homologyModule_resolvedObj c.1.obj hq)
    (algebra_dgPoint ((ofReductionPoint X).obj c)) hn

/-- Connective crystals on a smooth scheme have no maps to crystals in negative degrees, seen at
field points. -/
theorem subsingleton_hom_crystals (X : (smoothSeparatedFiniteType k).FullSubcategory)
    {M N : qcohHo.obj (op (schemePrestack X.obj).deRham)} (hM : connectiveHo _ M)
    (hN : fieldBound (schemePrestack X.obj).deRham (-1) N) : Subsingleton (M ⟶ N) := by
  obtain ⟨t, ht⟩ := exists_tStructure_crystals X
  exact subsingleton_of_forall_eq _ fun f => t.zero' f ((ht M.as.as).1.2 fun n hn c _ _ a =>
    hM _ a n hn) ((ht N.as.as).2.2 fun n hn => chartsVanish_of_fieldBound hN hn)

/-- **Connective crystals have no maps to crystals in negative degrees**, seen at field points. -/
theorem subsingleton_hom_tuples (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] (K : Type u) [Finite K]
    {M N : qcohHo.obj (op (tuplesDeRham X K))} (hM : connectiveHo _ M)
    (hN : fieldBound (tuplesDeRham X K) (-1) N) : Subsingleton (M ⟶ N) := by
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  let Y : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨power X K, property_power_hom @Smooth inferInstance K,
      property_power_hom @IsSeparated inferInstance K,
      property_power_hom @QuasiCompact inferInstance K⟩
  let f : tuplesDeRham X K ⟶ (schemePrestack Y.obj).deRham := tuplesToPower X K
  have : IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f) := isIso_points_tuplesToPower X K
  have : IsIso f := isIso_of_reflects_iso f (ObjectProperty.ι _ ⋙ Over.forget _)
  let E := sheafPullback (inv f)
  have hE : E ⋙ sheafPullback f = 𝟭 _ := by
    rw [← sheafPullback_comp, IsIso.hom_inv_id, sheafPullback_id]
  have : (E ⋙ sheafPullback f).Faithful := hE ▸ inferInstance
  have : E.Faithful := .of_comp E (sheafPullback f)
  have := subsingleton_hom_crystals Y (connectiveHo_pullback (inv f) hM)
    (fieldBound_sheafPullback (inv f) hN)
  exact (E.map_injective (X := M) (Y := N)).subsingleton

end SatakeTheory.CoarseFunctor

end
