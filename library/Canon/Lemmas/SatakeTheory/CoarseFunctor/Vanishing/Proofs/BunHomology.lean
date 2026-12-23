import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Exists
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bun
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.HalfTwistedCompact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Representation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartHomology

/-!
# Half-twisted crystals on the stack of bundles have noetherian homology

The gerbe of square roots of a line on the stack of bundles of a reductive group has smooth charts
with coordinates that reach all its points, and the coproducts of two charts are smooth over them.
So the cohomology on the charts of a compact half-twisted crystal consists of finite modules over
the operators.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.exists_coordinateAtlas`: the charts.
* `SatakeTheory.CoarseFunctor.Vanishing.hasNoetherianHomology_halfTwisted`
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG
open LanglandsSpectral (FrameScheme exists_frameScheme)
open SatakeTheory.CoarseFunctor.Presentation SatakeTheory.CoarseFunctor.Joint

noncomputable section

namespace SatakeTheory.CoarseFunctor.Vanishing

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))

include hG

/-- **Charts with coordinates** on the gerbe of square roots that reach every point. -/
theorem exists_coordinateAtlas :
    ∃ (Λ : Type (u + 1)) (t : Λ → (squareRootGerbe L).obj),
      (∀ l, (squareRootGerbe L).HasInfinitesimalLifting (t l) ∧
        Algebra.Smooth k ((squareRootGerbe L).p.obj (t l)) ∧
        ∃ n, Nonempty (CoordinateSystem k ((squareRootGerbe L).p.obj (t l)) (Fin n))) ∧
      ∀ x, (squareRootGerbe L).IsLocallyReached RingHom.Smooth t x := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨X₂⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let C := X₂.toTwoChartCurve
  obtain ⟨⟨n, c, σ, hc, hσ, hdet, htop⟩, -, ⟨μ, hμ⟩, _⟩ := hG.exists_representation
  choose a ha using fun l : ULift.{u + 1} ℕ ↦ exists_isFrameLength C hc hdet hμ htop l.down
  have Q (l : ULift.{u + 1} ℕ) : FrameScheme C c l.down (a l) :=
    (exists_frameScheme hσ hc hμ htop l.down (a l)).some
  choose p P v y δ hp hlift hsm using fun l ↦ exists_isGerbeChart L hc hμ (Q l)
  obtain ⟨Λ, t, ht, hΛ⟩ := exists_coordinateCharts (X := squareRootGerbe L) p hsm
  refine ⟨Λ, t, fun l => ?_, fun x => ht x (isLocallyReached_of_isGerbeChart hc
    (fun M ↦ ⟨⟨M.toNat⟩, M.self_le_toNat⟩) ha hp x)⟩
  obtain ⟨ct, l', f, g, e, hf⟩ := hΛ l
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (p l')) := hsm _
  have : Algebra.Smooth k (Localization.Away g) :=
    .comp k ((squareRootGerbe L).p.obj (p l')) _
  exact ⟨(hlift _).away f g e hf, .of_equiv (CommAlgCat.algEquivOfIso e), ct⟩

/-- **Half-twisted crystals on the stack of bundles have noetherian homology.** -/
theorem hasNoetherianHomology_halfTwisted :
    HasNoetherianHomology.{u + 1, u + 1, u} (StableHomotopy (isStableCategory_halfTwisted L)) := by
  obtain ⟨Λ, t, h, ht⟩ := exists_coordinateAtlas hG L
  have (l : Λ) := (h l).2.1
  refine hasNoetherianHomology_of_charts _ (isCocomplete_halfTwisted L)
    (preservesSmallColimits_halfTwisted_ι L) (fun x hx => ?_)
    (fun x => isCardinalCompact_of_halfTwisted) t (fun l => (h l).2.2) (fun i j => ?_)
    fun x _ p => ?_
  · have hA := isStableCategory_halfTwisted L
    have hB := Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham
    have := hA.quasicategory
    have := hB.quasicategory
    let E := (SSet.hoFunctor.map (halfTwisted L).ι).toFunctor
    obtain ⟨_, _⟩ : E.Full ∧ E.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
    exact (FurtherTheory.isZeroVertex_iff_isZero hA).2 (Limits.IsZero.of_full_of_faithful_of_isZero
      E _ ((FurtherTheory.isZeroVertex_iff_isZero hB).1 hx))
  · obtain ⟨c, n, m, hu, hn, -⟩ := exists_smooth_coproduct_squareRootGerbe_bunStack L (h j).1 (t i)
    exact ⟨c, m, n, hn, fun f g => by simpa only [and_comm] using hu g f⟩
  · obtain ⟨b, m, hm, hp, l, hl⟩ := ht x p
    exact ⟨l, b, m, hl, hm, hp⟩

end SatakeTheory.CoarseFunctor.Vanishing

end
