/-
The top generator of the wound family and the cores of a winding frame.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LensTop
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.CoreDifferential

/-!
# The top generator of the wound family and the cores

The longitude of a winding frame is wound along the meridian and back.  Then the wound family and
the cores meet in pairs of points, at the ends of two lenses, and in one more point.  So for generic
paths the distinguished point is the only chain that represents the top generator, and near the
complex structure it is a top generator over the integers for some system of orientations.

## Main results

* `RefinedNotions.OpenBookClass.holdsForGenericPath_isTopGenerator_iff`: modulo two.
* `RefinedNotions.OpenBookClass.exists_nhds_isIntegralTopGenerator`: over the integers.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
  FloerAnalysis.Orientation FloerAnalysis.Degeneration Supplements.ContactIndependence
  FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open FarFloer.ContactIndependence (IsIntegralTopGenerator)
open FloerTheory.TriangleLevels (signedDiscs)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {n : ℕ} {w : S}
  {hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
  (hwb : w ∈ F.band F.μ '' {p | |p.2| < 1})
include hwb

/-- The normal form of the wound family and the cores, with the distinguished point as the
generator of the upper corners. -/
private theorem exists_upper : ∃ (q : ℕ) (em : Fin q → Fin d) (G : Fin q → ℝ × ℝ → S),
    IsOnceCrossed ((F.bumpTriple n hw).pair 1 2 (by decide)) 1 F.μ em G ∧
      ∀ i, G i (0, 0) ∈ SymmetricProductSpace.points (F.woundTheta (bumpShift n)) := by
  obtain ⟨q, em, G, hG, hcorner⟩ := F.exists_isOnceCrossed_bump (n := n) (hw := hw) hwb
  exact ⟨q, em, G, hG, fun i =>
    hcorner i ▸ SymmetricProductSpace.mem_points_mk.2 ⟨em i, rfl⟩⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hadm : (F.bumpTriple n hw).IsAdmissible)
  (Δ : MultiAnalyticData (F.bumpTriple n hw))
include hadm

/-- The wound family and the cores have a top generator. -/
private theorem hasTopClass :
    HasTopClass ((F.bumpTriple n hw).pair 1 2 (by decide)) (0 : Fin 1) := by
  have hf := F.isCurveFamily_wound (isShift_bumpShift n)
  obtain ⟨p, hp, rfl⟩ := hwb
  exact hasTopClass_of_hasSubordinatePosition rfl (hadm.pair _) _ (hasSubordinatePosition_symm
    F.isCurveFamily_core.injective (fun i => ⟨hf.continuous i, hf.injective i⟩)
    (F.hasSubordinatePosition_wound (isShift_bumpShift n) fun i hi r hr h =>
      hi (F.band_disjoint i F.μ r p (hr.trans_lt (by norm_num)) hp h)))

/-- **The top generator modulo two** is the distinguished point, for generic paths. -/
theorem holdsForGenericPath_isTopGenerator_iff :
    (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      ∀ θ, IsTopGenerator (range ∘ (F.bumpTriple n hw).curve 1)
          (range ∘ (F.bumpTriple n hw).curve 2) w J θ ↔
        θ = Finsupp.single (⟨_, F.woundTheta_mem (bumpShift n)⟩, ⟨0, mem_Iic.2 le_rfl⟩) 1 := by
  obtain ⟨q, em, G, hG, hcorner⟩ := exists_upper (n := n) (hw := hw) hwb
  exact holdsForGenericPath_isTopGenerator_iff_upper (N := F.bumpTriple n hw) (j := 1) (l := 2)
    (hjl := by decide) rfl hG (θ := ⟨_, F.woundTheta_mem _⟩) hcorner (0 : Fin 1) hadm
    (hasTopClass hwb hadm) Δ

/-- **The top generator over the integers**: near the complex structure the distinguished point is
one for generic paths, for some system of orientations and all that agree with it near this
point. -/
theorem exists_nhds_isIntegralTopGenerator :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J => J ∈ V →
        Δ.IsRegularPath 3 1 2 (by decide) J ∧
          ∃ o₂, IsSignedTop (j := 1) (l := 2) Δ (by decide) (0 : Fin 1) J
            ⟨F.woundTheta (bumpShift n), F.woundTheta_mem _⟩ o₂ := by
  obtain ⟨q, em, G, hG, hcorner⟩ := exists_upper (n := n) (hw := hw) hwb
  exact exists_nhds_isSignedTop_upper (N := F.bumpTriple n hw) (i := 0) (j := 1) (l := 2)
    (hjl := by decide) rfl hG (θ := ⟨_, F.woundTheta_mem _⟩) hcorner (0 : Fin 1) hadm
    (hasTopClass hwb hadm) Δ (by decide) (by decide)

end RefinedNotions.OpenBookClass

end
