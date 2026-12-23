/-
Circles with a translate of them or a handleslide of them have free homology.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.FlatPair
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.SlideHomology
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.BandCycles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.FreePairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedSettings

/-!
# Free pairs of moves

A family of circles and a small translate of it have vanishing differential, and after a handleslide
the circles make, together with the old ones, the nice model of the slide.  So with the absolute
signs both pairs have homology without torsion, up to isotopy.

## Main results

* `RefinedNotions.SignedNaturality.exists_isFreePair_translate`: translates.
* `RefinedNotions.SignedNaturality.exists_isFreePair_of_handleslide`: handleslides.
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy Manifold3
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} (hk : E.k = 1)
include hk

/-- **Circles and a translate of them** form a free pair, up to isotopy. -/
theorem exists_isFreePair_translate {a : Fin E.d → Circle → E.Surface} (ha : IsDiagramFamily E a) :
    ∃ b b', IsJoinedPair E b b' ∧ IsSmoothCircleIsotopy (range E.w) b a ∧
      IsSmoothCircleIsotopy (range E.w) b' a ∧ IsFreePair E b b' := by
  obtain ⟨G, hG, h0⟩ := exists_bands ha
  have hv : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hv' : |((1 / 2, 0) : ℝ × ℝ).1| + |((1 / 2, 0) : ℝ × ℝ).2| < 1 := by norm_num
  have hne : (0 : ℝ × ℝ) ≠ (1 / 2, 0) := fun h => by simpa using congrArg Prod.fst h
  have hb := isDiagramFamily_bandCurve hG hv ha h0
  have hb' := isDiagramFamily_bandCurve hG hv' ha h0
  have hx : CurveFamily.Crosses (bandCurve G 0) (bandCurve G (1 / 2, 0)) := fun i j s t hst =>
    (hG.isTransverse_waveGraph hv hv' hne).velocity_circleDescent
      (hG.isCircleSystem_waveGraph hv) (hG.isCircleSystem_waveGraph hv') i j s t hst
  have hs := fun {b : Fin E.d → Circle → E.Surface} (h : IsDiagramFamily E b) =>
    (isDiagramFamily_iff_isSystem hk).1 h
  have i₀ : IsSmoothCircleIsotopy (range E.w) (bandCurve G 0) a :=
    (hs hb).isSmoothCircleIsotopy (congrArg range (funext fun i => (h0 i).symm))
  have hadm := (exists_top_of_waves hk hG hv hv' hne hb hb' hx).1
  have i₁ := hG.isSmoothCircleIsotopy_bandCurve hv hv'
  refine ⟨_, _, ⟨hb, hb', hx, hadm, .single ⟨hs hb, hs hb', .inl i₁⟩⟩, i₀,
    MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm i₁) i₀, ?_⟩
  have hA := areFamilies_pair hb hb' hx
  obtain ⟨Δ⟩ := hA.multi.nonempty_multiAnalyticData
  let m : Fin E.k := ⟨0, by omega⟩
  obtain ⟨G', hG', -⟩ := exists_isBandPair_wave (D := hA.multi.pair 0 1 (by decide)) hG hv hv' hne
    (fun _ => rfl) fun _ => rfl
  obtain ⟨R, -⟩ := hG'.exists_pairRealisation
  choose V hV hVP using exists_nhds_discs_eq_zero (D := hA.multi) hk (by decide) hG' Δ m
  let A := Δ.pairData 0 1 (by decide)
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have : Finite (hA.multi.Generator 0 1) := (hA.multi.pair 0 1 (by decide)).finite_generator
  have h0 : A.HoldsForGenericPath fun J =>
      (hA.multi.pair 0 1 (by decide)).hatDifferential J = 0 := by
    obtain ⟨S, hS, hd, hP⟩ := BDC.countsPolygons_of_nice' _ A R.isNiceDiagram
    exact ⟨S, hS, hd, fun J hJ => hG'.hatDifferential_eq_zero
      (CodeCells.indexOneDomainsArePolygons' R.isNiceDiagram) (hP J hJ)⟩
  obtain ⟨P, hPV, -, hP⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
    (A.toNearlySymmetricData.holdsForGenericPath_forall (ι := Bool)
      (P := fun q J => match q with
        | false => Δ.IsRegularPath 3 0 1 (by decide) J
        | true => (hA.multi.pair 0 1 (by decide)).hatDifferential J = 0) fun q => by
      cases q
      exacts [Δ.holdsForGenericPath_isRegularPath hp ENNReal.ofNat_ne_top _, h0])
    (Filter.iInter_mem.2 hV)
  refine (isFreePair_iff hA hk (i := 0) (j := 1) hadm m (hP false)).2
    (isTorsionFree_quotient_iff.2 ?_)
  rintro r hr s ⟨t, ht⟩
  have hz : (absoluteRule _ _).differential (D := hA.multi) m P (torsionGenerators hA.multi m 0 1)
      t = 0 := Finsupp.ext fun y => (matrixMap_apply _ t y).trans <|
    finsum_eq_zero_of_forall_eq_zero fun x => mul_eq_zero_of_right _
      (hVP x.1 P (mem_iInter.1 hPV x.1) (hP false) (LinearMap.congr_fun (hP true) _) y.1)
  rw [hz, eq_comm, smul_eq_zero_iff_right hr] at ht
  exact ht ▸ zero_mem _

/-- **The circles before and after a handleslide** form a free pair, up to isotopy. -/
theorem exists_isFreePair_of_handleslide {c c' : Fin E.d → Circle → E.Surface}
    (hc : IsDiagramFamily E c) (hc' : IsDiagramFamily E c')
    (h : IsSmoothHandleslide (range E.w) c c') :
    ∃ b b', IsJoinedPair E b b' ∧ IsSmoothCircleIsotopy (range E.w) c b ∧
      IsSmoothCircleIsotopy (range E.w) c' b' ∧ IsFreePair E b b' := by
  obtain ⟨B, e, δ, F, χ, he, heδ, hδ, hF, i, i', hj⟩ := exists_isFlatFrame_pair hk hc hc' h
  have hA := areFamilies_pair hj.lower hj.upper hj.crosses
  obtain ⟨Δ⟩ := hA.multi.nonempty_multiAnalyticData
  let m : Fin E.k := ⟨0, by omega⟩
  obtain ⟨P, hP, hfree⟩ := exists_isRegularPath_isTorsionFree (D := hA.multi) (i := 0) (j := 1)
    (by decide) Δ m hk subset_rfl hF hδ he heδ rfl rfl
  exact ⟨_, _, hj, i, i', (isFreePair_iff hA hk (i := 0) (j := 1) hj.isAdmissible m hP).2 hfree⟩

end RefinedNotions.SignedNaturality
