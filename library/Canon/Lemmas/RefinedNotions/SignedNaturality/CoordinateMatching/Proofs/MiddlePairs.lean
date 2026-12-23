/-
Lemmas only: the middle pairs of small moves have vanishing differential.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.BandTop
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.MoveChain
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.Guard
import Canon.Lemmas.FloerTheory.Invariance.Theta.Proofs.ThinLenses
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.JoinedWaves

/-!
# The middle pairs of small moves

Two small waves in common bands have vanishing differential.  So two systems of circles that are
joined by isotopies and handleslides have as many homology classes as there are choices of one
corner for every circle, and with no more generators their differential vanishes, as for the circles
before a slide and a thin family.  A guard of two systems for one flavour is a guard for the hat
flavour.

## Main results

* `RefinedNotions.SignedNaturality.holdsForGenericPath_hatDifferential_eq_zero_of_waves`: two waves.
* `RefinedNotions.SignedNaturality.holdsForGenericPath_hatDifferential_eq_zero_of_joined`: joined
  systems.
* `RefinedNotions.SignedNaturality.eventually_natCard_thin`: the generators of a thin slide.
* `RefinedNotions.SignedNaturality.isGuard_hat`: guards for the hat flavour.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy FloerTheory
open HeegaardFloer.CurveFamily FurtherTheory.FloerNaturality
open FarFloer.Signs (SlideFrame eq_of_mem_thinFamily thinFamily)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Two small waves** in common bands have vanishing differential for generic paths. -/
theorem holdsForGenericPath_hatDifferential_eq_zero_of_waves {D : PointedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ} (hG : IsBandFamily (range D.w) G)
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hl : ∀ i, range (D.lower i) = range (bandCurve G v i))
    (hu : ∀ i, range (D.upper i) = range (bandCurve G v' i)) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => D.hatDifferential J = 0 := by
  obtain ⟨G', hG', -⟩ := exists_isBandPair_wave hG hv hv' hne hl hu
  obtain ⟨R, -⟩ := hG'.exists_pairRealisation
  obtain ⟨S, hS, hd, hP⟩ := BDC.countsPolygons_of_nice' _ A R.isNiceDiagram
  exact ⟨S, hS, hd, fun J hJ => hG'.hatDifferential_eq_zero
    (CodeCells.indexOneDomainsArePolygons' R.isNiceDiagram) (hP J hJ)⟩

/-- **Joined systems with a generator for every choice of corners** have vanishing differential for
generic paths. -/
theorem holdsForGenericPath_hatDifferential_eq_zero_of_joined {D : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsAdmissible) (hj : MOV.SystemsJoined (range D.w) D.lower D.upper)
    (hcard : Nat.card D.Generator = 2 ^ D.d) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => D.hatDifferential J = 0 := by
  have ha := isDiagramFamily_lower D
  obtain ⟨G, hG, h0⟩ := exists_bands ha
  have hv : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hv' : |((1 / 2, 0) : ℝ × ℝ).1| + |((1 / 2, 0) : ℝ × ℝ).2| < 1 := by norm_num
  have hne : (0 : ℝ × ℝ) ≠ (1 / 2, 0) := fun h => by simpa using congrArg Prod.fst h
  have hb := (isDiagramFamily_iff_isSystem hk).1 (isDiagramFamily_bandCurve hG hv ha h0)
  have hb' := (isDiagramFamily_iff_isSystem hk).1 (isDiagramFamily_bandCurve hG hv' ha h0)
  have hx : CurveFamily.Crosses (bandCurve G 0) (bandCurve G (1 / 2, 0)) := fun i j s t hst =>
    (hG.isTransverse_waveGraph hv hv' hne).velocity_circleDescent
      (hG.isCircleSystem_waveGraph hv) (hG.isCircleSystem_waveGraph hv') i j s t hst
  have ha' := (isDiagramFamily_iff_isSystem hk).1 ha
  have hja : MOV.SystemsJoined (range D.w) D.lower (bandCurve G 0) :=
    .single ⟨ha', hb, .inl (ha'.isSmoothCircleIsotopy (congrArg range (funext h0)))⟩
  exact Surgery.holdsForGenericPath_eq_zero_of_systemsJoined BDC.moveInputs hk hD hcard hG hv hv'
    hne hb hb' hx (fun _ => rfl) (fun _ => rfl) hja (hj.symm.trans (hja.tail
      ⟨hb, hb', .inl (hG.isSmoothCircleIsotopy_bandCurve hv hv')⟩)) A

/-- **The circles before a slide and a thin family** have a generator for every choice of corners,
for small parameters. -/
theorem eventually_natCard_thin {D : PointedDiagram} {K : Set D.Surface}
    {B : SlideFrame D.Surface D.d K} {a : Fin D.d → Circle → D.Surface} (ha : IsCurveFamily a)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
      (Manifold3.circleSet a)) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (hcore : IsDiagramFamily D B.coreCurve)
      (hc : IsDiagramFamily D (thinFamily B ν η))
      (hx : CurveFamily.Crosses B.coreCurve (thinFamily B ν η)),
      Nat.card (withCircles hcore hc hx).Generator = 2 ^ D.d := by
  filter_upwards [Theta.eventually_exists_lenses (B := B) ha haA] with ν hν
  filter_upwards [hν] with η ⟨P, hη⟩ hcore hc hx
  obtain ⟨R, bot, hR⟩ := hη hcore hc hx
  exact HS.natCard_generator_of_paired (D := withCircles hcore hc hx)
    (fun i j hij => disjoint_left.2 fun p hi hj => hij (eq_of_mem_thinFamily P hi hj))
    fun l => by rw [(hR l).1.inter_eq, ncard_pair (hR l).1.ne]

variable {M : Canon.ClosedOrientedManifold 3} {A : MOV.Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b : Fin A.diagram.d → Circle → A.diagram.Surface} {Q : Set A.diagram.Surface}

/-- **Guards serve for the hat flavour.** -/
theorem isGuard_hat (hQ : IsGuard o f s A a b Q) : IsGuard o .hat s A a b Q := by
  obtain ⟨hd, F, G, h, hF, hG, hh, hw⟩ := hQ
  refine ⟨hd, F, G, h, hF, hG, hh, fun v u L hL hv =>
    ⟨fun hf => absurd hf (show (-1 : ℤ) ≠ 0 by decide), fun _ h0 => ?_⟩⟩
  by_cases hf : (-1 : ℤ) ∈ f.levels
  · have hn : ∀ x, liftValue F G (-v) (-u) (-L) x = -liftValue F G v u L x := fun x => by
      simp [liftValue, CutFamily.combo, Finset.sum_neg_distrib]
      ring
    have hc : ∀ x, F.combo (-v) x + G.combo (-u) x = -(F.combo v x + G.combo u x) := fun x => by
      simp [CutFamily.combo]
      ring
    have hL' : IsPeriodicLift F G (range A.diagram.w) (-v) (-u) (-L) :=
      ⟨fun x => by rw [hc, AddCircle.coe_neg, hL.1 x]; rfl, fun y hy => by
        rw [ContinuousMap.coe_neg, hn, hL.2 y hy, neg_zero]⟩
    obtain ⟨q, hq, h₁⟩ := (hw v u L hL hv).1 hf 0 (by simpa using h0)
    obtain ⟨q', hq', h₂⟩ := (hw (-v) (-u) (-L) hL' (neg_ne_zero.2 hv)).1 hf 0 (by simpa using h0)
    exact ⟨⟨q, hq, by simpa using h₁⟩, q', hq', by simpa [hn] using h₂⟩
  · exact (hw v u L hL hv).2 hf h0

end RefinedNotions.SignedNaturality

end
