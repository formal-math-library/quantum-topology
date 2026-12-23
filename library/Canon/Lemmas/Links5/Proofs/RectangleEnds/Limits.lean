/-
The published limits of rectangles and the neighbourhoods of the proofs.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity
import Canon.Lemmas.Links5.Proofs.RectangleEnds.Coordinates
import Canon.Lemmas.Links5.Proofs.RectangleEnds.Merging

/-!
# Limits of rectangles and neighbourhoods of broken ones

A sequence of rectangles converges, in the published sense, to a rectangle with a disc at a vertex,
or to two triangles, exactly when it is finally in all neighbourhoods of this broken rectangle.

## Main results

* `Links5.breaksAtVertex_iff`, `Links5.breaksAtVertex_last_iff`: a disc at a vertex.
* `Links5.breaksTall_iff`, `Links5.breaksFlat_iff`: two triangles.
-/

open Set Filter Metric Topology FloerAnalysis
open FloerAnalysis.GLUB (stripPointIn)
open FloerAnalysis.StripPath (topPoint bottomPoint)
open scoped Real

noncomputable section

namespace Links5

variable {X : Type*} [MetricSpace X]

/-- Close coordinates give close maps. -/
theorem eventually_dist_comp_le {Z : Type*} (v : C(closedBall (0 : ℂ) 1, X))
    {A B : ℕ → Z → closedBall (0 : ℂ) 1}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (A n z) (B n z) ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (v (A n z)) (v (B n z)) ≤ ε := fun ε hε => by
  obtain ⟨δ, hδ, hv⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous v.continuous) ε hε
  exact (h (δ / 2) (half_pos hδ)).mono fun n hn z =>
    (hv ((hn z).trans_lt (half_lt_self hδ))).le

/-- A half turn exchanges the translations in the two directions. -/
theorem negDisk_diskShift (b : ℝ) (z : closedBall (0 : ℂ) 1) :
    Duality.negDisk (diskShift (-b) z) = diskShift b (Duality.negDisk z) := by
  refine Subtype.ext ?_
  show -HeegaardFloer.diskTranslationFun (-Real.tanh (π * -b / 2)) z =
    HeegaardFloer.diskTranslationFun (-Real.tanh (π * b / 2)) (-z)
  rw [show π * -b / 2 = -(π * b / 2) by ring, Real.tanh_neg, HeegaardFloer.diskTranslationFun,
    HeegaardFloer.diskTranslationFun, ← neg_div]
  push_cast
  ring_nf

/-- The vertex where the published limit breaks. -/
theorem limitFrame_bottomPoint (h : ℝ) (m : Fin 3) :
    limitFrame h m bottomPoint = rectangleVertex h m.castSucc := by
  have e : quarterBack bottomPoint = heightPoint 0 := Subtype.ext (by
    rw [coe_heightPoint_zero]
    show -Complex.I * -Complex.I = -1
    linear_combination Complex.I_mul_I)
  fin_cases m
  · exact Subtype.ext (by simp [limitFrame, rectangleVertex, endVertex, bottomPoint])
  · exact e
  · refine (congrArg (diskShift h) e).trans ?_
    rw [diskShift_heightPoint, zero_add]
    rfl

variable {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {U v : C(closedBall (0 : ℂ) 1, X)} {h : ℕ → ℝ}
  {h₀ : ℝ}

/-- **A disc at one of the first three vertices**, when the heights converge. -/
theorem exists_breaksInto_iff (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) (m : Fin 3)
    (hnode : v topPoint = U (rectangleVertex h₀ m.castSucc)) :
    (∃ r, Published5.BreaksInto (fun n => translate (-r n) ((u n).comp (limitFrame (h n) m))) r v
      (U.comp (limitFrame h₀ m))) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (rectangleReading m.castSucc h₀ s t))
        (fun s t => Duality.halfTurn v (stripPointIn s t)) ε
        fun s t => u n (rectangleReading m.castSucc (h n) s t) := by
  have htop : (U.comp (vertexTurn m.castSucc h₀)) topPoint = v topPoint := by
    rw [hnode, ContinuousMap.comp_apply, vertexTurn_I _ hh₀ rfl]
  have hneg : Duality.halfTurn v bottomPoint = v topPoint :=
    congrArg v (Subtype.ext (neg_neg Complex.I))
  refine Iff.trans ?_ (eventually_isNearVertex_iff
    (u := fun n => (u n).comp (vertexTurn m.castSucc (h n)))
    (f := U.comp (vertexTurn m.castSucc h₀)) (g := Duality.halfTurn v)
    (htop.trans hneg.symm)).symm
  obtain ⟨c, c₀, hc, hclose⟩ := exists_vertexFrame_close hh hh₀ m
  have hQ : v topPoint = U.comp (limitFrame h₀ m) bottomPoint := by
    rw [hnode, ContinuousMap.comp_apply, limitFrame_bottomPoint]
  have key : ∀ r : ℕ → ℝ, Tendsto r atTop atTop →
      (IsMerged (fun n => translate (-r n) ((u n).comp (limitFrame (h n) m))) (fun _ => v)
        (fun n => translate (-r n) (U.comp (limitFrame h₀ m))) (v topPoint) ↔
      IsMerged (fun n => (u n).comp (vertexTurn m.castSucc (h n)))
        (fun _ => U.comp (vertexTurn m.castSucc h₀))
        (fun n => translate (-(r n - c n)) (Duality.halfTurn v)) (v topPoint)) := fun r hr => by
    have hs : ∀ n, Function.Surjective fun z => diskShift (r n) (vertexFrame (h n) m z) :=
      fun n => Function.Surjective.comp (fun z => ⟨diskShift (-r n) z, diskShift_diskShift_neg _ z⟩)
        (surjective_vertexFrame (h n) m)
    have hb : ∀ (n : ℕ) (w : C(closedBall (0 : ℂ) 1, X)) z,
        translate (-r n) w (diskShift (r n) z) = w z := fun n w z => congrArg w (by
      have := diskShift_diskShift_neg (-r n) z
      rwa [neg_neg] at this)
    have hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (v (diskShift (r n) (vertexFrame (h n) m z)))
        (translate (-(r n - c n)) (Duality.halfTurn v) z) ≤ ε := fun ε hε => by
      refine (eventually_dist_comp_le v (hclose r hr) ε hε).mono fun n hn z => ?_
      have h1 := hn z
      rwa [← negDisk_diskShift] at h1
    have hG : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (U.comp (limitFrame h₀ m) (vertexFrame (h n) m z))
        (U.comp (vertexTurn m.castSucc h₀) z) ≤ ε := fun ε hε => by
      refine (Metric.tendsto_nhds.1 (((continuousAt_const (y := U.comp (limitFrame h₀ m))).compCM
        (continuousAt_vertexFrame hh₀ m)).tendsto.comp hh) ε hε).mono fun n hn z => ?_
      rw [ContinuousMap.comp_apply (f := U) (g := vertexTurn m.castSucc h₀),
        ← limitFrame_vertexFrame]
      exact (ContinuousMap.dist_apply_le_dist z).trans hn.le
    rw [← isMerged_comp_iff hs]
    simp only [Function.comp_def, hb]
    rw [show (fun n x => (u n).comp (limitFrame (h n) m) (vertexFrame (h n) m x)) =
      fun n => ⇑((u n).comp (vertexTurn m.castSucc (h n))) from
        funext fun n => funext fun x => congrArg (u n) (limitFrame_vertexFrame (h n) m x)]
    refine ⟨fun hm => (hm.congr hF hG).symm,
      fun hm => hm.symm.congr (fun ε hε => ?_) fun ε hε => ?_⟩
    · simpa only [dist_comm] using hF ε hε
    · simpa only [dist_comm] using hG ε hε
  rw [htop]
  simp only [breaksInto_iff]
  constructor
  · rintro ⟨r, hr, -, hm⟩
    exact ⟨fun n => r n - c n, hr.atTop_add hc.neg, (key r hr).1 hm⟩
  · rintro ⟨b, hb, hm⟩
    refine ⟨fun n => b n + c n, hb.atTop_add hc, hQ, (key _ (hb.atTop_add hc)).2 ?_⟩
    simpa using hm

variable {p : ℕ → ℝ × C(closedBall (0 : ℂ) 1, X)} {q : ℝ × C(closedBall (0 : ℂ) 1, X)}

/-- The neighbourhoods of a disc at a vertex restrict the height and the map. -/
theorem eventually_mem_vertexEndSet_iff {m : Fin 4} {D : C(closedBall (0 : ℂ) 1, X)} :
    (∀ ε > 0, ∀ᶠ n in atTop, p n ∈ vertexEndSet Prod.snd Prod.fst m q.1 q.2 D ε) ↔
      Tendsto (fun n => (p n).1) atTop (𝓝 q.1) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        IsNearVertex (fun s t => q.2 (rectangleReading m q.1 s t)) (fun s t => D (stripPointIn s t))
          ε fun s t => (p n).2 (rectangleReading m (p n).1 s t) := by
  rw [Metric.tendsto_nhds]
  exact ⟨fun h => ⟨fun ε hε => (h ε hε).mono fun n hn => hn.1, fun ε hε =>
    (h ε hε).mono fun n hn => hn.2⟩, fun h ε hε => (h.1 ε hε).and (h.2 ε hε)⟩

/-- **A disc at one of the first three vertices.** -/
theorem breaksAtVertex_iff (hq : 0 < q.1) (m : Fin 3)
    (hnode : v topPoint = q.2 (rectangleVertex q.1 m.castSucc)) :
    Published5.BreaksAtVertex v q p m.castSucc m.succ ↔ ∀ ε > 0, ∀ᶠ n in atTop,
      p n ∈ vertexEndSet Prod.snd Prod.fst m.castSucc q.1 q.2 (Duality.halfTurn v) ε := by
  rw [eventually_mem_vertexEndSet_iff]
  refine Iff.trans ?_ (and_congr_right fun hh =>
    exists_breaksInto_iff (u := fun n => (p n).2) hh hq m hnode)
  fin_cases m <;> rfl

/-- **A disc at the last vertex.** -/
theorem breaksAtVertex_last_iff (hnode : q.2 topPoint = v bottomPoint) :
    Published5.BreaksAtVertex v q p 0 3 ↔ ∀ ε > 0, ∀ᶠ n in atTop,
      p n ∈ vertexEndSet Prod.snd Prod.fst 3 q.1 q.2 v ε := by
  rw [eventually_mem_vertexEndSet_iff]
  refine and_congr_right fun _ => ?_
  simp only [breaksInto_iff]
  refine Iff.trans ?_ (eventually_isNearVertex_iff (u := fun n => (p n).2) hnode).symm
  exact exists_congr fun r => and_congr_right fun _ => and_iff_right hnode

/-- **Two triangles in a tall rectangle.** -/
theorem breaksTall_iff {f g : C(closedBall (0 : ℂ) 1, X)} (hfg : f topPoint = g bottomPoint) :
    Published5.BreaksTall f g p ↔ ∀ ε > 0, ∀ᶠ n in atTop,
      p n ∈ neckEndSet Prod.snd Prod.fst f g ε := by
  refine breaksInto_iff.trans (Iff.trans ?_ (eventually_isNearSplit_iff hfg).symm)
  exact and_congr_right fun _ => and_iff_right hfg

/-- **Two triangles in a flat rectangle.** -/
theorem breaksFlat_iff {f g : C(closedBall (0 : ℂ) 1, X)} (hp : ∀ n, 0 < (p n).1)
    (hfg : f topPoint = g (heightPoint 0)) :
    Published5.BreaksFlat f g p ↔ ∀ ε > 0, ∀ᶠ n in atTop,
      p n ∈ lowerNeckEndSet Prod.snd Prod.fst f (turnedUpperTriangle g) ε := by
  have h1 : f topPoint = Published5.quarterTurn g bottomPoint :=
    hfg.trans (congrArg g (limitFrame_bottomPoint 0 1)).symm
  have h2 : turnedUpperTriangle g bottomPoint = g (heightPoint 0) := by
    refine congrArg g ?_
    rw [ContinuousMap.comp_apply, show bottomPoint = vertexPoint 2 from rfl,
      vertexShift_vertexPoint, vertexShift_vertexPoint]
    exact Subtype.ext coe_heightPoint_zero.symm
  refine breaksInto_iff.trans (Iff.trans ?_ (eventually_isNearSplit_iff
    (u := fun n => (p n).2.comp (turnMap (dualHeight (p n).1))) (hfg.trans h2.symm)).symm)
  rw [tendsto_published_dualHeight_iff hp]
  refine and_congr_right fun hk => (and_iff_right h1).trans ?_
  have hs : ∀ n, Function.Surjective fun z => diskShift (Published5.dualHeight (p n).1)
      (quarterMap (turnMap (dualHeight (p n).1) z)) := fun n =>
    Function.Surjective.comp (fun z => ⟨diskShift (-_) z, diskShift_diskShift_neg _ z⟩)
      (Function.Surjective.comp (fun z => ⟨_, quarterMap_quarterBack z⟩) (surjective_turnMap _))
  have hb : ∀ (n : ℕ) (w : C(closedBall (0 : ℂ) 1, X)) z,
      translate (-Published5.dualHeight (p n).1) (Published5.quarterTurn w)
        (diskShift (Published5.dualHeight (p n).1) (quarterMap z)) = w z := fun n w z => by
    have := diskShift_diskShift_neg (-Published5.dualHeight (p n).1) (quarterMap z)
    rw [neg_neg] at this
    exact (congrArg (Published5.quarterTurn w) this).trans (congrArg w (quarterBack_quarterMap z))
  rw [← isMerged_comp_iff hs]
  simp only [Function.comp_def, hb]
  have hF := eventually_dist_comp_le f (eventually_flat_close hp hk)
  refine ⟨fun hm => hm.congr hF fun ε hε => Eventually.of_forall fun n z => ?_, fun hm => hm.congr
    (fun ε hε => by simpa only [dist_comm] using hF ε hε) fun ε hε => Eventually.of_forall
      fun n z => ?_⟩
  · exact (dist_self (g (turnMap (dualHeight (p n).1) z))).trans_le hε.le
  · exact (dist_self (g (turnMap (dualHeight (p n).1) z))).trans_le hε.le

end Links5

end
