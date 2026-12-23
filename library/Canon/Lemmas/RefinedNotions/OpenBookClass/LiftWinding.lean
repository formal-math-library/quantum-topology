/-
Lemmas only: discs over a band between a line and a graph.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.OneHandle.LensLoop
import Canon.Lemmas.FloerAnalysis.SURG.BandLift
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrameTransport
import Canon.Lemmas.HeegaardFloer.Degree

/-!
# Discs over a band between a line and a graph

A holomorphic disc over a band lifts to a disc of the strip that covers the band.  The lift winds a
positive number of times about the regular values that it takes, as it is positive wherever its
derivative is invertible.  When the right half of the boundary is on a line and the left half on a
graph that is beyond the line between two heights, the number of turns depends on the two corners
only.  So the disc lies in the lens between the line and the graph and leads from the lower end of
the lens to the upper one.

## Main results

* `RefinedNotions.OpenBookClass.exists_hasWinding_lift`: a lift winds a positive number of times.
* `RefinedNotions.OpenBookClass.hasWinding_edges`: the turns of a disc between a line and a graph.
* `RefinedNotions.OpenBookClass.mapsTo_lens`: a disc between a line and a graph is in the lens.
-/

open Set Metric Function Filter
open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.OneHandle HeegaardFloer.ModelDisk
open scoped Manifold Topology ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A lift to the strip of a holomorphic map is differentiable, and the band carries its derivative
to that of the map, a complex number. -/
theorem exists_hasFDerivAt_lift {G : ℝ × ℝ → S} (hG : IsBand G) {w : ℂ → ℝ × ℝ} {z₀ : ℂ}
    (hw : ContinuousAt w z₀) (hw1 : |(w z₀).2| < 1)
    (hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ w) z₀) :
    ∃ (k : ℂ) (L : ℂ →L[ℝ] ℝ × ℝ), HasFDerivAt w L z₀ ∧ ∀ v, bandDeriv G (w z₀) (L v) = v * k := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set f : ℝ × ℝ → ℂ := chartAt ℂ (G (w z₀)) ∘ G
  set B : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (hG.isLocalDiffeomorphAt (w z₀) hw1).mfderivToContinuousLinearEquiv (by simp)
  have hB : (B : ℝ × ℝ →L[ℝ] ℂ) = bandDeriv G (w z₀) :=
    (hG.isLocalDiffeomorphAt (w z₀) hw1).mfderivToContinuousLinearEquiv_coe (by simp)
  have hf : HasStrictFDerivAt f (B : ℝ × ℝ →L[ℝ] ℂ) (w z₀) := by
    rw [hB, ← (hG.hasFDerivAt_bandDeriv (w z₀)).fderiv]
    exact (HS.contDiffAt_chart_band hG (mem_chart_source ℂ _)).hasStrictFDerivAt one_ne_zero
  have hr : DifferentiableAt ℂ (f ∘ w) z₀ :=
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)).comp z₀
      hd).differentiableAt
  refine ⟨deriv (f ∘ w) z₀, _, (hf.to_localInverse.hasFDerivAt.comp z₀
    (hr.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq ?_, fun v => ?_⟩
  · exact (hw.eventually hf.eventually_left_inverse).mono fun z hz => hz.symm
  · rw [← hB]
    simp

/-- **A lift winds.**  A lift to the strip of a holomorphic map that is open inside winds a positive
number of times about some point of every open set that it meets inside and misses on the
boundary. -/
theorem exists_hasWinding_lift {G : ℝ × ℝ → S} (hG : IsBand G)
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1)))
    {w : ℂ → ℝ × ℝ} (hw : ContinuousOn w (closedBall 0 1))
    (hws : MapsTo w (closedBall 0 1) bandStrip)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ w) z)
    (ho : IsOpen (w '' ball 0 1)) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hm : (O ∩ w '' ball 0 1).Nonempty) (hb : ∀ z : ℂ, ‖z‖ = 1 → w z ∉ O) :
    ∃ q ∈ O, ∃ n : ℤ, 0 < n ∧ HasWinding (fun z =>
      Complex.equivRealProdCLM.symm (w z) - Complex.equivRealProdCLM.symm q) n := by
  have hwb : ∀ z ∈ ball (0 : ℂ) 1, |(w z).2| < 1 := fun z hz =>
    mem_bandStrip.1 (hws (ball_subset_closedBall hz))
  choose! k L hL hk using fun z (hz : z ∈ ball (0 : ℂ) 1) => exists_hasFDerivAt_lift hG
    (hw.continuousAt (closedBall_mem_nhds_of_mem hz)) (hwb z hz) (hd z hz)
  set e := Complex.equivRealProdCLM.symm
  set A : ℂ → ℂ →L[ℝ] ℂ := fun z => (e : ℝ × ℝ →L[ℝ] ℂ).comp (L z)
  have hA : ∀ z ∈ ball (0 : ℂ) 1, HasFDerivAt (fun z => e (w z)) (A z) z := fun z hz =>
    e.hasFDerivAt.comp z (hL z hz)
  -- the determinants are not negative
  have hdet : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (A z).det := fun z hz => by
    have h1 : signedArea (A z 1) (A z Complex.I) = (A z).det := by
      rw [Surgery.signedArea_clm_apply]
      simp [signedArea]
    have h2 := signedArea_map (bandDeriv G (w z)) (L z 1) (L z Complex.I)
    rw [hk z hz, hk z hz, signedArea_mul_mul] at h2
    have h3 : signedArea (A z 1) (A z Complex.I) =
        (L z 1).1 * (L z Complex.I).2 - (L z 1).2 * (L z Complex.I).1 := by
      simp [A, e, signedArea]
    rw [← h1, h3]
    refine nonneg_of_mul_nonneg_left (h2 ▸ ?_) (hpos _ (hwb z hz))
    simp [signedArea, Complex.normSq_nonneg]
  -- a regular value
  obtain ⟨z₁, hz₁, hz₁O, hreg⟩ : ∃ z₁ ∈ ball (0 : ℂ) 1, w z₁ ∈ O ∧
      ∀ z ∈ ball (0 : ℂ) 1, w z = w z₁ → (A z).det ≠ 0 := by
    have h0 := MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      MeasureTheory.volume (s := {z ∈ ball (0 : ℂ) 1 | (A z).det = 0})
      (fun z hz => (hA z hz.1).hasFDerivWithinAt) fun z hz => hz.2
    have h1 : 0 < MeasureTheory.volume (e '' (O ∩ w '' ball 0 1)) :=
      (e.toHomeomorph.isOpenMap _ (hO.inter ho)).measure_pos _ (hm.image _)
    obtain ⟨y, ⟨_, ⟨hy, z₁, hz₁, rfl⟩, rfl⟩, hyn⟩ : (e '' (O ∩ w '' ball 0 1) \
        (fun z => e (w z)) '' {z ∈ ball (0 : ℂ) 1 | (A z).det = 0}).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      exact h1.ne' (MeasureTheory.measure_mono_null (sdiff_eq_empty.1 h) h0)
    exact ⟨z₁, hz₁, hy, fun z hz he h => hyn ⟨z, ⟨hz, h⟩, congrArg e he⟩⟩
  set Z : Set ℂ := {z ∈ closedBall (0 : ℂ) 1 | w z = w z₁} with hZ
  have hZb : ∀ z ∈ Z, z ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun h => hb z h (hz.2 ▸ hz₁O))
  have hZc : IsClosed Z := hw.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hZf : Z.Finite := by
    by_contra hinf
    obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hZc fun z hz => hz.1) Subset.rfl
    have hne : ∀ᶠ y in 𝓝[≠] z, e (w y) ≠ e (w z₁) := by
      exact (hA z (hZb z hz)).eventually_ne
        ⟨_, ((A z).toContinuousLinearEquivOfDetNeZero (hreg z (hZb z hz) hz.2)).antilipschitz⟩
    obtain ⟨y, hy, hyZ⟩ := ((accPt_iff_frequently_nhdsNE.1 hacc).and_eventually hne).exists
    exact hyZ (congrArg e hy.2)
  refine ⟨w z₁, hz₁O, _, ?_, hasWinding_sum_of_transverse (Z := hZf.toFinset) (ε := fun _ => 1)
    ((e.continuous.comp_continuousOn hw).sub continuousOn_const) (fun z hz => ?_) fun z hz => ?_⟩
  · rw [Finset.sum_const, nsmul_one]
    exact_mod_cast Finset.card_pos.2
      ⟨z₁, hZf.mem_toFinset.2 ⟨ball_subset_closedBall hz₁, rfl⟩⟩
  · rw [hZf.mem_toFinset]
    exact (sub_eq_zero.trans e.injective.eq_iff).trans (and_iff_right hz).symm
  · rw [hZf.mem_toFinset] at hz
    refine ⟨mem_ball_zero_iff.1 (hZb z hz), A z, (hA z (hZb z hz)).sub_const _, Or.inl rfl, ?_⟩
    simpa using (hdet z (hZb z hz)).lt_of_ne' (hreg z (hZb z hz) hz.2)

/-- At a zero of the graph the arguments along the axis and along the graph agree, but for a turn
to the left of a point between the two. -/
theorem graphArg_sub_graphArg {s : ℝ → ℝ} {p : ℂ} (hp : p.im ≠ 0) (hp' : s p.re ≠ p.im) {x : ℝ}
    (hx : s x = 0) : graphArg s p x - graphArg (fun _ => 0) p x =
      if x < p.re then π * (graphSide s p - graphSide (fun _ => 0) p) else 0 := by
  rcases lt_or_gt_of_ne hp with h1 | h1 <;> rcases lt_or_gt_of_ne hp' with h2 | h2
  · -- the graph below the point below the axis
    have hne : x ≠ p.re := fun h => (h2.trans h1).ne (h ▸ hx)
    have hR : graphSide (fun _ => 0) p = 1 := if_pos h1
    have hL : graphSide s p = -1 := if_neg h2.not_gt
    set w : ℂ := ((-p.im : ℝ) : ℂ) + ((p.re - x : ℝ) : ℂ) * Complex.I with hw
    have e1 : -(((-1 : ℝ) : ℂ) * Complex.I) * graphVec s p x = -w := by
      apply Complex.ext <;> simp [graphVec, hw, hx]
    have e2 : -(((1 : ℝ) : ℂ) * Complex.I) * graphVec (fun _ => 0) p x = w := by
      apply Complex.ext <;> simp [graphVec, hw]
    unfold graphArg
    rw [hR, hL, e1, e2]
    split_ifs with h
    · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp [hw, h])]
      ring
    · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg
        (by simp [hw, lt_of_le_of_ne (not_lt.1 h) hne.symm])]
      ring
  · have e : graphSide s p = graphSide (fun _ => 0) p := (if_pos h2).trans (if_pos h1).symm
    simp [graphArg, graphVec, hx, e]
  · have e : graphSide s p = graphSide (fun _ => 0) p :=
      (if_neg h2.not_gt).trans (if_neg h1.not_gt).symm
    simp [graphArg, graphVec, hx, e]
  · rw [graphArg_sub_graphArg_zero h1 h2 hx fun h => (h1.trans h2).ne' (h ▸ hx),
      show graphSide s p = 1 from if_pos h2,
      show graphSide (fun _ => 0) p = -1 from if_neg h1.not_gt]
    congr 1
    ring

variable {C : ℝ → ℝ} {L : ℝ} {w : ℂ → ℝ × ℝ}

/-- A disc with the right half of the boundary on a line and the left one on a graph winds about a
point off both by the arguments at the corners. -/
theorem hasWinding_edges (hC : Continuous C) (hw : ContinuousOn w (sphere 0 1))
    (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (w z).1 = L)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (w z).1 = C (w z).2) {q : ℝ × ℝ} (hq : q.1 ≠ L)
    (hq' : q.1 ≠ C q.2) {n : ℤ}
    (hn : ((if (w (-Complex.I)).2 < q.2 then 1 else 0) -
      (if (w Complex.I).2 < q.2 then 1 else 0)) *
      (if C q.2 < q.1 ∧ q.1 < L then 1 else if L < q.1 ∧ q.1 < C q.2 then -1 else 0) = n) :
    HasWinding (fun z => Complex.equivRealProdCLM.symm (w z) - Complex.equivRealProdCLM.symm q)
      n := by
  set F : ℂ → ℂ := fun z => ((w z).2 : ℂ) + ((L - (w z).1 : ℝ) : ℂ) * Complex.I with hF
  set p : ℂ := (q.2 : ℂ) + ((L - q.1 : ℝ) : ℂ) * Complex.I with hp
  have hre : ∀ z, (F z).re = (w z).2 := fun z => by simp [hF]
  have him : ∀ z, (F z).im = L - (w z).1 := fun z => by simp [hF]
  have hpre : p.re = q.2 := by simp [hp]
  have hpim : p.im = L - q.1 := by simp [hp]
  have hp0 : p.im ≠ 0 := hpim ▸ sub_ne_zero.2 hq.symm
  have hps : L - C p.re ≠ p.im := by
    rw [hpre, hpim]
    exact fun h => hq' (by linarith)
  have hc : ∀ z : ℂ, ‖z‖ = 1 → z.re = 0 → L - C (F z).re = 0 := fun z hz h => by
    rw [hre, ← hl z hz h.le, hr z hz h.ge, sub_self]
  have hs : graphSide (fun t => L - C t) p - graphSide (fun _ => 0) p =
      2 * ((if C q.2 < q.1 ∧ q.1 < L then 1 else if L < q.1 ∧ q.1 < C q.2 then -1 else 0 : ℤ) :
        ℝ) := by
    simp only [graphSide, hpre, hpim, sub_lt_sub_iff_left, sub_neg]
    rcases lt_or_gt_of_ne hq with h1 | h1 <;> rcases lt_or_gt_of_ne hq' with h2 | h2 <;>
      simp [h1, h2, h1.not_gt, h2.not_gt] <;> norm_num
  have h := hasWinding_of_graph (s := fun t => L - C t) (F := F) (continuous_const.sub hC) ?_
    (fun z hz h => by rw [him, hr z hz h, sub_self])
    (fun z hz h => by rw [him, hre, hl z hz h]) hp0 hps (n := n) ?_
  · have h' := (hasWinding_const Complex.I_ne_zero).mul h
    rw [zero_add] at h'
    refine h'.congr fun z _ => ?_
    apply Complex.ext <;> simp [hF, hp]
  · exact (Complex.continuous_ofReal.comp_continuousOn (continuous_snd.comp_continuousOn hw)).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.sub (continuous_fst.comp_continuousOn hw))).mul continuousOn_const)
  · have e1 := graphArg_sub_graphArg (s := fun t => L - C t) hp0 hps
      (hc (-Complex.I) (by simp) (by simp))
    have e2 := graphArg_sub_graphArg (s := fun t => L - C t) hp0 hps
      (hc Complex.I (by simp) (by simp))
    rw [hs, hpre, hre] at e1 e2
    have e3 : ∀ a b c d : ℝ, a - b + (c - d) = (c - b) - (d - a) := fun a b c d => by ring
    rw [e3, hre, hre, e1, e2, ← hn]
    push_cast
    split_ifs <;> ring

/-- **A disc between a line and a graph.**  Let the right half of the boundary of a disc of the
strip, holomorphic over the band and open inside, be on a line and the left one on a graph that is
beyond the line between two heights.  Then the disc lies between the two and leads from the lower
height to the upper one. -/
theorem mapsTo_lens {G : ℝ × ℝ → S} (hG : IsBand G)
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1)))
    (hC : Continuous C) {a b : ℝ} (hab : a < b) (hlt : ∀ t, C t < L ↔ t ∈ Ioo a b)
    (heq : ∀ t, C t = L ↔ t = a ∨ t = b) (hw : ContinuousOn w (closedBall 0 1))
    (hws : MapsTo w (closedBall 0 1) bandStrip)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ w) z)
    (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (w z).1 = L)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (w z).1 = C (w z).2) (ho : IsOpen (w '' ball 0 1)) :
    MapsTo w (ball 0 1) {p | C p.2 < p.1 ∧ p.1 < L} ∧
      (w (-Complex.I)).2 = a ∧ (w Complex.I).2 = b := by
  have hcor : ∀ z : ℂ, ‖z‖ = 1 → z.re = 0 → (w z).2 = a ∨ (w z).2 = b := fun z hz h =>
    (heq _).1 ((hl z hz h.le).symm.trans (hr z hz h.ge))
  have ha := hcor (-Complex.I) (by simp) (by simp)
  have hb := hcor Complex.I (by simp) (by simp)
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → (w z).1 = L ∨ (w z).1 = C (w z).2 := fun z hz =>
    (le_total 0 z.re).imp (hr z hz) (hl z hz)
  have hC2 : Continuous fun p : ℝ × ℝ => C p.2 := hC.comp continuous_snd
  have hws' := hw.mono sphere_subset_closedBall
  -- outside the lens the disc does not wind
  have hout : ∀ z ∈ ball (0 : ℂ) 1, ((w z).1 < C (w z).2 ∨ L < (w z).1) →
      (w z).1 = L ∨ (w z).1 = C (w z).2 := by
    intro z hz hzO
    by_contra hcon
    push Not at hcon
    obtain ⟨q, ⟨⟨h1, h2⟩, h3⟩, n, hn, hwind⟩ := exists_hasWinding_lift hG hpos hw hws hd ho
      (O := {p | p.1 ≠ L} ∩ {p | p.1 ≠ C p.2} ∩ ({p | p.1 < C p.2} ∪ {p | L < p.1}))
      (((isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun continuous_fst hC2)).inter ((isOpen_lt continuous_fst hC2).union
          (isOpen_lt continuous_const continuous_fst)))
      ⟨w z, ⟨hcon, hzO⟩, mem_image_of_mem w hz⟩
      fun z hz h => (hbd z hz).elim h.1.1 h.1.2
    refine hn.ne' (hwind.unique (hasWinding_edges hC hws' hr hl h1 h2 (n := 0) ?_))
    by_cases h4 : L < q.1 ∧ q.1 < C q.2
    · have h5 : (w (-Complex.I)).2 < q.2 ↔ (w Complex.I).2 < q.2 := by
        have h6 := h4.1.trans h4.2
        have h7 : q.2 ≠ a ∧ q.2 ≠ b := by
          rw [← not_or, ← heq]
          exact h6.ne'
        have h8 := (hlt q.2).not.1 h6.not_gt
        rcases h7.1.lt_or_gt with h | h
        · have h' := h.trans hab
          rcases ha with e | e <;> rcases hb with e' | e' <;> simp [e, e', h.not_gt, h'.not_gt]
        · have h' : b < q.2 := (not_lt.1 fun h' => h8 ⟨h, h'⟩).lt_of_ne' h7.2
          rcases ha with e | e <;> rcases hb with e' | e' <;> simp [e, e', h, h']
      simp [h5]
    · have h5 : ¬(C q.2 < q.1 ∧ q.1 < L) := fun h => h3.elim h.1.not_gt h.2.not_gt
      rw [if_neg h5, if_neg h4, mul_zero]
  -- so it is in the lens
  have hin : MapsTo w (ball 0 1) {p | C p.2 < p.1 ∧ p.1 < L} := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho (w z) (mem_image_of_mem w hz)
    have key : ∀ δ : ℝ, |δ| < ε → ((w z).1 + δ < C (w z).2 ∨ L < (w z).1 + δ) →
        (w z).1 + δ = L ∨ (w z).1 + δ = C (w z).2 := fun δ hδ h => by
      obtain ⟨z', hz', he⟩ := hball (show ((w z).1 + δ, (w z).2) ∈ ball (w z) ε by
        rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff, add_sub_cancel_left]
        exact ⟨hδ, hε⟩)
      have := hout z' hz'
      rw [he] at this
      exact this h
    by_contra hcon
    rcases le_or_gt L (w z).1 with h | h
    · have h1 := key (ε / 2) (by rw [abs_of_pos] <;> linarith) (Or.inr (by linarith))
      have h2 := key (ε / 3) (by rw [abs_of_pos] <;> linarith) (Or.inr (by linarith))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    · have h' : (w z).1 ≤ C (w z).2 := not_lt.1 fun h' => hcon ⟨h', h⟩
      have h1 := key (-(ε / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith) (Or.inl (by linarith))
      have h2 := key (-(ε / 3)) (by rw [abs_neg, abs_of_pos] <;> linarith) (Or.inl (by linarith))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  obtain ⟨q, hq, n, hn, hwind⟩ := exists_hasWinding_lift hG hpos hw hws hd ho
    ((isOpen_lt hC2 continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
    ⟨w 0, hin (mem_ball_self one_pos), mem_image_of_mem w (mem_ball_self one_pos)⟩
    fun z hz h => (hbd z hz).elim h.2.ne h.1.ne'
  have h1 := hwind.unique (hasWinding_edges hC hws' hr hl hq.2.ne hq.1.ne' rfl)
  rw [if_pos (show C q.2 < q.1 ∧ q.1 < L from hq), mul_one] at h1
  obtain ⟨h2, h3⟩ := (hlt q.2).1 (hq.1.trans hq.2)
  refine ⟨hin, ha.resolve_right fun e => ?_, hb.resolve_left fun e => ?_⟩
  · rw [e, if_neg h3.not_gt] at h1
    split_ifs at h1 <;> omega
  · rw [e, if_pos h2] at h1
    split_ifs at h1 <;> omega

end RefinedNotions.OpenBookClass

end
