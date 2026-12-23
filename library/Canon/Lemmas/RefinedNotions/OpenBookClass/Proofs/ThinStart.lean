/-
The exits from thin circles of a book.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinRays

/-!
# The exits from thin circles

The circle over a tunnel of a book crosses the lower circle of the tunnel.  The exits start in the
crossing between the two circles, miss the lower circles and cross only later thin arcs.

## Main results

* `RefinedNotions.OpenBookClass.ThinChoice.isDoubledFamily`: the crossings.
* `RefinedNotions.OpenBookClass.ThinChoice.lower_notMem_exit`: the exits miss the lower circles.
* `RefinedNotions.OpenBookClass.ThinChoice.position_lt`: they cross only later arcs.
* `RefinedNotions.OpenBookClass.ThinChoice.exists_start`: they start between the circles.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis HeegaardFloer Metric
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass.ThinChoice

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {w : B.Surface} (Θ : ThinChoice F w)

/-- The strip at the crossing on the tunnel `j`. -/
abbrev strip (j : Fin B.number) : ℝ × ℝ → B.Surface :=
  Θ.N j ∘ graphStrip (Θ.f j) (Θ.κ j) (Θ.R / 4)

/-- **The circles cross the lower ones** on the tunnels. -/
theorem isDoubledFamily :
    IsDoubledFamily F Θ.circle Θ.strip (fun _ => Θ.R / 4 / 2) fun j => Θ.f j (Θ.R / 4) := by
  have hR := Θ.isLegData.radius_mem
  have hball : ∀ z ∈ ball (Θ.R / 4) (Θ.R / 8), |z| < Θ.q := fun z hz => by
    rw [Real.ball_eq_Ioo] at hz
    rw [abs_lt]
    constructor <;> linarith [hz.1, hz.2, Θ.radius_le, hR.1]
  refine isDoubledFamily_of_graph B Θ.pairwise_disjoint Θ.disc Θ.disjoint_long Θ.band_notMem
    Θ.inter_last_subset Θ.isBand Θ.band_eq Θ.sign_sq (fun j => Θ.sign_pos j _ ?_)
    (r := fun _ => Θ.R / 8) (fun _ => by linarith [hR.1]) (fun _ => by linarith [hR.1])
    (fun _ => by linarith [hR.2]) (fun j => (Θ.contDiffOn_graph j).mono fun z hz => ?_)
    (fun j z hz => (Θ.graph_le j z (hball z hz).le).trans_lt (by norm_num))
    (fun i j s hs z hz => Θ.mem_lower_iff i j s hs z (hball z hz).le) fun i j s hs z hz => ?_
  · rw [abs_of_pos (by linarith [hR.1])]
    linarith [hR.2]
  · rw [mem_ball_zero_iff]
    exact hball z hz
  · exact mem_thinCircle_iff Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq Θ.mem_circle_iff
      Θ.sign_sq Θ.cos_angle hs hz (Θ.band_eq j (s, z) ((hball z hz).trans Θ.height_mem.2))

/-- The graphs near the belts. -/
theorem graph_le_of_mem (j : Fin B.number) {z : ℝ} (hz : z ∈ Icc 0 (Θ.R / 2)) :
    |Θ.f j z| ≤ 1 / 8 :=
  Θ.graph_le j z (by
    rw [abs_of_nonneg hz.1]
    linarith [hz.2, Θ.radius_le, Θ.isLegData.radius_mem.1])

/-- The rays miss the lower circles. -/
theorem ray_notMem_lower (hF : B.IsFrame F) {j : Fin B.number} {t : ℝ} (ht : t ≠ 1 / 8)
    (htq : |2 * Θ.R * t| ≤ Θ.q) (i : Fin (B.number + 1)) : Θ.ray j t ∉ range (F.lower i) := by
  have hR := Θ.isLegData.radius_mem
  have h1 := abs_exitAngle_lt (t := t) (Θ.sign_sq j) hR.1 (fun z => Θ.graph_le_of_mem j)
    (fun k => Θ.angle_mem (j, k)) hR.2
  intro hi
  induction i using Fin.lastCases with
  | last =>
    rw [hF.mem_last_iff, ray, Θ.band_eq _ _ (htq.trans_lt Θ.height_mem.2),
      B.angle_sidePoint_eq_neg_one_iff, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hi
    · exact (Real.cos_pos_of_mem_Ioo (abs_lt.1 h1)).ne' hi
    · rw [abs_div, abs_two]
      linarith [Θ.height_mem.2]
  | cast i =>
    refine exitAngle_ne (Θ.sign_sq j) hR.1 (fun z => Θ.graph_le_of_mem j)
      (fun k => Θ.angle_mem (j, k)) ht (Θ.graph_le j _ htq) ?_
    exact ((Θ.mem_lower_iff i j _ (abs_le.1 h1.le) _ htq).1 hi).2

/-- **The exits miss the lower circles.** -/
theorem lower_notMem_exit (hF : B.IsFrame F) (j : Fin B.number) {s : SignType} (hs : s ≠ 0)
    (i : Fin (B.number + 1)) : ∀ p ∈ range (F.lower i), p ∉ Θ.exit j s := by
  rintro p hp (⟨t, ⟨ht, rfl⟩, rfl⟩ | h)
  · exact Θ.ray_notMem_lower hF (sub_ne_zero.1 (sign_ne_zero.1 hs)) ht i hp
  · exact Θ.lower_notMem_way _ i p hp h

/-- The side of a time off the crossing. -/
theorem decide_sign_eq {k : Bool} {t : ℝ} (h : 1 / 4 < endHeight k * t) :
    decide (0 < SignType.sign (t - 1 / 8)) = k := by
  cases k
  · have h1 : t - 1 / 8 < 0 := by
      simp only [endHeight] at h
      norm_num at h
      linarith
    rw [sign_neg h1]
    rfl
  · have h1 : 0 < t - 1 / 8 := by
      simp only [endHeight] at h
      norm_num at h
      linarith
    rw [_root_.sign_pos h1]
    rfl

/-- **The exits cross only later arcs.** -/
theorem position_lt (j : Fin B.number) {s : SignType} (hs : s ≠ 0) (l : Fin B.number) {t : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (he : Θ.arc l t ∈ Θ.exit j s) :
    Θ.a (j, decide (0 < s)) 0 < Θ.a (l, decide (0 < SignType.sign (t - 1 / 8))) 0 := by
  rcases he with ⟨t', ⟨ht', rfl⟩, he⟩ | he
  · obtain ⟨k, k', h1, h2, h3, -⟩ := exists_of_thinArc_eq_exit B.isPageTunnels Θ.strip_eq
      Θ.isLegData Θ.notMem_feet Θ.sign_sq (fun j z => Θ.graph_le_of_mem j) Θ.angle_mem Θ.cos_angle
      Θ.strictAnti (i := l) (j := j) (sub_ne_zero.1 (sign_ne_zero.1 hs)) ht (by
        rw [← Θ.arc_eq l t ht, ← he, ray, Θ.band_eq _ _ (ht'.trans_lt Θ.height_mem.2)]
        congr 2
        ring)
    rwa [decide_sign_eq h2, decide_sign_eq (k := k) (by linarith)]
  · exact absurd he (Θ.arc_notMem_way _ l t ht)

/-- The rays are continuous. -/
theorem continuous_ray (j : Fin B.number) : Continuous (Θ.ray j) := by
  have hR := Θ.isLegData.radius_mem
  have h1 := continuous_exitAngle (f := Θ.f j) (κ := Θ.κ j) (A := fun s => Θ.A (j, s)) hR.1.le
    ((Θ.contDiffOn_graph j).continuousOn.mono fun z hz => by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hz.1]
      linarith [hz.2, Θ.radius_le, hR.1])
  exact (Θ.isBand j).contMDiff.continuous.comp (h1.prodMk (by fun_prop))

/-- **The exits are connected.** -/
theorem isPreconnected_exit (j : Fin B.number) {s : SignType} (hs : s ≠ 0) :
    IsPreconnected (Θ.exit j s) := by
  have hR := Θ.isLegData.radius_mem
  have hq := Θ.height_mem
  obtain ⟨k, hk⟩ : ∃ k, k = decide (0 < s) := ⟨_, rfl⟩
  have hend : 1 / 2 ≤ Θ.q / (2 * Θ.R) := by
    rw [le_div_iff₀ (by linarith [hR.1])]
    linarith [Θ.radius_le]
  have h2R : 2 * Θ.R * (Θ.q / (2 * Θ.R)) = Θ.q := mul_div_cancel₀ _ (by linarith [hR.1])
  have hs' : SignType.sign (endHeight k * (Θ.q / (2 * Θ.R)) - 1 / 8) = s := by
    rcases s.trichotomy with rfl | rfl | rfl
    · rw [hk]
      exact _root_.sign_neg (by simp [endHeight]; linarith)
    · exact absurd rfl hs
    · rw [hk]
      exact _root_.sign_pos (by simp [endHeight]; linarith)
  have hk1 : 2 * Θ.R * (endHeight k * (Θ.q / (2 * Θ.R))) = endHeight k * Θ.q := by
    rw [mul_left_comm, h2R]
  refine IsPreconnected.union (Θ.ray j (endHeight k * (Θ.q / (2 * Θ.R)))) ⟨_, ⟨?_, hs'⟩, rfl⟩ ?_
    (IsPreconnected.image (OrdConnected.isPreconnected ?_) _ (Θ.continuous_ray j).continuousOn)
      (Θ.isPreconnected_way _)
  · rw [hk1, abs_mul, abs_of_pos hq.1]
    cases k <;> simp [endHeight]
  · rw [ray, hk1, ← hk]
    exact Θ.band_mem_way (j, k) _ (exitAngle_mem (Θ.sign_sq j) hR.1 (fun z => Θ.graph_le_of_mem j)
      (fun k => Θ.angle_mem (j, k)) k (by
        cases k <;> simp only [cond_true, cond_false] <;> linarith))
  · have h1 : OrdConnected ((fun t : ℝ => 2 * Θ.R * t) ⁻¹' Icc (-Θ.q) Θ.q) :=
      ordConnected_Icc.preimage_mono fun t t' h => by
        have := hR.1
        gcongr
    have h2 : OrdConnected ((fun t : ℝ => SignType.sign (t - 1 / 8)) ⁻¹' {s}) :=
      ordConnected_singleton.preimage_mono fun t t' h =>
        SignType.sign.monotone (sub_le_sub_right h _)
    have h3 : {t | |2 * Θ.R * t| ≤ Θ.q ∧ SignType.sign (t - 1 / 8) = s} =
        (fun t : ℝ => 2 * Θ.R * t) ⁻¹' Icc (-Θ.q) Θ.q ∩
          (fun t : ℝ => SignType.sign (t - 1 / 8)) ⁻¹' {s} := by
      ext t
      rw [mem_ofPred_eq, abs_le]
      rfl
    exact h3 ▸ h1.inter h2

/-- The strips in the coordinates of the tunnels. -/
theorem graphStrip_eq (j : Fin B.number) (t u : ℝ) :
    graphStrip (Θ.f j) (Θ.κ j) (Θ.R / 4) (1 / 2 - Θ.κ j * Θ.R * (t - 1 / 8), u) =
      (Θ.f j (2 * Θ.R * t) + 2 * Θ.κ j * Θ.R * (t - 1 / 8) + u, 2 * Θ.R * t) := by
  have h1 : Θ.R / 4 - 2 * Θ.κ j * (1 / 2 - Θ.κ j * Θ.R * (t - 1 / 8) - 1 / 2) = 2 * Θ.R * t := by
    linear_combination 2 * Θ.R * (t - 1 / 8) * Θ.sign_sq j
  rw [graphStrip]
  simp only
  rw [h1]
  ring_nf

/-- **The exits start between the circles.** -/
theorem exists_start (j : Fin B.number) {s : SignType} (hs : s ≠ 0) {U : Set (ℝ × ℝ)}
    (hU : U ∈ 𝓝 ((1 / 2 : ℝ), (0 : ℝ))) : ∃ p ∈ U,
      SignType.sign (-Θ.κ j / Θ.R * (p.1 - 1 / 2)) = s ∧ 0 < p.2 * (p.1 - 1 / 2) ∧
        |p.2| < |2 * p.1 - 1| ∧ Θ.strip j p ∈ Θ.exit j s := by
  have hR := Θ.isLegData.radius_mem
  have h1 : Tendsto (fun t : ℝ => (1 / 2 - Θ.κ j * Θ.R * (t - 1 / 8), -(Θ.κ j * Θ.R * (t - 1 / 8))))
      (𝓝 (1 / 8)) (𝓝 (1 / 2, 0)) := by
    have h2 : Continuous fun t : ℝ =>
      (1 / 2 - Θ.κ j * Θ.R * (t - 1 / 8), -(Θ.κ j * Θ.R * (t - 1 / 8))) := by fun_prop
    simpa using h2.tendsto (1 / 8)
  obtain ⟨t, ⟨htU, ht⟩, hts⟩ : ∃ t, ((1 / 2 - Θ.κ j * Θ.R * (t - 1 / 8),
      -(Θ.κ j * Θ.R * (t - 1 / 8))) ∈ U ∧ t ∈ Icc (1 / 16 : ℝ) (3 / 16)) ∧
        SignType.sign (t - 1 / 8) = s := by
    have h2 := (h1.eventually_mem hU).and
      (Icc_mem_nhds (by norm_num : (1 / 16 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 3 / 16))
    rcases s.trichotomy with rfl | rfl | rfl
    · obtain ⟨t, h3, h4⟩ := ((h2.filter_mono (nhdsWithin_le_nhds (s := Iio (1 / 8)))).and
        self_mem_nhdsWithin).exists
      exact ⟨t, h3, _root_.sign_neg (sub_neg.2 h4)⟩
    · exact absurd rfl hs
    · obtain ⟨t, h3, h4⟩ := ((h2.filter_mono (nhdsWithin_le_nhds (s := Ioi (1 / 8)))).and
        self_mem_nhdsWithin).exists
      exact ⟨t, h3, _root_.sign_pos (sub_pos.2 h4)⟩
  have ht0 : Θ.κ j * Θ.R * (t - 1 / 8) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (fun h => ?_) hR.1.ne') (sign_ne_zero.1 (hts ▸ hs))
    have h2 := Θ.sign_sq j
    simp [h] at h2
  refine ⟨_, htU, ?_, ?_, ?_, Or.inl ⟨t, ⟨?_, hts⟩, ?_⟩⟩
  · have h2 : -Θ.κ j / Θ.R * (1 / 2 - Θ.κ j * Θ.R * (t - 1 / 8) - 1 / 2) =
        Θ.κ j ^ 2 * (t - 1 / 8) := by
      have := hR.1.ne'
      field_simp
      ring
    rw [h2, Θ.sign_sq, one_mul, hts]
  · nlinarith [mul_self_pos.2 ht0]
  · rw [abs_neg, show 2 * (1 / 2 - Θ.κ j * Θ.R * (t - 1 / 8)) - 1 =
      -(2 * (Θ.κ j * Θ.R * (t - 1 / 8))) by ring, abs_neg, abs_mul 2, abs_two]
    linarith [abs_pos.2 ht0]
  · rw [abs_of_nonneg (mul_nonneg (by linarith [hR.1]) (by linarith [ht.1]))]
    nlinarith [hR.1, ht.2, Θ.radius_le]
  · change _ = Θ.N j _
    rw [graphStrip_eq, ray, exitAngle_of_mem ht]
    congr 2
    ring

/-- The arcs in the strips. -/
theorem arc_eq_strip (j : Fin B.number) : ∀ᶠ q in 𝓝 (1 / 2 : ℝ),
    Θ.arc j (1 / 8 + -Θ.κ j / Θ.R * (q - 1 / 2)) = Θ.strip j (q, 0) := by
  have hR := Θ.isLegData.radius_mem
  have h1 : Continuous fun q : ℝ => 1 / 8 + -Θ.κ j / Θ.R * (q - 1 / 2) := by fun_prop
  filter_upwards [h1.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (a := (1 / 16 : ℝ)) (b := 3 / 16) (by norm_num) (by norm_num))] with q hq
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / 8 + -Θ.κ j / Θ.R * (q - 1 / 2) := ⟨_, rfl⟩
  replace hq : t ∈ Icc (1 / 16 : ℝ) (3 / 16) := ht ▸ hq
  have h2 : q = 1 / 2 - Θ.κ j * Θ.R * (t - 1 / 8) := by
    have h3 : Θ.κ j * Θ.R * (-Θ.κ j / Θ.R * (q - 1 / 2)) = -Θ.κ j ^ 2 * (q - 1 / 2) := by
      have := hR.1.ne'
      field_simp
    rw [ht, add_sub_cancel_left, h3, Θ.sign_sq]
    ring
  rw [← ht, h2]
  refine B.injective_inclusion ?_
  change _ = B.inclusion (Θ.N j _)
  rw [graphStrip_eq, Θ.arc_eq j t ⟨by linarith [hq.1], by linarith [hq.2]⟩, thinArc,
    if_pos (abs_le.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩), thinAngle_of_mem hq, Θ.band_eq]
  · simp only
    congr 2
    · ring
    · congr 1
      ring
  · rw [abs_of_nonneg (mul_nonneg (by linarith [hR.1]) (by linarith [hq.1]))]
    nlinarith [hR.1, hR.2, hq.2]

end RefinedNotions.OpenBookClass.ThinChoice

end
