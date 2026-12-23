import Canon.Lemmas.Manifold3.Sweep.SuperlevelExtension
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# The pieces above a critical level of a function of two variables

Above a regular level there is one piece near each point.  Above the level of an isolated
critical point at which the second differential does not vanish there are at most two: along the
lines in a direction in which the function is strictly convex a point lies above the level up to
one of the two ends, and along lines in a direction of strict concavity the pieces are the two
sides of the critical point.

## Main results

* `Manifold3.Sweep.hasOnePiece_of_fderiv_ne_zero`
* `Manifold3.Sweep.hasTwoPieces_of_isolated_critical`
-/

open Set Filter
open scoped Topology

namespace Manifold3.Sweep

section Transport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Having one piece above is read in a chart. -/
theorem HasOnePiece.of_chart {f : X → ℝ} {x : X} (e : OpenPartialHomeomorph X Y)
    (hx : x ∈ e.source) (h : HasOnePiece (f ∘ e.symm) (e x)) : HasOnePiece f x := by
  intro U hU
  obtain ⟨N, P, hN, hxN, hNU, hP, hPU, hNP⟩ := h (e '' (U ∩ e.source))
    (e.image_mem_nhds hx (inter_mem hU (e.open_source.mem_nhds hx)))
  have hsub : e '' (U ∩ e.source) ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩; exact e.map_source hy.2
  have hmem : ∀ {z}, z ∈ e '' (U ∩ e.source) → e.symm z ∈ U := by
    rintro _ ⟨y, hy, rfl⟩; rw [e.left_inv hy.2]; exact hy.1
  refine ⟨e.source ∩ e ⁻¹' N, e.symm '' P, e.isOpen_inter_preimage hN, ⟨hx, hxN⟩, fun y hy => ?_,
    hP.image _ (e.continuousOn_symm.mono fun z hz => hsub (hPU hz).1), ?_, fun y hy => ?_⟩
  · simpa [e.left_inv hy.1] using hmem (hNU hy.2)
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨hmem (hPU hz).1, ?_⟩
    simpa [e.left_inv hx] using (hPU hz).2
  · exact ⟨e y, hNP ⟨hy.1.2, by simpa [e.left_inv hx, e.left_inv hy.1.1] using hy.2⟩,
      e.left_inv hy.1.1⟩

/-- Having two pieces above is read in a chart. -/
theorem HasTwoPieces.of_chart {f : X → ℝ} {x : X} (e : OpenPartialHomeomorph X Y)
    (hx : x ∈ e.source) (h : HasTwoPieces (f ∘ e.symm) (e x)) : HasTwoPieces f x := by
  intro U hU
  obtain ⟨N, P, Q, hN, hxN, hNU, hP, hQ, hPU, hQU, hNPQ⟩ := h (e '' (U ∩ e.source))
    (e.image_mem_nhds hx (inter_mem hU (e.open_source.mem_nhds hx)))
  have hsub : e '' (U ∩ e.source) ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩; exact e.map_source hy.2
  have hmem : ∀ {z}, z ∈ e '' (U ∩ e.source) → e.symm z ∈ U := by
    rintro _ ⟨y, hy, rfl⟩; rw [e.left_inv hy.2]; exact hy.1
  have himg : ∀ {R}, R ⊆ e '' (U ∩ e.source) ∩ {z | (f ∘ e.symm) (e x) < (f ∘ e.symm) z} →
      e.symm '' R ⊆ U ∩ {y | f x < f y} := by
    rintro R hR _ ⟨z, hz, rfl⟩
    refine ⟨hmem (hR hz).1, ?_⟩
    simpa [e.left_inv hx] using (hR hz).2
  refine ⟨e.source ∩ e ⁻¹' N, e.symm '' P, e.symm '' Q, e.isOpen_inter_preimage hN, ⟨hx, hxN⟩,
    fun y hy => ?_, hP.image _ (e.continuousOn_symm.mono fun z hz => hsub (hPU hz).1),
    hQ.image _ (e.continuousOn_symm.mono fun z hz => hsub (hQU hz).1), himg hPU, himg hQU,
    fun y hy => ?_⟩
  · simpa [e.left_inv hy.1] using hmem (hNU hy.2)
  · rcases hNPQ ⟨hy.1.2, by simpa [e.left_inv hx, e.left_inv hy.1.1] using hy.2⟩ with h' | h'
    · exact Or.inl ⟨e y, h', e.left_inv hy.1.1⟩
    · exact Or.inr ⟨e y, h', e.left_inv hy.1.1⟩

end Transport

section Axis

variable {G : ℝ × ℝ → ℝ} {r δ t : ℝ}

/-- The points of a box whose whole segment to the right end lies above the level. -/
theorem isPreconnected_rightSegments (hr : 0 ≤ r)
    (htop : ∀ w ∈ Icc (-δ) δ, t < G (r, w)) :
    IsPreconnected {p : ℝ × ℝ | p ∈ Icc (-r) r ×ˢ Icc (-δ) δ ∧
      ∀ u ∈ Icc p.1 r, t < G (u, p.2)} := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · rw [show {p : ℝ × ℝ | p ∈ Icc (-r) r ×ˢ Icc (-δ) δ ∧ ∀ u ∈ Icc p.1 r, t < G (u, p.2)} = ∅ from
      eq_empty_of_forall_notMem fun p hp => by linarith [hp.1.2.1, hp.1.2.2]]
    exact isPreconnected_empty
  refine isPreconnected_of_forall (r, 0) fun p hp =>
    ⟨(fun u => (u, p.2)) '' Icc p.1 r ∪ (fun w => (r, w)) '' Icc (-δ) δ, ?_,
      Or.inr ⟨0, ⟨by linarith, hδ⟩, rfl⟩, Or.inl ⟨p.1, ⟨le_rfl, hp.1.1.2⟩, rfl⟩,
      (isPreconnected_Icc.image _ (by fun_prop)).union (r, p.2)
        ⟨r, ⟨hp.1.1.2, le_rfl⟩, rfl⟩ ⟨p.2, hp.1.2, rfl⟩
        (isPreconnected_Icc.image _ (by fun_prop))⟩
  rintro q (⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩)
  · exact ⟨⟨⟨hp.1.1.1.trans hu.1, hu.2⟩, hp.1.2⟩, fun v hv => hp.2 v ⟨hu.1.trans hv.1, hv.2⟩⟩
  · exact ⟨⟨⟨by linarith, le_rfl⟩, hw⟩, fun v hv => by
      rw [show v = r from le_antisymm hv.2 hv.1]; exact htop w hw⟩

/-- The points of a box whose whole segment to the left end lies above the level. -/
theorem isPreconnected_leftSegments (hr : 0 ≤ r)
    (hbot : ∀ w ∈ Icc (-δ) δ, t < G (-r, w)) :
    IsPreconnected {p : ℝ × ℝ | p ∈ Icc (-r) r ×ˢ Icc (-δ) δ ∧
      ∀ u ∈ Icc (-r) p.1, t < G (u, p.2)} := by
  have h := (isPreconnected_rightSegments (G := fun q => G (-q.1, q.2)) (δ := δ) (t := t) hr
    (by simpa using hbot)).image (fun q : ℝ × ℝ => (-q.1, q.2)) (by fun_prop)
  convert h using 1
  ext p
  constructor
  · intro hp
    refine ⟨(-p.1, p.2), ⟨⟨⟨?_, ?_⟩, hp.1.2⟩, fun u hu => hp.2 (-u) ⟨?_, ?_⟩⟩, by simp⟩
    · show -r ≤ -p.1; linarith [hp.1.1.2]
    · show -p.1 ≤ r; linarith [hp.1.1.1]
    · show -r ≤ -u; linarith [show u ≤ r from hu.2]
    · show -u ≤ p.1; linarith [show -p.1 ≤ u from hu.1]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, hq.1.2⟩, fun u hu => ?_⟩
    · show -r ≤ -q.1; linarith [hq.1.1.2]
    · show -q.1 ≤ r; linarith [hq.1.1.1]
    · simpa using hq.2 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

variable {D D₂ E : ℝ × ℝ → ℝ}

/-- A box about the origin in a given neighbourhood on which given eventual conditions hold. -/
theorem exists_box {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 0) :
    ∃ r > 0, Icc (-r) r ×ˢ Icc (-r) r ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / 2, by linarith, fun p hp => hsub ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  exact ⟨(abs_le.2 hp.1).trans_lt (by linarith), (abs_le.2 hp.2).trans_lt (by linarith)⟩

/-- With a positive derivative along the first axis there is one piece above. -/
theorem hasOnePiece_axis (hG : ∀ᶠ p in 𝓝 0, ContinuousAt G p)
    (hD : ∀ᶠ p in 𝓝 0, HasDerivAt (fun u => G (u, p.2)) (D p) p.1)
    (hpos : ∀ᶠ p in 𝓝 0, 0 < D p) : HasOnePiece G 0 := by
  intro U hU
  obtain ⟨r, hr, hsub⟩ := exists_box (inter_mem hU (hG.and (hD.and hpos)))
  have hmono : ∀ w ∈ Icc (-r) r, StrictMonoOn (fun u => G (u, w)) (Icc (-r) r) := fun w hw =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (hsub (mk_mem_prod hu hw)).2.2.1.continuousAt.continuousWithinAt)
      fun u hu => by
        rw [(hsub (mk_mem_prod (interior_subset hu) hw)).2.2.1.deriv]
        exact (hsub (mk_mem_prod (interior_subset hu) hw)).2.2.2
  have htop : G 0 < G (r, 0) :=
    hmono 0 ⟨by linarith, hr.le⟩ ⟨by linarith, hr.le⟩ ⟨by linarith, le_rfl⟩ hr
  have hc : ContinuousAt (fun w => G (r, w)) 0 :=
    (hsub (mk_mem_prod (a := r) (b := (0 : ℝ)) ⟨by linarith, le_rfl⟩ ⟨by linarith, hr.le⟩)).2.1
      |>.comp (f := fun w : ℝ => (r, w)) (by fun_prop)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 (hc.eventually (eventually_gt_nhds htop))
  set δ := min r (η / 2) with hδ
  have hδpos : 0 < δ := lt_min hr (by linarith)
  have htop' : ∀ w ∈ Icc (-δ) δ, G 0 < G (r, w) := fun w hw => hηsub (by
    rw [Metric.mem_ball, dist_zero_right]
    exact (abs_le.2 hw).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  have hδr : Icc (-δ) δ ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨Ioo (-r) r ×ˢ Ioo (-δ) δ, _, isOpen_Ioo.prod isOpen_Ioo,
    ⟨⟨neg_lt_zero.2 hr, hr⟩, ⟨neg_lt_zero.2 hδpos, hδpos⟩⟩,
    fun p hp => (hsub ⟨Ioo_subset_Icc_self hp.1, hδr (Ioo_subset_Icc_self hp.2)⟩).1,
    isPreconnected_rightSegments hr.le htop', fun p hp => ?_, fun p hp => ?_⟩
  · exact ⟨(hsub ⟨hp.1.1, hδr hp.1.2⟩).1, hp.2 p.1 ⟨le_rfl, hp.1.1.2⟩⟩
  · refine ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩, fun u hu => ?_⟩
    exact lt_of_lt_of_le hp.2 ((hmono p.2 (hδr (Ioo_subset_Icc_self hp.1.2))).monotoneOn
      (Ioo_subset_Icc_self hp.1.1) ⟨hp.1.1.1.le.trans hu.1, hu.2⟩ hu.1)

/-- At a critical point with positive second derivative along the first axis there are at most
two pieces above. -/
theorem hasTwoPieces_axis_convex (hG : ∀ᶠ p in 𝓝 0, ContinuousAt G p)
    (hD : ∀ᶠ p in 𝓝 0, HasDerivAt (fun u => G (u, p.2)) (D p) p.1)
    (hD₂ : ∀ᶠ p in 𝓝 0, HasDerivAt (fun u => D (u, p.2)) (D₂ p) p.1)
    (hpos : ∀ᶠ p in 𝓝 0, 0 < D₂ p) (h0 : D 0 = 0) : HasTwoPieces G 0 := by
  intro U hU
  obtain ⟨r, hr, hsub⟩ := exists_box (inter_mem hU (hG.and (hD.and (hD₂.and hpos))))
  have hDm : ∀ w ∈ Icc (-r) r, StrictMonoOn (fun u => D (u, w)) (Icc (-r) r) := fun w hw =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (hsub (mk_mem_prod hu hw)).2.2.2.1.continuousAt.continuousWithinAt)
      fun u hu => by
        rw [(hsub (mk_mem_prod (interior_subset hu) hw)).2.2.2.1.deriv]
        exact (hsub (mk_mem_prod (interior_subset hu) hw)).2.2.2.2
  have hcont : ∀ w ∈ Icc (-r) r, ContinuousOn (fun u => G (u, w)) (Icc (-r) r) := fun w hw u hu =>
    (hsub (mk_mem_prod hu hw)).2.2.1.continuousAt.continuousWithinAt
  have hconv : ∀ w ∈ Icc (-r) r, ConvexOn ℝ (Icc (-r) r) fun u => G (u, w) := fun w hw => by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (hcont w hw)
      (fun u hu => (hsub (mk_mem_prod (interior_subset hu) hw)).2.2.1.differentiableAt.differentiableWithinAt)
      ?_
    refine ((hDm w hw).monotoneOn.mono interior_subset).congr fun u hu => ?_
    exact ((hsub (mk_mem_prod (interior_subset hu) hw)).2.2.1.deriv).symm
  have h00 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hrr : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hnr : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have htop : G 0 < G (r, 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      ((hcont 0 h00).mono (Icc_subset_Icc (by linarith) le_rfl)) (fun u hu => ?_)
      ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr
    rw [interior_Icc] at hu
    rw [(hsub (mk_mem_prod (a := u) ⟨by linarith [hu.1], hu.2.le⟩ h00)).2.2.1.deriv]
    exact (show D ((0 : ℝ), (0 : ℝ)) = 0 from h0).symm.trans_lt
      (hDm 0 h00 h00 ⟨by linarith [hu.1], hu.2.le⟩ hu.1)
  have hbot : G 0 < G (-r, 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-r) 0)
      ((hcont 0 h00).mono (Icc_subset_Icc le_rfl hr.le)) (fun u hu => ?_)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    rw [interior_Icc] at hu
    rw [(hsub (mk_mem_prod (a := u) ⟨hu.1.le, by linarith [hu.2]⟩ h00)).2.2.1.deriv]
    exact (hDm 0 h00 ⟨hu.1.le, by linarith [hu.2]⟩ h00 hu.2).trans_eq
      (show D ((0 : ℝ), (0 : ℝ)) = 0 from h0)
  have hc : ∀ v ∈ Icc (-r) r, ContinuousAt (fun w => G (v, w)) 0 := fun v hv =>
    (hsub (mk_mem_prod hv h00)).2.1.comp (f := fun w : ℝ => (v, w)) (by fun_prop)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 (((hc r hrr).eventually
    (eventually_gt_nhds htop)).and ((hc (-r) hnr).eventually (eventually_gt_nhds hbot)))
  set δ := min r (η / 2) with hδ
  have hδpos : 0 < δ := lt_min hr (by linarith)
  have hends : ∀ w ∈ Icc (-δ) δ, G 0 < G (r, w) ∧ G 0 < G (-r, w) := fun w hw => hηsub (by
    rw [Metric.mem_ball, dist_zero_right]
    exact (abs_le.2 hw).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  have hδr : Icc (-δ) δ ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨Ioo (-r) r ×ˢ Ioo (-δ) δ, _, _, isOpen_Ioo.prod isOpen_Ioo,
    ⟨⟨neg_lt_zero.2 hr, hr⟩, ⟨neg_lt_zero.2 hδpos, hδpos⟩⟩,
    fun p hp => (hsub ⟨Ioo_subset_Icc_self hp.1, hδr (Ioo_subset_Icc_self hp.2)⟩).1,
    isPreconnected_rightSegments hr.le fun w hw => (hends w hw).1,
    isPreconnected_leftSegments hr.le fun w hw => (hends w hw).2,
    fun p hp => ⟨(hsub ⟨hp.1.1, hδr hp.1.2⟩).1, hp.2 p.1 ⟨le_rfl, hp.1.1.2⟩⟩,
    fun p hp => ⟨(hsub ⟨hp.1.1, hδr hp.1.2⟩).1, hp.2 p.1 ⟨hp.1.1.1, le_rfl⟩⟩, fun p hp => ?_⟩
  have hpB : p ∈ Icc (-r) r ×ˢ Icc (-δ) δ :=
    ⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩
  by_cases hall : ∀ u ∈ Icc p.1 r, G 0 < G (u, p.2)
  · exact Or.inl ⟨hpB, hall⟩
  · refine Or.inr ⟨hpB, fun v hv => ?_⟩
    obtain ⟨u, hu, hule⟩ : ∃ u ∈ Icc p.1 r, G (u, p.2) ≤ G 0 := by push Not at hall; exact hall
    by_contra hvle
    have := (hconv p.2 (hδr hpB.2)).le_max_of_mem_Icc ⟨hv.1, hv.2.trans hpB.1.2⟩
      ⟨hpB.1.1.trans hu.1, hu.2⟩ ⟨hv.2, hu.1⟩
    exact not_lt.2 (this.trans (max_le (not_lt.1 hvle) hule)) hp.2

/-- Points above a level over an interval of lines, each line being above in an interval and
lifting to nearby lines, form a preconnected set. -/
theorem isPreconnected_of_fibres {S : Set (ℝ × ℝ)} (hW : IsPreconnected (Prod.snd '' S))
    (hfib : ∀ w, IsPreconnected {u | (u, w) ∈ S})
    (hopen : ∀ p ∈ S, ∀ᶠ w in 𝓝 p.2, w ∈ Prod.snd '' S → (p.1, w) ∈ S) : IsPreconnected S := by
  intro A B hA hB hcov ⟨a, haS, haA⟩ ⟨b, hbS, hbB⟩
  by_contra hno
  have hdis : ∀ p ∈ S, p ∈ A → p ∉ B := fun p hp h1 h2 => hno ⟨p, hp, h1, h2⟩
  have hline : ∀ w, (∀ u, (u, w) ∈ S → (u, w) ∈ A) ∨ (∀ u, (u, w) ∈ S → (u, w) ∈ B) := by
    intro w
    by_contra h
    push Not at h
    obtain ⟨⟨u₁, h₁, h₁A⟩, u₂, h₂, h₂B⟩ := h
    obtain ⟨u, hu, huA, huB⟩ := hfib w ((fun u => (u, w)) ⁻¹' A) ((fun u => (u, w)) ⁻¹' B)
      (hA.preimage (by fun_prop)) (hB.preimage (by fun_prop)) (fun u hu => hcov hu)
      ⟨u₂, h₂, (hcov h₂).resolve_right h₂B⟩ ⟨u₁, h₁, (hcov h₁).resolve_left h₁A⟩
    exact hno ⟨(u, w), hu, huA, huB⟩
  have key : ∀ {O : Set (ℝ × ℝ)}, IsOpen O → ∀ p ∈ S, p ∈ O →
      ∀ᶠ w in 𝓝 p.2, w ∈ Prod.snd '' S → ∃ u, (u, w) ∈ S ∧ (u, w) ∈ O := by
    intro O hO p hp hpO
    have : ∀ᶠ w in 𝓝 p.2, (p.1, w) ∈ O :=
      (Continuous.prodMk_right p.1).continuousAt.eventually (hO.mem_nhds hpO)
    filter_upwards [hopen p hp, this] with w hw hwO hwS
    exact ⟨p.1, hw hwS, hwO⟩
  let WA := interior {w | w ∈ Prod.snd '' S → ∃ u, (u, w) ∈ S ∧ (u, w) ∈ A}
  let WB := interior {w | w ∈ Prod.snd '' S → ∃ u, (u, w) ∈ S ∧ (u, w) ∈ B}
  have hcovW : Prod.snd '' S ⊆ WA ∪ WB := by
    rintro _ ⟨p, hp, rfl⟩
    rcases hcov hp with h | h
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (key hA p hp h))
    · exact Or.inr (mem_interior_iff_mem_nhds.2 (key hB p hp h))
  obtain ⟨w, hwS, hwA, hwB⟩ := hW WA WB isOpen_interior isOpen_interior hcovW
    ⟨a.2, mem_image_of_mem _ haS, mem_interior_iff_mem_nhds.2 (key hA a haS haA)⟩
    ⟨b.2, mem_image_of_mem _ hbS, mem_interior_iff_mem_nhds.2 (key hB b hbS hbB)⟩
  obtain ⟨u₁, h₁, h₁A⟩ := interior_subset hwA hwS
  obtain ⟨u₂, h₂, h₂B⟩ := interior_subset hwB hwS
  rcases hline w with h | h
  · exact hdis _ h₂ (h u₂ h₂) h₂B
  · exact hdis _ h₁ h₁A (h u₁ h₁)

/-- Along a strictly concave family of lines with no critical point on the inner lines between
two of them, a level exceeded on both outer lines is exceeded on each line between. -/
theorem exists_lt_between (hr : 0 < r) {a b : ℝ}
    (hcont : ContinuousOn G (Icc (-r) r ×ˢ Icc a b))
    (hconc : ∀ w ∈ Icc a b, StrictConcaveOn ℝ (Icc (-r) r) fun u => G (u, w))
    (hD : ∀ p ∈ Icc (-r) r ×ˢ Icc a b, HasDerivAt (fun u => G (u, p.2)) (D p) p.1)
    (hE : ∀ p ∈ Icc (-r) r ×ˢ Icc a b, HasDerivAt (fun w => G (p.1, w)) (E p) p.2)
    (hEc : ContinuousOn E (Icc (-r) r ×ˢ Icc a b))
    (hends : ∀ w ∈ Icc a b, G (r, w) < G (0, w) ∧ G (-r, w) < G (0, w))
    (hcrit : ∀ p ∈ Icc (-r) r ×ˢ Ioo a b, D p = 0 → E p ≠ 0)
    (ha : ∃ u ∈ Icc (-r) r, t < G (u, a)) (hb : ∃ u ∈ Icc (-r) r, t < G (u, b)) :
    ∀ w ∈ Icc a b, ∃ u ∈ Icc (-r) r, t < G (u, w) := by
  intro w₀ hw₀
  by_contra hw₀'
  push Not at hw₀'
  have hab : a ≤ b := hw₀.1.trans hw₀.2
  have hrr : -r ≤ r := by linarith
  let H : ℝ → ℝ → ℝ := fun w u => G (projIcc (-r) r hrr u, projIcc a b hab w)
  have hH : Continuous (Function.uncurry H) :=
    hcont.comp_continuous
      (((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst))
      fun q => ⟨(projIcc (-r) r hrr q.2).2, (projIcc a b hab q.1).2⟩
  have hHeq : ∀ u ∈ Icc (-r) r, ∀ w ∈ Icc a b, H w u = G (u, w) := fun u hu w hw => by
    simp [H, projIcc_of_mem hrr hu, projIcc_of_mem hab hw]
  let φ : ℝ → ℝ := fun w => sSup (H w '' Icc (-r) r)
  have hφc : Continuous φ := isCompact_Icc.continuous_sSup hH
  have hne : (Icc (-r) r).Nonempty := nonempty_Icc.2 hrr
  have hmaxH : ∀ w, ∃ u ∈ Icc (-r) r, φ w = H w u ∧ ∀ v ∈ Icc (-r) r, H w v ≤ H w u := fun w =>
    isCompact_Icc.exists_sSup_image_eq_and_ge hne
      (hH.comp (Continuous.prodMk_right w)).continuousOn
  obtain ⟨w₂, hw₂, hmin⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
    (nonempty_Icc.2 hab) hφc.continuousOn
  have hφle : φ w₂ ≤ t := by
    obtain ⟨u, hu, hφu, -⟩ := hmaxH w₀
    calc φ w₂ ≤ φ w₀ := hmin hw₀
      _ = G (u, w₀) := by rw [hφu, hHeq u hu w₀ hw₀]
      _ ≤ t := hw₀' u hu
  obtain ⟨m, hm, hφm, hmmax⟩ := hmaxH w₂
  have hw₂o : w₂ ∈ Ioo a b := by
    refine ⟨hw₂.1.lt_of_ne ?_, hw₂.2.lt_of_ne ?_⟩
    · rintro rfl
      obtain ⟨u, hu, hlt⟩ := ha
      have := hmmax u hu
      rw [hHeq u hu a hw₂, ← hφm] at this
      linarith
    · rintro rfl
      obtain ⟨u, hu, hlt⟩ := hb
      have := hmmax u hu
      rw [hHeq u hu w₂ hw₂, ← hφm] at this
      linarith
  have hmaxG : ∀ v ∈ Icc (-r) r, G (v, w₂) ≤ G (m, w₂) := fun v hv => by
    simpa [hHeq v hv w₂ hw₂, hHeq m hm w₂ hw₂] using hmmax v hv
  have hmo : m ∈ Ioo (-r) r := by
    have h0 := hmaxG 0 ⟨by linarith, hr.le⟩
    refine ⟨hm.1.lt_of_ne ?_, hm.2.lt_of_ne ?_⟩
    · rintro rfl; linarith [(hends w₂ hw₂).2]
    · rintro rfl; linarith [(hends w₂ hw₂).1]
  have hDm : D (m, w₂) = 0 :=
    IsLocalMax.hasDerivAt_eq_zero
      (eventually_of_mem (Ioo_mem_nhds hmo.1 hmo.2) fun v hv => hmaxG v (Ioo_subset_Icc_self hv))
      (hD (m, w₂) ⟨hm, hw₂⟩)
  have hEm : E (m, w₂) ≠ 0 := hcrit _ ⟨hm, hw₂o⟩ hDm
  have hEat : ContinuousAt E (m, w₂) := hEc.continuousAt
    (prod_mem_nhds (Icc_mem_nhds hmo.1 hmo.2) (Icc_mem_nhds hw₂o.1 hw₂o.2))
  obtain ⟨ε, hε, hEsign⟩ := Metric.mem_nhds_iff.1
    (show {p | 0 < E p * E (m, w₂)} ∈ 𝓝 (m, w₂) from
      (hEat.mul continuousAt_const).eventually (eventually_gt_nhds (mul_self_pos.2 hEm)))
  have hout : ∀ᶠ w in 𝓝 w₂, ∀ u ∈ Icc (-r) r \ Metric.ball m ε, H w u < φ w₂ := by
    refine (isCompact_Icc.diff Metric.isOpen_ball).eventually_forall_of_forall_eventually
      fun u hu => hH.continuousAt.eventually (eventually_lt_nhds (b := φ w₂) ?_)
    show H w₂ u < φ w₂
    rw [hφm, hHeq u hu.1 w₂ hw₂, hHeq m hm w₂ hw₂]
    refine (hmaxG u hu.1).lt_of_ne fun he => hu.2 ?_
    rw [(hconc w₂ hw₂).eq_of_isMaxOn (fun v hv => (hmaxG v hv).trans he.ge)
      (fun v hv => hmaxG v hv) hu.1 hm]
    exact Metric.mem_ball_self hε
  obtain ⟨ν, hν, hνsub⟩ := Metric.mem_nhds_iff.1 (hout.and (Icc_mem_nhds hw₂o.1 hw₂o.2))
  set s : ℝ := if 0 < E (m, w₂) then w₂ - min (ν / 2) (ε / 2) else w₂ + min (ν / 2) (ε / 2)
  have hmin0 : 0 < min (ν / 2) (ε / 2) := lt_min (by linarith) (by linarith)
  have hsν : |s - w₂| < ν ∧ |s - w₂| < ε := by
    have habs : |s - w₂| = min (ν / 2) (ε / 2) := by
      simp only [s]; split <;> simp [abs_of_pos hmin0]
    rw [habs]
    exact ⟨(min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨hsout, hsI⟩ := hνsub (Metric.mem_ball.2 (by simpa [Real.dist_eq] using hsν.1))
  obtain ⟨u, hu, hφu, -⟩ := hmaxH s
  have hφge : φ w₂ ≤ H s u := hφu ▸ hmin hsI
  have hub : u ∈ Metric.ball m ε := by
    by_contra h
    exact not_lt.2 hφge (hsout u ⟨hu, h⟩)
  have hline : ∀ w ∈ uIcc w₂ s, w ∈ Icc a b ∧ 0 < E (u, w) * E (m, w₂) := fun w hw => by
    refine ⟨uIcc_subset_Icc hw₂ hsI hw, hEsign ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hub, (abs_sub_left_of_mem_uIcc hw).trans_lt hsν.2⟩
  have hmono : G (u, s) < G (u, w₂) := by
    have hc : ContinuousOn (fun w => G (u, w)) (uIcc w₂ s) :=
      fun w hw => (hE (u, w) ⟨hu, (hline w hw).1⟩).continuousAt.continuousWithinAt
    have hd : ∀ w ∈ interior (uIcc w₂ s), deriv (fun w => G (u, w)) w = E (u, w) := fun w hw =>
      (hE (u, w) ⟨hu, (hline w (interior_subset hw)).1⟩).deriv
    rcases lt_or_gt_of_ne hEm with hneg | hpos
    · refine strictAntiOn_of_deriv_neg (convex_uIcc _ _) hc (fun w hw => ?_) left_mem_uIcc
        right_mem_uIcc ?_
      · rw [hd w hw]; exact neg_of_mul_pos_left (hline w (interior_subset hw)).2 hneg.le
      · simp only [s, if_neg (not_lt.2 hneg.le)]; linarith
    · refine strictMonoOn_of_deriv_pos (convex_uIcc _ _) hc (fun w hw => ?_) right_mem_uIcc
        left_mem_uIcc ?_
      · rw [hd w hw]; exact pos_of_mul_pos_left (hline w (interior_subset hw)).2 hpos.le
      · simp only [s, if_pos hpos]; linarith
  rw [hHeq u hu s hsI, hφm, hHeq m hm w₂ hw₂] at hφge
  exact not_lt.2 ((hmaxG u hu).trans hφge) hmono

/-- At an isolated critical point with negative second derivative along the first axis there are
at most two pieces above. -/
theorem hasTwoPieces_axis_concave (hG : ∀ᶠ p in 𝓝 0, ContinuousAt G p)
    (hD : ∀ᶠ p in 𝓝 0, HasDerivAt (fun u => G (u, p.2)) (D p) p.1)
    (hD₂ : ∀ᶠ p in 𝓝 0, HasDerivAt (fun u => D (u, p.2)) (D₂ p) p.1)
    (hE : ∀ᶠ p in 𝓝 0, HasDerivAt (fun w => G (p.1, w)) (E p) p.2)
    (hEc : ∀ᶠ p in 𝓝 0, ContinuousAt E p)
    (hneg : ∀ᶠ p in 𝓝 0, D₂ p < 0) (h0 : D 0 = 0)
    (hiso : ∀ᶠ p in 𝓝 0, p ≠ 0 → D p = 0 → E p ≠ 0) : HasTwoPieces G 0 := by
  intro U hU
  obtain ⟨r, hr, hsub⟩ := exists_box
    (inter_mem hU (hG.and (hD.and (hD₂.and (hE.and (hEc.and (hneg.and hiso)))))))
  have hDm : ∀ w ∈ Icc (-r) r, StrictAntiOn (fun u => D (u, w)) (Icc (-r) r) := fun w hw =>
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => (hsub (mk_mem_prod hu hw)).2.2.2.1.continuousAt.continuousWithinAt)
      fun u hu => by
        rw [(hsub (mk_mem_prod (interior_subset hu) hw)).2.2.2.1.deriv]
        exact (hsub (mk_mem_prod (interior_subset hu) hw)).2.2.2.2.2.2.1
  have hcont : ∀ w ∈ Icc (-r) r, ContinuousOn (fun u => G (u, w)) (Icc (-r) r) := fun w hw u hu =>
    (hsub (mk_mem_prod hu hw)).2.2.1.continuousAt.continuousWithinAt
  have hconc : ∀ w ∈ Icc (-r) r, StrictConcaveOn ℝ (Icc (-r) r) fun u => G (u, w) := fun w hw =>
    StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) (hcont w hw)
      ((((hDm w hw).mono interior_subset)).congr fun u hu =>
        ((hsub (mk_mem_prod (interior_subset hu) hw)).2.2.1.deriv).symm)
  have h00 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hmax0 : ∀ u ∈ Icc (-r) r, u ≠ 0 → G (u, 0) < G 0 := by
    intro u hu hu0
    rcases lt_or_gt_of_ne hu0 with hlt | hgt
    · refine strictMonoOn_of_deriv_pos (convex_Icc (-r) 0)
        ((hcont 0 h00).mono (Icc_subset_Icc le_rfl hr.le)) (fun v hv => ?_)
        ⟨hu.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
      rw [interior_Icc] at hv
      rw [(hsub (mk_mem_prod (a := v) ⟨hv.1.le, by linarith [hv.2]⟩ h00)).2.2.1.deriv]
      exact (show D ((0 : ℝ), (0 : ℝ)) = 0 from h0).symm.trans_lt
        (hDm 0 h00 ⟨hv.1.le, by linarith [hv.2]⟩ h00 hv.2)
    · refine strictAntiOn_of_deriv_neg (convex_Icc 0 r)
        ((hcont 0 h00).mono (Icc_subset_Icc (by linarith) le_rfl)) (fun v hv => ?_)
        ⟨le_rfl, hr.le⟩ ⟨hgt.le, hu.2⟩ hgt
      rw [interior_Icc] at hv
      rw [(hsub (mk_mem_prod (a := v) ⟨by linarith [hv.1], hv.2.le⟩ h00)).2.2.1.deriv]
      exact (hDm 0 h00 h00 ⟨by linarith [hv.1], hv.2.le⟩ hv.1).trans_eq
        (show D ((0 : ℝ), (0 : ℝ)) = 0 from h0)
  have hc : ∀ v ∈ Icc (-r) r, ContinuousAt (fun w => G (v, w)) 0 := fun v hv =>
    (hsub (mk_mem_prod hv h00)).2.1.comp (f := fun w : ℝ => (v, w)) (by fun_prop)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1
    (((hc r ⟨by linarith, le_rfl⟩).eventually_lt (hc 0 h00)
      (hmax0 r ⟨by linarith, le_rfl⟩ hr.ne')).and
    ((hc (-r) ⟨le_rfl, by linarith⟩).eventually_lt (hc 0 h00)
      (hmax0 (-r) ⟨le_rfl, by linarith⟩ (by linarith))))
  set δ := min r (η / 2) with hδ
  have hδpos : 0 < δ := lt_min hr (by linarith)
  have hends : ∀ w ∈ Icc (-δ) δ, G (r, w) < G (0, w) ∧ G (-r, w) < G (0, w) := fun w hw =>
    hηsub (by
      rw [Metric.mem_ball, dist_zero_right]
      exact (abs_le.2 hw).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  have hδr : Icc (-δ) δ ⊆ Icc (-r) r :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  let S : Set ℝ → Set (ℝ × ℝ) := fun J =>
    {p | p.1 ∈ Icc (-r) r ∧ p.2 ∈ Icc (-δ) δ ∩ J ∧ G 0 < G p}
  have hSU : ∀ J, S J ⊆ U ∩ {q | G 0 < G q} := fun J p hp =>
    ⟨(hsub ⟨hp.1, hδr hp.2.1.1⟩).1, hp.2.2⟩
  have hSconn : ∀ J : Set ℝ, J.OrdConnected → 0 ∉ J → IsPreconnected (S J) := by
    intro J hJ h0J
    refine isPreconnected_of_fibres ?_ ?_ ?_
    · refine isPreconnected_iff_ordConnected.2 ⟨?_⟩
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ w hw
      have hI : Icc p.2 q.2 ⊆ Icc (-δ) δ ∩ J := fun v hv =>
        ⟨⟨hp.2.1.1.1.trans hv.1, hv.2.trans hq.2.1.1.2⟩, hJ.out hp.2.1.2 hq.2.1.2 hv⟩
      have hbox : Icc (-r) r ×ˢ Icc p.2 q.2 ⊆ Icc (-r) r ×ˢ Icc (-r) r :=
        prod_mono_right fun v hv => hδr (hI hv).1
      obtain ⟨u, hu, hlt⟩ := exists_lt_between (D := D) (E := E) (t := G 0) hr
        (fun z hz => (hsub (hbox hz)).2.1.continuousWithinAt)
        (fun v hv => hconc v (hδr (hI hv).1)) (fun z hz => (hsub (hbox hz)).2.2.1)
        (fun z hz => (hsub (hbox hz)).2.2.2.2.1)
        (fun z hz => (hsub (hbox hz)).2.2.2.2.2.1.continuousWithinAt)
        (fun v hv => hends v (hI hv).1)
        (fun z hz => (hsub (hbox ⟨hz.1, Ioo_subset_Icc_self hz.2⟩)).2.2.2.2.2.2.2 fun h =>
          h0J (by simpa [h] using (hI (Ioo_subset_Icc_self hz.2)).2))
        ⟨p.1, hp.1, hp.2.2⟩ ⟨q.1, hq.1, hq.2.2⟩ w hw
      exact ⟨(u, w), ⟨hu, hI hw, hlt⟩, rfl⟩
    · intro w
      by_cases hw : w ∈ Icc (-δ) δ ∩ J
      · have : {u | (u, w) ∈ S J} = {u ∈ Icc (-r) r | G 0 < G (u, w)} := by
          ext u; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hw, h.2⟩⟩
        rw [this]
        exact ((hconc w (hδr hw.1)).concaveOn.convex_gt (G 0)).isPreconnected
      · rw [show {u | (u, w) ∈ S J} = ∅ from eq_empty_of_forall_notMem fun u hu => hw hu.2.1]
        exact isPreconnected_empty
    · intro p hp
      have hev : ∀ᶠ w in 𝓝 p.2, G 0 < G (p.1, w) :=
        ((hsub ⟨hp.1, hδr hp.2.1.1⟩).2.1.comp (f := fun w : ℝ => (p.1, w))
          (Continuous.prodMk_right p.1).continuousAt).eventually (eventually_gt_nhds hp.2.2)
      filter_upwards [hev] with w hw
      rintro ⟨q, hq, rfl⟩
      exact ⟨hp.1, hq.2.1, hw⟩
  refine ⟨Ioo (-r) r ×ˢ Ioo (-δ) δ, S (Ioi 0), S (Iio 0), isOpen_Ioo.prod isOpen_Ioo,
    ⟨⟨neg_lt_zero.2 hr, hr⟩, ⟨neg_lt_zero.2 hδpos, hδpos⟩⟩,
    fun p hp => (hsub ⟨Ioo_subset_Icc_self hp.1, hδr (Ioo_subset_Icc_self hp.2)⟩).1,
    hSconn _ ordConnected_Ioi (lt_irrefl (0 : ℝ)), hSconn _ ordConnected_Iio (lt_irrefl (0 : ℝ)),
    hSU _, hSU _, fun p hp => ?_⟩
  rcases lt_trichotomy p.2 0 with h | h | h
  · exact Or.inr ⟨Ioo_subset_Icc_self hp.1.1, ⟨Ioo_subset_Icc_self hp.1.2, h⟩, hp.2⟩
  · exfalso
    have hlt : G 0 < G (p.1, 0) := by
      have := hp.2
      rwa [show p = (p.1, 0) from Prod.ext rfl h] at this
    rcases eq_or_ne p.1 0 with h1 | h1
    · rw [h1] at hlt; exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hmax0 p.1 (Ioo_subset_Icc_self hp.1.1) h1)
  · exact Or.inl ⟨Ioo_subset_Icc_self hp.1.1, ⟨Ioo_subset_Icc_self hp.1.2, h⟩, hp.2⟩

end Axis

section Plane

variable {F : ℝ × ℝ → ℝ} {z a : ℝ × ℝ}

/-- The squared length of a non-zero vector of the plane is not zero. -/
theorem sq_add_sq_ne_zero_of_ne_zero (ha : a ≠ 0) : a.1 ^ 2 + a.2 ^ 2 ≠ 0 := fun h =>
  ha (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1
      ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h).1)
    (pow_eq_zero_iff two_ne_zero |>.1
      ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h).2))

/-- An affine chart of the plane with a given first axis and centre. -/
noncomputable def axisChart (z a : ℝ × ℝ) (ha : a ≠ 0) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  (Homeomorph.mk
    { toFun := fun q => ((a.1 * (q.1 - z.1) + a.2 * (q.2 - z.2)) / (a.1 ^ 2 + a.2 ^ 2),
        (a.1 * (q.2 - z.2) - a.2 * (q.1 - z.1)) / (a.1 ^ 2 + a.2 ^ 2))
      invFun := fun p => z + p.1 • a + p.2 • ((-a.2, a.1) : ℝ × ℝ)
      left_inv := fun q => by
        have h := sq_add_sq_ne_zero_of_ne_zero ha
        refine Prod.ext ?_ ?_ <;> simp <;> field_simp <;> ring
      right_inv := fun p => by
        have h := sq_add_sq_ne_zero_of_ne_zero ha
        refine Prod.ext ?_ ?_ <;> simp <;> field_simp <;> ring }
    (by fun_prop) (by fun_prop)).toOpenPartialHomeomorph

/-- The centre goes to the origin. -/
theorem axisChart_centre (ha : a ≠ 0) : axisChart z a ha z = 0 := by
  simp [axisChart]

/-- The inverse chart. -/
theorem axisChart_symm_apply (ha : a ≠ 0) (p : ℝ × ℝ) :
    (axisChart z a ha).symm p = z + p.1 • a + p.2 • ((-a.2, a.1) : ℝ × ℝ) := rfl

/-- Derivatives along the axes of a function read in the chart. -/
theorem hasDerivAt_axisChart {ψ : ℝ × ℝ → ℝ} (ha : a ≠ 0) {p : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ ((axisChart z a ha).symm p)) :
    HasDerivAt (fun u => ψ ((axisChart z a ha).symm (u, p.2)))
      (fderiv ℝ ψ ((axisChart z a ha).symm p) a) p.1 ∧
    HasDerivAt (fun w => ψ ((axisChart z a ha).symm (p.1, w)))
      (fderiv ℝ ψ ((axisChart z a ha).symm p) (-a.2, a.1)) p.2 := by
  refine ⟨hψ.hasFDerivAt.comp_hasDerivAt p.1 ?_, hψ.hasFDerivAt.comp_hasDerivAt p.2 ?_⟩
  · have h1 := ((hasDerivAt_id p.1).smul_const a).const_add z
    simpa only [axisChart_symm_apply, id, one_smul] using
      h1.add_const (p.2 • ((-a.2, a.1) : ℝ × ℝ))
  · have h1 := ((hasDerivAt_id p.2).smul_const ((-a.2, a.1) : ℝ × ℝ)).const_add (z + p.1 • a)
    simpa only [axisChart_symm_apply, id, one_smul] using h1

/-- The chart carries what holds near the centre to what holds near the origin. -/
theorem eventually_axisChart {Φ : ℝ × ℝ → Prop} (ha : a ≠ 0) (h : ∀ᶠ q in 𝓝 z, Φ q) :
    ∀ᶠ p in 𝓝 0, Φ ((axisChart z a ha).symm p) := by
  have hc : Continuous fun p : ℝ × ℝ => z + p.1 • a + p.2 • ((-a.2, a.1) : ℝ × ℝ) := by fun_prop
  exact (hc.tendsto' 0 z (by simp)).eventually h

/-- Where the differential does not vanish there is one piece above. -/
theorem hasOnePiece_of_fderiv_ne_zero (hF : ContDiffAt ℝ 2 F z) (hne : fderiv ℝ F z ≠ 0) :
    HasOnePiece F z := by
  obtain ⟨a, hpos⟩ : ∃ a, 0 < fderiv ℝ F z a := by
    obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ F z a ≠ 0 := by
      by_contra! h; exact hne (ContinuousLinearMap.ext h)
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨-a, by simpa using h⟩
    · exact ⟨a, h⟩
  have ha : a ≠ 0 := fun h => by simp [h] at hpos
  have hev : ∀ᶠ q in 𝓝 z, ContDiffAt ℝ 2 F q := hF.eventually (by simp)
  refine HasOnePiece.of_chart (axisChart z a ha) trivial ?_
  rw [axisChart_centre]
  refine hasOnePiece_axis (D := fun p => fderiv ℝ F ((axisChart z a ha).symm p) a) ?_ ?_ ?_
  · filter_upwards [eventually_axisChart ha hev] with p hp
    exact hp.continuousAt.comp ((axisChart z a ha).continuousAt_symm trivial)
  · filter_upwards [eventually_axisChart ha hev] with p hp
    exact (hasDerivAt_axisChart ha (hp.differentiableAt (by simp))).1
  · exact eventually_axisChart ha ((((hF.fderiv_right (m := 1) le_rfl).continuousAt.clm_apply
      continuousAt_const).eventually (eventually_gt_nhds hpos)))

/-- At an isolated critical point with non-zero second differential there are at most two pieces
above. -/
theorem hasTwoPieces_of_isolated_critical (hF : ContDiffAt ℝ 2 F z) (h0 : fderiv ℝ F z = 0)
    (h2 : fderiv ℝ (fderiv ℝ F) z ≠ 0) (hiso : ∀ᶠ q in 𝓝 z, q ≠ z → fderiv ℝ F q ≠ 0) :
    HasTwoPieces F z := by
  obtain ⟨a, ha2⟩ : ∃ a, fderiv ℝ (fderiv ℝ F) z a a ≠ 0 := by
    by_contra! h
    refine h2 (ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_)
    have hs := hF.isSymmSndFDerivAt (by simp)
    have := h (u + v)
    simp only [map_add, add_apply, h u, h v, hs.eq v u] at this
    simp only [zero_apply]
    linarith
  have ha : a ≠ 0 := fun h => by simp [h] at ha2
  have hev : ∀ᶠ q in 𝓝 z, ContDiffAt ℝ 2 F q := hF.eventually (by simp)
  have hd1 : ∀ q, ContDiffAt ℝ 2 F q → ContDiffAt ℝ 1 (fderiv ℝ F) q := fun q hq =>
    hq.fderiv_right le_rfl
  let D : ℝ × ℝ → ℝ := fun p => fderiv ℝ F ((axisChart z a ha).symm p) a
  let D₂ : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fderiv ℝ F) ((axisChart z a ha).symm p) a a
  have hG : ∀ᶠ p in 𝓝 0, ContinuousAt (F ∘ (axisChart z a ha).symm) p := by
    filter_upwards [eventually_axisChart ha hev] with p hp
    exact hp.continuousAt.comp ((axisChart z a ha).continuousAt_symm trivial)
  have hD : ∀ᶠ p in 𝓝 0, HasDerivAt (fun u => (F ∘ (axisChart z a ha).symm) (u, p.2)) (D p) p.1 := by
    filter_upwards [eventually_axisChart ha hev] with p hp
    exact (hasDerivAt_axisChart ha (hp.differentiableAt (by simp))).1
  have hD₂ : ∀ᶠ p in 𝓝 0, HasDerivAt (fun u => D (u, p.2)) (D₂ p) p.1 := by
    filter_upwards [eventually_axisChart ha hev] with p hp
    have hd : HasFDerivAt (fun q => fderiv ℝ F q a) ((ContinuousLinearMap.apply ℝ ℝ a).comp
        (fderiv ℝ (fderiv ℝ F) ((axisChart z a ha).symm p))) ((axisChart z a ha).symm p) :=
      (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp _
        ((hd1 _ hp).differentiableAt (by simp)).hasFDerivAt
    have := (hasDerivAt_axisChart ha hd.differentiableAt).1
    rwa [hd.fderiv] at this
  have hD0 : D 0 = 0 := by
    simp only [D, axisChart_symm_apply, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, h0,
      zero_apply]
  have hsec : ContinuousAt (fun q => fderiv ℝ (fderiv ℝ F) q a a) z :=
    ((((hd1 z hF).fderiv_right (m := 0) le_rfl).continuousAt.clm_apply continuousAt_const).clm_apply
      continuousAt_const)
  refine HasTwoPieces.of_chart (axisChart z a ha) trivial ?_
  rw [axisChart_centre]
  rcases lt_or_gt_of_ne ha2 with hneg | hpos
  · refine hasTwoPieces_axis_concave (D₂ := D₂)
      (E := fun p => fderiv ℝ F ((axisChart z a ha).symm p) (-a.2, a.1)) hG hD hD₂ ?_ ?_
      (eventually_axisChart ha (hsec.eventually (eventually_lt_nhds hneg))) hD0 ?_
    · filter_upwards [eventually_axisChart ha hev] with p hp
      exact (hasDerivAt_axisChart ha (hp.differentiableAt (by simp))).2
    · filter_upwards [eventually_axisChart ha hev] with p hp
      exact ((hd1 _ hp).continuousAt.clm_apply continuousAt_const).comp
        ((axisChart z a ha).continuousAt_symm trivial)
    · filter_upwards [eventually_axisChart ha hiso] with p hp hp0 hDp hEp
      refine hp (fun h => hp0 ?_) (ContinuousLinearMap.ext fun v => ?_)
      · have := congrArg (axisChart z a ha) h
        rwa [(axisChart z a ha).right_inv trivial, axisChart_centre] at this
      · have hv : v = ((a.1 * v.1 + a.2 * v.2) / (a.1 ^ 2 + a.2 ^ 2)) • a +
            ((a.1 * v.2 - a.2 * v.1) / (a.1 ^ 2 + a.2 ^ 2)) • ((-a.2, a.1) : ℝ × ℝ) := by
          have h := sq_add_sq_ne_zero_of_ne_zero ha
          refine Prod.ext ?_ ?_ <;> simp <;> field_simp <;> ring
        rw [hv, map_add, map_smul, map_smul, show fderiv ℝ F _ a = 0 from hDp,
          show fderiv ℝ F _ (-a.2, a.1) = 0 from hEp]
        simp
  · exact hasTwoPieces_axis_convex (D₂ := D₂) hG hD hD₂
      (eventually_axisChart ha (hsec.eventually (eventually_gt_nhds hpos))) hD0

end Plane

end Manifold3.Sweep
