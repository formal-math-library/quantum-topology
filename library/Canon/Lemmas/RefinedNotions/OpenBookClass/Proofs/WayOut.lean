/-
The lower circles of a book frame and the upper halves of the belts do not cut its surface.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.ParallelCircle
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DoubledCircles
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CircleDuals

/-!
# The way out beside the lower circles

The surface of a book stays connected without the lower circles of a frame and the upper halves of
the belts of the tunnels.  The lower circle of a tunnel cuts the half of its belt in two, and the
two sides of each part are joined by a parallel of this circle.

## Main results

* `RefinedNotions.OpenBookClass.mem_upperArcs_iff`: the upper halves of the belts.
* `RefinedNotions.OpenBookClass.isPreconnected_compl_upperArcs`: the rest of the surface is connected.
* `RefinedNotions.OpenBookClass.exists_wayOut`: there are ways in the rest to every point.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Metric
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open Isotopy (IsBand)
open Manifold3.TunnelFilling (IsTunnelCharts)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- The upper halves of the belts in bands about them. -/
theorem mem_upperArcs_iff (hF : B.IsFrame F) {N : Fin B.number → ℝ × ℝ → B.Surface}
    (hN : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
      B.inclusion (N j p) = B.tunnel j (sidePoint (p.2 / 2) (Circle.exp p.1))) {x : B.Surface} :
    x ∈ upperArcs ρ B.inclusion B.band ↔
      ∃ j, ∃ s ∈ Icc (-(π / 2)) (π / 2), N j (s, 0) = x := by
  have h0 : ∀ j (s : ℝ), B.inclusion (N j (s, 0)) = B.tunnel j (sidePoint 0 (Circle.exp s)) :=
    fun j s => by simpa using hN j (s, 0) (by simp)
  have hcore : ∀ j, x ∈ range (graphCircle (B.band j.castSucc) 0) ↔ ∃ s, N j (s, 0) = x :=
    fun j => by
    rw [← graphCircle_zero_congr (hF.band_zero j.castSucc), ← WindingFrame.core,
      ← B.injective_inclusion.mem_set_image, hF.range_core]
    refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨s, hs⟩ => ⟨Circle.exp s, hs ▸ (h0 j s).symm⟩⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact ⟨s, B.injective_inclusion ((h0 j s).trans hu)⟩
  have hr : 0 < √(sideSq 0) := Real.sqrt_pos.2 (sideSq_pos (by simp))
  have him : ∀ j (s : ℝ), (ρ (B.inclusion (N j (s, 0)))).im ≤ 0 ↔ 0 ≤ Real.cos s := fun j s => by
    have h1 : (Surgery.sidePoint 0 (Circle.exp s)) 0 = √(sideSq 0) * Real.cos s := by
      simp [Surgery.sidePoint, Complex.exp_ofReal_mul_I_re]
    rw [h0, B.angle_tunnel, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      neg_nonpos, Real.sin_arctan_nonneg, h1, mul_nonneg_iff_of_pos_left hr]
  refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h2
    obtain ⟨s, rfl⟩ := (hcore j).1 hj
    refine ⟨j, Complex.arg (Circle.exp s), abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 ?_),
      B.injective_inclusion ?_⟩
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact (him j s).1 h1
    · rw [h0, h0, Circle.exp_arg]
  · rintro ⟨j, s, hs, rfl⟩
    exact ⟨(him j s).2 (Real.cos_nonneg_of_mem_Icc hs), mem_iUnion.2 ⟨j, (hcore j).2 ⟨s, rfl⟩⟩⟩

/-- The part of a strip on one side of a graph and of the line of height zero is connected. -/
theorem isPreconnected_beside_graph {f : ℝ → ℝ} {r σ : ℝ} (hf : ContinuousOn f (ball 0 r))
    (hf2 : ∀ z ∈ ball (0 : ℝ) r, |f z| < π / 2) (hσ : σ * σ = 1) (τ : ℝ) :
    IsPreconnected {p : ℝ × ℝ | p.2 ∈ ball (0 : ℝ) r ∧ 0 < τ * p.2 ∧ 0 < σ * (p.1 - f p.2) ∧
      σ * p.1 < π / 2} := by
  have hpos : ∀ z ∈ ball (0 : ℝ) r, 0 < π / 2 - σ * f z := fun z hz => by
    have h1 := abs_lt.1 (hf2 z hz)
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> linarith
  have hD : Convex ℝ (Ioo (0 : ℝ) 1 ×ˢ (ball (0 : ℝ) r ∩ (τ • LinearMap.id (R := ℝ) (M := ℝ)) ⁻¹'
      Ioi 0)) := (convex_Ioo 0 1).prod ((convex_ball 0 r).inter ((convex_Ioi 0).linear_preimage _))
  have hc : ContinuousOn (fun q : ℝ × ℝ => (f q.2 + q.1 * (σ * (π / 2) - f q.2), q.2))
      (Ioo (0 : ℝ) 1 ×ˢ (ball (0 : ℝ) r ∩ (τ • LinearMap.id (R := ℝ) (M := ℝ)) ⁻¹' Ioi 0)) := by
    have h1 := hf.comp continuousOn_snd (s := Ioo (0 : ℝ) 1 ×ˢ (ball (0 : ℝ) r ∩
      (τ • LinearMap.id (R := ℝ) (M := ℝ)) ⁻¹' Ioi 0)) fun q hq => hq.2.1
    exact (h1.add (continuousOn_fst.mul (continuousOn_const.sub h1))).prodMk continuousOn_snd
  convert hD.isPreconnected.image _ hc using 1
  refine Subset.antisymm (fun p ⟨h1, h2, h3, h4⟩ => ?_) ?_
  · have h5 := hpos _ h1
    refine ⟨(σ * (p.1 - f p.2) / (π / 2 - σ * f p.2), p.2), ⟨⟨by positivity, ?_⟩, h1, h2⟩,
      Prod.ext ?_ rfl⟩
    · rw [div_lt_one h5]
      linarith
    · have h6 : σ * (π / 2) - f p.2 = σ * (π / 2 - σ * f p.2) := by linear_combination f p.2 * hσ
      have h7 : σ * (p.1 - f p.2) / (π / 2 - σ * f p.2) * (σ * (π / 2 - σ * f p.2)) =
          σ * σ * (p.1 - f p.2) := by
        rw [mul_left_comm, div_mul_cancel₀ _ h5.ne', mul_assoc]
      simp only
      rw [h6, h7, hσ, one_mul, add_sub_cancel]
  · rintro _ ⟨⟨l, z⟩, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    have h5 := hpos z h3
    have h6 : σ * (f z + l * (σ * (π / 2) - f z) - f z) = l * (π / 2 - σ * f z) := by
      linear_combination l * (π / 2) * hσ
    exact ⟨h3, h4, h6 ▸ mul_pos h1 h5, by
      have h7 : σ * (f z + l * (σ * (π / 2) - f z)) =
        π / 2 - (1 - l) * (π / 2 - σ * f z) := by linear_combination l * (π / 2) * hσ
      rw [h7, sub_lt_self_iff]
      exact mul_pos (sub_pos.2 h2) h5⟩

/-- **The way out.**  The surface of a book stays connected without the lower circles of a frame and
the upper halves of the belts of the tunnels. -/
theorem isPreconnected_compl_upperArcs (hF : B.IsFrame F) :
    IsPreconnected ((⋃ i, range (F.lower i)) ∪ upperArcs ρ B.inclusion B.band)ᶜ := by
  have hp := Real.pi_pos
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have hφ : IsTunnelCharts (backTube B.tube).closedTube B.tunnel :=
    (closedTube_backTube B.tube).symm ▸ B.isPageTunnels.isTunnelCharts
  choose N hN hNι using fun j => exists_sideBand B.isCollar hφ B.toLevel j
  replace hNι : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
    B.inclusion (N j p) = B.tunnel j (sidePoint (p.2 / 2) (Circle.exp p.1)) := hNι
  choose f r hr hr1 hf0 hf hf2 hfL using fun j => hF.exists_upperGraph j (hN j) (hNι j)
  obtain ⟨M, hM, hM0, -, hML⟩ := exists_isBand_of_circles F.lower_isSmoothEmbedding
    (fun i j hij => F.lower_disjoint hij) isClosed_empty fun _ => disjoint_empty _
  have hH : ∀ x, x ∈ upperArcs ρ B.inclusion B.band ↔ _ := fun x => mem_upperArcs_iff hF hNι
  have hf1 : ∀ j, ∀ z ∈ ball (0 : ℝ) (r j), |f j z| < π / 2 := fun j z hz =>
    (hf2 j z hz).trans (by linarith [Real.two_le_pi])
  have h0 : ∀ j, (0 : ℝ) ∈ ball (0 : ℝ) (r j) := fun j => mem_ball_self (hr j)
  have hz1 : ∀ {j} {z : ℝ}, z ∈ ball (0 : ℝ) (r j) → |z| < 1 := fun {j z} hz =>
    (mem_ball_zero_iff.1 hz).trans_le (hr1 j)
  -- the bands about the belts are disjoint and meet the circles in few places
  have hNi : ∀ {i j} {p q : ℝ × ℝ}, |p.2| < 1 → |q.2| < 1 → N i p = N j q → i = j ∧ p.2 = q.2 :=
    fun {i j p q} hp hq e => by
    have h1 := B.eq_of_tunnel_eq (t := p.2 / 2) (by
      rw [abs_div, abs_two]
      linarith) ((hNι i p hp).symm.trans ((congrArg _ e).trans (hNι j q hq)))
    exact ⟨h1.1, by linarith [h1.2.1]⟩
  have hlast : ∀ {j} {p : ℝ × ℝ}, |p.2| < 1 →
      (N j p ∈ range (F.lower (Fin.last B.number)) ↔ Real.cos p.1 = 0) := fun {j p} hp => by
    rw [hF.mem_last_iff, hNι j p hp, B.angle_sidePoint_eq_neg_one_iff j (by
      rw [abs_div, abs_two]
      linarith), Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  let σ : Bool → ℝ := fun b => cond b 1 (-1)
  have hσ : ∀ b, σ b * σ b = 1 := fun b => by cases b <;> norm_num [σ]
  have hσs : ∀ b (s : ℝ), |σ b * s| = |s| := fun b s => by cases b <;> simp [σ]
  let C : Fin B.number × Bool → Set B.Surface := fun i =>
    (fun s => N i.1 (σ i.2 * s, 0)) '' Icc 0 (π / 2)
  let D : Fin B.number × Bool → ℝ → Set (ℝ × ℝ) := fun i τ => {p | p.2 ∈ ball (0 : ℝ) (r i.1) ∧
    0 < τ * p.2 ∧ 0 < σ i.2 * (p.1 - f i.1 p.2) ∧ σ i.2 * p.1 < π / 2}
  let O : Fin B.number × Bool → Set (ℝ × ℝ) := fun i => {p | p.2 ∈ ball (0 : ℝ) (r i.1) ∧
    0 < σ i.2 * (p.1 - f i.1 p.2) ∧ σ i.2 * p.1 < π / 2}
  have hCH : upperArcs ρ B.inclusion B.band = ⋃ i, C i := by
    ext x
    rw [hH, mem_iUnion]
    constructor
    · rintro ⟨j, s, hs, rfl⟩
      rcases le_total 0 s with h | h
      · exact ⟨(j, true), s, ⟨h, hs.2⟩, by simp [σ]⟩
      · exact ⟨(j, false), -s, ⟨neg_nonneg.2 h, by linarith [hs.1]⟩, by simp [σ]⟩
    · rintro ⟨i, s, hs, rfl⟩
      exact ⟨i.1, _, abs_le.1 (by rw [hσs, abs_of_nonneg hs.1]; exact hs.2), rfl⟩
  have hCc : ∀ i, IsClosed (C i) := fun i => (isCompact_Icc.image
    ((hN i.1).contMDiff.continuous.comp (by fun_prop))).isClosed
  -- the arcs beside the circles
  have hP : ∀ i : Fin B.number × Bool, ∃ P ⊆ M i.1.castSucc '' {p | p.2 ≠ 0 ∧ |p.2| < 1} \
      upperArcs ρ B.inclusion B.band, IsPreconnected P ∧ ∀ τ : ℝ, τ ≠ 0 →
        ∃ s ∈ Ioo (-(π / 2)) (π / 2), ∃ z ∈ ball (0 : ℝ) (r i.1), 0 < σ i.2 * (s - f i.1 z) ∧
          0 < τ * z ∧ N i.1 (s, z) ∈ P := fun i => by
    have hrange : range (fun θ => M i.1.castSucc (θ, 0)) = range (F.lower i.1.castSucc) := by
      simp only [hM0]
      exact Circle.exp_surjective.range_comp _
    obtain ⟨u, hu⟩ : N i.1 (0, 0) ∈ range (F.lower i.1.castSucc) :=
      (hfL i.1 i.1 0 ⟨by linarith, by linarith⟩ 0 (h0 i.1)).2 ⟨rfl, (hf0 i.1).symm⟩
    obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u
    refine exists_parallelArc (hN i.1) (hM _) (hCH ▸ isClosed_iUnion_of_finite hCc) (by positivity)
      (by linarith) (hr i.1) (hr1 i.1) (hf i.1).continuousOn (hf0 i.1) (fun s hs z hz => ?_)
      ((hM0 _ θ₀).trans hu) (fun θ hθ => ?_) (left_ne_zero_of_mul_eq_one (hσ i.2))
    · rw [hrange, hfL i.1 i.1 s (Ioo_subset_Icc_self hs) z hz, and_iff_right rfl]
    · obtain ⟨j, s, hs, e⟩ := (hH _).1 hθ
      obtain ⟨h1, h2⟩ := (hfL j i.1 s hs 0 (h0 j)).1 (by
        rw [e, ← hrange]
        exact mem_range_self θ)
      rw [← e, h2, hf0, h1]
  choose P hPs hPc hPm using hP
  have hD1 : ∀ i, ∀ p ∈ O i, p.1 ∈ Ioo (-(π / 2)) (π / 2) := fun i p hp => by
    have h1 := abs_lt.1 (hf1 i.1 p.2 hp.1)
    have h2 := hp.2.1
    have h3 := hp.2.2
    rcases mul_self_eq_one_iff.1 (hσ i.2) with h | h <;> rw [h] at h2 h3 <;>
      constructor <;> linarith
  have hDO : ∀ i τ, D i τ ⊆ O i := fun i τ p hp => ⟨hp.1, hp.2.2⟩
  have hDU : ∀ i (τ : ℝ), N i.1 '' D i τ ⊆ (⋃ j, range (F.lower j))ᶜ \ ⋃ j, C j := by
    rintro i τ _ ⟨p, hp, rfl⟩
    have h1 := hz1 hp.1
    have h2 := hD1 i p (hDO i τ hp)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      induction j using Fin.lastCases with
      | last => exact (Real.cos_pos_of_mem_Ioo h2).ne' ((hlast h1).1 hj)
      | cast j =>
        have h3 := ((hfL i.1 j p.1 (Ioo_subset_Icc_self h2) p.2 hp.1).1 hj).2
        have h4 := hp.2.2.1
        rw [h3, sub_self, mul_zero] at h4
        exact lt_irrefl 0 h4
    · rw [← hCH, hH] at h
      obtain ⟨j, s, -, e⟩ := h
      have h3 := hp.2.1
      rw [← (hNi (by simp) h1 e).2, mul_zero] at h3
      exact lt_irrefl 0 h3
  have hDP : ∀ i (τ : ℝ), τ ≠ 0 → (N i.1 '' D i τ ∩ P i).Nonempty := fun i τ hτ => by
    obtain ⟨s, hs, z, hz, h1, h2, h3⟩ := hPm i τ hτ
    exact ⟨_, ⟨(s, z), ⟨hz, h2, h1, by
      refine (le_abs_self _).trans_lt ?_
      rw [hσs]
      exact abs_lt.2 hs⟩, rfl⟩, h3⟩
  have hDc : ∀ i (τ : ℝ), IsPreconnected (N i.1 '' D i τ) := fun i τ =>
    (isPreconnected_beside_graph (hf i.1).continuousOn (hf1 i.1) (hσ i.2) τ).image _
      (hN i.1).contMDiff.continuous.continuousOn
  rw [compl_union, ← Set.sdiff_eq, hCH]
  refine isPreconnected_sdiff_iUnion_of_sides (O := fun i => N i.1 '' O i)
    (T := fun i => N i.1 '' D i 1 ∪ (P i ∪ N i.1 '' D i (-1))) F.lower_isPreconnected hCc
    (fun i => (hN i.1).isOpen_image ?_ fun p hp => hz1 hp.1) ?_
    (fun i => (hDc i 1).union' ((hDP i 1 one_ne_zero).mono (inter_subset_inter_right _
      subset_union_left)) ((hPc i).union' (inter_comm _ _ ▸ hDP i (-1) (by norm_num)) (hDc i _)))
    (fun i => union_subset (hDU i 1) (union_subset ?_ (hDU i _))) ?_
  · have h1 := ((continuousOn_const (c := σ i.2)).mul (continuousOn_fst.sub
      ((hf i.1).continuousOn.comp continuousOn_snd fun p hp => hp))).isOpen_inter_preimage
      (isOpen_ball.preimage continuous_snd) (isOpen_Ioi (a := (0 : ℝ)))
    convert h1.inter (isOpen_lt (show Continuous fun p : ℝ × ℝ => σ i.2 * p.1 by fun_prop)
      (continuous_const (y := π / 2))) using 1
    ext p
    exact and_assoc.symm
  · rintro i _ ⟨hx, s, hs, rfl⟩
    have h1 : σ i.2 * s ∈ Icc (-(π / 2)) (π / 2) :=
      abs_le.1 (by rw [hσs, abs_of_nonneg hs.1]; exact hs.2)
    have h2 : s ≠ 0 := by
      rintro rfl
      exact hx (mem_iUnion.2 ⟨_, (hfL i.1 i.1 _ h1 0 (h0 i.1)).2 ⟨rfl, by rw [hf0, mul_zero]⟩⟩)
    have h3 : s ≠ π / 2 := by
      rintro rfl
      refine hx (mem_iUnion.2 ⟨_, (hlast (by simp)).2 ?_⟩)
      rw [← Real.cos_abs, hσs, Real.cos_abs, Real.cos_pi_div_two]
    refine ⟨(σ i.2 * s, 0), ⟨h0 i.1, ?_, ?_⟩, rfl⟩
    · rw [hf0, sub_zero, ← mul_assoc, hσ, one_mul]
      exact hs.1.lt_of_ne' h2
    · rw [← mul_assoc, hσ, one_mul]
      exact hs.2.lt_of_ne h3
  · intro x hx
    obtain ⟨⟨p, hp, rfl⟩, hxH⟩ := hPs i hx
    refine ⟨fun h => ?_, hCH ▸ hxH⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hp.1 ((hML _ j p hp.2).1 hj).2
  · rintro i _ ⟨⟨-, p, hp, rfl⟩, hxC⟩
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact Or.inr (Or.inr ⟨p, ⟨hp.1, by linarith, hp.2⟩, rfl⟩)
    · have h1 := hp.2.1
      rw [h, hf0, sub_zero] at h1
      refine absurd ⟨σ i.2 * p.1, ⟨h1.le, hp.2.2.le⟩, ?_⟩ hxC
      simp only
      rw [← mul_assoc, hσ, one_mul, ← h]
    · exact Or.inl ⟨p, ⟨hp.1, by linarith, hp.2⟩, rfl⟩

/-- **A way out to a given point** from a connected set off the lower circles and the upper halves
of the belts. -/
theorem exists_wayOut (hF : B.IsFrame F) {w : B.Surface} {C : Set B.Surface} (hC : IsCompact C)
    (hCc : IsConnected C)
    (hCd : insert w C ⊆ ((⋃ i, range (F.lower i)) ∪ upperArcs ρ B.inclusion B.band)ᶜ) :
    ∃ P, IsCompact P ∧ IsPreconnected P ∧ insert w C ⊆ P ∧
      P ⊆ ((⋃ i, range (F.lower i)) ∪ upperArcs ρ B.inclusion B.band)ᶜ := by
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : LocallyPathConnectedSpace B.Surface := ChartedSpace.locallyPathConnectedSpace ℂ _
  have hcl : IsClosed (upperArcs ρ B.inclusion B.band) := by
    have hφ : IsTunnelCharts (backTube B.tube).closedTube B.tunnel :=
      (closedTube_backTube B.tube).symm ▸ B.isPageTunnels.isTunnelCharts
    choose N hN hNι using fun j => exists_sideBand B.isCollar hφ B.toLevel j
    have h1 : upperArcs ρ B.inclusion B.band =
        ⋃ j, (fun s => N j (s, 0)) '' Icc (-(π / 2)) (π / 2) := by
      ext x
      rw [mem_upperArcs_iff hF hNι, mem_iUnion]
      rfl
    rw [h1]
    exact isClosed_iUnion_of_finite fun j => (isCompact_Icc.image
      ((hN j).contMDiff.continuous.comp (by fun_prop))).isClosed
  have hU : IsOpen ((⋃ i, range (F.lower i)) ∪ upperArcs ρ B.inclusion B.band)ᶜ :=
    ((isClosed_iUnion_of_finite fun i => (isCompact_range
      (F.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed).union hcl).isOpen_compl
  obtain ⟨q, hq⟩ := hCc.nonempty
  obtain ⟨hw, hC'⟩ := insert_subset_iff.1 hCd
  obtain ⟨γ, hγ⟩ := ((hU.isConnected_iff_isPathConnected.1 ⟨⟨w, hw⟩,
    isPreconnected_compl_upperArcs hF⟩).joinedIn w hw q (hC' hq))
  refine ⟨range γ ∪ C, (isCompact_range γ.continuous).union hC, (isPreconnected_range
    γ.continuous).union q ⟨1, γ.target⟩ hq hCc.isPreconnected, insert_subset (Or.inl ⟨0, γ.source⟩)
      subset_union_right, union_subset (range_subset_iff.2 hγ) hC'⟩

end RefinedNotions.OpenBookClass

end
