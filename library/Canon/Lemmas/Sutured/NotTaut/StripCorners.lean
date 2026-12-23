/-
The corners of a function supported in one finger.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.NotTaut.FingerDomains

/-!
# Corners of functions supported in one finger

Let a function be constant on the regions of the two families of a finger system and vanish off
one finger.  At a crossing that is not the end of a segment of that finger its corners vanish.
At the two ends of a segment only the two quarters inside the finger count, and these belong to
the rectangles before and beyond the level, so the two corners have the same absolute value, the
difference of the values in these rectangles.

## Main results

* `Sutured.natAbs_alternatingSum_of_sides`: the corner of a function that vanishes on one side
  of the second axis.
* `Sutured.alternatingSum_eq_zero_of_notMem`: no corner outside a closed set off which the
  function vanishes.
* `Sutured.FingerSystem.alternatingSum_eq_zero`, `natAbs_alternatingSum_edge`: the corners of
  a function supported in a finger.
* `Sutured.FingerSystem.points_eq_of_class_in_strip`: a class supported in a finger moves the
  point on the pushed circle along one segment and fixes the other points.
-/

open Set Metric Filter Topology
open FloerAnalysis FloerAnalysis.CornerChart HeegaardFloer
open Manifold3 (IsCrossingChart mem_sector_iff exists_mem_sector_inter_ball circleSet
  re_ne_zero_of_mem_sector im_ne_zero_of_mem_sector)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

/-- A function on a disc whose zeros are those of a real linear form and which takes both signs
has on each side of the line one sign, different on the two sides. -/
theorem exists_sign_of_zeros {r : ℝ} (L : ℂ →L[ℝ] ℝ) {F : ℂ → ℝ}
    (hF : ContinuousOn F (ball 0 r)) (h0 : ∀ w ∈ ball (0 : ℂ) r, F w = 0 ↔ L w = 0)
    (hp : ∃ w ∈ ball (0 : ℂ) r, 0 < F w) (hn : ∃ w ∈ ball (0 : ℂ) r, F w < 0) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ w ∈ ball (0 : ℂ) r, L w ≠ 0 → 0 < e * L w * F w := by
  obtain ⟨a, ha, haF⟩ := hp
  obtain ⟨b, hb, hbF⟩ := hn
  have hLa : L a ≠ 0 := fun h => haF.ne' ((h0 a ha).2 h)
  have hLb : L b ≠ 0 := fun h => hbF.ne ((h0 b hb).2 h)
  have hone : ∀ s : ℝ, ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, 0 < s * L z → 0 < s * L w →
      0 < F z * F w := fun s z hz w hw hzs hws =>
    mul_pos_of_isPreconnected
      (((convex_ball 0 r).inter
        (convex_halfSpace_gt (s • L).toLinearMap.isLinear 0)).isPreconnected)
      (hF.mono inter_subset_left) (fun x hx h => by
        have := (h0 x hx.1).1 h
        simpa [this] using hx.2)
      ⟨hz, by simpa using hzs⟩ ⟨hw, by simpa using hws⟩
  obtain ⟨e, he, hea⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * L a := by
    rcases lt_or_gt_of_ne hLa with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have heb : 0 < -e * L b := by
    by_contra h
    have h' : 0 < e * L b := lt_of_le_of_ne (by linarith) (mul_ne_zero (by
      rcases he with rfl | rfl <;> norm_num) hLb).symm
    nlinarith [hone e a ha b hb hea h']
  refine ⟨e, he, fun w hw hLw => ?_⟩
  rcases lt_or_gt_of_ne (mul_ne_zero (by rcases he with rfl | rfl <;> norm_num : e ≠ 0) hLw)
    with h | h
  · have h1 := hone (-e) b hb w hw heb (by linarith)
    have hFw : F w < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg h hFw
  · have h1 := hone e a ha w hw hea h
    exact mul_pos h (by nlinarith)

variable {S : Type*} [TopologicalSpace S] {A B : Set S} {p : S}
  {c : OpenPartialHomeomorph (univ : Set S) ℂ} {f : S → ℤ}

/-- The points of a small quarter of a crossing chart carry the value at its middle. -/
theorem exists_mem_ball_apply_eq
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hc : IsCrossingChart univ A B p c) {r : ℝ} (hr : 0 < r) (j : ZMod 4) :
    ∃ w ∈ ball (0 : ℂ) r, w ∈ sector j ∧ (c.symm w : S) ∉ A ∪ B ∧
      f (quadrantPoint c j) = f (c.symm w : S) := by
  obtain ⟨w, hwj, hwr⟩ := exists_mem_sector_inter_ball j hr
  refine ⟨w, hwr, hwj, fun h => ?_, (apply_eq_quadrantPoint hf hc hwj).symm⟩
  exact ((hc.cornerSet_subset j) ⟨w, hwj, rfl⟩).2 h

/-- The centre of a crossing chart has small discs in a given neighbourhood of the point. -/
theorem exists_ball_subset (hc : IsCrossingChart univ A B p c) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ r > 0, r ≤ 1 ∧ ∀ w ∈ ball (0 : ℂ) r, (c.symm w : S) ∈ U := by
  have h0 : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have ht : Tendsto (fun w => (c.symm w : S)) (𝓝 0) (𝓝 p) := by
    have h := (continuous_subtype_val.tendsto _).comp (c.continuousAt_symm h0).tendsto
    rwa [hc.2.1] at h
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (ht hU)
  exact ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun w hw =>
    hεU (ball_subset_ball (min_le_left _ _) hw)⟩

/-- No corner at a point outside a closed set off which the function vanishes. -/
theorem alternatingSum_eq_zero_of_notMem
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hc : IsCrossingChart univ A B p c) {K : Set S} (hK : IsClosed K) (hp : p ∉ K)
    (hoff : ∀ x ∉ A ∪ B, x ∉ K → f x = 0) : alternatingSum f c = 0 := by
  obtain ⟨r, hr, -, hrU⟩ := exists_ball_subset hc (hK.isOpen_compl.mem_nhds hp)
  have h : ∀ j, f (quadrantPoint c j) = 0 := fun j => by
    obtain ⟨w, hw, -, hwAB, he⟩ := exists_mem_ball_apply_eq hf hc hr j
    rw [he, hoff _ hwAB (hrU w hw)]
  simp [alternatingSum, h]

/-- Near the crossing let `A` be the zeros of `u` and `B` those of `v`, both changing sign where
the other is not zero, and let the function vanish for negative `v` and be `mp`, `mm` by the sign
of `u` for positive `v`.  The absolute value of its corner is that of `mp - mm`. -/
theorem natAbs_alternatingSum_of_sides
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hc : IsCrossingChart univ A B p c) {U : Set S} (hU : U ∈ 𝓝 p) {u v : S → ℝ}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U) (hA : ∀ x ∈ U, x ∈ A ↔ u x = 0)
    (hB : ∀ x ∈ U, x ∈ B ↔ v x = 0)
    (hsu : ∀ x ∈ U, u x = 0 → v x ≠ 0 → ∀ W ∈ 𝓝 x, (∃ y ∈ W, 0 < u y) ∧ ∃ y ∈ W, u y < 0)
    (hsv : ∀ x ∈ U, v x = 0 → u x ≠ 0 → ∀ W ∈ 𝓝 x, (∃ y ∈ W, 0 < v y) ∧ ∃ y ∈ W, v y < 0)
    {mp mm : ℤ} (hout : ∀ x ∈ U, x ∉ A ∪ B → v x < 0 → f x = 0)
    (hplus : ∀ x ∈ U, x ∉ A ∪ B → 0 < v x → 0 < u x → f x = mp)
    (hminus : ∀ x ∈ U, x ∉ A ∪ B → 0 < v x → u x < 0 → f x = mm) :
    (alternatingSum f c).natAbs = (mp - mm).natAbs := by
  obtain ⟨r, hr, hr1, hrU⟩ := exists_ball_subset hc hU
  have hsub : ball (0 : ℂ) r ⊆ c.target := by rw [hc.1]; exact ball_subset_ball hr1
  have hcont : ∀ {g : S → ℝ}, ContinuousOn g U →
      ContinuousOn (fun w => g (c.symm w : S)) (ball (0 : ℂ) r) := fun hg =>
    hg.comp (continuous_subtype_val.comp_continuousOn (c.continuousOn_symm.mono hsub)) hrU
  have hzu : ∀ w ∈ ball (0 : ℂ) r, u (c.symm w : S) = 0 ↔ w.im = 0 := fun w hw => by
    rw [← hA _ (hrU w hw), (hc.2.2 w (ball_subset_ball hr1 hw)).1]
  have hzv : ∀ w ∈ ball (0 : ℂ) r, v (c.symm w : S) = 0 ↔ w.re = 0 := fun w hw => by
    rw [← hB _ (hrU w hw), (hc.2.2 w (ball_subset_ball hr1 hw)).2]
  have hopen : IsOpen ((fun w => (c.symm w : S)) '' ball (0 : ℂ) r) := by
    have h := (isOpen_univ (X := S)).isOpenMap_subtype_val _
      (c.isOpen_image_symm_of_subset_target isOpen_ball hsub)
    rwa [image_image] at h
  have hboth : ∀ {g : S → ℝ} (w : ℂ), w ∈ ball (0 : ℂ) r →
      (∀ W ∈ 𝓝 (c.symm w : S), (∃ y ∈ W, 0 < g y) ∧ ∃ y ∈ W, g y < 0) →
      (∃ z ∈ ball (0 : ℂ) r, 0 < g (c.symm z : S)) ∧
        ∃ z ∈ ball (0 : ℂ) r, g (c.symm z : S) < 0 := by
    intro g w hw h
    obtain ⟨⟨_, ⟨z, hz, rfl⟩, hz'⟩, _, ⟨z', hz'', rfl⟩, hz'''⟩ :=
      h _ (hopen.mem_nhds ⟨w, hw, rfl⟩)
    exact ⟨⟨z, hz, hz'⟩, z', hz'', hz'''⟩
  have hreal : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have himag : ((r / 2 : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, ← mem_ball_zero_iff]
    exact hreal
  obtain ⟨hup, hun⟩ := hboth (g := u) _ hreal (hsu _ (hrU _ hreal) ((hzu _ hreal).2 (by simp))
    (mt (hzv _ hreal).1 (by simp; linarith)))
  obtain ⟨hvp, hvn⟩ := hboth (g := v) _ himag (hsv _ (hrU _ himag) ((hzv _ himag).2 (by simp))
    (mt (hzu _ himag).1 (by simp; linarith)))
  obtain ⟨e₁, he₁, h₁⟩ := exists_sign_of_zeros Complex.imCLM (hcont hu) hzu hup hun
  obtain ⟨e₂, he₂, h₂⟩ := exists_sign_of_zeros Complex.reCLM (hcont hv) hzv hvp hvn
  simp only [Complex.imCLM_apply] at h₁
  simp only [Complex.reCLM_apply] at h₂
  choose w hwr hwj hwAB hwf using fun j => exists_mem_ball_apply_eq hf hc hr j
  have hval : ∀ j, f (quadrantPoint c j) =
      if 0 < e₂ * (-1 : ℝ) ^ ((j.val + 1) / 2) then
        (if 0 < e₁ * (-1 : ℝ) ^ (j.val / 2) then mp else mm) else 0 := by
    intro j
    obtain ⟨-, hre, him⟩ := (mem_sector_iff j _).1 (hwj j)
    have hu' := h₁ _ (hwr j) (im_ne_zero_of_mem_sector (hwj j))
    have hv' := h₂ _ (hwr j) (re_ne_zero_of_mem_sector (hwj j))
    have hsign : ∀ {e s x F : ℝ}, (e = 1 ∨ e = -1) → (s = 1 ∨ s = -1) → 0 < s * x →
        0 < e * x * F → (0 < F ↔ 0 < e * s) ∧ (F < 0 ↔ ¬ 0 < e * s) := by
      intro e s x F he hs h h'
      have hF : 0 < e * s * F := by nlinarith [mul_pos h h', mul_self_nonneg x]
      rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;>
        refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, ⟨fun _ => ?_, fun _ => ?_⟩⟩ <;> linarith
    obtain ⟨hup, hun⟩ := hsign he₁ (neg_one_pow_eq_or ℝ _) him hu'
    obtain ⟨hvp, hvn⟩ := hsign he₂ (neg_one_pow_eq_or ℝ _) hre hv'
    rw [hwf j]
    split_ifs with hV hUp
    · exact hplus _ (hrU _ (hwr j)) (hwAB j) (hvp.2 hV) (hup.2 hUp)
    · exact hminus _ (hrU _ (hwr j)) (hwAB j) (hvp.2 hV) (hun.2 hUp)
    · exact hout _ (hrU _ (hwr j)) (hwAB j) (hvn.2 hV)
  simp only [alternatingSum, hval, show (0 : ZMod 4).val = 0 from rfl,
    show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl]
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> norm_num <;> omega

namespace FingerSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}
  (F : FingerSystem E Pl Pu)

/-- The crossings in a closed finger are the ends of its segments. -/
theorem mem_edges_of_mem_closedStrip {C : Fin F.count} {x : E.Surface}
    (hx : x ∈ F.chart C '' closedFingerStrip) (hA : x ∈ circleSet E.lower)
    (hB : x ∈ circleSet E.upper) : ∃ t ∈ F.levels C, ∃ b, F.edge C t b = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hbox := closedStrip_subset_fingerBox hz
  have ht := (F.mem_lower C z hbox).1 hA
  obtain ⟨j, hj⟩ := mem_iUnion.1 hB
  obtain ⟨-, hg⟩ := (F.mem_upper C z hbox j).1 hj
  obtain ⟨h0, h1⟩ := F.levels_subset C ht
  rcases (fingerProfile_eq_iff (c := z.re) ⟨h0, by linarith⟩).1 hg.symm with h | h
  · exact ⟨z.re, ht, false, congrArg (F.chart C) (Complex.ext rfl h.symm)⟩
  · exact ⟨z.re, ht, true, congrArg (F.chart C) (Complex.ext rfl h.symm)⟩

/-- A function that is constant on the regions is constant on the part of a finger between two
levels. -/
theorem apply_eq_of_between {C : Fin F.count} {f : E.Surface → ℤ}
    (hf : ∀ x ∉ circleSet E.lower ∪ circleSet E.upper,
      ∀ y ∈ connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ x, f y = f x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : ∀ s ∈ Ioo a b, s ∉ F.levels C) {z : ℂ}
    (hz : z.re ∈ Ioo a b) (hz' : z.re < fingerProfile z.im) {x₀ : ℝ} (hx : x₀ ∈ Ioo a b) :
    f (F.chart C z) = f (F.chart C x₀) := by
  set P : Set ℂ := {w | w.re ∈ Ioo a b ∧ w.re < fingerProfile w.im} with hP
  have hstrip : P ⊆ fingerBox := fun w hw => closedStrip_subset_fingerBox
    (fingerStrip_subset ⟨(ha.trans_lt hw.1.1).le, hw.2⟩)
  have hoff : F.chart C '' P ⊆ (circleSet E.lower ∪ circleSet E.upper)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ (h | h)
    · exact hab _ hw.1 ((F.mem_lower C w (hstrip hw)).1 h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hw.2.ne ((F.mem_upper C w (hstrip hw) j).1 hj).2
  have hmono : ∀ {y y' : ℝ}, y' ^ 2 ≤ y ^ 2 → fingerProfile y ≤ fingerProfile y' := fun h => by
    unfold fingerProfile
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (expNegInvGlue.monotone (by linarith)) (Real.exp_pos 1).le) (by norm_num)
  have h1 : segment ℝ z (z.re : ℂ) ⊆ P := by
    rintro w ⟨u, v, hu, hv, huv, rfl⟩
    have hre : (u • z + v • (z.re : ℂ)).re = z.re := by simp [← add_mul, huv]
    have him : (u • z + v • (z.re : ℂ)).im = u * z.im := by simp
    refine ⟨by rw [hre]; exact hz, ?_⟩
    rw [hre, him]
    refine hz'.trans_le (hmono ?_)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hu (by linarith))
  have h2 : segment ℝ (z.re : ℂ) (x₀ : ℂ) ⊆ P := by
    rintro w ⟨u, v, hu, hv, huv, rfl⟩
    have hre : (u • (z.re : ℂ) + v • (x₀ : ℂ)).re = u * z.re + v * x₀ := by simp
    have him : (u • (z.re : ℂ) + v • (x₀ : ℂ)).im = 0 := by simp
    have hI : u * z.re + v * x₀ ∈ Ioo a b := (convex_Ioo a b) hz hx hu hv huv
    refine ⟨by rw [hre]; exact hI, ?_⟩
    rw [hre, him, fingerProfile_zero]
    linarith [hI.2]
  have hconn : IsPreconnected (F.chart C '' (segment ℝ z (z.re : ℂ) ∪
      segment ℝ (z.re : ℂ) (x₀ : ℂ))) :=
    ((convex_segment _ _).isPreconnected.union (z.re : ℂ) (right_mem_segment ℝ _ _)
      (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected).image _
      ((F.isDisc C).contMDiffOn.continuousOn.mono ((union_subset h1 h2).trans hstrip))
  exact (hf _ (hoff ⟨z, h1 (left_mem_segment ℝ _ _), rfl⟩) _
    (hconn.subset_connectedComponentIn ⟨z, Or.inl (left_mem_segment ℝ _ _), rfl⟩
      ((image_mono (union_subset h1 h2)).trans hoff)
      ⟨_, Or.inr (right_mem_segment ℝ _ _), rfl⟩)).symm

/-- Outside the ends of the segments of a finger a function supported in it has no corners. -/
theorem alternatingSum_eq_zero {C : Fin F.count} {f : E.Surface → ℤ}
    (hf : ∀ x ∉ circleSet E.lower ∪ circleSet E.upper,
      ∀ y ∈ connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ x, f y = f x)
    (hoff : ∀ x ∉ circleSet E.lower ∪ circleSet E.upper, x ∉ F.strip C → f x = 0)
    {p : E.Surface} {c : OpenPartialHomeomorph (univ : Set E.Surface) ℂ}
    (hc : IsCrossingChart univ (circleSet E.lower) (circleSet E.upper) p c)
    (hA : p ∈ circleSet E.lower) (hB : p ∈ circleSet E.upper)
    (hp : ∀ t ∈ F.levels C, ∀ b, F.edge C t b ≠ p) : alternatingSum f c = 0 := by
  refine alternatingSum_eq_zero_of_notMem hf hc (F.isClosed_closedStrip C) (fun h => ?_)
    fun x hx hxK => hoff x hx fun h => hxK (image_mono fingerStrip_subset h)
  obtain ⟨t, ht, b, hb⟩ := F.mem_edges_of_mem_closedStrip h hA hB
  exact hp t ht b hb

/-- At both ends of a segment of a finger a function supported in it has corners of one absolute
value. -/
theorem natAbs_alternatingSum_edge {C : Fin F.count} {f : E.Surface → ℤ}
    (hf : ∀ x ∉ circleSet E.lower ∪ circleSet E.upper,
      ∀ y ∈ connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ x, f y = f x)
    (hoff : ∀ x ∉ circleSet E.lower ∪ circleSet E.upper, x ∉ F.strip C → f x = 0)
    {t : ℝ} (ht : t ∈ F.levels C) :
    ∃ n : ℕ, ∀ b, ∀ c : OpenPartialHomeomorph (univ : Set E.Surface) ℂ,
      IsCrossingChart univ (circleSet E.lower) (circleSet E.upper) (F.edge C t b) c →
        (alternatingSum f c).natAbs = n := by
  classical
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball t ε ⊆ Ioo 0 1 ∩ (↑((F.levels C).erase t) : Set ℝ)ᶜ :=
    Metric.mem_nhds_iff.1 <| inter_mem (isOpen_Ioo.mem_nhds (F.levels_subset C ht))
      (((F.levels C).erase t).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
  rw [Real.ball_eq_Ioo] at hball
  have hlev : ∀ s ∈ Ioo (t - ε) (t + ε), s ∈ F.levels C → s = t := fun s hs h => by
    by_contra hne
    exact (hball hs).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, h⟩))
  have ht0 : 0 ≤ t - ε := by
    by_contra h
    linarith [(hball (a := 0) ⟨by linarith, by linarith [(F.levels_subset C ht).1]⟩).1.1]
  have ht1 : t + ε ≤ 1 := by
    by_contra h
    linarith [(hball (a := 1) ⟨by linarith [(F.levels_subset C ht).2], by linarith⟩).1.2]
  refine ⟨(f (F.chart C ((t + ε / 2 : ℝ) : ℂ)) - f (F.chart C ((t - ε / 2 : ℝ) : ℂ))).natAbs,
    fun b c hc => ?_⟩
  set V : Set ℂ := fingerBox ∩ {z | z.re ∈ Ioo (t - ε) (t + ε)} with hVdef
  have hV : IsOpen V := isOpen_fingerBox.inter (isOpen_Ioo.preimage Complex.continuous_re)
  set g := Function.invFunOn (F.chart C) fingerBox
  have hg : ∀ z ∈ V, g (F.chart C z) = z := fun z hz => F.leftInvOn_coordinate C hz.1
  have hgc : ContinuousOn g (F.chart C '' V) :=
    (F.continuousOn_coordinate C).mono (image_mono inter_subset_left)
  have hmove : ∀ z ∈ V, ∀ W ∈ 𝓝 (F.chart C z), ∃ δ > 0, z + (δ : ℝ) ∈ V ∧ z - (δ : ℝ) ∈ V ∧
      F.chart C (z + (δ : ℝ)) ∈ W ∧ F.chart C (z - (δ : ℝ)) ∈ W := by
    intro z hz W hW
    have hpre : V ∩ F.chart C ⁻¹' W ∈ 𝓝 z := inter_mem (hV.mem_nhds hz)
      (((F.isDisc C).contMDiffOn.continuousOn.continuousAt
        (isOpen_fingerBox.mem_nhds hz.1)).preimage_mem_nhds hW)
    obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 hpre
    have hm : z + (ρ / 2 : ℝ) ∈ ball z ρ ∧ z - (ρ / 2 : ℝ) ∈ ball z ρ := by
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_sub_cancel_left, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ρ / 2)]
      exact ⟨by linarith, by linarith⟩
    exact ⟨ρ / 2, by positivity, (hρW hm.1).1, (hρW hm.2).1, (hρW hm.1).2, (hρW hm.2).2⟩
  have hedge : (⟨t, if b then -fingerHeight t else fingerHeight t⟩ : ℂ) ∈ V :=
    ⟨F.edgePoint_mem_fingerBox ht b, show t ∈ Ioo _ _ from ⟨by linarith, by linarith⟩⟩
  refine natAbs_alternatingSum_of_sides hf hc
    (((F.isDisc C).isOpen_image hV inter_subset_left).mem_nhds ⟨_, hedge, rfl⟩)
    (u := fun x => (g x).re - t) (v := fun x => fingerProfile (g x).im - (g x).re)
    ((Complex.continuous_re.comp_continuousOn hgc).sub continuousOn_const)
    ((contDiff_fingerProfile.continuous.comp_continuousOn
      (Complex.continuous_im.comp_continuousOn hgc)).sub
      (Complex.continuous_re.comp_continuousOn hgc)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [F.mem_lower C z hz.1, hg z hz, sub_eq_zero]
    exact ⟨hlev _ hz.2, fun h => h ▸ ht⟩
  · rintro _ ⟨z, hz, rfl⟩
    simp only [hg z hz, sub_eq_zero]
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨F.arc C, (F.mem_upper C z hz.1 _).2 ⟨rfl, h.symm⟩⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact ((F.mem_upper C z hz.1 j).1 hj).2.symm
  · rintro _ ⟨z, hz, rfl⟩ h - W hW
    obtain ⟨δ, hδ, h1, h2, h3, h4⟩ := hmove z hz W hW
    simp only [hg z hz] at h
    exact ⟨⟨_, h3, by simp [hg _ h1]; linarith⟩, _, h4, by simp [hg _ h2]; linarith⟩
  · rintro _ ⟨z, hz, rfl⟩ h - W hW
    obtain ⟨δ, hδ, h1, h2, h3, h4⟩ := hmove z hz W hW
    simp only [hg z hz] at h
    exact ⟨⟨_, h4, by simp [hg _ h2]; linarith⟩, _, h3, by simp [hg _ h1]; linarith⟩
  · rintro _ ⟨z, hz, rfl⟩ hx h
    simp only [hg z hz] at h
    refine hoff _ hx ?_
    rintro ⟨w, hw, hwz⟩
    obtain rfl := (F.isDisc C).injOn (closedStrip_subset_fingerBox (fingerStrip_subset hw)) hz.1 hwz
    linarith [hw.2]
  · rintro _ ⟨z, hz, rfl⟩ hx hv hu
    simp only [hg z hz] at hu hv
    exact F.apply_eq_of_between hf (by linarith) ht1
      (fun s hs h => hs.1.ne' (hlev s ⟨by linarith [hs.1], hs.2⟩ h))
      ⟨by linarith, hz.2.2⟩ (by linarith) ⟨by linarith, by linarith⟩
  · rintro _ ⟨z, hz, rfl⟩ hx hv hu
    simp only [hg z hz] at hu hv
    exact F.apply_eq_of_between hf ht0 (by linarith)
      (fun s hs h => hs.2.ne (hlev s ⟨hs.1, by linarith [hs.2]⟩ h))
      ⟨hz.2.1, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩

/-- Different ends of segments are different points. -/
theorem edge_injective {C : Fin F.count} {t t' : ℝ} (ht : t ∈ F.levels C) (ht' : t' ∈ F.levels C)
    {b b' : Bool} (h : F.edge C t b = F.edge C t' b') : t = t' ∧ b = b' := by
  have he := (F.isDisc C).injOn (F.edgePoint_mem_fingerBox ht b)
    (F.edgePoint_mem_fingerBox ht' b') h
  rw [Complex.ext_iff] at he
  obtain ⟨rfl, him⟩ := he
  obtain ⟨h0, h1⟩ := F.levels_subset C ht
  obtain ⟨⟨hh0, -⟩, -⟩ := fingerHeight_spec (c := t) ⟨h0, by linarith⟩
  refine ⟨rfl, ?_⟩
  cases b <;> cases b' <;> simp at him ⊢ <;> linarith

open Classical in
/-- A generator has one point on each upper circle. -/
theorem count_eq_of_mem_upper {x : SymmetricProductSpace E.Surface E.size}
    (hx : x ∈ torus (range ∘ E.upper)) {i : Fin E.size} {p q : E.Surface}
    (hq : q ∈ SymmetricProductSpace.points x) (hqi : q ∈ range (E.upper i))
    (hp : p ∈ range (E.upper i)) :
    (SymmetricProductSpace.points x).count p = if p = q then 1 else 0 := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hq
  have huniq : ∀ {k r}, P k = r → r ∈ range (E.upper i) → k = i := fun {k r} h hr => by
    by_contra hne
    exact Set.disjoint_left.1 (E.upper_pairwise_disjoint hne) (hP k) (h ▸ hr)
  rw [DomainBoundary.count_points_mk]
  split_ifs with h
  · subst h
    rw [Finset.card_eq_one]
    refine ⟨i, Finset.eq_singleton_iff_unique_mem.2
      ⟨?_, fun l hl => huniq (Finset.mem_filter.1 hl).2 hp⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, huniq hk hqi ▸ hk⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ hl
    exact h (by rw [← hl, huniq hl hp, ← huniq hk hqi, hk])

variable [Nonempty E.Surface]

open Classical in
/-- **Rigidity in a finger.**  If the domain of a class from `x` to `y` vanishes off one finger,
`x` has the start of a segment on the pushed circle and `y` the end of one, then it is the same
segment and the two generators differ only there. -/
theorem points_eq_of_class_in_strip {x y : SymmetricProductSpace E.Surface E.size}
    (hx : x ∈ torus (range ∘ E.lower) ∩ torus (range ∘ E.upper))
    (hy : y ∈ torus (range ∘ E.lower) ∩ torus (range ∘ E.upper))
    {φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y}
    {f : E.Surface → ℤ} (hf : IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f) {C : Fin F.count}
    (hoff : ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, p ∉ F.strip C → f p = 0)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ F.levels C) (ht₁ : t₁ ∈ F.levels C)
    (hx₀ : F.edge C t₀ false ∈ SymmetricProductSpace.points x)
    (hy₁ : F.edge C t₁ true ∈ SymmetricProductSpace.points y) :
    t₁ = t₀ ∧ SymmetricProductSpace.points y =
      (SymmetricProductSpace.points x).erase (F.edge C t₀ false) + {F.edge C t₀ true} := by
  have hreg : ∀ p ∉ circleSet E.lower ∪ circleSet E.upper,
      ∀ q ∈ connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ p, f q = f p :=
    fun p hp q hq => hf.eq_of_mem_connectedComponentIn
      (fun k => (isCompact_range (E.isCurveFamily_lower.continuous k)).isClosed)
      (fun k => (isCompact_range (E.isCurveFamily_upper.continuous k)).isClosed) hp hq
  have hK := hf.hasCorners E.isCurveFamily_lower E.isCurveFamily_upper E.transverse
  have hchart : ∀ p ∈ circleSet E.lower, p ∈ circleSet E.upper →
      ∃ c, IsCrossingChart univ (circleSet E.lower) (circleSet E.upper) p c ∧
        alternatingSum f c = ((SymmetricProductSpace.points x).count p : ℤ) -
          (SymmetricProductSpace.points y).count p := fun p hA hB => by
    obtain ⟨Ψ, hΨ, hax, he⟩ := hK p ⟨hA, hB⟩
    exact ⟨onUniv Ψ, isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax, he⟩
  have habs : ∀ t ∈ F.levels C,
      (((SymmetricProductSpace.points x).count (F.edge C t false) : ℤ) -
          (SymmetricProductSpace.points y).count (F.edge C t false)).natAbs =
        (((SymmetricProductSpace.points x).count (F.edge C t true) : ℤ) -
          (SymmetricProductSpace.points y).count (F.edge C t true)).natAbs := fun t ht => by
    obtain ⟨n, hn⟩ := F.natAbs_alternatingSum_edge hreg hoff ht
    obtain ⟨c, hc, he⟩ := hchart _ (F.edge_mem_crossing C ht false).1
      (mem_iUnion.2 ⟨_, (F.edge_mem_crossing C ht false).2⟩)
    obtain ⟨c', hc', he'⟩ := hchart _ (F.edge_mem_crossing C ht true).1
      (mem_iUnion.2 ⟨_, (F.edge_mem_crossing C ht true).2⟩)
    rw [← he, ← he', hn false c hc, hn true c' hc']
  have hcx : ∀ p ∈ range (E.upper (F.arc C)), (SymmetricProductSpace.points x).count p =
      if p = F.edge C t₀ false then 1 else 0 := fun p hp =>
    count_eq_of_mem_upper hx.2 hx₀ (F.edge_mem_crossing C ht₀ false).2 hp
  have hcy : ∀ p ∈ range (E.upper (F.arc C)), (SymmetricProductSpace.points y).count p =
      if p = F.edge C t₁ true then 1 else 0 := fun p hp =>
    count_eq_of_mem_upper hy.2 hy₁ (F.edge_mem_crossing C ht₁ true).2 hp
  have hne : ∀ {t t'}, t ∈ F.levels C → t' ∈ F.levels C →
      F.edge C t true ≠ F.edge C t' false := fun ht ht' h => by
    simpa using (F.edge_injective ht ht' h).2
  have heq : t₁ = t₀ := by
    by_contra ht
    have h := habs t₀ ht₀
    rw [hcx _ (F.edge_mem_crossing C ht₀ false).2, hcy _ (F.edge_mem_crossing C ht₀ false).2,
      hcx _ (F.edge_mem_crossing C ht₀ true).2, hcy _ (F.edge_mem_crossing C ht₀ true).2,
      if_pos rfl, if_neg (hne ht₁ ht₀).symm, if_neg (hne ht₀ ht₀),
      if_neg fun e => ht (F.edge_injective ht₀ ht₁ e).1.symm] at h
    simp at h
  subst heq
  refine ⟨rfl, Multiset.ext.2 fun p => ?_⟩
  rw [Multiset.count_add, Multiset.count_singleton]
  by_cases hp : p ∈ range (E.upper (F.arc C))
  · have h01 := hne ht₀ ht₀
    rw [hcy p hp]
    by_cases hp0 : p = F.edge C t₁ false
    · subst hp0
      rw [Multiset.count_erase_self, hcx _ hp, if_pos rfl, if_neg h01.symm]
    · rw [Multiset.count_erase_of_ne hp0, hcx p hp, if_neg hp0, zero_add]
  · have hp0 : p ≠ F.edge C t₁ false := fun e => hp (e ▸ (F.edge_mem_crossing C ht₀ false).2)
    rw [Multiset.count_erase_of_ne hp0,
      if_neg fun (e : p = F.edge C t₁ true) => hp (e ▸ (F.edge_mem_crossing C ht₀ true).2),
      add_zero]
    by_cases hAB : p ∈ circleSet E.lower ∧ p ∈ circleSet E.upper
    · obtain ⟨c, hc, he⟩ := hchart p hAB.1 hAB.2
      rw [F.alternatingSum_eq_zero hreg hoff hc hAB.1 hAB.2
        fun t ht b (e : F.edge C t b = p) => hp (e ▸ (F.edge_mem_crossing C ht b).2)] at he
      omega
    · have h0 : ∀ {z}, z ∈ torus (range ∘ E.lower) ∩ torus (range ∘ E.upper) →
          (SymmetricProductSpace.points z).count p = 0 := by
        rintro z ⟨⟨P, hP, rfl⟩, Q, hQ, hQP⟩
        rw [Multiset.count_eq_zero]
        intro h
        obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 h
        rw [← hQP] at h
        obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 h
        exact hAB ⟨mem_iUnion.2 ⟨k, hP k⟩, mem_iUnion.2 ⟨l, hl ▸ hQ l⟩⟩
      rw [h0 hx, h0 hy]

end FingerSystem

end Sutured

end
