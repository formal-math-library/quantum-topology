/-
The alternating sum of the multiplicities of a chain round a crossing of its boundary.
-/
import Canon.Lemmas.SingularHomology.ClassConstancy
import Canon.Lemmas.SingularHomology.HomotopyTrack
import Canon.TopManifold.ROrientation

/-!
# Multiplicities round a crossing

Let two curves on a surface cross at a point, the first the real axis and the second the imaginary
axis of a chart, and let the boundary of a 2-chain be the sum of a chain on the first curve and a
chain on the second that has no boundary near the crossing.  Then the multiplicities of the 2-chain
in the four quarters have alternating sum zero.  For the second chain can be bent to the right of
the crossing.  The homotopy has one multiplicity along the vertical line on the right and none on
the left, and with it the 2-chain has one multiplicity along each of the two horizontal lines that
the bent curve no longer meets.

## Main definitions

* `SingularSubdivision.bend e r`: the homotopy that bends the surface to the right in the disc of
  radius `r` of the chart `e`.

## Main results

* `SingularSubdivision.alternatingSum_eq_zero`: the alternating sum at the corners of a square.
-/

open AlgebraicTopology Set Topology Metric TopManifold

noncomputable section

namespace SingularSubdivision

variable {S : Type} [TopologicalSpace S]

open Classical in
/-- The homotopy that bends the surface to the right in the disc of radius `r` of a chart: at the
time `t` the point with the coordinate `w` of the disc is moved by `t (r - ‖w‖) / 2`, with `t`
brought into the unit interval. -/
def bend (e : OpenPartialHomeomorph S ℂ) (r : ℝ) (v : ℝ × S) : S :=
  if v.2 ∈ e.source then
    e.symm (e v.2 + ((max 0 (min v.1 1) * (max 0 (r - ‖e v.2‖) / 2) : ℝ) : ℂ))
  else v.2

variable {e : OpenPartialHomeomorph S ℂ} {r : ℝ}

/-- Outside the disc the homotopy is constant. -/
theorem bend_of_notMem {v : ℝ × S} (hv : v.2 ∉ e.symm '' closedBall 0 r) : bend e r v = v.2 := by
  by_cases h : v.2 ∈ e.source
  · have hn : r < ‖e v.2‖ := by
      by_contra hn
      exact hv ⟨e v.2, mem_closedBall_zero_iff.2 (not_lt.1 hn), e.left_inv h⟩
    rw [bend, if_pos h, max_eq_left (by linarith : r - ‖e v.2‖ ≤ 0)]
    simp [e.left_inv h]
  · rw [bend, if_neg h]

/-- At the time zero nothing is bent. -/
theorem bend_zero (y : S) : bend e r (0, y) = y := by
  rw [bend]
  split_ifs with h
  · simp [e.left_inv h]
  · rfl

/-- The bent points stay in the disc. -/
theorem add_mem_closedBall {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r) (t : ℝ) :
    w + ((max 0 (min t 1) * (max 0 (r - ‖w‖) / 2) : ℝ) : ℂ) ∈ closedBall (0 : ℂ) r := by
  rw [mem_closedBall_zero_iff] at hw ⊢
  have h0 : 0 ≤ max 0 (min t 1) := le_max_left _ _
  have h1 : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have h2 : max 0 (r - ‖w‖) = r - ‖w‖ := max_eq_right (by linarith)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, h2, abs_of_nonneg (by positivity)]
  nlinarith

/-- The homotopy is continuous. -/
theorem continuous_bend [T2Space S] (hr : closedBall 0 r ⊆ e.target) : Continuous (bend e r) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases h : v.2 ∈ e.source
  · have hev : (fun v : ℝ × S =>
        e.symm (e v.2 + ((max 0 (min v.1 1) * (max 0 (r - ‖e v.2‖) / 2) : ℝ) : ℂ))) =ᶠ[𝓝 v]
          bend e r := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h)]
        with u hu
      exact (if_pos hu).symm
    refine ContinuousAt.congr ?_ hev
    have hc : ContinuousAt (fun v : ℝ × S => e v.2) v :=
      (e.continuousAt h).comp continuousAt_snd
    refine ContinuousAt.comp' (f := fun v : ℝ × S =>
      e v.2 + ((max 0 (min v.1 1) * (max 0 (r - ‖e v.2‖) / 2) : ℝ) : ℂ)) (e.continuousAt_symm ?_) ?_
    · by_cases hn : ‖e v.2‖ ≤ r
      · exact hr (add_mem_closedBall (mem_closedBall_zero_iff.2 hn) v.1)
      · rw [max_eq_left (by linarith : r - ‖e v.2‖ ≤ 0)]
        simpa using e.map_source h
    · refine hc.add (Complex.continuous_ofReal.continuousAt.comp' ?_)
      have h1 : ContinuousAt (fun v : ℝ × S => max 0 (min v.1 1)) v := by fun_prop
      exact h1.mul (((continuousAt_const).max (continuousAt_const.sub hc.norm)).div_const 2)
  · have hC : IsClosed (e.symm '' closedBall 0 r) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hr)).isClosed
    have hv : v.2 ∉ e.symm '' closedBall 0 r := by
      rintro ⟨w, hw, hwv⟩
      exact h (hwv ▸ e.map_target (hr hw))
    refine continuousAt_snd.congr ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hv)]
      with u hu
    exact (bend_of_notMem hu).symm

/-- Where the points of the imaginary axis are moved. -/
theorem re_eq_of_bend_eq (hr : closedBall 0 r ⊆ e.target) {t : ℝ} {y : S}
    (hy : ∀ w ∈ closedBall (0 : ℂ) r, e.symm w = y → w.re = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r)
    (h : bend e r (t, y) = e.symm z) : z.re = max 0 (min t 1) * ((r - |z.im|) / 2) := by
  have hyC : y ∈ e.symm '' closedBall 0 r := by
    by_contra hyC
    exact hyC ⟨z, ball_subset_closedBall hz, h.symm.trans (bend_of_notMem hyC)⟩
  obtain ⟨w, hw, rfl⟩ := hyC
  have hw0 := hy w hw rfl
  rw [bend, if_pos (e.map_target (hr hw)), e.right_inv (hr hw)] at h
  have hzw := e.symm.injOn (hr (add_mem_closedBall hw t)) (hr (ball_subset_closedBall hz)) h
  have hn : ‖w‖ = |w.im| := by
    rw [← Complex.abs_im_eq_norm.2 hw0]
  have hwr : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 hw
  have him : z.im = w.im := by
    rw [← hzw, Complex.add_im, Complex.ofReal_im, add_zero]
  rw [him, ← hn, ← hzw, Complex.add_re, Complex.ofReal_re, hw0, zero_add,
    max_eq_right (by linarith : 0 ≤ r - ‖w‖)]

/-- **A class along a preconnected set.**  On a preconnected set of charted points that the boundary
of a chain misses, the chain has one multiplicity with respect to an orientation. -/
theorem relativeClass_eq_smul_of_isPreconnected [T2Space S] {n : ℕ} (μ : ROrientation ℤ (n + 1) S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {O : Set S}
    (hO : IsPreconnected O) (hchart : ∀ y ∈ O, ∃ e : OpenPartialHomeomorph S E, y ∈ e.source)
    (z : SChain S (n + 1)) (hz : ∀ τ ∈ (sbdry S n z).support, Disjoint O (range τ)) {k : ℤ} {x : S}
    (hx : x ∈ O) (h : relativeClass ({x}ᶜ : Set S) z = k • (μ.toFun x).val) {y : S} (hy : y ∈ O) :
    relativeClass ({y}ᶜ : Set S) z = k • (μ.toFun y).val := by
  refine relativeClass_eq_of_isPreconnected (μ := fun y => k • (μ.toFun y).val) hO hchart z hz
    (fun p _ => ?_) hx h hy
  obtain ⟨U, hU, hpU, w, -, hw⟩ := μ.locally_consistent p
  exact ⟨U, hU, hpU, k • w, fun q hq => by rw [map_zsmul, hw q hq]⟩

/-- **Multiplicities round a crossing.**  Let the boundary of a 2-chain be the sum of a chain on the
set `A`, which in a disc of a chart is on the real axis, and a chain on the set `B`, which is there
on the imaginary axis, and let the second chain have no boundary in the disc.  Then the alternating
sum of the multiplicities at the corners of a small square about the centre is zero. -/
theorem alternatingSum_eq_zero [T2Space S] (μ : ROrientation ℤ 2 S)
    (hr : closedBall 0 r ⊆ e.target) {A B : Set S}
    (hA : ∀ w ∈ closedBall (0 : ℂ) r, e.symm w ∈ A → w.im = 0)
    (hB : ∀ w ∈ closedBall (0 : ℂ) r, e.symm w ∈ B → w.re = 0) {d : SChain S 2} {a b : SChain S 1}
    (hd : sbdry S 1 d = a + b)
    (hb0 : ∀ σ ∈ (sbdry S 0 b).support, Disjoint (range σ) (e.symm '' closedBall 0 r))
    (ha : ∀ σ ∈ a.support, range σ ⊆ A) (hb : ∀ σ ∈ b.support, range σ ⊆ B) {ε : ℝ} (hε : 0 < ε)
    (hεr : 3 * ε < r) {n : ℂ → ℤ}
    (hn : ∀ w : ℂ, |w.re| = ε → |w.im| = ε →
      relativeClass ({e.symm w}ᶜ : Set S) d = n w • (μ.toFun (e.symm w)).val) :
    n ⟨ε, ε⟩ - n ⟨-ε, ε⟩ + n ⟨-ε, -ε⟩ - n ⟨ε, -ε⟩ = 0 := by
  have hbc := continuous_bend hr
  -- the homotopy from the second cycle to the bent cycle
  obtain ⟨b, rfl⟩ := exists_push_val_eq hb
  let ι : C(B, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hb0' : ∀ σ ∈ (sbdry B 0 b).support,
      range σ ⊆ {y : B | (y : S) ∉ e.symm '' closedBall 0 r} := by
    rintro σ hσ _ ⟨t, rfl⟩
    refine disjoint_left.1 (hb0 (ι.comp σ) ?_) ⟨t, rfl⟩
    have hι : Function.Injective fun σ : C(Splx 0, B) => ι.comp σ := fun _ _ h =>
      ContinuousMap.ext fun t => Subtype.val_injective (DFunLike.congr_fun h t)
    rw [← push_sbdry, Finsupp.mem_support_iff]
    exact (Finsupp.mapDomain_apply hι _ σ).trans_ne (Finsupp.mem_support_iff.1 hσ)
  let W : Set S := range fun v : ℝ × B => bend e r (v.1, v.2)
  let F : C(ℝ × B, W) :=
    ⟨fun v => ⟨bend e r (v.1, v.2), mem_range_self v⟩, (hbc.comp (by fun_prop)).subtype_mk _⟩
  let G : C(B, S) := ⟨fun y => bend e r (1, y), hbc.comp (by fun_prop)⟩
  obtain ⟨w, v, hw, hv⟩ := exists_sbdry_add_eq_push_sub_push F b hb0'
  let j : C(W, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hP : sbdry S 1 (push j 2 w) = push G 1 b - push ι 1 b - push j 1 v := by
    rw [← push_sbdry, eq_sub_of_add_eq hw, map_sub, map_sub, push_push, push_push]
    congr 4
    exact ContinuousMap.ext fun y => bend_zero _
  -- the points of the square are on neither curve, and only those on the right are swept
  have hball : ∀ {w : ℂ}, |w.re| ≤ ε → |w.im| ≤ ε → w ∈ ball (0 : ℂ) r := fun {w} h1 h2 =>
    mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans_lt (by linarith))
  have hBy : ∀ (y : B), ∀ w ∈ closedBall (0 : ℂ) r, e.symm w = y → w.re = 0 :=
    fun y w hw h => hB w hw (h ▸ y.2)
  have hswept : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) r → e.symm w ∈ W → 0 ≤ w.re := by
    rintro w hw ⟨⟨t, y⟩, h⟩
    rw [re_eq_of_bend_eq hr (hBy y) hw h]
    have h1 : |w.im| ≤ r := (Complex.abs_im_le_norm w).trans (mem_ball_zero_iff.1 hw).le
    have h2 : 0 ≤ max 0 (min t 1) := le_max_left _ _
    exact mul_nonneg h2 (by linarith)
  have hbent : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) r → e.symm w ∈ range G → w.re = (r - |w.im|) / 2 := by
    rintro w hw ⟨y, h⟩
    simpa using re_eq_of_bend_eq hr (hBy y) hw h
  have hsource : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) r → e.symm w ∈ e.source := fun hw =>
    e.map_target (hr (ball_subset_closedBall hw))
  have hinj : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) r →
      Function.Bijective fun k : ℤ => k • (μ.toFun (e.symm w)).val := fun {w} hw => by
    obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e (hsource hw)
      Complex.finrank_real_complex
    rw [← funext fun k => int_smul_eq_zsmul _ k (μ.toFun (e.symm w)).val]
    exact (span_singleton_eq_top_iff_bijective_smul h₀ _).1 (μ.toFun (e.symm w)).span_eq_top
  -- the boundaries
  have hdsupp : ∀ τ ∈ (sbdry S 1 d).support, range τ ⊆ A ∪ B := fun τ hτ => by
    classical
    rw [hd] at hτ
    rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h | h
    exacts [(ha τ h).trans subset_union_left, (hb τ h).trans subset_union_right]
  have hPsupp : ∀ τ ∈ (push j 2 w).support, range τ ⊆ W := fun τ hτ => by
    classical
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rintro _ ⟨t, rfl⟩
    exact (σ t).2
  have hGsupp : ∀ τ ∈ (push G 1 b).support, range τ ⊆ range G := fun τ hτ => by
    classical
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rintro _ ⟨t, rfl⟩
    exact mem_range_self _
  have hvsupp : ∀ τ ∈ (push j 1 v).support, range τ ⊆ B \ e.symm '' closedBall 0 r := fun τ hτ => by
    classical
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rintro _ ⟨t, rfl⟩
    obtain ⟨⟨u, y⟩, ⟨-, hy⟩, h⟩ := hv σ hσ ⟨t, rfl⟩
    have h' : j (σ t) = y := (congrArg Subtype.val h).symm.trans (bend_of_notMem hy)
    exact ⟨h' ▸ y.2, h' ▸ hy⟩
  have hPb : ∀ τ ∈ (sbdry S 1 (push j 2 w)).support, range τ ⊆ range G ∪ B := fun τ hτ => by
    classical
    rw [hP] at hτ
    rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_sub h) with h | h
      exacts [(hGsupp τ h).trans subset_union_left, (hb τ h).trans subset_union_right]
    · exact ((hvsupp τ h).trans sdiff_subset).trans subset_union_right
  have hsum : ∀ τ ∈ (sbdry S 1 (d + push j 2 w)).support,
      range τ ⊆ A ∪ range G ∪ (e.symm '' closedBall 0 r)ᶜ := fun τ hτ => by
    classical
    rw [map_add, hd, hP, ← add_sub_assoc, add_add_sub_cancel] at hτ
    rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      exacts [((ha τ h).trans subset_union_left).trans subset_union_left,
        ((hGsupp τ h).trans subset_union_right).trans subset_union_left]
    · exact ((hvsupp τ h).trans fun y hy => hy.2).trans subset_union_right
  have hchart : ∀ {T : Set ℂ}, T ⊆ ball 0 r →
      ∀ y ∈ e.symm '' T, ∃ e' : OpenPartialHomeomorph S ℂ, y ∈ e'.source := by
    rintro T hT _ ⟨w, hw, rfl⟩
    exact ⟨e, hsource (hT hw)⟩
  have hcont : ∀ {T : Set ℂ}, T ⊆ ball 0 r → ContinuousOn e.symm T := fun hT =>
    e.continuousOn_symm.mono ((hT.trans ball_subset_closedBall).trans hr)
  -- the multiplicity of the swept chain on the right
  have hε' : |ε| = ε := abs_of_pos hε
  have hnε' : |-ε| = ε := by rw [abs_neg, hε']
  obtain ⟨m, hm⟩ := (hinj (hball (w := ⟨ε, ε⟩) hε'.le hε'.le)).2
    (relativeClass ({e.symm ⟨ε, ε⟩}ᶜ : Set S) (push j 2 w))
  have hconn : ∀ {s t : Set ℝ}, IsPreconnected s → IsPreconnected t → IsPreconnected (s ×ℂ t) :=
    fun hs ht => Complex.equivRealProdCLM.toHomeomorph.isPreconnected_preimage.2 (hs.prod ht)
  have hVb : {ε} ×ℂ Icc (-ε) ε ⊆ ball (0 : ℂ) r := fun w hw =>
    hball (by rw [hw.1, hε']) (abs_le.2 hw.2)
  have hV : relativeClass ({e.symm ⟨ε, -ε⟩}ᶜ : Set S) (push j 2 w) =
      m • (μ.toFun (e.symm ⟨ε, -ε⟩)).val := by
    refine relativeClass_eq_smul_of_isPreconnected μ
      ((hconn isPreconnected_singleton isPreconnected_Icc).image _ (hcont hVb))
      (hchart hVb) _ (fun τ hτ => disjoint_left.2 ?_)
      (mem_image_of_mem _ ⟨rfl, neg_le_self hε.le, le_rfl⟩) hm.symm
      (mem_image_of_mem _ ⟨rfl, le_rfl, neg_le_self hε.le⟩)
    rintro _ ⟨w, hw, rfl⟩ h
    have hwb := hVb hw
    have h1 : w.re = ε := hw.1
    have h2 : |w.im| ≤ ε := abs_le.2 hw.2
    rcases hPb τ hτ h with h | h
    · have := hbent hwb h
      linarith
    · exact hε.ne' (h1.symm.trans (hB w (ball_subset_closedBall hwb) h))
  -- the multiplicities on the left and on the right
  have hdoff : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) r → w.re ≠ 0 → w.im ≠ 0 → ∀ τ ∈ (sbdry S 1 d).support,
      range τ ⊆ ({e.symm w}ᶜ : Set S) := fun {w} hw h1 h2 τ hτ p hp h => by
    rcases hdsupp τ hτ hp with h' | h'
    exacts [h2 (hA w (ball_subset_closedBall hw) (h ▸ h')),
      h1 (hB w (ball_subset_closedBall hw) (h ▸ h'))]
  have hPoff : ∀ {w' : ℂ}, w' ∈ ball (0 : ℂ) r → w'.re ≠ 0 → w'.re ≠ (r - |w'.im|) / 2 →
      ∀ τ ∈ (sbdry S 1 (push j 2 w)).support, range τ ⊆ ({e.symm w'}ᶜ : Set S) :=
    fun {w'} hw h1 h2 τ hτ p hp h => by
      rcases hPb τ hτ hp with h' | h'
      exacts [h2 (hbent hw (h ▸ h')), h1 (hB w' (ball_subset_closedBall hw) (h ▸ h'))]
  have hH : ∀ y : ℝ, |y| = ε → relativeClass ({e.symm ⟨ε, y⟩}ᶜ : Set S) (push j 2 w) =
      m • (μ.toFun (e.symm ⟨ε, y⟩)).val → n ⟨-ε, y⟩ = n ⟨ε, y⟩ + m := fun y hy hm => by
    have hy0 : y ≠ 0 := fun h => hε.ne' (by rw [← hy, h, abs_zero])
    have hHb : Icc (-ε) ε ×ℂ {y} ⊆ ball (0 : ℂ) r := fun w hw =>
      hball (abs_le.2 hw.1) (by rw [hw.2, hy])
    have hq₁ : (⟨ε, y⟩ : ℂ) ∈ ball (0 : ℂ) r := hball hε'.le hy.le
    have hq₂ : (⟨-ε, y⟩ : ℂ) ∈ ball (0 : ℂ) r := hball hnε'.le hy.le
    have h1 : relativeClass ({e.symm ⟨ε, y⟩}ᶜ : Set S) (d + push j 2 w) =
        (n ⟨ε, y⟩ + m) • (μ.toFun (e.symm ⟨ε, y⟩)).val := by
      rw [relativeClass_add d _ (hdoff hq₁ hε.ne' hy0) (hPoff hq₁ hε.ne' ?_), hn _ hε' hy, hm,
        add_zsmul]
      show ε ≠ (r - |y|) / 2
      rw [hy]
      exact fun h => by linarith
    have h2 : relativeClass ({e.symm ⟨-ε, y⟩}ᶜ : Set S) (d + push j 2 w) =
        (n ⟨ε, y⟩ + m) • (μ.toFun (e.symm ⟨-ε, y⟩)).val := by
      refine relativeClass_eq_smul_of_isPreconnected μ
        ((hconn isPreconnected_Icc isPreconnected_singleton).image _ (hcont hHb))
        (hchart hHb) _ (fun τ hτ => disjoint_left.2 ?_)
        (mem_image_of_mem _ ⟨⟨neg_le_self hε.le, le_rfl⟩, rfl⟩) h1
        (mem_image_of_mem _ ⟨⟨le_rfl, neg_le_self hε.le⟩, rfl⟩)
      rintro _ ⟨w, hw, rfl⟩ h
      have hwb := hHb hw
      have h3 : w.im = y := hw.2
      rcases hsum τ hτ h with (h | h) | h
      · exact hy0 (h3.symm.trans (hA w (ball_subset_closedBall hwb) h))
      · have h4 := hbent hwb h
        rw [h3, hy] at h4
        linarith [hw.1.2]
      · exact h (mem_image_of_mem _ (ball_subset_closedBall hwb))
    have h3 : relativeClass ({e.symm ⟨-ε, y⟩}ᶜ : Set S) (push j 2 w) = 0 :=
      (relativeClass_eq_zero_iff _ (hPoff hq₂ (neg_ne_zero.2 hε.ne') (by
        show -ε ≠ (r - |y|) / 2
        rw [hy]
        exact fun h => by linarith))).2 ⟨0, push j 2 w, by rw [map_zero, zero_add],
          fun τ hτ p hp h => by
            have := hswept hq₂ (h ▸ hPsupp τ hτ hp)
            exact absurd this (not_le.2 (neg_lt_zero.2 hε))⟩
    rw [relativeClass_add d _ (hdoff hq₂ (neg_ne_zero.2 hε.ne') hy0)
      (hPoff hq₂ (neg_ne_zero.2 hε.ne') (by
        show -ε ≠ (r - |y|) / 2
        rw [hy]
        exact fun h => by linarith)), h3, add_zero, hn _ hnε' hy] at h2
    exact (hinj hq₂).1 h2
  linarith [hH ε hε' hm.symm, hH (-ε) hnε' hV]

end SingularSubdivision
