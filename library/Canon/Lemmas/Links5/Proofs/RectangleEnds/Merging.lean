/-
Sequences of maps that split into two.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets
import Canon.Lemmas.Published5.BrokenStrips
import Canon.Published5.RectangleEnds

/-!
# Maps that split into two

Maps `u n` of the disc split into `f` and `g` when they are close to `F n` where `G n` is close to
the common value `y`, and close to `G n` where `F n` is, for `F n` and `G n` the maps `f` and `g`
after changes of coordinates.  This description does not depend on coordinates, and both the
published limits and the neighbourhoods of the proofs have it.

## Main definitions

* `Links5.IsMerged`: the description.

## Main results

* `Links5.breaksInto_iff`: the published limits of maps of the strip.
* `Links5.eventually_isNearVertex_iff`, `Links5.eventually_isNearSplit_iff`: the neighbourhoods.
-/

open Set Filter Metric Topology FloerAnalysis
open FloerAnalysis.GLUB (stripPointIn)
open FloerAnalysis.StripPath (topPoint bottomPoint stripArc)

noncomputable section

namespace Links5

variable {Z Z' X : Type*} [MetricSpace X]

/-- The maps `u n` are close to `F n` where `G n` is close to `y`, and to `G n` where `F n` is. -/
def IsMerged (u F G : ℕ → Z → X) (y : X) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (u n z) (F n z) ≤ dist (G n z) y + ε ∧
    dist (u n z) (G n z) ≤ dist (F n z) y + ε

variable {u F G F' G' : ℕ → Z → X} {y : X}

/-- The two pieces can be exchanged. -/
theorem IsMerged.symm (h : IsMerged u F G y) : IsMerged u G F y := fun ε hε =>
  (h ε hε).mono fun _ hn z => (hn z).symm

/-- Other coordinates. -/
theorem IsMerged.comp (h : IsMerged u F G y) (c : ℕ → Z' → Z) :
    IsMerged (fun n => u n ∘ c n) (fun n => F n ∘ c n) (fun n => G n ∘ c n) y := fun ε hε =>
  (h ε hε).mono fun n hn z => hn (c n z)

/-- Other coordinates do not matter when they reach every point. -/
theorem isMerged_comp_iff {c : ℕ → Z' → Z} (hc : ∀ n, Function.Surjective (c n)) :
    IsMerged (fun n => u n ∘ c n) (fun n => F n ∘ c n) (fun n => G n ∘ c n) y ↔
      IsMerged u F G y :=
  ⟨fun h ε hε => (h ε hε).mono fun n hn z => by
    obtain ⟨z, rfl⟩ := hc n z
    exact hn z, fun h => h.comp c⟩

/-- The pieces can be replaced by close ones. -/
theorem IsMerged.congr (h : IsMerged u F G y)
    (hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (F n z) (F' n z) ≤ ε)
    (hG : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (G n z) (G' n z) ≤ ε) : IsMerged u F' G' y := by
  intro ε hε
  filter_upwards [h (ε / 3) (by positivity), hF (ε / 3) (by positivity), hG (ε / 3) (by positivity)]
    with n h1 h2 h3 z
  have h4 := h1 z
  have h5 := h2 z
  have h6 := h3 z
  constructor
  · linarith [dist_triangle (u n z) (F n z) (F' n z), dist_triangle (G n z) (G' n z) y]
  · linarith [dist_triangle (u n z) (G n z) (G' n z), dist_triangle (F n z) (F' n z) y]

/-- A dense set of points suffices. -/
theorem isMerged_of_denseRange [TopologicalSpace Z] {π : Z' → Z} (hπ : DenseRange π)
    (hu : ∀ n, Continuous (u n)) (hF : ∀ n, Continuous (F n)) (hG : ∀ n, Continuous (G n))
    (h : IsMerged (fun n => u n ∘ π) (fun n => F n ∘ π) (fun n => G n ∘ π) y) :
    IsMerged u F G y := fun ε hε => (h ε hε).mono fun n hn => by
  have hc : IsClosed {z | dist (u n z) (F n z) ≤ dist (G n z) y + ε ∧
      dist (u n z) (G n z) ≤ dist (F n z) y + ε} :=
    (isClosed_le ((hu n).dist (hF n)) (((hG n).dist continuous_const).add continuous_const)).inter
      (isClosed_le ((hu n).dist (hG n)) (((hF n).dist continuous_const).add continuous_const))
  exact fun z => hπ.induction_on z hc hn

/-- One sequence serves for all sizes. -/
theorem exists_seq_of_eventually {β : Type*} [Nonempty β] {P : ℝ → ℕ → β → Prop}
    (hm : ∀ {ε ε' n b}, 0 < ε → ε ≤ ε' → P ε n b → P ε' n b)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ b, P ε n b) :
    ∃ b : ℕ → β, ∀ ε > 0, ∀ᶠ n in atTop, P ε n (b n) := by
  classical
  set Q : ℕ → ℕ → Prop := fun n k => ∃ b, P (1 / (k + 1)) n b
  have hc : ∀ n, ∃ b, (∃ k ≤ n, Q n k) → P (1 / (Nat.findGreatest (Q n) n + 1)) n b := fun n => by
    by_cases hk : ∃ k ≤ n, Q n k
    · obtain ⟨k, hkn, hk⟩ := hk
      obtain ⟨b, hb⟩ := Nat.findGreatest_spec hkn hk
      exact ⟨b, fun _ => hb⟩
    · exact ⟨Classical.arbitrary β, fun hk' => absurd hk' hk⟩
  choose b hb using hc
  refine ⟨b, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  filter_upwards [h (1 / (K + 1)) (by positivity), eventually_ge_atTop K] with n hn hKn
  refine hm (by positivity) ?_ (hb n ⟨K, hKn, hn⟩)
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hK.le
  have := Nat.le_findGreatest (P := Q n) hKn hn
  exact_mod_cast Nat.add_le_add_right this 1

/-! ### The limits of maps of the strip -/

/-- The height of a point of the strip, as a point of the disc. -/
theorem discHeight_stripPointIn (s : Icc (0 : ℝ) 1) (t : ℝ) :
    discHeight (stripPointIn s t) = Real.tanh (Real.pi * t) := by
  have h := discHeight_stripMap (w := StripPath.stripPair (t, s))
    (StripPath.re_stripPair_mem (t, s))
  rwa [StripPath.im_stripPair] at h

section Limits

variable {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {f g : C(closedBall (0 : ℂ) 1, X)} {r : ℕ → ℝ}

/-- Convergence off a point is uniform convergence on the compact sets without it. -/
theorem tendstoOff_iff {p : ℂ} : Published5.TendstoOff p u f ↔
    ∀ C : Set (closedBall (0 : ℂ) 1), IsCompact C → (∀ z ∈ C, (z : ℂ) ≠ p) → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ z ∈ C, dist (u n z) (f z) < ε := by
  rw [Published5.TendstoOff, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  constructor
  · intro h C hC hp ε hε
    have h1 := Metric.tendstoUniformlyOn_iff.1 (h (Subtype.val ⁻¹' C)
      (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
        (by rw [Subtype.range_coe]; exact hp) |>.2 hC)) ε hε
    exact h1.mono fun n hn z hz => by
      rw [dist_comm]
      exact hn ⟨z, hp z hz⟩ hz
  · intro h C hC
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    exact (h _ (hC.image continuous_subtype_val) (by rintro _ ⟨z, -, rfl⟩; exact z.2) ε hε).mono
      fun n hn z hz => by
        rw [dist_comm]
        exact hn z (mem_image_of_mem _ hz)

/-- Convergence off the upper end is uniform convergence below each height. -/
theorem tendstoOff_top_iff : Published5.TendstoOff Complex.I u f ↔
    ∀ R, ∀ ε > 0, ∀ᶠ n in atTop, ∀ s, ∀ t ≤ R,
      dist (u n (stripPointIn s t)) (f (stripPointIn s t)) ≤ ε := by
  rw [tendstoOff_iff]
  constructor
  · intro h R ε hε
    refine (h {z | discHeight z ≤ Real.tanh (Real.pi * R)} (IsClosed.isCompact (isClosed_le
      (continuous_discHeight.comp continuous_subtype_val) continuous_const)) (fun z hz e => ?_)
      ε hε).mono fun n hn s t ht => (hn _ ?_).le
    · have hz' : discHeight z ≤ Real.tanh (Real.pi * R) := hz
      rw [e, discHeight_of_norm_eq_one (by simp), Complex.I_im] at hz'
      exact absurd (Real.tanh_lt_one _) (not_lt.2 hz')
    · show discHeight _ ≤ _
      rw [discHeight_stripPointIn]
      exact tanh_pi_mul_le ht
  · intro h C hC hp ε hε
    obtain ⟨R, hR⟩ := Published5.exists_below hC fun hm => hp _ hm rfl
    filter_upwards [h R (ε / 2) (half_pos hε)] with n hn z hz
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rcases hR z hz with rfl | ⟨t, ht, s, rfl⟩
    · have e := fun v : C(closedBall (0 : ℂ) 1, X) =>
        ((continuous_eval_const (F := C(unitInterval, X)) 0).tendsto _).comp
          (StripPath.tendsto_stripArc_atBot v)
      exact le_of_tendsto ((e (u n)).dist (e f))
        ((eventually_le_atBot R).mono fun t ht => hn 0 t ht)
    · exact hn s t ht

/-- Convergence off the lower end is uniform convergence above each height. -/
theorem tendstoOff_bottom_iff : Published5.TendstoOff (-Complex.I) u f ↔
    ∀ R, ∀ ε > 0, ∀ᶠ n in atTop, ∀ s, ∀ t ≥ R,
      dist (u n (stripPointIn s t)) (f (stripPointIn s t)) ≤ ε := by
  rw [tendstoOff_iff]
  constructor
  · intro h R ε hε
    refine (h {z | Real.tanh (Real.pi * R) ≤ discHeight z} (IsClosed.isCompact (isClosed_le
      continuous_const (continuous_discHeight.comp continuous_subtype_val))) (fun z hz e => ?_)
      ε hε).mono fun n hn s t ht => (hn _ ?_).le
    · have hz' : Real.tanh (Real.pi * R) ≤ discHeight z := hz
      rw [e, discHeight_of_norm_eq_one (by simp), Complex.neg_im, Complex.I_im] at hz'
      exact absurd (Real.neg_one_lt_tanh _) (not_lt.2 hz')
    · show _ ≤ discHeight _
      rw [discHeight_stripPointIn]
      exact tanh_pi_mul_le ht
  · intro h C hC hp ε hε
    obtain ⟨R, hR⟩ := Published5.exists_above hC fun hm => hp _ hm rfl
    filter_upwards [h R (ε / 2) (half_pos hε)] with n hn z hz
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rcases hR z hz with rfl | ⟨t, ht, s, rfl⟩
    · have e := fun v : C(closedBall (0 : ℂ) 1, X) =>
        ((continuous_eval_const (F := C(unitInterval, X)) 0).tendsto _).comp
          (StripPath.tendsto_stripArc_atTop v)
      exact le_of_tendsto ((e (u n)).dist (e f))
        ((eventually_ge_atTop R).mono fun t ht => hn 0 t ht)
    · exact hn s t ht

/-- The published limits in the coordinates of the strip. -/
theorem breaksInto_iff_isBroken :
    Published5.BreaksInto u r f g ↔ Published5.IsBroken u r f g := by
  have h1 : HeegaardFloer.diskExtension f Complex.I = f topPoint :=
    StripDisc.diskExtension_apply topPoint.2
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [h1]
  refine forall₂_congr fun U _ => exists_congr fun R => eventually_congr (Eventually.of_forall
    fun n => ⟨fun h t ht s => ?_, fun h s hs t ht => ?_⟩)
  · exact Published5.diskExtension_stripPoint_eq (u n) t s ▸ h s s.2 t ht
  · exact Published5.diskExtension_stripPoint_eq (u n) t ⟨s, hs⟩ ▸ h t ht ⟨s, hs⟩

/-- **The published limits of maps of the strip.** -/
theorem breaksInto_iff : Published5.BreaksInto u r f g ↔ Tendsto r atTop atTop ∧
    f topPoint = g bottomPoint ∧ IsMerged (fun n => u n) (fun _ => f)
      (fun n => translate (-r n) g) (f topPoint) := by
  have hA : ∀ {v : C(closedBall (0 : ℂ) 1, X)} {ε : ℝ}, 0 < ε →
      ∃ A, ∀ s, ∀ t ≥ A, dist (v (stripPointIn s t)) (v topPoint) < ε := fun {v ε} hε => by
    exact (hasLimits_stripPointIn v).atTop ε hε
  have hB : ∀ {v : C(closedBall (0 : ℂ) 1, X)} {ε : ℝ}, 0 < ε →
      ∃ A, ∀ s, ∀ t ≤ A, dist (v (stripPointIn s t)) (v bottomPoint) < ε := fun {v ε} hε => by
    exact (hasLimits_stripPointIn v).atBot ε hε
  have hext : ∀ (v : C(closedBall (0 : ℂ) 1, X)) (s : Icc (0 : ℝ) 1) (t : ℝ),
      HeegaardFloer.diskExtension v (HeegaardFloer.stripPoint (s, t)) = v (stripPointIn s t) :=
    fun v s t => Published5.diskExtension_stripPoint_eq v t s
  have htop : ∀ v : C(closedBall (0 : ℂ) 1, X),
      HeegaardFloer.diskExtension v Complex.I = v topPoint := fun v =>
    StripDisc.diskExtension_apply topPoint.2
  constructor
  · intro h
    have hfg := (breaksInto_iff_isBroken.1 h).top_eq_bottom
    obtain ⟨hr, hf, hg, hn⟩ := h
    rw [htop] at hn
    rw [tendstoOff_top_iff] at hf
    rw [tendstoOff_bottom_iff] at hg
    refine ⟨hr, hfg, isMerged_of_denseRange StripPath.denseRange_stripPoint
      (fun n => (u n).continuous) (fun _ => f.continuous) (fun n => (translate (-r n) g).continuous)
      fun ε hε => ?_⟩
    have h4 : 0 < ε / 4 := by positivity
    obtain ⟨R, hR⟩ := hn _ (ball_mem_nhds _ h4)
    obtain ⟨A, hA⟩ := hA (v := f) h4
    obtain ⟨B, hB⟩ := hB (v := g) h4
    rw [← hfg] at hB
    set L := max (max R A) (-B)
    have hLR : R ≤ L := (le_max_left _ _).trans (le_max_left _ _)
    have hLA : A ≤ L := (le_max_right _ _).trans (le_max_left _ _)
    have hLB : -B ≤ L := le_max_right _ _
    filter_upwards [hf L _ h4, hg (-L) _ h4, hR, hr.eventually_ge_atTop (2 * L)]
      with n h1 h2 h3 h4 p
    obtain ⟨t, s⟩ := p
    show dist (u n (stripPointIn s t)) (f (stripPointIn s t)) ≤
      dist (translate (-r n) g (stripPointIn s t)) _ + ε ∧
        dist (u n (stripPointIn s t)) (translate (-r n) g (stripPointIn s t)) ≤
          dist (f (stripPointIn s t)) _ + ε
    rw [GLUB.translate_stripPointIn]
    set y := f topPoint
    set P := u n (stripPointIn s t) with hP
    set F := f (stripPointIn s t)
    set G := g (stripPointIn s (t + -r n))
    have hF : L ≤ t → dist F y < ε / 4 := fun ht => hA s t (hLA.trans ht)
    have hG : t ≤ r n - L → dist G y < ε / 4 := fun ht => hB s _ (by linarith)
    have t1 := dist_triangle4 P F y G
    have t2 := dist_triangle4 P G y F
    rw [dist_comm y] at t1 t2
    rcases le_total t L with ht | ht
    · have h5 := h1 s t ht
      have h6 := hG (by linarith)
      exact ⟨by linarith [dist_nonneg (x := G) (y := y)], by linarith⟩
    rcases le_total t (r n - L) with ht' | ht'
    · have h5 := h3 s s.2 t ⟨hLR.trans ht, by linarith⟩
      rw [hext, ← hP, mem_ball] at h5
      have h6 := hF ht
      have h7 := hG ht'
      have t3 := dist_triangle_right P F y
      have t4 := dist_triangle_right P G y
      exact ⟨by linarith [dist_nonneg (x := G) (y := y)],
        by linarith [dist_nonneg (x := F) (y := y)]⟩
    · have h5 := h2 s (t + -r n) (by linarith)
      rw [GLUB.translate_stripPointIn, neg_add_cancel_right, ← hP] at h5
      have h6 := hF ht
      exact ⟨by linarith, by linarith [dist_nonneg (x := F) (y := y)]⟩
  · rintro ⟨hr, hfg, h⟩
    have h' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s t,
        dist (u n (stripPointIn s t)) (f (stripPointIn s t)) ≤
          dist (g (stripPointIn s (t + -r n))) (f topPoint) + ε ∧
        dist (u n (stripPointIn s t)) (g (stripPointIn s (t + -r n))) ≤
          dist (f (stripPointIn s t)) (f topPoint) + ε := fun ε hε =>
      (h ε hε).mono fun n hn s t => by
        rw [← GLUB.translate_stripPointIn]
        exact hn _
    refine ⟨hr, tendstoOff_top_iff.2 fun R ε hε => ?_, tendstoOff_bottom_iff.2 fun R ε hε => ?_,
      fun U hU => ?_⟩
    · obtain ⟨B, hB⟩ := hB (v := g) (half_pos hε)
      filter_upwards [h' _ (half_pos hε), hr.eventually_ge_atTop (R - B)] with n h1 h2 s t ht
      have h3 := hB s (t + -r n) (by linarith)
      rw [← hfg] at h3
      linarith [(h1 s t).1]
    · obtain ⟨A, hA⟩ := hA (v := f) (half_pos hε)
      filter_upwards [h' _ (half_pos hε), hr.eventually_ge_atTop (A - R)] with n h1 h2 s t ht
      have h3 := hA s (t + r n) (by linarith [show R ≤ t from ht])
      have h4 := (h1 s (t + r n)).2
      rw [add_neg_cancel_right] at h4
      rw [GLUB.translate_stripPointIn]
      linarith
    · rw [htop] at hU
      obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
      have h4 : 0 < ε / 4 := by positivity
      obtain ⟨A, hA⟩ := hA (v := f) h4
      obtain ⟨B, hB⟩ := hB (v := g) h4
      rw [← hfg] at hB
      refine ⟨max A (-B), (h' _ h4).mono fun n h1 s hs t ht => hU ?_⟩
      have h2 := hA ⟨s, hs⟩ t ((le_max_left _ _).trans ht.1)
      have h3 := hB ⟨s, hs⟩ (t + -r n) (by linarith [ht.2, le_max_right A (-B)])
      have h5 := (h1 ⟨s, hs⟩ t).1
      rw [show HeegaardFloer.diskExtension (u n) (HeegaardFloer.stripPoint (s, t)) = _ from
        hext (u n) ⟨s, hs⟩ t, mem_ball]
      linarith [dist_triangle (u n (stripPointIn ⟨s, hs⟩ t)) (f (stripPointIn ⟨s, hs⟩ t))
        (f topPoint)]

/-- Maps of the strip split into `f` and `g` at the distances `b n` when they are close to `f`
followed by `g`. -/
theorem isMerged_iff_splice {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    (hfg : f topPoint = g bottomPoint) :
    IsMerged (fun n => u n) (fun _ => f) (fun n => translate (-b n) g) (f topPoint) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ s t, dist (u n (stripPointIn s t))
        (GLUB.splice (fun s t => f (stripPointIn s t)) (fun s t => g (stripPointIn s t)) 0 (b n)
          s t) ≤ ε := by
  have hA : ∀ {ε : ℝ}, 0 < ε → ∃ A, ∀ s, ∀ t ≥ A, dist (f (stripPointIn s t)) (f topPoint) < ε :=
    fun hε => (hasLimits_stripPointIn f).atTop _ hε
  have hB : ∀ {ε : ℝ}, 0 < ε → ∃ B, ∀ s, ∀ t ≤ B, dist (g (stripPointIn s t)) (f topPoint) < ε :=
    fun hε => hfg ▸ (hasLimits_stripPointIn g).atBot _ hε
  constructor
  · intro h ε hε
    obtain ⟨A, hA⟩ := hA (half_pos hε)
    obtain ⟨B, hB⟩ := hB (half_pos hε)
    filter_upwards [h _ (half_pos hε), hb.eventually_ge_atTop (2 * A),
      hb.eventually_ge_atTop (-2 * B)] with n h1 h2 h3 s t
    have h4 := h1 (stripPointIn s t)
    rw [GLUB.translate_stripPointIn] at h4
    simp only [GLUB.splice, zero_add, sub_zero]
    split_ifs with ht
    · linarith [h4.1, hB s (t + -b n) (by linarith)]
    · rw [sub_eq_add_neg]
      linarith [h4.2, hA s t (by linarith)]
  · intro h
    refine isMerged_of_denseRange StripPath.denseRange_stripPoint
      (fun n => (u n).continuous) (fun _ => f.continuous) (fun n => (translate (-b n) g).continuous)
      fun ε hε => ?_
    have h3 : 0 < ε / 3 := by positivity
    obtain ⟨A, hA⟩ := hA h3
    obtain ⟨B, hB⟩ := hB h3
    filter_upwards [h _ h3, hb.eventually_ge_atTop (2 * A),
      hb.eventually_ge_atTop (-2 * B)] with n h1 h2 h3 p
    obtain ⟨t, s⟩ := p
    show dist (u n (stripPointIn s t)) (f (stripPointIn s t)) ≤
      dist (translate (-b n) g (stripPointIn s t)) _ + ε ∧
        dist (u n (stripPointIn s t)) (translate (-b n) g (stripPointIn s t)) ≤
          dist (f (stripPointIn s t)) _ + ε
    rw [GLUB.translate_stripPointIn]
    have h4 := h1 s t
    simp only [GLUB.splice, zero_add, sub_zero] at h4
    rw [sub_eq_add_neg] at h4
    set y := f topPoint
    set P := u n (stripPointIn s t)
    set F := f (stripPointIn s t)
    set G := g (stripPointIn s (t + -b n))
    have t1 := dist_triangle4 P F y G
    have t2 := dist_triangle4 P G y F
    rw [dist_comm y] at t1 t2
    split_ifs at h4 with ht
    · have h5 : dist G y < ε / 3 := hB s _ (by linarith)
      exact ⟨by linarith [dist_nonneg (x := G) (y := y)], by linarith⟩
    · have h5 : dist F y < ε / 3 := hA s t (by linarith)
      exact ⟨by linarith, by linarith [dist_nonneg (x := F) (y := y)]⟩

/-- Numbers greater than `1/ε` for every `ε` tend to infinity. -/
theorem tendsto_atTop_of_inv_lt {b : ℕ → ℝ} (h : ∀ ε > 0, ∀ᶠ n in atTop, ε⁻¹ < b n) :
    Tendsto b atTop atTop := tendsto_atTop.2 fun R => by
  filter_upwards [h (|R| + 1)⁻¹ (by positivity)] with n hn
  rw [inv_inv] at hn
  linarith [le_abs_self R]

/-- **The neighbourhoods of a map with another one at the upper end.** -/
theorem eventually_isNearVertex_iff (hfg : f topPoint = g bottomPoint) :
    (∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => f (stripPointIn s t))
      (fun s t => g (stripPointIn s t)) ε fun s t => u n (stripPointIn s t)) ↔
      ∃ b, Tendsto b atTop atTop ∧
        IsMerged (fun n => u n) (fun _ => f) (fun n => translate (-b n) g) (f topPoint) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_seq_of_eventually (P := fun ε n b => ε⁻¹ < b ∧ ∀ s t,
        dist (u n (stripPointIn s t)) (GLUB.splice (fun s t => f (stripPointIn s t))
          (fun s t => g (stripPointIn s t)) 0 b s t) ≤ ε)
      (fun hε hle h => ⟨(inv_anti₀ hε hle).trans_lt h.1, fun s t => (h.2 s t).trans hle⟩)
      fun ε hε => (h ε hε).mono fun n ⟨b, δ, hδ, hb, h⟩ => ⟨b, hb, fun s t => (h s t).trans hδ.le⟩
    have hb' := tendsto_atTop_of_inv_lt fun ε hε => (hb ε hε).mono fun n h => h.1
    exact ⟨b, hb', (isMerged_iff_splice hb' hfg).2 fun ε hε => (hb ε hε).mono fun n h => h.2⟩
  · rintro ⟨b, hb, h⟩ ε hε
    filter_upwards [(isMerged_iff_splice hb hfg).1 h _ (half_pos hε),
      hb.eventually_gt_atTop ε⁻¹] with n h1 h2
    exact ⟨b n, ε / 2, half_lt_self hε, h2, h1⟩

/-- A small translation moves a map little. -/
theorem eventually_dist_translate_le {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (translate (c n) g z) (g z) ≤ ε := fun ε hε => by
  have h : Tendsto (fun c => g.comp (diskShift c)) (𝓝 0) (𝓝 g) :=
    (continuous_const.compCM continuous_diskShift).tendsto' 0 g (by rw [diskShift_zero]; rfl)
  exact (Metric.tendsto_nhds.1 (h.comp hc) ε hε).mono fun n hn z =>
    (ContinuousMap.dist_apply_le_dist (f := translate (c n) g) (g := g) z).trans hn.le

/-- **The neighbourhoods of a pair of maps**, with the distance given. -/
theorem eventually_isNearSplit_iff {h : ℕ → ℝ} (hfg : f topPoint = g bottomPoint) :
    (∀ ε > 0, ∀ᶠ n in atTop, IsNearSplit (fun s t => f (stripPointIn s t))
      (fun s t => g (stripPointIn s t)) ε (h n) fun s t => u n (stripPointIn s t)) ↔
      Tendsto h atTop atTop ∧
        IsMerged (fun n => u n) (fun _ => f) (fun n => translate (-h n) g) (f topPoint) := by
  constructor
  · intro hn
    obtain ⟨b, hb⟩ := exists_seq_of_eventually (P := fun ε n b => ε⁻¹ < b ∧ |b - h n| < ε ∧
        ∀ s t, dist (u n (stripPointIn s t)) (GLUB.splice (fun s t => f (stripPointIn s t))
          (fun s t => g (stripPointIn s t)) 0 b s t) ≤ ε)
      (fun hε hle h => ⟨(inv_anti₀ hε hle).trans_lt h.1, h.2.1.trans_le hle,
        fun s t => (h.2.2 s t).trans hle⟩)
      fun ε hε => (hn ε hε).mono fun n ⟨b, δ, hδ, hb, hbh, h⟩ =>
        ⟨b, hb, hbh, fun s t => (h s t).trans hδ.le⟩
    have hb' := tendsto_atTop_of_inv_lt fun ε hε => (hb ε hε).mono fun n h => h.1
    have hd : Tendsto (fun n => b n - h n) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε =>
      (hb ε hε).mono fun n h => by simpa using h.2.1
    have hd' : Tendsto (fun n => h n - b n) atTop (𝓝 0) := by simpa using hd.neg
    have hm := (isMerged_iff_splice hb' hfg).2 fun ε hε => (hb ε hε).mono fun n h => h.2.2
    refine ⟨(hb'.atTop_add hd').congr fun n => by ring, hm.congr (fun ε hε => Eventually.of_forall
      fun n z => by simpa using hε.le) fun ε hε => ?_⟩
    filter_upwards [eventually_dist_translate_le (g := g) hd' ε hε] with n h1 z
    show dist (g (diskShift (-b n) z)) (g (diskShift (-h n) z)) ≤ ε
    rw [show -b n = h n - b n + -h n by ring, diskShift_add]
    exact h1 _
  · rintro ⟨hh, hm⟩ ε hε
    filter_upwards [(isMerged_iff_splice hh hfg).1 hm _ (half_pos hε),
      hh.eventually_gt_atTop ε⁻¹] with n h1 h2
    exact ⟨h n, ε / 2, half_lt_self hε, h2, by simpa using hε, h1⟩

end Limits

end Links5

end
