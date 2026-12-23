/-
Solutions on a manifold with a plug that leave a generator have energy.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Basepoint
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.QuietEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortBelow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueLabel

/-!
# Levels cost energy

A sequence of solutions on a manifold with a plug is near a generator after the time zero, and near
a generator long before. If it is not near the first generator at some times that tend to zero, its
limit is not constant. So the energies around the time zero do not tend to zero.

## Main result

* `SeibergWitten.HeegaardPlug.IsLevelSequence.exists_not_tendsto_energy`: levels cost energy.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open Manifold3 (circleSet)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}

/-- The multiplicity of the short orbit in the limit is the number of zeros across it. -/
theorem eq_of_integral_short {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    (hE : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.IsSteadyAt D (F.tubeMap q).2 ∧
      P.IsBoxAt F.tubeMap q ∧ P.TendstoAt F.tubeMap E q) {s : ℝ} {k l : ℕ}
    (hk : ∀ w, ‖w‖ ≤ F.short.radius / 2 → E (I * s) w = if w = 0 then (k : ℕ∞) else 0)
    (hl : ∃ᶠ n in atTop, ∫ w in ball 0 1, discDensity (P.form n)
      (fun w => (s, F.short (0, F.short.radius / 2 * w))) w = l) : k = l := by
  have hr : 0 < F.short.radius / 2 := half_pos F.short.radius_pos
  have hw (w : ℂ) (hw : w ∈ closedBall 0 (F.short.radius / 2)) :=
    hE (I * s, w) ((mem_closedBall_zero_iff.1 hw).trans_lt (half_lt_self F.short.radius_pos))
  have h1 := PathSequence.eventually_discDensity_eq (κ := .refl ℂ) (Φ := F.tubeMap)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)) hr (subset_univ _)
    (fun w h => (hw w h).1) (fun w h => (hw w h).2.1) (fun w h => (hw w h).2.2) (mem_ball_self hr)
    fun w hw => hk w (mem_closedBall_zero_iff.1 hw)
  obtain ⟨n, hn, hn'⟩ := (hl.and_eventually (h1.curry.mono fun n h => h.self_of_nhds)).exists
  refine Nat.cast_injective (R := ℝ) (hn'.symm.trans (Eq.trans ?_ hn))
  simp [PlugField.tubeMap]

variable [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {ε : ℝ}
  {x y : SymmetricProductSpace S g} {k l : ℕ}

omit [CompactSpace S] [ConnectedSpace S] in
open Classical in
/-- If the limit has only crossings over a parameter at a time near `[x, k]`, these are the points
of `x`. -/
theorem IsLevelSequence.eq_count (hD : IsPlugDiagram a b c T) (h : IsLevelSequence F A D P ε x k)
    (hL : HasLimit P (F 0) N B E) {s : ℝ} (hs : 0 < s)
    (h0 : ∀ p ≠ c.symm 0, p ∉ circleSet a ∩ circleSet b → N (1 / 2 + s * I) p = 0) {p : S}
    (hp : p ≠ c.symm 0) : N (1 / 2 + s * I) p = (points x).count p := by
  have hx {p : S} (hp : p ∈ points x) := mem_circleSet_of_mem_points h.mem_torus hp
  obtain ⟨r, -, hr⟩ := h.mem_torus.1
  have hr' (i : Fin g) : r i ∈ circleSet a ∩ circleSet b := hx (hr ▸ mem_points_mk.2 ⟨i, rfl⟩)
  let N₀ (ζ : ℂ) (p : S) : ℕ∞ := if p = c.symm 0 then 0 else N ζ p
  have h1 (q : ℂ × S) (hq : (q.2, 2 - q.1.re) ∈ (F 0).page.source) :
      P.TendstoAt (F 0).pageMap N₀ q := (hL.page q hq).congr <| by
    filter_upwards [continuousAt_snd.eventually_ne ((F 0).mem_page_source.1 hq).1] with z hz
    exact (if_neg hz).symm
  have h2 : ∀ᶠ n in atTop, IsNearLabel P (F 0) ε (SymmetricProductSpace.mk r) k n s := by
    obtain ⟨ρ, hρ, h2⟩ := h.exists_isNearLabel
    filter_upwards [h2, hρ.eventually_gt_atTop s] with n h2 h3
    exact hr ▸ h2 s ⟨hs, h3⟩
  have h3 (p : S) (hp : p ∉ circleSet a ∩ circleSet b) : N₀ (1 / 2 + s * I) p = 0 := by
    by_cases hp0 : p = c.symm 0
    · exact if_pos hp0
    · exact (if_neg hp0).trans (h0 p hp0 hp)
  obtain ⟨w, hw, hwN⟩ := h.exists_tuple h.isFine h1 hr'
    (nodup_points_mk.1 (hr ▸ nodup_points hD.isCurveFamily_lower h.mem_torus.1)) h2
    fun p hp => h3 p fun h4 => disjoint_left.1 (h.isFine.disjoint_basepoint p h4)
      ⟨_, mem_ball_self (by linarith [h.isFine.pos]), (chartAt ℂ p).left_inv
        (mem_chart_source ℂ p)⟩ hp
  have h4 : w = x := (h.isFine.eq_mk_of_mem_closure hr' (subset_closure hw) fun p hp => by
    by_contra h4
    have h5 := (hwN p).symm.trans (h3 p h4)
    rw [Nat.cast_eq_zero, Multiset.count_eq_zero] at h5
    exact h5 hp).trans hr
  rw [← h4, ← hwN p]
  exact (if_neg hp).symm

/-- If the paths are near `[y, l]` far below, the limit contains the short orbit `l` times there. -/
theorem IsLevelSequence.exists_short_eq_of_isNearLabel (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hS : ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤)
    {S₁ : ℝ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hl : ∀ n, ∀ s ∈ Ioo (-R n) (-S₁), IsNearLabel P (F 0) ε y l n s) :
    ∃ (δ : ℝ) (η : ℂ → ℂ) (k₀ : ℂ) (f : ℂ → Polynomial ℂ) (S₂ : ℝ),
      HasPolynomials (F 0) B E k δ η k₀ f ∧ Polynomial.X ^ l ∣ f 0 ∧ ∀ Z w : ℂ, Z.re < -S₂ →
        ‖w‖ ≤ (F 0).short.radius / 2 → E (I * Z) w = if w = 0 then (l : ℕ∞) else 0 := by
  obtain ⟨δ, η, k₀, f, hf⟩ := h.exists_hasPolynomials hD hL
  obtain ⟨N', hL', hm, hfin⟩ := h.exists_meetsPlaneAt hD hL hf
  have hst : IsStripLimit (F 0) N' (f 0) := ⟨hm, hfin, fun ζ p hp hζ => by
    rw [← ((hL.page (ζ, p) hp).eventually_eq (hL'.page (ζ, p) hp)).self_of_nhds]
    exact hS ζ p hp hζ⟩
  obtain ⟨l', S₂, hdvd, hE⟩ := h.exists_short_eq hD hL' hf hst
  obtain rfl : l' = l := by
    obtain ⟨s, hs⟩ := exists_lt (-max S₁ S₂)
    refine eq_of_integral_short (fun q hq => ⟨h.isSteadyAt_tubeMap hq, h.isBoxAt_tubeMap hq,
      hL.short q hq⟩) (s := s) (fun w hw => hE s w ?_ hw) ?_
    · exact hs.trans_le (neg_le_neg (le_max_right S₁ S₂))
    · refine Eventually.frequently ?_
      filter_upwards [hR.eventually_gt_atTop (-s)] with n hn
      exact (hl n s ⟨by linarith, hs.trans_le (neg_le_neg (le_max_left S₁ S₂))⟩).integral_short
  exact ⟨δ, η, k₀, f, S₂, hf, hdvd, hE⟩

/-- If the limit has only the points of `x` over the interior of the strip, it consists of the lines
of `x` and of `k` times the short orbit. -/
theorem IsLevelSequence.limit_eq (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hS : ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤)
    {S₁ : ℝ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hl : ∀ n, ∀ s ∈ Ioo (-R n) (-S₁), IsNearLabel P (F 0) ε y k n s)
    (hN : ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0, p ∉ points x → N ζ p = 0) :
    (∀ p ∈ points x, N (1 / 2) p = 1) ∧
      (∀ ζ : ℂ, 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) → ∀ w, B ζ w = 0) ∧
      ∀ ζ w : ℂ, ‖w‖ ≤ (F 0).short.radius / 2 → E ζ w = if w = 0 then (k : ℕ∞) else 0 := by
  obtain ⟨δ, η, k₀, f, S₂, hf, hdvd, hE⟩ := h.exists_short_eq_of_isNearLabel hD hL hS hR hl
  have hf0 : f 0 = Polynomial.X ^ k := by
    obtain ⟨h1, h2⟩ := hf.monic 0 (by simp)
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_X_pow k) h1 hdvd
      (by simp [h2])
  have hB (ζ : ℂ) (hζ : 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2)) (w : ℂ) : B ζ w = 0 := by
    refine (h.eq_zero_or_eq_top hD hL hζ w).resolve_right (hf.ne_top hL.back hζ ?_ w)
    rw [hf0, Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_ne_zero k (exp_ne_zero _)
  refine ⟨fun p hp => ?_, hB, fun ζ w hw => h.short_eq hD.lt hL hf hB hE ζ hw⟩
  classical
  have hpc : p ∈ circleSet a ∩ circleSet b := mem_circleSet_of_mem_points h.mem_torus hp
  have hp0 : p ≠ c.symm 0 := fun h1 => disjoint_left.1 (h.isFine.disjoint_basepoint p hpc)
    ⟨_, mem_ball_self (by linarith [h.isFine.pos]), (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩
    ⟨0, by simp, h1.symm⟩
  have hs : (1 / 2 : ℂ) ∈ verticalStrip 0 1 := by norm_num [verticalStrip]
  have h1 := (hL.page (1 / 2, p) ((F 0).mk_mem_source hp0
    (by norm_num))).isSheetCurveAt.eventually_eq <| by
      have h2 : {q | q ∈ points x ∧ q ≠ p}ᶜ ∈ 𝓝 p := ((points x).finite_toSet.subset
        fun q hq => hq.1).isClosed.isOpen_compl.mem_nhds fun h2 => h2.2 rfl
      filter_upwards [prod_mem_nhds ((isOpen_Ioo.preimage continuous_re).mem_nhds hs)
        (inter_mem h2 (isOpen_ne.mem_nhds hp0))] with z hz hzp
      exact hN _ hz.1 _ hz.2.2 fun h3 => hz.2.1 ⟨h3, hzp⟩
  have h2 : Tendsto (fun s : ℝ => (1 / 2 + s * I : ℂ)) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs1, hs0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  rw [← hs1, h.eq_count hD hL hs0 (fun q hq hqc => hN _ ?_ q hq fun h3 =>
    hqc (mem_circleSet_of_mem_points h.mem_torus h3)) hp0, Multiset.count_eq_one_of_mem
      (nodup_points hD.isCurveFamily_lower h.mem_torus.1) hp, Nat.cast_one]
  norm_num [verticalStrip]

/-- If the limit consists of the lines of `x` and of `k` times the short orbit, the paths are near
the generator `[x, k]` around the time zero, too. -/
theorem IsLevelSequence.eventually_isNearLabel (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hS : ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤)
    {S₁ : ℝ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hl : ∀ n, ∀ s ∈ Ioo (-R n) (-S₁), IsNearLabel P (F 0) ε y k n s)
    (hN : ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0, p ∉ points x → N ζ p = 0) :
    ∀ᶠ z in atTop ×ˢ 𝓝 0, IsNearLabel P (F 0) ε x k z.1 z.2 := by
  obtain ⟨h1, hB, hE⟩ := h.limit_eq hD hL hS hR hl hN
  have hx {q : S} (hq : q ∈ points x) : q ∈ circleSet a ∩ circleSet b :=
    mem_circleSet_of_mem_points h.mem_torus hq
  have hp {p : S} {r : ℝ} (hr : 0 < r) : p ∈ chartDisc p r :=
    ⟨_, mem_ball_self hr, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩
  refine (h.hasScreenLimit hL).eventually_isNearLabel hD.lt h.isFine (fun p => hx)
    (fun t _ q hq hqt hqx => hN _ ?_ _ ((F 0).page_source ▸ hq).1 fun h2 => hqx _ h2
      (hp h.isFine.pos)) (fun p hpx => ⟨p, hp h.isFine.pos, fun q hq => ⟨?_, fun hqp => hN _ ?_ _
        (fun h2 => ?_) fun h2 => ?_⟩⟩) (fun t _ q hq hqt _ => hB _ ?_ _) fun Z w _ hw => hE _ w hw
  · rw [verticalStrip, mem_preimage]
    simp only [add_re, sub_re, re_ofNat, ofReal_re, mul_I_re, add_im, ofReal_im]
    constructor <;> linarith [hqt.1, hqt.2]
  · rintro rfl
    simpa using h1 q hpx
  · norm_num [verticalStrip]
  · exact disjoint_left.1 (h.isFine.disjoint_basepoint p (hx hpx)) hq ⟨0, by simp, h2.symm⟩
  · exact disjoint_left.1 (h.isFine.disjoint p q (hx hpx) (hx h2) hqp.symm) hq
      (hp (by linarith [h.isFine.pos]))
  · simp only [add_re, sub_re, re_ofNat, ofReal_re, mul_I_re, add_im, ofReal_im]
    constructor <;> linarith [hqt.1, hqt.2, hD.lt]

/-- If the energy tends to zero, the limit is constant. -/
theorem IsLevelSequence.eq_of_tendsto_energy (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hS : ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤)
    {S₁ : ℝ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hl : ∀ n, ∀ s ∈ Ioo (-R n) (-S₁), IsNearLabel P (F 0) ε y l n s)
    (hE : ∀ S, Tendsto (fun n => P.energy n (-S) S (A n)ᶜ) atTop (𝓝 0)) :
    l = k ∧ ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0, p ∉ points x → N ζ p = 0 := by
  obtain ⟨ρ, hρ, hn⟩ := h.exists_isNearLabel
  have hpage (q : ℂ × S) (hq : (q.2, 2 - q.1.re) ∈ (F 0).page.source) :
      ∀ᶠ x in 𝓝 q, N x.1 x.2 ≠ ⊤ ∧ N x.1 x.2 = N q.1 x.2 := by
    have hv : ((F 0).pageMap q).2 ∈ (F 0).visible := .inl (.inl ((F 0).page.map_source hq))
    obtain ⟨U, hU, hUE⟩ := h.exists_tendsto_energy hE hv
    refine (hL.page q hq).eventually_eq_of_energy (h.isBoxAt_pageMap hq) (fun ζ p t => ?_)
      (h.isSteadyAt hv) (h.isBoundedAt hD hv) hU hUE
    simp [PlugField.pageMap, discMap, raise, add_sub_right_comm]
  have hshort (q : ℂ × ℂ) (hq : ‖q.2‖ < (F 0).short.radius) :
      ∀ᶠ x in 𝓝 q, E x.1 x.2 ≠ ⊤ ∧ E x.1 x.2 = E q.1 x.2 := by
    have hv : ((F 0).tubeMap q).2 ∈ (F 0).visible := by
      refine .inr ⟨_, ?_, rfl⟩
      have h1 := norm_exp_ofReal_mul_I (-(q.1.re * (F 0).short.rotation 0))
      push_cast at h1
      change ‖exp _ * q.2‖ < _
      rwa [norm_mul, h1, one_mul]
    obtain ⟨U, hU, hUE⟩ := h.exists_tendsto_energy hE hv
    refine (hL.short q hq).eventually_eq_of_energy (h.isBoxAt_tubeMap hq) (fun ζ p t => ?_)
      (h.isSteadyAt hv) (h.isBoundedAt hD hv) hU hUE
    simp [PlugField.tubeMap, raise]
  constructor
  · obtain ⟨-, -, -, -, S₂, -, -, h1⟩ := h.exists_short_eq_of_isNearLabel hD hL hS hR hl
    refine eq_of_integral_short (fun q hq => ⟨h.isSteadyAt_tubeMap hq, h.isBoxAt_tubeMap hq,
      hL.short q hq⟩) (s := 1) (fun w hw => ?_) ?_
    · rw [← h1 (-S₂ - 1 : ℝ) w (by simp) hw]
      refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun ζ => E ζ w)
        ((IsLocallyConstant.iff_eventually_eq _).2 fun ζ => ?_) _ _
      exact (Continuous.prodMk_left w).continuousAt.eventually ((hshort (ζ, w) (hw.trans_lt
        (half_lt_self (F 0).short.radius_pos))).mono fun x hx => hx.2)
    · refine Eventually.frequently ?_
      filter_upwards [hn, hρ.eventually_gt_atTop 1] with n h2 h3
      exact (h2 1 ⟨one_pos, h3⟩).integral_short
  · have hs {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) {p : S} (hp : p ≠ c.symm 0) :
        (p, 2 - ζ.re) ∈ (F 0).page.source :=
      (F 0).mk_mem_source hp ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
    have h1 (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) (p : S) (hp : p ≠ c.symm 0)
        (hpc : p ∉ circleSet a ∩ circleSet b) : N ζ p = 0 :=
      (h.eq_zero_of_tendsto_energy (B := B) (by linarith [hD.lt])
        (fun y hy => h.isBoundedAt hD (.inl hy)) hE).1 hL.page
          (fun ζ p hp hζ => (hS ζ p hp hζ).resolve_right (hpage (ζ, p) hp).self_of_nhds.1)
            ζ p (hs hζ hp) hpc
    intro ζ hζ p hp hpx
    classical
    have hζ' : (1 / 2 + (1 : ℝ) * I : ℂ) ∈ verticalStrip 0 1 := by norm_num [verticalStrip]
    have h2 := h.eq_count hD hL one_pos (h1 _ hζ') hp
    rw [Multiset.count_eq_zero_of_notMem hpx, Nat.cast_zero] at h2
    have h3 : ContinuousOn (fun ζ => decide (N ζ p = 0)) (verticalStrip 0 1) := fun ζ hζ =>
      ((continuousAt_const (y := decide (N ζ p = 0))).congr
        (((Continuous.prodMk_left p).continuousAt.eventually (hpage (ζ, p) (hs hζ hp))).mono
          fun ζ' h => by simp [h.2])).continuousWithinAt
    exact (decide_eq_decide.1 (((convex_Ioo (0 : ℝ) 1).linear_preimage reLm).isPreconnected.constant
      h3 hζ hζ')).2 h2

/-- **Levels cost energy**: if the paths are not near the generator `[x, k]` at some times that tend
to zero, the limit is not constant, and the energy near the time zero does not tend to zero. -/
theorem IsLevelSequence.exists_not_tendsto_energy (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hS : ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤)
    {S₁ : ℝ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hl : ∀ n, ∀ s ∈ Ioo (-R n) (-S₁), IsNearLabel P (F 0) ε y l n s) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hsx : ∀ n, ¬ IsNearLabel P (F 0) ε x k n (s n)) :
    ¬ (l = k ∧ ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0, p ∉ points x → N ζ p = 0) ∧
      ∃ S, ¬ Tendsto (fun n => P.energy n (-S) S (A n)ᶜ) atTop (𝓝 0) := by
  have h1 : ¬ (l = k ∧ ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0, p ∉ points x → N ζ p = 0) := by
    rintro ⟨rfl, hN⟩
    obtain ⟨n, hn⟩ := ((tendsto_id.prodMk hs).eventually
      (h.eventually_isNearLabel hD hL hS hR hl hN)).exists
    exact hsx n hn
  refine ⟨h1, by_contra fun h2 => h1 (h.eq_of_tendsto_energy hD hL hS hR hl fun S => ?_)⟩
  exact not_not.1 fun h3 => h2 ⟨S, h3⟩

end SeibergWitten.HeegaardPlug
