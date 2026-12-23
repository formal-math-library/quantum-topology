/-
A tube over an arc of a meridian region is slid to the other side of the core.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.ArcGerm
import Canon.Lemmas.Links5.Proofs.Cerf.MeridianRegion
import Canon.Lemmas.Links5.Proofs.Cerf.ThinTubes

/-!
# Slides over an arc of the meridian region

A tube whose framed core runs over the graph of `slideGraph` in the meridian region of another tube
is thinned out except over the middle of the graph, where it gets the thickness which the definition
of a slide asks for.

## Main results

* `Links5.Cerf.exists_thin_system`: thin tubes with given framed cores, one of them exact over an
  arc.
* `Links5.Cerf.exists_arc_system`: the same with full thickness over the middle of the arc.
* `Links5.Cerf.exists_isSlide_of_arc`: the slide.
-/

open Set Filter Function Metric Manifold HandleCalculus HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

/-- A map which avoids a closed set along a compact set avoids it nearby. -/
theorem exists_radius_notMem {X : Type*} [TopologicalSpace X] {f : ℝ × ℂ → X} (hf : Continuous f)
    {L : Set X} (hL : IsClosed L) {J : Set ℝ} (hJ : IsCompact J) (h : ∀ t ∈ J, f (t, 0) ∉ L) :
    ∃ r > 0, ∀ t ∈ J, ∀ w : ℂ, ‖w‖ < r → f (t, w) ∉ L := by
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ J, f (t, w) ∉ L :=
    hJ.eventually_forall_of_forall_eventually (P := fun w t => f (t, w) ∉ L) fun t ht =>
      ((hf.comp continuous_swap).tendsto ((0, t) : ℂ × ℝ)).eventually
        (hL.isOpen_compl.eventually_mem (h t ht))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  exact ⟨r, hr, fun t ht w hw => hball w (mem_ball_zero_iff.2 hw) t ht⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {h : M → ℝ} {m : ℕ}
  (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0)
  {T : Fin m → ℝ × ℂ → M} (hT : IsTubeSystem {x | h x = 0} T) {i j : Fin m} (hij : i ≠ j)
  {W : ℝ × ℂ → M} (hW : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => W)
  (hj : ∀ t, T j (t, 0) = W (t, 0) ∧ IsFramed W t (frameVec (T j) t))
  {a ε c : ℝ} (hε : ε = 1 ∨ ε = -1) (hc : 0 < c)
  (hi : ∀ t, |t| < 23 / 32 → T i (t, 0) = meridianMap W a ε c 1 (slideArc 1 (t, 0)) ∧
    IsFramed (T i) t (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W a ε c 1) (slideArc 1 (t, 0))
      (Complex.I, (0 : ℝ))))
  (hrest : ∀ t, 7 / 10 ≤ |t| → |t| ≤ π → ∀ s w, ‖w‖ ≤ 57 / 5 * c → T i (t, 0) ≠ W (s, w))
  (hoff : ∀ k, k ≠ i → k ≠ j → ∀ t s w, ‖w‖ ≤ 57 / 5 * c → T k (t, 0) ≠ W (s, w))
include hh hreg hT hij hW hj hε hc hi hrest hoff

/-- Thin tubes with the given framed cores: the tube `j` is the wide tube `W`, the tube `i` is exact
over an arc, and the rest is off `W`. -/
theorem exists_thin_system : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 2 * ρ < c ∧ ∃ B : Fin m → ℝ × ℂ → M,
    IsTubeSystem {x | h x = 0} B ∧
    (∀ k t, B k (t, 0) = T k (t, 0) ∧ IsFramed (T k) t (frameVec (B k) t)) ∧
    (∀ s w, B j (s, w) = W (s, shrinkDisc ρ w)) ∧
    (∀ t w, |t| ≤ 7 / 10 →
      B i (t, w) = meridianMap W a ε c 1 (slideArc 1 (t, ρ • squeeze w))) ∧
    (∀ t w s z, 7 / 10 ≤ |t| → |t| ≤ π → ‖z‖ ≤ 57 / 5 * c → B i (t, w) ≠ W (s, z)) ∧
    ∀ k, k ≠ i → k ≠ j → ∀ t w s z, ‖z‖ ≤ 57 / 5 * c → B k (t, w) ≠ W (s, z) := by
  have hs0 : squeeze 0 = 0 := squeeze_of_norm_le (by simp)
  have hκ : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ) := contDiff_const
  have hκ0 : ∀ _ : ℝ, (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := fun _ => ⟨one_pos, le_rfl⟩
  set E := windowTube W a ε c 1 fun _ => 1
  have hE0 : ∀ t, E (t, 0) = meridianMap W a ε c 1 (slideArc 1 (t, 0)) := fun t => by
    simp only [E, windowTube, hs0, smul_zero]
  obtain ⟨P, hPs, hPp, hPl, hPc, r₀, hr₀, hPE⟩ := exists_core_germ hh hreg hT i (b := 7 / 10)
    (q := 23 / 32) (E := E) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
    (fun t _ => Eventually.of_forall fun p =>
      ⟨contMDiff_prod_iff.1 (contMDiff_windowTube hW hε (.inr rfl) hκ hκ0) p, hW.mem 0 _⟩)
    (fun t ht => (hE0 t).trans (hi t ht).1.symm)
    (fun t _ => injective_mfderiv_windowTube hW hε hc (.inr rfl) hκ hκ0 _)
    fun t ht => by
      rw [frameVec_windowTube hW hε (.inr rfl) hκ hκ0]
      exact (hi t ht).2.smul (by norm_num)
  -- maps with the given framed cores
  set K : Fin m → ℝ × ℂ → M := update (update T j W) i P
  have hKi : K i = P := update_self ..
  have hKj : K j = W := (update_of_ne hij.symm ..).trans (update_self ..)
  have hKk : ∀ k, k ≠ i → k ≠ j → K k = T k := fun k hki hkj =>
    (update_of_ne hki ..).trans (update_of_ne hkj ..)
  have hcases : ∀ {p : Fin m → Prop}, p i → p j → (∀ k, k ≠ i → k ≠ j → p k) → ∀ k, p k :=
    fun h1 h2 h3 k => by
      rcases eq_or_ne k i with rfl | hki
      · exact h1
      · rcases eq_or_ne k j with rfl | hkj
        exacts [h2, h3 k hki hkj]
  have hKs : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (K k) :=
    hcases (hKi ▸ hPs) (hKj ▸ hW.contMDiff 0) fun k h1 h2 => hKk k h1 h2 ▸ hT.contMDiff k
  have hKc : ∀ k t, K k (t, 0) = T k (t, 0) := hcases (fun t => hKi ▸ (hPc t).2.1)
    (fun t => hKj ▸ (hj t).1.symm) fun k h1 h2 t => by rw [hKk k h1 h2]
  have hKf : ∀ k t, IsFramed (T k) t (frameVec (K k) t) := hcases (fun t => hKi ▸ (hPc t).2.2)
    (fun t => hKj ▸ (hj t).2.symm (coreVec_congr (hW.contMDiff 0) (hT.contMDiff j)
      fun s => (hj s).1)) fun k h1 h2 t => by rw [hKk k h1 h2]; exact isFramed_frameVec _ _
  obtain ⟨r₁, hr₁, hK⟩ := exists_isTubeSystem_of_cores hh hreg (K := K) hKs
    (hcases (hKi ▸ hPp) (hKj ▸ hW.periodic 0) fun k h1 h2 => hKk k h1 h2 ▸ hT.periodic k)
    (hcases (hKi ▸ hPl) (hKj ▸ hW.mem 0) fun k h1 h2 => hKk k h1 h2 ▸ hT.mem k)
    (hcases (hKi ▸ fun t => (hPc t).1) (hKj ▸ fun t => hW.mfderiv_injective 0 _)
      fun k h1 h2 => hKk k h1 h2 ▸ fun t => hT.mfderiv_injective k _)
    fun k l s t e => by
      rw [hKc, hKc] at e
      exact ⟨(hT.injective k l s t 0 0 e).1, (hT.injective k l s t 0 0 e).2.2⟩
  -- thinness
  set L := W '' (univ ×ˢ closedBall (0 : ℂ) (57 / 5 * c))
  have hL : IsClosed L := (hW.isCompact_tube_image 0 _).isClosed
  have hLn : ∀ {x}, x ∉ L → ∀ s z, ‖z‖ ≤ 57 / 5 * c → x ≠ W (s, z) := fun hx s z hz e =>
    hx ⟨(s, z), ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩, e.symm⟩
  have hLn' : ∀ {x}, (∀ s z, ‖z‖ ≤ 57 / 5 * c → x ≠ W (s, z)) → x ∉ L := by
    rintro x hx ⟨⟨s, z⟩, ⟨-, hz⟩, e⟩
    exact hx s z (mem_closedBall_zero_iff.1 hz) e.symm
  obtain ⟨r₂, hr₂, hPL⟩ := exists_radius_notMem hPs.continuous hL
    (J := Icc (-π) π ∩ {t | 7 / 10 ≤ |t|})
    (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)) fun t ht => by
      rw [(hPc t).2.1]
      exact hLn' (hrest t ht.2 (abs_le.2 ht.1))
  have hrk : ∀ k, ∃ r > (0 : ℝ), k ≠ i → k ≠ j → ∀ t w, ‖w‖ < r → T k (t, w) ∉ L := fun k => by
    by_cases hk : k ≠ i ∧ k ≠ j
    · obtain ⟨r, hr, h⟩ := exists_radius_notMem (hT.contMDiff k).continuous hL
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) fun t _ => hLn' (hoff k hk.1 hk.2 t)
      refine ⟨r, hr, fun _ _ t w hw => ?_⟩
      obtain ⟨s, hs, e⟩ := hT.exists_mem_Icc k t w
      exact e ▸ h s hs w hw
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose r hr hTL using hrk
  obtain ⟨ρ, hρ, hρ2, hρc, hρ₀, hρ₁, hρ₂, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 2 * ρ < c ∧
      2 * ρ < r₀ ∧ 2 * ρ < r₁ ∧ 2 * ρ < r₂ ∧ ∀ k, 2 * ρ < r k := by
    have hlt : ∀ {r : ℝ}, 0 < r → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 2 * ρ < r := fun hr => by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with ρ h
      linarith [h.2]
    obtain ⟨ρ, ⟨h1, h2, h3, h4, h5, h6⟩, h0⟩ := (((hlt one_pos).and ((hlt hc).and ((hlt hr₀).and
      ((hlt hr₁).and ((hlt hr₂).and (eventually_all.2 fun k => hlt (hr k))))))).and
        self_mem_nhdsWithin).exists
    exact ⟨ρ, h0, by linarith, h2, h3, h4, h5, h6⟩
  have hρ1 : ρ ≤ 1 := hρ2.trans (by norm_num)
  set g : Fin m → ℂ → ℂ := update (fun _ => shrinkDisc ρ) i (squeezeMix 0 ρ)
  have hgi : g i = squeezeMix 0 ρ := update_self ..
  have hgk : ∀ k, k ≠ i → g k = shrinkDisc ρ := fun k hk => update_of_ne hk ..
  have hcases' : ∀ {p : Fin m → Prop}, p i → (∀ k, k ≠ i → p k) → ∀ k, p k := fun h1 h2 =>
    hcases h1 (h2 j hij.symm) fun k hk _ => h2 k hk
  have hgr : ∀ k w, ‖g k w‖ ≤ 2 * ρ := hcases' (hgi ▸ fun w => (norm_squeezeMix_zero_lt hρ w).le)
    fun k hk => hgk k hk ▸ norm_shrinkDisc_le hρ hρ2
  have hg0 : ∀ k, g k 0 = 0 := hcases' (hgi ▸ smul_zero _) fun k hk => hgk k hk ▸ smul_zero _
  have hgd : ∀ k, HasFDerivAt (g k) (ρ • ContinuousLinearMap.id ℝ ℂ) 0 := hcases' (by
    refine ((hasFDerivAt_id (0 : ℂ)).const_smul ρ).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
    rw [hgi, squeezeMix_zero, squeeze_of_norm_le (mem_ball_zero_iff.1 hw).le]
    rfl) fun k hk => hgk k hk ▸ hasFDerivAt_shrinkDisc_zero ρ
  refine ⟨ρ, hρ, hρ2, hρc, fun k p => K k (p.1, g k p.2), hK g
    (hcases' (hgi ▸ contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), ρ))).prodMk
      contDiff_id)) fun k hk => hgk k hk ▸ contDiff_shrinkDisc hρ.le hρ1)
    (hcases' (hgi ▸ injective_squeezeMix le_rfl hρ.le (by linarith))
      fun k hk => hgk k hk ▸ shrinkDisc_injective hρ hρ1)
    (hcases' (hgi ▸ injective_fderiv_squeezeMix le_rfl hρ.le (by linarith))
      fun k hk => hgk k hk ▸ fderiv_shrinkDisc_injective hρ hρ1)
    fun k w => (hgr k w).trans_lt hρ₁, fun k t => ⟨?_, ?_⟩, fun s w => ?_, fun t w ht => ?_,
    fun t w s z ht ht' hz => ?_, fun k hki hkj t w s z hz => ?_⟩
  · simp only [hg0, hKc]
  · rw [(coreVec_frameVec_comp (hKs k) (hasDerivAt_id t) (hgd k) (hg0 k) (by rfl)).2]
    exact (hKf k t).smul hρ
  · simp only [hKj, hgk j hij.symm]
  · have hn : ‖ρ • squeeze w‖ ≤ 2 * ρ := squeezeMix_zero ρ w ▸ (norm_squeezeMix_zero_lt hρ w).le
    simp only [hKi, hgi]
    rw [squeezeMix_zero, hPE t _ ht (hn.trans_lt hρ₀)]
    simp only [E, windowTube, squeeze_of_norm_le (hn.trans (by linarith)), one_smul]
  · simp only [hKi]
    exact hLn (hPL t ⟨abs_le.1 ht', ht⟩ _ ((hgr i w).trans_lt hρ₂)) s z hz
  · simp only [hKk k hki hkj]
    exact hLn (hTL k hki hkj t _ ((hgr k w).trans_lt (hρr k))) s z hz

omit hh hreg hT hij hW hj hε hc hi hrest hoff

/-- Beyond three the two arcs agree. -/
theorem slideArc_eq {v : ℝ} (hv : v = 0 ∨ v = 1) {t : ℝ} (ht : 3 ≤ |16 * t|) (w : ℂ) :
    slideArc v (t, w) = slideArc 1 (t, w) := by
  rcases hv with rfl | rfl
  · simp [slideArc, slideGraph_of_three_le ht]
  · rfl

/-- The middle part of the two arcs is near the core. -/
theorem norm_slideArc_le {v : ℝ} (hv : v = 0 ∨ v = 1) {t : ℝ} (ht : |t| < 5 / 8) {w : ℂ}
    (hw : ‖w‖ < 2) : ‖(slideArc v (t, w)).1‖ ≤ 57 / 5 := by
  have hre := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
  have hg := abs_le.1 (abs_slideGraph_le (16 * t))
  have ht' := abs_lt.1 ht
  have h1 : (slideArc v (t, w)).1.re ^ 2 ≤ 10 ^ 2 := by
    rw [slideArc_re]
    exact sq_le_sq' (by linarith) (by linarith)
  have h2 : (slideArc v (t, w)).1.im ^ 2 ≤ (13 / 4) ^ 2 := by
    rw [slideArc_im]
    rcases hv with rfl | rfl
    · exact sq_le_sq' (by linarith) (by linarith)
    · exact sq_le_sq' (by linarith) (by linarith)
  have h3 := Complex.sq_norm (slideArc v (t, w)).1
  rw [Complex.normSq_apply] at h3
  refine le_of_not_gt fun h => ?_
  nlinarith

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- Over the arc the thin tube is replaced by one of full thickness, on either side of the core. -/
theorem exists_arc_system {S : Set M} {B : Fin m → ℝ × ℂ → M} (hB : IsTubeSystem S B)
    (hW : IsTubeSystem S fun _ : Fin 1 => W) (hε : ε = 1 ∨ ε = -1) (hc : 0 < c) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hρc : 2 * ρ < c)
    (hBj : ∀ s w, B j (s, w) = W (s, shrinkDisc ρ w))
    (hBi : ∀ t w, |t| ≤ 7 / 10 →
      B i (t, w) = meridianMap W a ε c 1 (slideArc 1 (t, ρ • squeeze w)))
    (hBL : ∀ t w s z, 7 / 10 ≤ |t| → |t| ≤ π → ‖z‖ ≤ 57 / 5 * c → B i (t, w) ≠ W (s, z))
    (hBk : ∀ k, k ≠ i → k ≠ j → ∀ t w s z, ‖z‖ ≤ 57 / 5 * c → B k (t, w) ≠ W (s, z))
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ0 : ∀ t, κ t ∈ Ioc (0 : ℝ) 1)
    (hκρ : ∀ t, 9 / 16 ≤ |t| → κ t = ρ) {v : ℝ} (hv : v = 0 ∨ v = 1) :
    ∃ Q : ℝ × ℂ → M, IsTubeSystem S (update B i Q) ∧
      (∀ t w, |t| ≤ 7 / 10 → Q (t, w) = windowTube W a ε c v κ (t, w)) ∧
      ∀ t w, 9 / 16 ≤ |t| → |t| ≤ π → Q (t, w) = B i (t, w) := by
  set F := windowTube W a ε c v κ
  have hFB : ∀ t w, 9 / 16 ≤ |t| → |t| ≤ 7 / 10 → F (t, w) = B i (t, w) := fun t w ht ht' => by
    rw [hBi t w ht', ← slideArc_eq hv (by rw [abs_mul]; norm_num; linarith)]
    simp only [F, windowTube, hκρ t ht]
  have hFn : ∀ t w, |t| < 5 / 8 → ∃ s z, ‖z‖ ≤ 57 / 5 * c ∧ F (t, w) = W (s, z) := fun t w ht => by
    obtain ⟨s, z, hz, e⟩ := exists_meridianMap_eq W a ε hc 1 (slideArc v (t, κ t • squeeze w))
    refine ⟨s, z, ?_, e⟩
    rw [hz, mul_comm]
    refine mul_le_mul_of_nonneg_right (norm_slideArc_le hv ht ?_) hc.le
    rw [norm_smul, Real.norm_of_nonneg (hκ0 t).1.le]
    nlinarith [norm_squeeze_lt w, norm_nonneg (squeeze w), (hκ0 t).1, (hκ0 t).2]
  have hFi := injective_windowTube hW hε hc hv hκ0 (a := a)
  have hoff : ∀ t w s z, |t| < 9 / 16 → 5 / 8 ≤ |s| → |s| ≤ π → F (t, w) ≠ B i (s, z) :=
    fun t w s z ht hs hs' e => by
      rcases le_or_gt |s| (7 / 10) with h | h
      · rw [← hFB s z (by linarith) h] at e
        rw [(Prod.mk.inj (hFi e)).1] at ht
        linarith
      · obtain ⟨s', z', hz', e'⟩ := hFn t w (by linarith)
        exact hBL s z s' z' h.le hs' hz' (e.symm.trans e')
  have hne : ∀ k, k ≠ i → ∀ t w p, |t| < 9 / 16 → F (t, w) ≠ B k p := fun k hk t w p ht e => by
    rcases eq_or_ne k j with rfl | hkj
    · have h1 := slideArc_squeeze_mem hv hκ0 (t, w)
      refine meridianMap_ne hW hc (r := 2 * ρ) ?_ (norm_shrinkDisc_le hρ hρ2 p.2)
        (e.trans (hBj _ _))
      exact hρc.trans (lt_mul_of_one_lt_right hc (lt_trans (by norm_num) h1.1))
    · obtain ⟨s', z', hz', e'⟩ := hFn t w (by linarith)
      exact hBk k hk hkj p.1 p.2 s' z' hz' (e.symm.trans e')
  obtain ⟨Q, hQ, hQF, hQB⟩ := exists_isTubeSystem_splice hB i (F := F) (a := 5 / 8) (b := 9 / 16)
    (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
    (fun t w _ => ⟨contMDiff_windowTube hW hε hv hκ hκ0 _,
      injective_mfderiv_windowTube hW hε hc hv hκ hκ0 _, hW.mem 0 _⟩)
    (fun t w s z _ _ e => Prod.mk.inj (hFi e))
    (fun t w ht ht' => hFB t w ht (by linarith)) hoff hne
  refine ⟨Q, hQ, fun t w ht => ?_, hQB⟩
  rcases lt_or_ge |t| (5 / 8) with h | h
  · exact hQF t w h
  · rw [hQB t w (by linarith) (by linarith [Real.pi_gt_three]), hFB t w (by linarith) ht]

include hh hreg hT hij hW hj hε hc hi hrest hoff

/-- **A tube over an arc of a meridian region differs by a slide from the tube on the other side of
the core.** -/
theorem exists_isSlide_of_arc : ∃ T' : Fin m → ℝ × ℂ → M, IsTubeSystem {x | h x = 0} T' ∧
    (∀ k, k ≠ i → ∀ t, T' k (t, 0) = T k (t, 0) ∧ IsFramed (T' k) t (frameVec (T k) t)) ∧
    (∀ t, 1 / 4 ≤ |t| → |t| ≤ π → T' i (t, 0) = T i (t, 0) ∧
      ∀ v, IsFramed (T i) t v → IsFramed (T' i) t v) ∧
    (∀ t, |t| < 1 / 2 → T' i (t, 0) = meridianMap W a ε c 1 (slideArc 0 (t, 0)) ∧
      IsFramed (T' i) t (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W a ε c 1) (slideArc 0 (t, 0))
        (Complex.I, (0 : ℝ)))) ∧
    ∃ A B : Node M, Relation.EqvGen IsProofIsotopy ⟨h, m, T'⟩ A ∧ A.IsSlide B ∧
      Relation.EqvGen IsProofIsotopy B ⟨h, m, T⟩ := by
  obtain ⟨ρ, hρ, hρ2, hρc, B, hB, hBf, hBj, hBi, hBL, hBk⟩ :=
    exists_thin_system hh hreg hT hij hW hj hε hc hi hrest hoff
  -- the thickness
  obtain ⟨κ, hκ, hκ0, hκ1, hκρ⟩ : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, κ t ∈ Ioc (0 : ℝ) 1) ∧
      (∀ t, |t| ≤ 1 / 2 → κ t = 1) ∧ ∀ t, 9 / 16 ≤ |t| → κ t = ρ := by
    set f : ℝ → ℝ := fun t => Real.smoothTransition ((81 / 256 - t ^ 2) / (17 / 256))
    have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
    refine ⟨fun t => ρ + (1 - ρ) * f t, contDiff_const.add (contDiff_const.mul hf), fun t => ?_,
      fun t ht => ?_, fun t ht => ?_⟩
    · have h0 : 0 ≤ f t := Real.smoothTransition.nonneg _
      have h1 : f t ≤ 1 := Real.smoothTransition.le_one _
      constructor <;> nlinarith
    · have h1 : f t = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div (by norm_num)).2 (by nlinarith [sq_abs t, abs_nonneg t]))
      simp only [h1]
      ring
    · have h1 : f t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs t, abs_nonneg t]) (by norm_num))
      simp only [h1]
      ring
  obtain ⟨Q₀, hQ₀, hQ₀F, hQ₀B⟩ := exists_arc_system hB hW hε hc hρ hρ2 hρc hBj hBi hBL hBk hκ hκ0
    hκρ (.inl rfl)
  obtain ⟨Q₁, hQ₁, hQ₁F, hQ₁B⟩ := exists_arc_system hB hW hε hc hρ hρ2 hρc hBj hBi hBL hBk hκ hκ0
    hκρ (.inr rfl)
  have hπ := Real.pi_gt_three
  have hs0 : squeeze 0 = 0 := squeeze_of_norm_le (by simp)
  have hQs : ∀ {Q}, IsTubeSystem {x | h x = 0} (update B i Q) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ Q ∧
        ∀ t w, Q (t + 2 * π, w) = Q (t, w) := fun hQ => by
    have h1 := hQ.contMDiff i
    have h2 := hQ.periodic i
    rw [update_self] at h1 h2
    exact ⟨h1, h2⟩
  -- the two tubes agree off the middle of the arc
  have hQQ : ∀ t w, 3 / 16 ≤ |t| → |t| ≤ π → Q₀ (t, w) = Q₁ (t, w) := fun t w ht ht' => by
    rcases le_or_gt |t| (7 / 10) with h | h
    · rw [hQ₀F t w h, hQ₁F t w h]
      simp only [windowTube]
      rw [slideArc_eq (.inl rfl) (by rw [abs_mul]; norm_num; linarith)]
    · rw [hQ₀B t w (by linarith) ht', hQ₁B t w (by linarith) ht']
  have hcos : ∀ {b t : ℝ}, 0 ≤ b → b < |t| → |t| ≤ π → Real.cos t < Real.cos b := fun hb h h' => by
    rw [← Real.cos_abs]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hb h' h
  -- the core and the framing of the tube over the graph
  have hf₁ : ∀ t, |t| ≤ π → Q₁ (t, 0) = T i (t, 0) ∧ IsFramed (T i) t (frameVec Q₁ t) :=
    fun t ht => by
      rcases lt_or_ge |t| (7 / 10) with h | h
      · have he : Q₁ =ᶠ[𝓝 (t, 0)] windowTube W a ε c 1 κ := by
          filter_upwards [continuous_fst.abs.continuousAt.eventually_lt continuousAt_const h]
            with p hp using hQ₁F p.1 p.2 hp.le
        obtain ⟨h1, h2⟩ := hi t (h.trans (by norm_num))
        rw [he.self_of_nhds, h1, (coreVec_frameVec_congr he).2,
          frameVec_windowTube hW hε (.inr rfl) hκ hκ0]
        exact ⟨by simp only [windowTube, hs0, smul_zero], h2.smul (by linarith [(hκ0 t).1])⟩
      · have he : Q₁ =ᶠ[𝓝 (t, 0)] B i := eventuallyEq_of_periodic (hQs hQ₁).2 (hB.periodic i)
          (by linarith) hQ₁B (hcos (by norm_num) (by linarith) ht)
        rw [he.self_of_nhds, (coreVec_frameVec_congr he).2]
        exact hBf i t
  have hf : ∀ k t, update B i Q₁ k (t, 0) = T k (t, 0) ∧
      IsFramed (T k) t (frameVec (update B i Q₁ k) t) := fun k t => by
    rcases eq_or_ne k i with rfl | hk
    · obtain ⟨s, n, hs, rfl⟩ := exists_eq_add_int t
      obtain ⟨h1, h2⟩ := hf₁ s (abs_le.2 ⟨hs.1.le, hs.2⟩)
      obtain ⟨h3, h4⟩ := coreVec_frameVec_add_int (hT.contMDiff k) (hT.periodic k) n s
      rw [update_self, apply_add_int (hQs hQ₁).2, apply_add_int (hT.periodic k),
        (coreVec_frameVec_add_int (hQs hQ₁).1 (hQs hQ₁).2 n s).2, IsFramed, h3, h4]
      exact ⟨h1, h2⟩
    · rw [update_of_ne hk]
      exact hBf k t
  -- the slide
  have hcr : ∀ p ∈ crossingDomain, ∃ s z, ‖z‖ ≤ 57 / 5 * c ∧
      meridianMap W a ε c 1 p = W (s, z) := by
    rintro p ⟨h1, h2, -⟩
    obtain ⟨s, z, hz, e⟩ := exists_meridianMap_eq W a ε hc 1 p
    refine ⟨s, z, ?_, e⟩
    rw [hz, mul_comm]
    refine mul_le_mul_of_nonneg_right (le_of_not_gt fun h => ?_) hc.le
    have h3 := Complex.sq_norm p.1
    rw [Complex.normSq_apply] at h3
    nlinarith [sq_lt_sq' (by linarith [(abs_lt.1 h1).1]) (abs_lt.1 h1).2,
      sq_lt_sq' (by linarith [(abs_lt.1 h2).1]) (abs_lt.1 h2).2]
  let N : Node M := ⟨h, m, update B i Q₀⟩
  have hN : N.IsRegular := ⟨hh, hreg, hQ₀⟩
  have hNi : N.tube i = Q₀ := update_self ..
  have hNk : ∀ k, k ≠ i → N.tube k = B k := fun k hk => update_of_ne hk ..
  obtain ⟨N₁, N₂, h₁, -, -, hsl, h₂⟩ := exists_isSlide_of_meridianCrossing hN
    (T' := update B i Q₁) hQ₁ hW hij (l := ρ) hρ (hρ2.trans (by norm_num))
    (fun s w => by rw [hNk j hij.symm, hBj])
    (fun k hk => by rw [hNk k hk, update_of_ne hk]) (a := a) (μ := 1) hε
    (Complex.ofReal_ne_zero.2 hc.ne') (by simp) one_ne_zero
    (fun k hki hkj p hp _ s w _ e => by
      obtain ⟨s', z, hz, e'⟩ := hcr p hp
      rw [hNk k hki] at e
      exact hBk k hki hkj s w s' z hz (e.symm.trans e'))
    (fun p hp _ s w _ e => by
      obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
      rw [hNi, apply_add_int (hQs hQ₀).2] at e
      rcases le_or_gt |t| (7 / 10) with h | h
      · rw [hQ₀F t w h] at e
        have h1 := eq_of_meridianMap_eq hW hε hc hp.2.2 (slideArc_squeeze_mem (.inl rfl) hκ0 (t, w))
          e.symm
        have h2 := hp.1
        rw [h1, slideArc_re] at h2
        exact ⟨16 * t, n, h2, by ring⟩
      · obtain ⟨s', z, hz, e'⟩ := hcr p hp
        have ht' : |t| ≤ π := abs_le.2 ⟨ht.1.le, ht.2⟩
        rw [hQ₀B t w (by linarith) ht', e'] at e
        exact absurd e (hBL t w s' z h.le ht' hz))
    (fun x w hx hw => by
      have hx' : |x / 16| < 1 / 2 := by
        rw [abs_div]
        norm_num
        linarith
      have e : 16 * (x / 16) = x := by ring
      rw [hNi, update_self, hQ₀F _ w (by linarith), hQ₁F _ w (by linarith)]
      simp only [windowTube, hκ1 _ hx'.le, squeeze_of_norm_le hw, one_smul, slideArc_zero,
        slideArc_one, e, and_self])
    (fun s w _ hs => by
      obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
      have h1 := hs n
      rw [add_sub_cancel_right] at h1
      rw [hNi, update_self, apply_add_int (hQs hQ₀).2, apply_add_int (hQs hQ₁).2]
      exact (hQQ t w (by linarith) (abs_le.2 ⟨ht.1.le, ht.2⟩)).symm)
  have hsub : ∀ A B : Node M, A.IsRegular ∧ B.IsRegular ∧ (A.IsTubeIsotopy B ∨ A.IsReparam B) →
      IsProofIsotopy A B := fun A B h => ⟨h.1, h.2.1, .inr h.2.2⟩
  -- the tube over the graph is the given one up to isotopy
  obtain ⟨σ, hσ⟩ := exists_areIsotopicTubes_of_isFramed hh hreg hT hQ₁ (fun k t => (hf k t).1)
    fun k t => (hf k t).2
  let R : Node M := ⟨h, m, fun k p => T k (p.1, reflection (σ k) p.2)⟩
  have hR : R.IsRegular := ⟨hh, hreg, isTubeSystem_reflection hT σ⟩
  have hTr : (⟨h, m, T⟩ : Node M).IsRegular := ⟨hh, hreg, hT⟩
  have hend : Relation.EqvGen IsProofIsotopy (N.withTube (update B i Q₁)) ⟨h, m, T⟩ :=
    .trans _ R _ (.rel _ _ ⟨hN.withTube hQ₁, hR, .inr (.inl
      (isTubeIsotopy_of_areIsotopicTubes rfl rfl (Equiv.refl _) (Equiv.refl _) hσ))⟩)
      (.symm _ _ (.rel _ _ ⟨hTr, hR, .inr (.inr ⟨rfl, rfl, Equiv.refl _, fun k =>
        ⟨0, 1, reflection (σ k), .inl rfl, reflection_eq _, fun s w => by simp [R]⟩⟩)⟩))
  refine ⟨update B i Q₀, hQ₀, fun k hk t => ?_, fun t ht ht' => ?_, fun t ht => ?_, N₁, N₂,
    h₁.mono hsub, hsl, .trans _ _ _ (h₂.mono hsub) hend⟩
  · rw [update_of_ne hk]
    exact ⟨(hBf k t).1, (hBf k t).2.symm (coreVec_congr (hT.contMDiff k) (hB.contMDiff k)
      fun s => (hBf k s).1)⟩
  · have he : Q₀ =ᶠ[𝓝 (t, 0)] Q₁ := eventuallyEq_of_periodic (hQs hQ₀).2 (hQs hQ₁).2
      (by linarith) hQQ (hcos (by norm_num) (by linarith) ht')
    obtain ⟨h1, h2⟩ := coreVec_frameVec_congr he
    have h3 := coreVec_congr (t := t) (hT.contMDiff i) (hQ₁.contMDiff i) fun s => (hf i s).1
    have h4 := (hf i t).2.symm h3
    rw [update_self] at h3 h4 ⊢
    rw [he.self_of_nhds]
    refine ⟨(hf₁ t ht').1, fun v hv => ?_⟩
    rw [IsFramed, h1, h2]
    exact h4.trans h3.symm hv
  · have he : Q₀ =ᶠ[𝓝 (t, 0)] windowTube W a ε c 0 κ := by
      filter_upwards [continuous_fst.abs.continuousAt.eventually_lt continuousAt_const ht]
        with p hp using hQ₀F p.1 p.2 (by linarith)
    rw [update_self, he.self_of_nhds]
    exact ⟨by simp only [windowTube, hs0, smul_zero], isFramed_of_frameVec_eq
      (show 0 < κ t / 8 by linarith [(hκ0 t).1]) ((coreVec_frameVec_congr he).2.trans
        (frameVec_windowTube hW hε (.inl rfl) hκ hκ0 t))⟩

end Links5.Cerf
