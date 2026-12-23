/-
Smooth convergence read in an embedding and in charts.
-/
import Canon.Geometry.Manifold.SmoothConvergence
import Canon.Lemmas.FloerAnalysis.CPT.Limit
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Energy
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# From the space of the embedding to charts

Bounded derivatives of all orders and pointwise convergence to a smooth map give convergence with
all derivatives on a convex part.  So the convergence of curves, read in the space of the
embedding, is convergence in `C^∞` in charts, also after a smooth change of parameters.

## Main results

* `Symplectic.GromovCompactness.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_bounds`: the
  analytic fact.
* `Symplectic.GromovCompactness.TendstoSmoothlyOn.manifold`: convergence in charts.
-/

open Set Filter Metric FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

section Analysis

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Eventual bounds on all derivatives and pointwise convergence to a smooth map give locally
uniform convergence of all derivatives on a convex set with unique derivatives. -/
theorem tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_bounds {s : Set P} (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) {f : ℕ → P → F} {g : P → F} (hg : ContDiffOn ℝ ∞ g s)
    (hlim : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hf : ∀ x ∈ s, ∃ r > 0, (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (s ∩ ball x r)) ∧
      ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ y ∈ s ∩ ball x r,
        ‖iteratedFDerivWithin ℝ k (f n) s y‖ ≤ C) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f n) s)
      (iteratedFDerivWithin ℝ k g s) atTop s := by
  have hpt : ∀ x ∈ s, Tendsto (fun n => iteratedFDerivWithin ℝ k (f n) s x) atTop
      (𝓝 (iteratedFDerivWithin ℝ k g s x)) := by
    intro x hx
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, g', hms, -, hg0, hgk⟩ := exists_subseq_contDiffOn_tendsto hs hu
      (f := fun n => f (ns n)) fun y hy => by
        obtain ⟨r, hr, h1, h2⟩ := hf y hy
        exact ⟨r, hr, hns.eventually h1, fun j => (h2 j).imp fun C hC => hns.eventually hC⟩
    have heq : EqOn g' g s := fun y hy => tendsto_nhds_unique (hg0.tendsto_at hy)
      ((hlim y hy).comp (hns.comp hms.tendsto_atTop))
    refine ⟨ms, ?_⟩
    rw [← iteratedFDerivWithin_congr heq hx]
    exact (hgk k).tendsto_at hx
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx => ?_
  obtain ⟨r, hr, hsm, hbd⟩ := hf x hx
  obtain ⟨C, hC⟩ := hbd (k + 1)
  have hcont := (hg.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hu) x hx
  set δ := min r (ε / (4 * (|C| + 1)))
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨(s ∩ ball x δ) ∩ iteratedFDerivWithin ℝ k g s ⁻¹'
      ball (iteratedFDerivWithin ℝ k g s x) (ε / 4),
    inter_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)))
      (hcont.preimage_mem_nhdsWithin (ball_mem_nhds _ (by positivity))), ?_⟩
  filter_upwards [hsm, hC, Metric.tendsto_nhds.1 (hpt x hx) (ε / 4) (by positivity)]
    with n h1 h2 h3 y hy
  have hyr : y ∈ s ∩ ball x r := ⟨hy.1.1, ball_subset_ball (min_le_left _ _) hy.1.2⟩
  have h4 := SmoothAscoli.norm_iteratedFDerivWithin_sub_le hs hu h1 h2 hyr ⟨hx, mem_ball_self hr⟩
  rw [← dist_eq_norm] at h4
  have hyd : ‖y - x‖ ≤ ε / (4 * (|C| + 1)) := by
    rw [← dist_eq_norm]; exact (mem_ball.1 hy.1.2).le.trans (min_le_right _ _)
  have h5 : C * ‖y - x‖ ≤ ε / 4 := by
    calc C * ‖y - x‖ ≤ (|C| + 1) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (norm_nonneg _)
      _ ≤ (|C| + 1) * (ε / (4 * (|C| + 1))) := mul_le_mul_of_nonneg_left hyd (by positivity)
      _ = ε / 4 := by field_simp
  have h6 := mem_ball.1 hy.2
  have t1 := dist_triangle4 (iteratedFDerivWithin ℝ k g s y) (iteratedFDerivWithin ℝ k g s x)
    (iteratedFDerivWithin ℝ k (f n) s x) (iteratedFDerivWithin ℝ k (f n) s y)
  linarith [dist_comm (iteratedFDerivWithin ℝ k (f n) s x) (iteratedFDerivWithin ℝ k g s x),
    dist_comm (iteratedFDerivWithin ℝ k (f n) s x) (iteratedFDerivWithin ℝ k (f n) s y)]

end Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set M} {e : M → W}

/-- **Convergence in charts.**  Curves that converge with all derivatives in the space of the
embedding converge in `C^∞`, read in charts, after a smooth change of parameters `h` that carries
a set `C₀ ∩ O`, with `C₀` closed and convex and `O` open, into the part of the side where they
converge. -/
theorem TendstoSmoothlyOn.manifold (T : IsStripTarget (E := E) T₀ T₁ e) {S U : Set (ℝ × ℝ)}
    {v : ℕ → ℝ × ℝ → M} {w : ℝ × ℝ → M} (hconv : TendstoSmoothlyOn e S U v w) (hS : IsSideSet S)
    (hU : IsOpen U) (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w (U ∩ S))
    (hsm : ∀ z ∈ U ∩ S, ∃ N ∈ 𝓝 z, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (v n) (N ∩ S))
    {C₀ O O' : Set ℂ} (hC : Convex ℝ C₀) (hCc : IsClosed C₀) (hne : (interior C₀).Nonempty)
    (hO : IsOpen O) (hO' : IsOpen O') {h : ℂ → ℝ × ℝ} (hh : ContDiffOn ℝ ∞ h O')
    (hCO : C₀ ∩ O ⊆ O') (hmaps : MapsTo h (C₀ ∩ O) (U ∩ S)) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E) (fun n z => v n (h z)) (fun z => w (h z)) atTop
      (C₀ ∩ O) := by
  have : ProperSpace W := FiniteDimensional.proper_real W
  refine ⟨hw.comp (hh.contMDiffOn.mono hCO) hmaps, fun z₀ hz₀ => ?_⟩
  set p₀ := h z₀
  have hp₀ : p₀ ∈ U ∩ S := hmaps hz₀
  obtain ⟨V, U₁, G, hV, hxV, hVs, hU₁, hVU, hG, hGe⟩ := T.exists_leftInverse (w p₀)
  obtain ⟨U₂, hU₂, hVeq⟩ := T.isClosedEmbedding.isInducing.isOpen_iff.1 hV
  obtain ⟨δ, hδ, hδsub⟩ := nhds_basis_closedBall.mem_iff.1 ((hU₁.inter hU₂).mem_nhds
    ⟨hVU hxV, show e (w p₀) ∈ U₂ from (hVeq ▸ hxV : w p₀ ∈ e ⁻¹' U₂)⟩)
  obtain ⟨N, hN, hvN⟩ := hsm p₀ hp₀
  -- a compact neighbourhood on the side
  have hwc : ContinuousWithinAt (e ∘ w) (U ∩ S) p₀ :=
    (T.contMDiff.continuous.comp_continuousOn hw.continuousOn) p₀ hp₀
  obtain ⟨r₁, hr₁, hr₁sub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem hN
    (hU.mem_nhds hp₀.1)) (show {p | p ∈ U ∩ S → e (w p) ∈ ball (e (w p₀)) (δ / 2)} ∈ 𝓝 p₀ from
      eventually_nhdsWithin_iff.1 (hwc.eventually (ball_mem_nhds _ (half_pos hδ)))))
  set K₁ : Set (ℝ × ℝ) := closedBall p₀ r₁ ∩ S
  have hK₁ : IsCompact K₁ := (isCompact_closedBall _ _).inter_right hS.isClosed
  have hK₁U : K₁ ⊆ U ∩ S := fun p hp => ⟨(hr₁sub hp.1).1.2, hp.2⟩
  have hunif : ∀ k, TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (e ∘ v n) S)
      (iteratedFDerivWithin ℝ k (e ∘ w) S) atTop K₁ := fun k =>
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK₁).1 ((hconv k).mono hK₁U)
  have hval : ∀ᶠ n in atTop, ∀ p ∈ K₁, dist (e (w p)) (e (v n p)) < δ / 2 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hunif 0) (δ / 2) (half_pos hδ)] with n hn p hp
    have h := hn p hp
    simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.dist_map] at h
    exact h
  -- a neighbourhood of the parameter
  have hhc : ContinuousAt h z₀ := hh.continuousOn.continuousAt (hO'.mem_nhds (hCO hz₀))
  obtain ⟨r₂, hr₂, hr₂sub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem
    (hO.mem_nhds hz₀.2) (hO'.mem_nhds (hCO hz₀))) (hhc.preimage_mem_nhds (ball_mem_nhds p₀ hr₁)))
  set s : Set ℂ := C₀ ∩ ball z₀ r₂
  have hsu : UniqueDiffOn ℝ s := (uniqueDiffOn_convex hC hne).inter isOpen_ball
  have hsC : s ⊆ C₀ ∩ O := fun z hz => ⟨hz.1, (hr₂sub (ball_subset_closedBall hz.2)).1.1⟩
  have hsK : MapsTo h s K₁ := fun z hz =>
    ⟨ball_subset_closedBall (hr₂sub (ball_subset_closedBall hz.2)).2, (hmaps (hsC hz)).2⟩
  have hwV : ∀ p ∈ K₁, w p ∈ V ∧ e (w p) ∈ ball (e (w p₀)) (δ / 2) := fun p hp => by
    have h1 : e (w p) ∈ ball (e (w p₀)) (δ / 2) := (hr₁sub hp.1).2 (hK₁U hp)
    refine ⟨hVeq ▸ (hδsub (ball_subset_closedBall (ball_subset_ball (by linarith) h1))).2, h1⟩
  have hvV : ∀ᶠ n in atTop, ∀ p ∈ K₁,
      v n p ∈ V ∧ e (v n p) ∈ closedBall (e (w p₀)) δ := by
    filter_upwards [hval] with n hn p hp
    have h1 : e (v n p) ∈ closedBall (e (w p₀)) δ := mem_closedBall.2 (by
      linarith [hn p hp, mem_ball.1 (hwV p hp).2, dist_triangle (e (v n p)) (e (w p)) (e (w p₀)),
        dist_comm (e (w p)) (e (v n p))])
    exact ⟨hVeq ▸ (hδsub h1).2, h1⟩
  set φ := chartAt E (w p₀)
  have hchart : (extChartAt 𝓘(ℝ, E) (w p₀) : M → E) = φ := by
    simp [extChartAt, OpenPartialHomeomorph.extend, φ]
  -- the coordinate maps
  set f : ℕ → ℂ → E := fun n => φ ∘ fun z => v n (h z)
  set g : ℂ → E := φ ∘ fun z => w (h z)
  have hfs : ∀ᶠ n in atTop, ∀ z ∈ s, f n z = G (e (v n (h z))) := by
    filter_upwards [hvV] with n hn z hz using (hGe _ (hn _ (hsK hz)).1).symm
  have hew : ContDiffOn ℝ ∞ (e ∘ w) (U ∩ S) :=
    contMDiffOn_iff_contDiffOn.1 (T.contMDiff.comp_contMDiffOn hw)
  have hgs : ∀ z ∈ s, g z = G (e (w (h z))) := fun z hz => (hGe _ (hwV _ (hsK hz)).1).symm
  have hg : ContDiffOn ℝ ∞ g s :=
    ((hG.comp ((hew.comp (hh.mono hCO) hmaps).mono hsC) fun z hz =>
      hVU (hwV _ (hsK hz)).1)).congr fun z hz => hgs z hz
  have hev : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (e ∘ v n) (N ∩ S) :=
    hvN.mono fun n hn => contMDiffOn_iff_contDiffOn.1 (T.contMDiff.comp_contMDiffOn hn)
  have hB : IsCompact (closedBall (e (w p₀)) δ) := isCompact_closedBall _ _
  have hBu : UniqueDiffOn ℝ (closedBall (e (w p₀)) δ) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨_, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ hδ)⟩
  have hGB : ContDiffOn ℝ ∞ G (closedBall (e (w p₀)) δ) := hG.mono fun y hy => (hδsub hy).1
  set K₀ : Set (ℝ × ℝ) := closedBall p₀ r₁ ∩ S
  have hKu : UniqueDiffOn ℝ (ball p₀ r₁ ∩ S) := by
    rw [inter_comm]; exact hS.uniqueDiffOn.inter isOpen_ball
  have hsKb : MapsTo h s (ball p₀ r₁ ∩ S) := fun z hz =>
    ⟨(hr₂sub (ball_subset_closedBall hz.2)).2, (hmaps (hsC hz)).2⟩
  have hbd : ∀ k : ℕ, ∃ Cb, ∀ᶠ n in atTop, ∀ y ∈ s,
      ‖iteratedFDerivWithin ℝ k (f n) s y‖ ≤ Cb := by
    intro k
    -- bounds on the three maps
    have hCv : ∀ j, ∃ Cj, ∀ᶠ n in atTop, ∀ p ∈ K₁,
        ‖iteratedFDerivWithin ℝ j (e ∘ v n) S p‖ ≤ Cj := by
      intro j
      obtain ⟨a, ha⟩ := hK₁.exists_bound_of_continuousOn
        ((hew.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
          (by rw [inter_comm]; exact hS.uniqueDiffOn.inter hU)).mono hK₁U)
      refine ⟨a + 1, ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hunif j) 1 one_pos] with n hn p hp
      have h1 := ha p hp
      rw [inter_comm U S, iteratedFDerivWithin_inter_open hU (hK₁U hp).1] at h1
      have h2 := hn p hp
      rw [dist_comm, dist_eq_norm] at h2
      exact (norm_le_insert' _ _).trans (add_le_add h1 h2.le)
    choose Cv hCv using hCv
    have hCG : ∀ j, ∃ Cj, ∀ y ∈ closedBall (e (w p₀)) δ,
        ‖iteratedFDerivWithin ℝ j G (closedBall (e (w p₀)) δ) y‖ ≤ Cj := fun j =>
      hB.exists_bound_of_continuousOn
        (hGB.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hBu)
    choose CG hCG using hCG
    have hCh : ∀ j, ∃ Cj, ∀ z ∈ closedBall z₀ r₂,
        ‖iteratedFDerivWithin ℝ j h O' z‖ ≤ Cj := fun j =>
      (isCompact_closedBall _ _).exists_bound_of_continuousOn
        ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hO'.uniqueDiffOn).mono
          fun z hz => (hr₂sub hz).1.2)
    choose Ch hCh using hCh
    set D₁ : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), |Ch j|
    set B₁ : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), |Cv j|
    set D₂ : ℝ := 1 + (k.factorial : ℝ) * B₁ * D₁ ^ k
    set B₂ : ℝ := ∑ j ∈ Finset.range (k + 1), |CG j|
    have hle : ∀ (F : ℕ → ℝ) j, j ≤ k → F j ≤ ∑ i ∈ Finset.range (k + 1), |F i| := fun F j hj =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |F i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega)))
    have hD₁ : 1 ≤ D₁ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
    refine ⟨k.factorial * B₂ * D₂ ^ k, ?_⟩
    filter_upwards [hfs, hev, hvV, (Filter.eventually_all_finset (Finset.range (k + 1))).2
      fun j _ => hCv j] with n hn hsmn hVn hbn y hy
    rw [iteratedFDerivWithin_congr (show EqOn (f n) (G ∘ ((e ∘ v n) ∘ h)) s from hn) hy]
    have hNS : ball p₀ r₁ ∩ S ⊆ N ∩ S :=
      fun p hp => ⟨(hr₁sub (ball_subset_closedBall hp.1)).1.1, hp.2⟩
    have hsm1 : ContDiffOn ℝ ∞ ((e ∘ v n) ∘ h) s :=
      (hsmn.mono hNS).comp (hh.mono fun z hz => hCO (hsC hz)) hsKb
    have hmapB : MapsTo ((e ∘ v n) ∘ h) s (closedBall (e (w p₀)) δ) := fun z hz =>
      (hVn _ (hsK hz)).2
    refine norm_iteratedFDerivWithin_comp_le hGB hsm1 (by exact_mod_cast le_top) hBu hsu hmapB hy
      (fun j hj => (hCG j _ (hmapB hy)).trans (hle CG j hj)) fun j hj1 hj => ?_
    have hb : ‖iteratedFDerivWithin ℝ j ((e ∘ v n) ∘ h) s y‖ ≤ j.factorial * B₁ * D₁ ^ j := by
      refine norm_iteratedFDerivWithin_comp_le (hsmn.mono hNS) (hh.mono fun z hz => hCO (hsC hz))
        (by exact_mod_cast le_top) hKu hsu hsKb hy (fun i hi => ?_) fun i hi1 hi => ?_
      · rw [inter_comm, iteratedFDerivWithin_inter_open isOpen_ball (hsKb hy).1]
        exact (hbn i (Finset.mem_range.2 (by omega)) _ (hsK hy)).trans
          ((hle Cv i (by omega)).trans (le_add_of_nonneg_left zero_le_one))
      · rw [iteratedFDerivWithin_subset (fun z hz => hCO (hsC hz)) hsu hO'.uniqueDiffOn
          (hh.of_le (by exact_mod_cast le_top)) hy]
        exact ((hCh i _ (ball_subset_closedBall hy.2)).trans
          ((hle Ch i (by omega)).trans (le_add_of_nonneg_left zero_le_one))).trans
            (le_self_pow₀ hD₁ (by omega))
    refine hb.trans ?_
    have hB₁ : 0 ≤ B₁ := by positivity
    calc (j.factorial : ℝ) * B₁ * D₁ ^ j ≤ k.factorial * B₁ * D₁ ^ k := by
          gcongr
      _ ≤ D₂ := le_add_of_nonneg_left zero_le_one
      _ ≤ D₂ ^ j := le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by omega)
  have hsmooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) s := by
    filter_upwards [hfs, hev, hvV] with n hn hsmn hVn
    refine ((hGB.comp ((hsmn.mono fun p (hp : p ∈ ball p₀ r₁ ∩ S) =>
      ⟨(hr₁sub (ball_subset_closedBall hp.1)).1.1, hp.2⟩).comp
      (hh.mono fun z hz => hCO (hsC hz)) hsKb) fun z hz => (hVn _ (hsK hz)).2)).congr hn
  have hlimp : ∀ z ∈ s, Tendsto (fun n => f n z) atTop (𝓝 (g z)) := fun z hz => by
    rw [hgs z hz]
    have h1 : Tendsto (fun n => e (v n (h z))) atTop (𝓝 (e (w (h z)))) := by
      have h2 := ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
        ((hunif 0).tendsto_at (hsK hz))
      simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using h2
    exact (((hG.continuousOn.continuousAt (hU₁.mem_nhds (hVU (hwV _ (hsK hz)).1))).tendsto).comp
      h1).congr' (hfs.mono fun n hn => (hn z hz).symm)
  have hall := tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_bounds
    (hC.inter (convex_ball z₀ r₂)) hsu hg hlimp fun x _ => ⟨1, one_pos,
      hsmooth.mono fun n hn => hn.mono inter_subset_left,
      fun k => (hbd k).imp fun Cb hCb => hCb.mono fun n hn y hy => hn y hy.1⟩
  -- the neighbourhood and the passage to `C₀ ∩ O`
  have hK : IsCompact (C₀ ∩ closedBall z₀ (r₂ / 2)) :=
    (isCompact_closedBall _ _).inter_left hCc
  have hKs : C₀ ∩ closedBall z₀ (r₂ / 2) ⊆ s := fun z hz =>
    ⟨hz.1, closedBall_subset_ball (half_lt_self hr₂) hz.2⟩
  have hev' : ∀ z ∈ s, s =ᶠ[𝓝 z] (C₀ ∩ O : Set ℂ) := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz.2] with y hy
    exact propext ⟨fun h' => hsC h', fun h' => ⟨h'.1, hy⟩⟩
  refine ⟨C₀ ∩ closedBall z₀ (r₂ / 2), ?_, fun z hz => hsC (hKs hz), fun z hz => ?_, ?_,
    fun k => ?_⟩
  · exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z₀ (half_pos hr₂))))
      fun z hz => ⟨hz.1.1, hz.2⟩
  · rw [extChartAt_source]
    exact hVs (hwV _ (hsK (hKs hz))).1
  · filter_upwards [hvV, hvN] with n hn hnN z hz
    refine ⟨by rw [extChartAt_source]; exact hVs (hn _ (hsK (hKs hz))).1, ?_⟩
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z => v n (h z)) s :=
      hnN.comp ((hh.mono fun z hz => hCO (hsC hz)).contMDiffOn)
        fun y hy => ⟨(hr₁sub (ball_subset_closedBall (hsKb hy).1)).1.1, (hsKb hy).2⟩
    exact ((h1 z (hKs hz)).congr_set (hev' z (hKs hz)))
  · have hu' := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      ((hall k).mono hKs)
    have hcs : ∀ (F : ℂ → E), ∀ z ∈ C₀ ∩ closedBall z₀ (r₂ / 2),
        iteratedFDerivWithin ℝ k F s z = iteratedFDerivWithin ℝ k F (C₀ ∩ O) z := fun F z hz =>
      iteratedFDerivWithin_congr_set (hev' z (hKs hz)) k
    exact (hu'.congr (Eventually.of_forall fun n z hz => hcs _ z hz)).congr_right
      fun z hz => hcs _ z hz

end Symplectic.GromovCompactness
