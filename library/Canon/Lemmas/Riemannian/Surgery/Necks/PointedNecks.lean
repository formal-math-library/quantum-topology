/-
Necks pass along pointed limits.
-/
import Canon.Lemmas.Gauge.Patching.Bootstrap
import Canon.Lemmas.Manifold.PullbackBilinearSection
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedEmbeddings
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CylinderQuotient
import Canon.Lemmas.Riemannian.Surgery.Necks.Limit

/-!
# Necks along pointed limits

* `Riemannian.Surgery.IsNeck.of_scaleMetric`: necks of a multiple of a metric.
* `Riemannian.IsPointedLimit.tendstoNear_pullback`: pullbacks by composites converge with all
  derivatives.
* `Riemannian.Surgery.IsNeck.eventually_comp`: a neck of the limit gives necks of every worse
  quality.
* `Riemannian.Surgery.IsCylinderMap.eventually_isNeck_comp`, `eventually_exists_isNeck`: a round cylinder in the limit gives
  necks of every quality about every point.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology
open SmoothConvergence (TendstoNear)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Riemannian

open Coord (Space)

/-- A neck of scale `Q` of `c g` is one of scale `c Q` of `g`. -/
theorem Surgery.IsNeck.of_scaleMetric {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
    {ε Q c : ℝ} {φ : Space n → M} (hc : 0 < c)
    (h : Surgery.IsNeck (scaleMetric g c) ε Q φ) : Surgery.IsNeck g ε (c * Q) φ := by
  have e : (fun z => Q • Surgery.pullback (scaleMetric g c) φ z - Surgery.cylinder z) =
      fun z => (c * Q) • Surgery.pullback g φ z - Surgery.cylinder z := by
    funext z
    ext a b
    show Q * (scaleMetric g c).inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z a)
        (mfderiv (𝓡 n) (𝓡 n) φ z b) - Surgery.cylinder z a b =
      c * Q * g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z a) (mfderiv (𝓡 n) (𝓡 n) φ z b) - Surgery.cylinder z a b
    rw [scaleMetric_inner hc]
    ring
  exact ⟨h.quality_pos, mul_pos hc h.scale_pos, h.contMDiffOn, h.injOn,
    fun j hj z hz => e ▸ h.close j hj z hz⟩

variable {n : ℕ} {ι : Type*} {H : Type*} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] {M : ι → Type u}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

/-- **Pullbacks converge**: by the composites of the maps with a map into the limit, smooth near
a point. -/
theorem IsPointedLimit.tendstoNear_pullback [T2Space H] (hF : IsPointedLimit l g x h p F)
    {φ : Space n → H} {O : Set (Space n)} (hO : IsOpen O)
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ O) {z : Space n} (hz : z ∈ O) :
    TendstoNear l (fun i => Surgery.pullback (g i) (fun w => F i (φ w)))
      (Surgery.pullback h φ) z := by
  set y := φ z
  set c := chartAt (Space n) y
  have hc : c ∈ atlas (Space n) H := chart_mem_atlas _ y
  obtain ⟨K, hK, hKy⟩ : ∃ K, IsCompact K ∧ K ∈ 𝓝 y :=
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
    exists_compact_mem_nhds y
  set W := O ∩ φ ⁻¹' (c.source ∩ interior K)
  have hW : IsOpen W := hφ.continuousOn.isOpen_inter_preimage hO (c.open_source.inter isOpen_interior)
  have hzW : z ∈ W := ⟨hz, mem_chart_source _ y, mem_interior_iff_mem_nhds.2 hKy⟩
  have hτ : ContDiffOn ℝ ∞ (c ∘ φ) W := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hc)).comp (hφ.mono inter_subset_left) fun w hw => hw.2.1)
  have hG := (hF.tendstoNear y).comp_right (φ := c ∘ φ) hW hzW hτ
  have hd : TendstoNear l (fun _ => fderiv ℝ (c ∘ φ)) (fderiv ℝ (c ∘ φ)) z :=
    SmoothConvergence.tendstoNear_const hW hzW (hτ.fderiv_of_isOpen hW (by simp))
  have hpair := (hG.prodMk hd).comp isOpen_univ
    Manifold.contDiff_bilinearComp_self.contDiffOn (mem_univ _)
  -- the value of a pullback read through the chart
  have hval : ∀ (G : (x : H) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ),
      ∀ w ∈ W, ∀ u v : Space n,
        chartMetric G c (c (φ w)) (fderiv ℝ (c ∘ φ) w u) (fderiv ℝ (c ∘ φ) w v) =
          G (φ w) (mfderiv (𝓡 n) (𝓡 n) φ w u) (mfderiv (𝓡 n) (𝓡 n) φ w v) := fun G w hw u v => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp w ((contMDiffAt_of_mem_maximalAtlas (n := ∞)
        (IsManifold.subset_maximalAtlas hc) hw.2.1).mdifferentiableAt (by simp))
      ((hφ.contMDiffAt (hO.mem_nhds hw.1)).mdifferentiableAt (by simp))]
    exact chartMetric_form_mfderiv G hc hw.2.1 _ _
  refine hpair.congr (hW.mem_nhds hzW) ?_ fun w hw => ?_
  · filter_upwards [hF.smooth K hK] with i hi w hw
    ext u v
    refine Eq.trans ?_ (hval (comapForm (F i) (g i)) w hw u v).symm
    have hdF : MDifferentiableAt (𝓡 n) (𝓡 n) (F i) (φ w) :=
      (hi _ (interior_subset hw.2.2)).mdifferentiableAt (by simp)
    let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) (F i) (φ w)
    let B : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ w
    have hAB : (mfderiv (𝓡 n) (𝓡 n) (fun w => F i (φ w)) w : Space n →L[ℝ] Space n) = A.comp B :=
      mfderiv_comp w hdF ((hφ.contMDiffAt (hO.mem_nhds hw.1)).mdifferentiableAt (by simp))
    let G : Space n →L[ℝ] Space n →L[ℝ] ℝ := (g i).inner (F i (φ w))
    show G ((mfderiv (𝓡 n) (𝓡 n) (fun w => F i (φ w)) w : Space n →L[ℝ] Space n) u)
        ((mfderiv (𝓡 n) (𝓡 n) (fun w => F i (φ w)) w : Space n →L[ℝ] Space n) v) =
      G (A (B u)) (A (B v))
    rw [hAB]
    rfl
  · ext u v
    exact (hval h.inner w hw u v).symm

namespace Surgery

/-- **Necks of the limit give necks**, of every worse quality. -/
theorem IsNeck.eventually_comp [T2Space H] (hF : IsPointedLimit l g x h p F) {ε₀ ε Q : ℝ}
    {ψ : Space n → H} (hψ : IsNeck h ε₀ Q ψ) (hε : ε₀ < ε) :
    ∀ᶠ i in l, IsNeck (g i) ε Q fun w => F i (ψ w) := by
  have hε0 : 0 < ε := hψ.quality_pos.trans hε
  have hinv : ε⁻¹ < ε₀⁻¹ := inv_strictAnti₀ hψ.quality_pos hε
  set L := ε⁻¹
  set K : Set (Space n) := {z | Real.exp (-L) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp L}
  have hK : IsCompact K := (isCompact_closedBall (0 : Space n) (Real.exp L)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hKsub : K ⊆ shell n ε₀⁻¹ := fun z hz =>
    ⟨(Real.exp_lt_exp.2 (neg_lt_neg hinv)).trans_le hz.1,
      hz.2.trans_lt (Real.exp_lt_exp.2 hinv)⟩
  have hcy : ContDiffOn ℝ ∞ (cylinder (E := Space n)) {0}ᶜ :=
    (contDiffOn_const.div (contDiff_norm_sq ℝ).contDiffOn fun z (hz : z ≠ 0) =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 hz)).smul contDiffOn_const
  set E : ∀ j : ℕ, ι → Space n → (Space n [×j]→L[ℝ] Space n →L[ℝ] Space n →L[ℝ] ℝ) := fun j i z =>
    iteratedFDeriv ℝ j (fun w => Q • pullback (g i) (fun w => F i (ψ w)) w - cylinder w) z
  set E₀ : ∀ j : ℕ, Space n → (Space n [×j]→L[ℝ] Space n →L[ℝ] Space n →L[ℝ] ℝ) := fun j z =>
    iteratedFDeriv ℝ j (fun w => Q • pullback h ψ w - cylinder w) z
  have hlim : ∀ z ∈ shell n ε₀⁻¹, TendstoNear l
      (fun i w => Q • pullback (g i) (fun w => F i (ψ w)) w - cylinder w)
      (fun w => Q • pullback h ψ w - cylinder w) z := fun z hz =>
    ((hF.tendstoNear_pullback (isOpen_shell n _) hψ.contMDiffOn hz).prodMk
      (SmoothConvergence.tendstoNear_const isOpen_compl_singleton (ne_zero_of_mem_shell hz)
        hcy)).comp isOpen_univ
      (Φ := fun a : (Space n →L[ℝ] Space n →L[ℝ] ℝ) × (Space n →L[ℝ] Space n →L[ℝ] ℝ) =>
        Q • a.1 - a.2) ((contDiff_fst.const_smul Q).sub contDiff_snd).contDiffOn (mem_univ _)
  set J := ⌊L⌋₊
  set B := Real.exp L ^ (2 + J) + 1
  have hB : 0 < B := by positivity
  have hη : 0 < (ε - ε₀) / B := div_pos (sub_pos.2 hε) hB
  have hev : ∀ᶠ i in l, ∀ j ≤ J, ∀ z ∈ K, ‖E j i z - E₀ j z‖ ≤ (ε - ε₀) / B := by
    refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ j ≤ J, ∀ z ∈ s,
        ‖E j i z - E₀ j z‖ ≤ (ε - ε₀) / B)
      (Eventually.of_forall fun _ _ _ z hz => absurd hz (notMem_empty z))
      (fun s t hst ht => ht.mono fun i hi j hj z hz => hi j hj z (hst hz))
      (fun s t hs ht => by
        filter_upwards [hs, ht] with i h1 h2 j hj z hz
        exact hz.elim (h1 j hj z) (h2 j hj z))
      fun z hz => ?_
    obtain ⟨V, hV, hu⟩ := (hlim z (hKsub hz)).tendstoUniformlyOn_iteratedFDeriv
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, ?_⟩
    have hall : ∀ j ∈ Finset.range (J + 1), ∀ᶠ i in l, ∀ w ∈ V,
        ‖E j i w - E₀ j w‖ ≤ (ε - ε₀) / B := fun j _ =>
      ((Metric.tendstoUniformlyOn_iff.1 (hu j)) _ hη).mono fun i hi w hw => by
        rw [← dist_eq_norm, dist_comm]
        exact (hi w hw).le
    filter_upwards [(Finset.eventually_all _).2 hall] with i hi j hj w hw
    exact hi j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) w hw
  filter_upwards [hF.smooth (ψ '' K) (hK.image_of_continuousOn
      (hψ.contMDiffOn.continuousOn.mono hKsub)),
    hF.injOn (ψ '' K) (hK.image_of_continuousOn (hψ.contMDiffOn.continuousOn.mono hKsub)), hev]
    with i hsm hinj hi
  have hshell : shell n ε⁻¹ ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  refine ⟨hε0, hψ.scale_pos, fun z hz => ?_, fun a ha b hb hab => ?_, fun j hj z hz => ?_⟩
  · exact ((hsm _ (mem_image_of_mem ψ (hshell hz))).comp z (hψ.contMDiffOn.contMDiffAt
      ((isOpen_shell n _).mem_nhds (hKsub (hshell hz))))).contMDiffWithinAt
  · exact hψ.injOn (hKsub (hshell ha)) (hKsub (hshell hb))
      (hinj (mem_image_of_mem ψ (hshell ha)) (mem_image_of_mem ψ (hshell hb)) hab)
  · have hjJ : j ≤ J := Nat.le_floor hj
    have hpow : ‖z‖ ^ (2 + j) ≤ B := by
      have h1 : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp (inv_nonneg.2 hε0.le)
      calc ‖z‖ ^ (2 + j) ≤ Real.exp L ^ (2 + j) := pow_le_pow_left₀ (norm_nonneg z) hz.2.le _
        _ ≤ Real.exp L ^ (2 + J) := pow_le_pow_right₀ h1 (by omega)
        _ ≤ B := le_add_of_nonneg_right zero_le_one
    calc ‖z‖ ^ (2 + j) * ‖E j i z‖
        ≤ ‖z‖ ^ (2 + j) * (‖E₀ j z‖ + ‖E j i z - E₀ j z‖) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le (E j i z) (E₀ j z)])
            (by positivity)
      _ ≤ ε₀ + B * ((ε - ε₀) / B) := by
          rw [mul_add]
          exact add_le_add (hψ.close j (hj.trans hinv.le) z (hKsub (hshell hz)))
            (mul_le_mul hpow (hi j hjJ z (hshell hz)) (norm_nonneg _) hB.le)
      _ = ε := by rw [mul_div_cancel₀ _ hB.ne']; ring

end Surgery

section Cylinder

variable {H : Type*} [TopologicalSpace H] [T2Space H]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H] {M : ι → Type u}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)]
  [∀ i, IsManifold (𝓡 3) ∞ (M i)]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M i => TangentSpace (𝓡 3) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : H => TangentSpace (𝓡 3) x)}
  {p : H} {F : ∀ i, H → M i}

/-- A cylinder map of the limit, injective on the shell of width `1/ε`, gives necks of quality `ε`
by composition. -/
theorem Surgery.IsCylinderMap.eventually_isNeck_comp (hF : IsPointedLimit l g x h p F) {Q : ℝ}
    {ρ : Space 3 → H} (hρ : IsCylinderMap h Q ρ) {ε : ℝ} (hinj : InjOn ρ (shell 3 ε⁻¹))
    (hε : 0 < ε) :
    ∀ᶠ i in l, IsNeck (g i) ε Q fun w => F i (ρ w) := by
  have hρo : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ρ {0}ᶜ := fun z hz =>
    (hρ.contMDiffAt z hz).contMDiffWithinAt
  refine eventually_isNeck_of_tendstoNear (g := g) (φ := fun i w => F i (ρ w))
    (Q := fun _ => Q) (l := l) (Eventually.of_forall fun _ => hρ.scale_pos) ?_
    (fun z hz => ?_) hε
  · set L := ε⁻¹
    set K : Set (Space 3) := {z | Real.exp (-L) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp L}
    have hK : IsCompact K := (isCompact_closedBall (0 : Space 3) (Real.exp L)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun z hz => mem_closedBall_zero_iff.2 hz.2
    have hK0 : K ⊆ {0}ᶜ := fun z hz => norm_pos_iff.1 ((Real.exp_pos _).trans_le hz.1)
    have himg := hK.image_of_continuousOn (hρo.continuousOn.mono hK0)
    filter_upwards [hF.smooth _ himg, hF.injOn _ himg] with i hsm hin
    refine ⟨fun z hz => ?_, fun a ha b hb hab => ?_⟩
    · exact ((hsm _ (mem_image_of_mem ρ (show z ∈ K from ⟨hz.1.le, hz.2.le⟩))).comp z
        (hρ.contMDiffAt z (ne_zero_of_mem_shell hz))).contMDiffWithinAt
    · exact hinj ha hb
        (hin (mem_image_of_mem ρ (show a ∈ K from ⟨ha.1.le, ha.2.le⟩))
          (mem_image_of_mem ρ (show b ∈ K from ⟨hb.1.le, hb.2.le⟩)) hab)
  · have h1 := (hF.tendstoNear_pullback isOpen_compl_singleton hρo (z := z) hz).comp isOpen_univ
      (Φ := fun a : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ => Q • a)
      (contDiff_id.const_smul Q).contDiffOn (mem_univ _)
    exact h1.congr (isOpen_compl_singleton.mem_nhds hz) (Eventually.of_forall fun _ _ _ => rfl)
      fun w hw => (hρ.pullback_eq w hw).symm

/-- **A round cylinder in the limit gives necks.** If `ρ` is injective where `ρ y = p`, then the
base points are eventually centres of necks of every quality. -/
theorem Surgery.IsCylinderMap.eventually_exists_isNeck (hF : IsPointedLimit l g x h p F) {Q : ℝ}
    {ρ : Space 3 → H} (hρ : IsCylinderMap h Q ρ) (hinj : InjOn ρ {0}ᶜ) {y : Space 3} (hy : y ≠ 0)
    (hyp : ρ y = p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ (Q' : ℝ) (φ : Space 3 → M i), IsNeck (g i) ε Q' φ ∧
      ∃ z, ‖z‖ = 1 ∧ φ z = x i := by
  set c := ‖y‖
  have hc : 0 < c := norm_pos_iff.2 hy
  have hpos : 0 < ε⁻¹ + |Real.log c| := by positivity
  filter_upwards [hρ.eventually_isNeck_comp hF (hinj.mono fun _ => ne_zero_of_mem_shell) (inv_pos.2 hpos),
    hF.base] with i hi hb
  exact ⟨Q, fun w => F i (ρ (c • w)), hi.dilate hc hε (by rw [inv_inv]), c⁻¹ • y, by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hc.ne'], by
    show F i (ρ (c • c⁻¹ • y)) = x i
    rw [smul_inv_smul₀ hc.ne', hyp, hb]⟩

end Cylinder

end Riemannian
