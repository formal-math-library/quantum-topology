/-
Small decaying corrections of a path as points of a moduli space, with a first order reading.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPoints
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalReading

/-!
# Corrections as points of the moduli space

Let corrections of a smooth path, indexed by a set in a normed space, be decaying sections that
solve the equation with one line of kernel, and let their time components and first derivatives
in the weighted supremum, and their forms in the supremum, be of the size of the parameter and
Lipschitz in it.  Then their transforms to the temporal gauge are points of the moduli space,
Lipschitz in the parameter on bounded sets, and the product with a form orthogonal to the orbit of
the path at one time reads them, to first order, as it reads the corrections.

* `FarTopology.InstantonClosed.exists_norm_temporalPoint_sub_le`: transforms are Lipschitz.
* `FarTopology.InstantonClosed.exists_abs_temporalPoint_reading_sub_le`: they read to first order.
* `FarTopology.InstantonClosed.exists_pointMap`: the map to the moduli space.
* `FarTopology.InstantonClosed.continuous_l2Inner_pathForm`: the reading is continuous.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- The product at one time with a continuous form is integrable. -/
theorem integrable_inner_pathForm (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) (t : ℝ) {h : Form M}
    (hh : ∀ a, Continuous (h a)) :
    Integrable (fun x => ∑ a, inner ℝ (pathForm F t a x) (h a x))
      (Manifold.frameVolume e.toFun) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  refine (continuous_finsetSum _ fun a _ => Continuous.inner ?_ (hh a)
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (continuous_apply a).comp (F.continuous.comp (continuous_const.prodMk continuous_id))

/-- The product at one time with a continuous form is continuous for compact convergence. -/
theorem continuous_l2Inner_pathForm (t : ℝ) {h : Form M} (hh : ∀ a, Continuous (h a)) :
    Continuous fun F : C(ℝ × M, Fin 3 → ℍ[ℝ]) => l2Inner e (pathForm F t) h := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have hev : Continuous fun z : C(ℝ × M, Fin 3 → ℍ[ℝ]) × M => z.1 (t, z.2) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hg : Continuous fun z : C(ℝ × M, Fin 3 → ℍ[ℝ]) × M =>
      ∑ a, inner ℝ (z.1 (t, z.2) a) (h a z.2) :=
    continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp hev).inner ((hh a).comp continuous_snd)
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hint : Continuous fun f : C(M, ℝ) => ∫ x, f x ∂Manifold.frameVolume e.toFun := by
    refine (LipschitzWith.of_dist_le_mul (K := ((Manifold.frameVolume e.toFun).real univ).toNNReal)
      fun f g => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, ← integral_sub
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      Real.coe_toNNReal _ measureReal_nonneg, mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (f - g).norm_coe_le_norm)
  exact hint.comp (ContinuousMap.continuous_of_continuous_uncurry (fun F : C(ℝ × M, Fin 3 → ℍ[ℝ]) =>
    (⟨fun x => ∑ a, inner ℝ (F (t, x) a) (h a x), hg.comp (Continuous.prodMk_right F)⟩ : C(M, ℝ)))
      hg)

/-- The products at one time subtract. -/
theorem l2Inner_pathForm_sub (F F' : C(ℝ × M, Fin 3 → ℍ[ℝ])) (t : ℝ) {h : Form M}
    (hh : ∀ a, Continuous (h a)) :
    l2Inner e (pathForm F t) h - l2Inner e (pathForm F' t) h =
      l2Inner e (fun a x => pathForm F t a x - pathForm F' t a x) h := by
  simp only [l2Inner, inner_sub_left, Finset.sum_sub_distrib]
  exact (integral_sub (integrable_inner_pathForm F t hh) (integrable_inner_pathForm F' t hh)).symm

omit [MeasurableSpace M] [BorelSpace M] in
/-- A smooth path of frames which is constant before and after two times has bounded transition
from a fixed frame. -/
theorem exists_abs_transition_le {F : ℝ → OrientedFrame o} {a₀ b₀ : ℝ}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b)
    (hl : ∀ t ≤ a₀, F t = F a₀) (hr : ∀ t, b₀ ≤ t → F t = F b₀) :
    ∃ Λ, 0 ≤ Λ ∧ ∀ t a c x, |e.transition (F t) x a c| ≤ Λ := by
  choose C hC using fun p : Fin 3 × Fin 3 =>
    ((isCompact_uIcc (a := a₀) (b := b₀)).prod (isCompact_univ (X := M))
      ).exists_bound_of_continuousOn (hF p.1 p.2).continuous.continuousOn
  refine ⟨∑ p, max (C p) 0, Finset.sum_nonneg fun p _ => le_max_right _ _, fun t a c x => ?_⟩
  obtain ⟨s, hs, hFs⟩ : ∃ s ∈ uIcc a₀ b₀, F t = F s := by
    rcases le_or_gt t a₀ with h | h
    · exact ⟨a₀, left_mem_uIcc, hl t h⟩
    rcases le_or_gt b₀ t with h' | h'
    · exact ⟨b₀, right_mem_uIcc, hr t h'⟩
    · exact ⟨t, Icc_subset_uIcc ⟨h.le, h'.le⟩, rfl⟩
  rw [hFs]
  exact ((hC (a, c) (s, x) ⟨hs, mem_univ x⟩).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (f := fun p => max (C p) 0) (fun p _ => le_max_right _ _)
      (Finset.mem_univ (a, c)))

section Temporal

variable {X : Type*} [NormedAddCommGroup X] {F : ℝ → OrientedFrame o} {Λ : ℝ}
  (hΛ : ∀ t a c x, |e.transition (F t) x a c| ≤ Λ) {A : ℝ → Form M} {Ha : ℝ}
  (hAb : ∀ t i x, ‖A t i x‖ ≤ Ha) {W : Set X} {v : X → PairPath M} {δ C : ℝ} (hδ : 0 < δ)
  (hC : 0 ≤ C) (hsec : ∀ w ∈ W, v w ∈ sections e)
  (hsize : ∀ w ∈ W, ∀ t x, ‖(v w t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v w t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
      ‖(v w t).2 i x‖ ≤ C * ‖w‖)
  (hdiff : ∀ w ∈ W, ∀ w' ∈ W, ∀ t x,
    ‖(v w t).1 x - (v w' t).1 x‖ ≤ C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v w t).1 x - e.deriv i (v w' t).1 x‖ ≤
        C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
      ‖(v w t).2 i x - (v w' t).2 i x‖ ≤ C * ‖w - w'‖)
  {u : X → ℝ → M → ℍ[ℝ]}
  (hu : ∀ w ∈ W, IsSmoothFamily (u w) ∧ (∀ t, u w t ∈ gaugeGroup M) ∧
    (∀ t x, HasDerivAt (fun s => u w s x) (-(v w t).1 x * u w t x) t) ∧
    ∀ x, Tendsto (fun t => u w t x) atBot (𝓝 1))

include hsec hu in
omit [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup X] in
/-- The transforms to the temporal gauge tend to one with their derivatives before. -/
theorem tendsto_deriv_temporalPoint {w : X} (hw : w ∈ W) (i : Fin 3) (x : M) :
    Tendsto (fun t => e.deriv i (u w t) x) atBot (𝓝 0) := by
  obtain ⟨δ', hδ', hvb⟩ :=
    (isExpSmall_iff_isFamilyBounded (hsec w hw).1 (hsec w hw).2.1).1 (hsec w hw).2.2.2
  exact tendsto_deriv_of_temporalGauge (hsec w hw).1 (fun t x => ((hsec w hw).2.2.1 t x).1) hδ'
    (fun n => (hvb n).1) (hu w hw).2.2.1 (hu w hw).2.2.2 i x

include hΛ hAb hδ hC hsec hsize hdiff hu in
omit [MeasurableSpace M] [BorelSpace M] in
/-- **The transforms are Lipschitz on bounded sets**, uniformly in the time. -/
theorem exists_norm_temporalPoint_sub_le (R : ℝ) :
    ∃ L, ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ R → ‖w'‖ ≤ R → ∀ t x i,
      ‖gaugeTransform (F t) (u w t) (A t + (v w t).2) i x -
        gaugeTransform (F t) (u w' t) (A t + (v w' t).2) i x‖ ≤ L * ‖w - w'‖ := by
  obtain ⟨C₁, hC₁, hstab⟩ := exists_norm_temporalGauge_sub_le (M := M) (o := o) (e := e) hδ
    (K := C * max R 0) (by positivity)
  refine ⟨C + C₁ * C * (1 + 2 * (|Ha| + C * max R 0)) + (1 + 3 * Λ) * (C₁ * C),
    fun w hw w' hw' hR hR' t x i => ?_⟩
  have hd0 := fun {w} (hw : w ∈ W) => tendsto_deriv_temporalPoint hsec hu hw
  have hK : ∀ {w : X}, w ∈ W → ‖w‖ ≤ R → ∀ j s y,
      ‖e.deriv j (v w s).1 y‖ ≤ C * max R 0 * Real.exp (-δ * |s|) := fun {w} hw hR j s y =>
    ((hsize w hw s y).2 j).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hR.trans (le_max_left _ _)) hC) (Real.exp_pos _).le)
  have hst := fun (B B' : ℝ → Form M) => hstab _ _ (u w) (u w') B B' (C * ‖w - w'‖)
    (hsec w hw).1 (hsec w' hw').1 (hu w hw).1 (hu w' hw').1
    (fun s y => ((hsec w hw).2.2.1 s y).1) (fun s y => ((hsec w' hw').2.2.1 s y).1)
    (hu w hw).2.1 (hu w' hw').2.1 (hu w hw).2.2.1 (hu w' hw').2.2.1 (hu w hw).2.2.2
    (hu w' hw').2.2.2 (hd0 hw) (hd0 hw') (hK hw hR) (hK hw' hR')
    (fun s y => (hdiff w hw w' hw' s y).1) (fun j s y => ((hdiff w hw w' hw' s y).2 j).1) t
  have hB : ∀ {w : X}, w ∈ W → ‖w‖ ≤ R → ∀ j,
      ‖(A t + (v w t).2) j x‖ ≤ |Ha| + C * max R 0 := fun {w} hw hR j =>
    (norm_add_le _ _).trans (add_le_add ((hAb t j x).trans (le_abs_self Ha))
      (((hsize w hw t x).2 j).2.trans
        (mul_le_mul_of_nonneg_left (hR.trans (le_max_left _ _)) hC)))
  refine (norm_gaugeTransform_sub_le_of_transition (e := e) (fun j k => hΛ t j k x)
    (D := C * ‖w - w'‖ + C₁ * (C * ‖w - w'‖) * (1 + 2 * (|Ha| + C * max R 0)))
    (D₀ := C₁ * (C * ‖w - w'‖))
    (fun j => (hst (fun s => A s + (v w s).2) (fun s => A s + (v w' s).2) j x).trans
      (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))))
    (fun j => (hst 0 0 j x).trans_eq (by simp)) i).trans_eq (by ring)
  · simpa using ((hdiff w hw w' hw' t x).2 j).2
  · linarith [hB hw hR j, hB hw' hR' j]

include hΛ hAb hδ hC hsec hsize hdiff hu in
/-- **The transforms read the corrections to first order** against bounded forms orthogonal to the
orbit of the path, uniformly in the time and the form. -/
theorem exists_abs_temporalPoint_reading_sub_le (hΛ0 : 0 ≤ Λ) (hA : ∀ t, IsConnection (A t))
    (Hh : ℝ) :
    ∃ C' ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ t (h : Form M), IsConnection h → (∀ i x, ‖h i x‖ ≤ Hh) →
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (fun i x => covDeriv (F t) (A t) ψ i x) h = 0) →
      ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ ρ₀ → ‖w'‖ ≤ ρ₀ →
        |l2Inner e (gaugeTransform (F t) (u w t) (A t + (v w t).2) -
              gaugeTransform (F t) (u w' t) (A t + (v w' t).2)) h -
            l2Inner e ((v w t).2 - (v w' t).2) h| ≤ C' * max ‖w‖ ‖w'‖ * ‖w - w'‖ := by
  obtain ⟨C₂, hC₂, hread⟩ := exists_abs_reading_sub_le (M := M) (o := o) (e := e) hδ hΛ0
    (Ha := |Ha| + |Hh|) (by positivity)
  refine ⟨C₂ * (C + 1) * C, 1 / (C + 1), by positivity,
    fun t h hh hhb horth w hw w' hw' hρ hρ' => ?_⟩
  have hb : ∀ i x, ‖A t i x‖ ≤ |Ha| + |Hh| ∧ ‖h i x‖ ≤ |Ha| + |Hh| := fun i x =>
    ⟨((hAb t i x).trans (le_abs_self Ha)).trans (le_add_of_nonneg_right (abs_nonneg Hh)),
      ((hhb i x).trans (le_abs_self Hh)).trans (le_add_of_nonneg_left (abs_nonneg Ha))⟩
  have hd0 := fun {w} (hw : w ∈ W) => tendsto_deriv_temporalPoint hsec hu hw
  set ρ := max ‖w‖ ‖w'‖
  have hC1 : C ≤ C + 1 := le_add_of_nonneg_right zero_le_one
  have hwb : ∀ {w : X}, ‖w‖ ≤ ρ → C * ‖w‖ ≤ (C + 1) * ρ := fun {w} h =>
    mul_le_mul hC1 h (norm_nonneg _) (by positivity)
  have hρ1 : (C + 1) * ρ ≤ 1 := by
    have h' : ρ ≤ 1 / (C + 1) := max_le hρ hρ'
    rwa [le_div_iff₀ (by positivity), mul_comm] at h'
  have hexp : ∀ {w : X}, ‖w‖ ≤ ρ → ∀ s, C * ‖w‖ * Real.exp (-δ * |s|) ≤
      (C + 1) * ρ * Real.exp (-δ * |s|) := fun h s =>
    mul_le_mul_of_nonneg_right (hwb h) (Real.exp_pos _).le
  have hl := le_max_left ‖w‖ ‖w'‖
  have hr := le_max_right ‖w‖ ‖w'‖
  have hcon : ∀ {w : X}, w ∈ W → IsConnection (v w t).2 := fun {w} hw i =>
    ⟨contMDiff_slice (F := fun s => (v w s).2 i) ((hsec w hw).2.1 i) t,
      fun x => ((hsec w hw).2.2.1 t x).2 i⟩
  exact (hread (F t) (A t) h _ _ (u w) (u w') (v w t).2 (v w' t).2 t
    ((C + 1) * ρ) (C * ‖w - w'‖) (hA t) hh hb (fun i j x => hΛ t i j x) (hcon hw) (hcon hw')
    horth (hsec w hw).1 (hsec w' hw').1 (hu w hw).1 (hu w' hw').1
    (fun s y => ((hsec w hw).2.2.1 s y).1) (fun s y => ((hsec w' hw').2.2.1 s y).1)
    (hu w hw).2.1 (hu w' hw').2.1 (hu w hw).2.2.1 (hu w' hw').2.2.1 (hu w hw).2.2.2
    (hu w' hw').2.2.2 (hd0 hw) (hd0 hw')
    (by positivity) hρ1 (fun i x => ((hsize w hw t x).2 i).2.trans (hwb hl))
    (fun i x => ((hsize w' hw' t x).2 i).2.trans (hwb hr))
    (fun s x => (hsize w hw s x).1.trans (hexp hl s))
    (fun s x => (hsize w' hw' s x).1.trans (hexp hr s))
    (fun i s x => ((hsize w hw s x).2 i).1.trans (hexp hl s))
    (fun i s x => ((hsize w' hw' s x).2 i).1.trans (hexp hr s))
    (fun s x => (hdiff w hw w' hw' s x).1)
    (fun i s x => ((hdiff w hw w' hw' s x).2 i).1)
    (fun i x => ((hdiff w hw w' hw' t x).2 i).2)).trans_eq (by ring)

end Temporal

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Paths Lipschitz on bounded sets, uniformly in the point, are continuous for compact
convergence. -/
theorem continuousOn_of_norm_sub_le {X : Type*} [NormedAddCommGroup X] {W : Set X}
    {Θ : X → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hlip : ∀ R, ∃ L, ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ R → ‖w'‖ ≤ R → ∀ p i,
      ‖Θ w p i - Θ w' p i‖ ≤ L * ‖w - w'‖) : ContinuousOn Θ W := fun w₁ hw₁ => by
  obtain ⟨L, hL⟩ := hlip (‖w₁‖ + 1)
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    fun K _ => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have h0 : Tendsto (fun w => |L| * ‖w - w₁‖) (𝓝[W] w₁) (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto' w₁ 0
      (by simp)
  filter_upwards [self_mem_nhdsWithin, h0.eventually (gt_mem_nhds hε),
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds w₁ one_pos)] with w hw hsmall h1 p _
  rw [dist_comm, dist_eq_norm]
  have hR : ‖w‖ ≤ ‖w₁‖ + 1 :=
    (norm_le_insert' w w₁).trans (by linarith [mem_closedBall_iff_norm.1 h1])
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) hsmall
  exact (hL w hw w₁ hw₁ hR (by linarith) p i).trans
    (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} {X : Type*} [NormedAddCommGroup X]

/-- **Corrections as points of the moduli space**: Lipschitz on bounded sets, and read to first
order by a form orthogonal to the orbit of the path. -/
theorem exists_pointMap [T2Space M] (H : Homotopy P π P' π') {d : OrientationData P π}
    {d' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} (F₀ : moduliSpace H d d' a c)
    (ha : IsConnection (d.rep a)) (hc : IsConnection (d'.rep c)) {g₀ : M → ℍ[ℝ]}
    (hg₀ : g₀ ∈ gaugeGroup M) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hAs : IsSmoothPath A) (hAα : IsExpSmall e (Iic 0) fun t => (0, A t - d.rep a))
    (hAβ : IsExpSmall e (Ici 0) fun t => (0, A t - gaugeTransform e' g₀ (d'.rep c))) {Ha : ℝ}
    (hAb : ∀ t i x, ‖A t i x‖ ≤ Ha) {W : Set X} (v : X → PairPath M) {δ C : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (hsec : ∀ w ∈ W, v w ∈ sections e)
    (heq : ∀ w ∈ W, ∀ t i x, deriv (fun s => A s i x) t -
      pathField e H.frame H.baseGradient t (A t) i x + (H.linearizedOperator A (v w) t).2 i x -
        (pathRemainder e H.frame H.baseGradient t (A t) (v w t)).2 i x = 0)
    (hker : ∀ w ∈ W, ∃ k ∈ sections e, k ≠ 0 ∧ H.linearizedOperator (fun t => A t + (v w t).2) k +
        timeBracket (fun t => (v w t).1) k = 0 ∧
      ∀ l ∈ sections e, H.linearizedOperator (fun t => A t + (v w t).2) l +
        timeBracket (fun t => (v w t).1) l = 0 → ∃ r : ℝ, l = r • k)
    (hsize : ∀ w ∈ W, ∀ t x, ‖(v w t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v w t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
        ‖(v w t).2 i x‖ ≤ C * ‖w‖)
    (hdiff : ∀ w ∈ W, ∀ w' ∈ W, ∀ t x,
      ‖(v w t).1 x - (v w' t).1 x‖ ≤ C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v w t).1 x - e.deriv i (v w' t).1 x‖ ≤
          C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
        ‖(v w t).2 i x - (v w' t).2 i x‖ ≤ C * ‖w - w'‖) :
    ∃ Θ : X → moduliSpace H d d' a c,
      (∀ w ∈ W, ∃ u : ℝ → M → ℍ[ℝ], IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun s => u s x) (-(v w t).1 x * u t x) t) ∧
        (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
        ∀ t x i, (Θ w).1 (t, x) i = gaugeTransform (H.frame t) (u t) (A t + (v w t).2) i x) ∧
      (∀ R, ∃ L, ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ R → ‖w'‖ ≤ R → ∀ p i,
        ‖(Θ w).1 p i - (Θ w').1 p i‖ ≤ L * ‖w - w'‖) ∧
      ContinuousOn Θ W ∧
      ∀ t (h : Form M), IsConnection h →
        (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (fun i x => covDeriv (H.frame t) (A t) ψ i x) h = 0) →
        ∃ C' ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ ρ₀ → ‖w'‖ ≤ ρ₀ →
          |l2Inner e (pathForm (Θ w).1 t) h - l2Inner e (pathForm (Θ w').1 t) h -
              l2Inner e ((v w t).2 - (v w' t).2) h| ≤ C' * max ‖w‖ ‖w'‖ * ‖w - w'‖ := by
  classical
  choose! u F hF hu hug hud hlim hform using fun (w : X) (hw : w ∈ W) =>
    exists_mem_moduliSpace_of_section H ha hc hg₀ hA hAs hAα hAβ (hsec w hw) (heq w hw) (hker w hw)
  set Θ : X → moduliSpace H d d' a c := fun w =>
    if hw : w ∈ W then ⟨F w, hF w hw⟩ else F₀
  have hΘ : ∀ w (hw : w ∈ W) t x i,
      (Θ w).1 (t, x) i = gaugeTransform (H.frame t) (u w t) (A t + (v w t).2) i x := by
    intro w hw t x i
    simp only [Θ, dif_pos hw]
    exact hform w hw t x i
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_abs_transition_le (e := e) H.smooth_frame (a₀ := 0) (b₀ := 1)
    (fun t ht => by rw [H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
  have hU := fun w (hw : w ∈ W) => And.intro (hu w hw) (And.intro (hug w hw)
    (And.intro (hud w hw) (hlim w hw)))
  have hlip : ∀ R, ∃ L, ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ R → ‖w'‖ ≤ R → ∀ p i,
      ‖(Θ w).1 p i - (Θ w').1 p i‖ ≤ L * ‖w - w'‖ := fun R => by
    obtain ⟨L, hL⟩ := exists_norm_temporalPoint_sub_le (e := e) hΛ hAb hδ hC hsec hsize hdiff hU R
    refine ⟨L, fun w hw w' hw' hR hR' ⟨t, x⟩ i => ?_⟩
    rw [hΘ w hw, hΘ w' hw']
    exact hL w hw w' hw' hR hR' t x i
  refine ⟨Θ, fun w hw => ⟨u w, hu w hw, hug w hw, hud w hw, hlim w hw, hΘ w hw⟩, hlip,
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_of_norm_sub_le hlip),
    fun t h hh horth => ?_⟩
  choose Hh hHh using fun i : Fin 3 =>
    (isCompact_univ (X := M)).exists_bound_of_continuousOn (hh i).1.continuous.continuousOn
  obtain ⟨C', ρ₀, hρ₀, hread⟩ := exists_abs_temporalPoint_reading_sub_le hΛ hAb hδ hC hsec hsize
    hdiff hU hΛ0 hA (∑ i, |Hh i|)
  refine ⟨C', ρ₀, hρ₀, fun w hw w' hw' hρ hρ' => ?_⟩
  rw [l2Inner_pathForm_sub _ _ t fun i => (hh i).1.continuous]
  simp only [pathForm, hΘ w hw, hΘ w' hw']
  exact hread t h hh (fun i x => ((hHh i x (mem_univ x)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |Hh i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
    horth w hw w' hw' hρ hρ'

end FarTopology.InstantonClosed

end
