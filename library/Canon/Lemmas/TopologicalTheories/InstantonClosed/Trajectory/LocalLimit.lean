/-
Local limits, up to gauge, of solutions of the flow equation with bounded velocity.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BoundedLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.JetCompactness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PiecewiseLimit

/-!
# Local limits of solutions with bounded velocity

Assume the interior bound: on a window a solution with bounded velocity has, in one gauge, all
derivatives bounded away from the ends.  Two such gauges differ by a transformation bounded with
all derivatives, so the gauge of one small window serves every compact interval around it.  Hence
solutions with velocity bounded on the compact subsets of an open interval subconverge there, in
time independent gauges and with all derivatives, to a solution, and there the points of the
gauge distance and the norms of the vector field converge.  Also a solution on the line with
bounded velocity and functional is a trajectory.

## Main results

* `FarTopology.InstantonClosed.exists_bound_transition`: bounds in another gauge.
* `FarTopology.InstantonClosed.ConvergesInGauge.eventually_dist_point_le`,
  `FarTopology.InstantonClosed.ConvergesInGauge.eventually_norm_vectorField`: what converges.
* `FarTopology.InstantonClosed.exists_isFlowLine_of_bounded_velocity`: bounded lines.
* `FarTopology.InstantonClosed.IsFieldLimit`: fields converging to a flow field.
* `FarTopology.InstantonClosed.hasLocalLimits`: the local limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Bounds in another gauge.**  If in the gauges `g` and `h` the derivatives along the frame of a
path at one time are bounded, then bounds of all derivatives in the gauge `h` at another time give
bounds in the gauge `g` there. -/
theorem exists_bound_transition (e : OrientedFrame o) (B₀ : List (Fin 3) → ℝ)
    (B : ℕ → List (Fin 3) → ℝ) (j : ℕ) (w : List (Fin 3)) :
    ∃ C, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, ∀ t₀ t : ℝ,
        (∀ v i x, ‖e.iteratedDeriv v (gaugeTransform e g (A t₀) i) x‖ ≤ B₀ v) →
        (∀ v i x, ‖e.iteratedDeriv v (gaugeTransform e h (A t₀) i) x‖ ≤ B 0 v) →
        (∀ k v i x, ‖e.iteratedDeriv v
          (formVelocity^[k] (fun r => gaugeTransform e h (A r)) t i) x‖ ≤ B k v) →
        ∀ i x, ‖e.iteratedDeriv w
          (formVelocity^[j] (fun r => gaugeTransform e g (A r)) t i) x‖ ≤ C := by
  set n := w.length
  set W := (List.finite_length_le (Fin 3) n).toFinset
  have hW : ∀ (f : List (Fin 3) → ℝ) (v : List (Fin 3)), v.length ≤ n →
      f v ≤ ∑ u ∈ W, |f u| := fun f v hv => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun u => |f u|) (fun u _ => abs_nonneg _)
      ((List.finite_length_le (Fin 3) n).mem_toFinset.2 hv))
  obtain ⟨U, hU, hU'⟩ :=
    exists_norm_iteratedDeriv_gauge_le e n (max (∑ v ∈ W, |B₀ v|) (∑ v ∈ W, |B 0 v|))
  set R := ∑ v ∈ W, |B j v|
  have hR : 0 ≤ R := Finset.sum_nonneg fun v _ => abs_nonneg _
  refine ⟨2 ^ n * (2 ^ n * (U * R) * U) + 2 ^ n * (U * U),
    fun A hA hA' g hg h hh t₀ t hg0 hh0 hB i x => ?_⟩
  set A' := fun r => gaugeTransform e h (A r) with hA'def
  have hs : IsSmoothPath A' := (isSmoothPath_gaugeTransform hA hh).1
  set u := fun y => star (h y) * g y
  have hu : u ∈ gaugeGroup M := mul_mem_gaugeGroup (star_mem_gaugeGroup hh) hg
  have hgu : ∀ r, gaugeTransform e g (A r) = gaugeTransform e u (A' r) := fun r => by
    rw [hA'def, ← gaugeTransform_mul e hh hu]
    congr 1
    funext y
    simp only [u, ← mul_assoc, mul_star_of_mem_gaugeGroup hh, one_mul]
  have huw := hU' u hu (A' t₀) (isConnection_gaugeTransform e hh (hA' t₀))
    (fun v hv a y => ((hh0 v a y).trans (hW _ v hv)).trans (le_max_right _ _))
    (fun v hv a y => by
      rw [← hgu t₀]
      exact ((hg0 v a y).trans (hW _ v hv)).trans (le_max_left _ _))
  have hsu := (star_mem_gaugeGroup hu).1
  have hun : ∀ v : List (Fin 3), v.length ≤ n → ∀ y, ‖e.iteratedDeriv v u y‖ ≤ U :=
    fun v hv => huw v (hv.trans n.le_succ)
  have hsun : ∀ v : List (Fin 3), v.length ≤ n → ∀ y,
      ‖e.iteratedDeriv v (fun z => star (u z)) y‖ ≤ U := fun v hv y => by
    rw [iteratedDeriv_star e v hu.1, Quaternion.norm_star]
    exact hun v hv y
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (formVelocity^[j] A' t i) :=
    contMDiff_slice (isSmoothPath_formVelocity_iterate hs j i) t
  have hconj : ‖e.iteratedDeriv w (fun y => star (u y) * formVelocity^[j] A' t i y * u y) x‖ ≤
      2 ^ n * (2 ^ n * (U * R) * U) :=
    norm_iteratedDeriv_mul_le e n (contMDiff_mul_quaternion hsu hf) hu.1
      (norm_iteratedDeriv_mul_le e n hsu hf hsun
        fun v hv y => (hB j v i y).trans (hW _ v hv)) hun w le_rfl x
  rw [funext hgu]
  rcases j with _ | k
  · have hdu : ∀ v : List (Fin 3), v.length ≤ n → ∀ y,
        ‖e.iteratedDeriv v (e.deriv i u) y‖ ≤ U := fun v hv y => by
      rw [← iteratedDeriv_append_singleton]
      exact huw (v ++ [i]) (by simpa using hv) y
    have he : gaugeTransform e u (A' t) i =
        fun y => star (u y) * A' t i y * u y + star (u y) * e.deriv i u y :=
      funext fun y => by simp [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hu]
    simp only [Function.iterate_zero_apply] at hf hconj
    show ‖e.iteratedDeriv w (gaugeTransform e u (A' t) i) x‖ ≤ _
    rw [he, iteratedDeriv_add e w (contMDiff_mul_quaternion (contMDiff_mul_quaternion hsu hf) hu.1)
      (contMDiff_mul_quaternion hsu (e.contMDiff_deriv i hu.1))]
    exact (norm_add_le _ _).trans (add_le_add hconj
      (norm_iteratedDeriv_mul_le e n hsu (e.contMDiff_deriv i hu.1) hsun hdu w le_rfl x))
  · rw [formVelocity_iterate_gaugeTransform hs hu]
    exact hconj.trans (le_add_of_nonneg_right (by positivity))

variable (e : OrientedFrame o) in
/-- The fields `Xs n` are gauge covariant and tend to the flow field `X` at connections which
converge uniformly and with their first derivatives. -/
structure IsFieldLimit (Xs : ℕ → ℝ → Form M → Form M) (X : ℝ → Form M → Form M) : Prop where
  /-- The limit is a flow field. -/
  isFlowField : IsFlowField e X
  /-- The fields are gauge covariant. -/
  covariant : ∀ n t A g, IsConnection A → g ∈ gaugeGroup M →
    Xs n t (gaugeTransform e g A) = fun a x => star (g x) * Xs n t A a x * g x
  /-- They tend to the limit, along each subsequence. -/
  tendsto : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t x (B : ℕ → Form M) L, (∀ n, IsConnection (B n)) →
    IsConnection L → (∀ a, TendstoUniformly (fun n => B n a) (L a) atTop) →
    (∀ k a, Tendsto (fun n => e.deriv k (B n a) x) atTop (𝓝 (e.deriv k (L a) x))) →
    ∀ a, Tendsto (fun n => Xs (φ n) t (B n) a x) atTop (𝓝 (X t L a x))

/-- The fields along a subsequence have the same limit. -/
theorem IsFieldLimit.comp {e : OrientedFrame o} {Xs : ℕ → ℝ → Form M → Form M}
    {X : ℝ → Form M → Form M} (h : IsFieldLimit e Xs X) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsFieldLimit e (fun n => Xs (φ n)) X where
  isFlowField := h.isFlowField
  covariant n := h.covariant (φ n)
  tendsto ψ hψ := h.tendsto (φ ∘ ψ) (hφ.comp hψ)

/-- A flow field is the limit of its constant sequence. -/
theorem IsFlowField.isFieldLimit {e : OrientedFrame o} {X : ℝ → Form M → Form M}
    (hX : IsFlowField e X) : IsFieldLimit e (fun _ => X) X where
  isFlowField := hX
  covariant _ := hX.covariant
  tendsto _ _ t x B L hB hL h0 h1 a := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := hX.lipschitz t 0 a x (∑ j, ‖L j x‖ + 1)
    set δ := min 1 (ε / (|K| + 1)) with hδ_def
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    filter_upwards [eventually_all.2 fun j => Metric.tendstoUniformly_iff.1 (h0 j) δ hδ,
      eventually_all.2 fun b => eventually_all.2 fun j => Metric.tendsto_nhds.1 (h1 b j) δ hδ]
      with n hn hn'
    have hw0 : ∀ j, ‖L j x‖ ≤ ∑ j, ‖L j x‖ := fun j =>
      Finset.single_le_sum (f := fun j => ‖L j x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have hle := hK t (B n) L δ (by simp) (hB n) hL hδ
      (fun j y => by rw [← dist_eq_norm, dist_comm]; exact (hn j y).le)
      (fun b j => by rw [← dist_eq_norm]; exact (hn' b j).le)
      (fun j => (norm_le_norm_add_norm_sub' _ (L j x)).trans (add_le_add (hw0 j) (by
        rw [← dist_eq_norm, dist_comm]; exact (hn j x).le.trans (min_le_left _ _))))
      fun j => (hw0 j).trans (le_add_of_nonneg_right zero_le_one)
    rw [dist_eq_norm]
    refine hle.trans_lt ((mul_le_mul_of_nonneg_right (le_abs_self K) hδ.le).trans_lt ?_)
    calc |K| * δ ≤ |K| * (ε / (|K| + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg K)
      _ < ε := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          linarith

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {e : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}

/-- **Local limits in gauges.**  Given the interior bound, paths that eventually solve the equation
on intervals, with velocity eventually bounded on compact subsets of an open interval of times,
subconverge there in time independent gauges to a solution. -/
theorem hasLocalLimits {Xs : ℕ → ℝ → Form M → Form M} {X : ℝ → Form M → Form M}
    (hX : IsFieldLimit e Xs X) (hjet : HasUniformJetBounds e Xs) : HasLocalLimits e Xs X := by
  intro A hA hA' hflow U hU hUc hUne hV
  have hnhds : ∀ t ∈ U, ∃ η > 0, Icc (t - η) (t + η) ⊆ U := fun t ht => by
    obtain ⟨η, hη, hη'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ht)
    exact ⟨η, hη, by rwa [← Real.closedBall_eq_Icc]⟩
  -- bounded velocity on a window gives bounds in a gauge away from its ends
  have hwin : ∀ a b δ : ℝ, 0 < δ → Icc a b ⊆ U → ∃ B : ℕ → List (Fin 3) → ℝ, ∀ᶠ n in atTop,
      ∃ g ∈ gaugeGroup M, ∀ t ∈ Icc (a + δ) (b - δ), ∀ k w i x,
        ‖e.iteratedDeriv w (formVelocity^[k] (fun r => gaugeTransform e g (A n r)) t i) x‖ ≤
          B k w := fun a b δ hδ hab => by
    obtain ⟨C, hC⟩ := hV _ hab isCompact_Icc
    obtain ⟨B, hB⟩ := hjet C (b - a) δ hδ
    exact ⟨B, (hC.and (hflow a b)).mono fun n hn =>
      hB n (A n) (hA n) (hA' n) a b le_rfl hn.2 hn.1⟩
  -- the gauges of one window
  obtain ⟨t₀, ht₀⟩ := hUne
  obtain ⟨η₀, hη₀, hsub₀⟩ := hnhds t₀ ht₀
  obtain ⟨B₀, hB₀⟩ := hwin _ _ η₀ hη₀ hsub₀
  have hmem : t₀ ∈ Icc (t₀ - η₀ + η₀) (t₀ + η₀ - η₀) := by simp
  obtain ⟨g, hg, hgB⟩ : ∃ g : ℕ → M → ℍ[ℝ], (∀ n, g n ∈ gaugeGroup M) ∧ ∀ᶠ n in atTop,
      ∀ v i x, ‖e.iteratedDeriv v (gaugeTransform e (g n) (A n t₀) i) x‖ ≤ B₀ 0 v := by
    have hex : ∀ n, ∃ g ∈ gaugeGroup M, (∃ g ∈ gaugeGroup M, ∀ v i x,
        ‖e.iteratedDeriv v (gaugeTransform e g (A n t₀) i) x‖ ≤ B₀ 0 v) → ∀ v i x,
          ‖e.iteratedDeriv v (gaugeTransform e g (A n t₀) i) x‖ ≤ B₀ 0 v := fun n => by
      by_cases h : ∃ g ∈ gaugeGroup M, ∀ v i x,
        ‖e.iteratedDeriv v (gaugeTransform e g (A n t₀) i) x‖ ≤ B₀ 0 v
      · exact h.imp fun g hg => ⟨hg.1, fun _ => hg.2⟩
      · exact ⟨fun _ => 1, (gaugeGroup M).one_mem, fun h' => absurd h' h⟩
    choose g hg hgB using hex
    exact ⟨g, hg, hB₀.mono fun n ⟨g', hg', hb⟩ =>
      hgB n ⟨g', hg', fun v i x => hb t₀ hmem 0 v i x⟩⟩
  set A' := fun n r => gaugeTransform e (g n) (A n r) with hA'def
  have hA's : ∀ n, IsSmoothPath (A' n) := fun n => (isSmoothPath_gaugeTransform (hA n) (hg n)).1
  have hA'c : ∀ n t, IsConnection (A' n t) := fun n t =>
    isConnection_gaugeTransform e (hg n) (hA' n t)
  -- they serve every compact interval
  have hb : ∀ a b, Icc a b ⊆ U → ∀ j w, ∃ C, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (A' n) t i) x‖ ≤ C := by
    intro a b hab j w
    rcases lt_or_ge b a with h | h
    · exact ⟨0, .of_forall fun n t ht => absurd (ht.1.trans ht.2) h.not_ge⟩
    have ha₁ : min a t₀ ∈ U := by
      rcases min_choice a t₀ with hc | hc <;> rw [hc]
      exacts [hab ⟨le_rfl, h⟩, ht₀]
    have hb₁ : max b t₀ ∈ U := by
      rcases max_choice b t₀ with hc | hc <;> rw [hc]
      exacts [hab ⟨h, le_rfl⟩, ht₀]
    obtain ⟨η₁, hη₁, hsub₁⟩ := hnhds _ ha₁
    obtain ⟨η₂, hη₂, hsub₂⟩ := hnhds _ hb₁
    obtain ⟨B, hB⟩ := hwin (min a t₀ - min η₁ η₂) (max b t₀ + min η₁ η₂) (min η₁ η₂)
      (lt_min hη₁ hη₂) (hUc.out
        (hsub₁ ⟨by linarith [min_le_left η₁ η₂], by linarith [lt_min hη₁ hη₂]⟩)
        (hsub₂ ⟨by linarith [lt_min hη₁ hη₂], by linarith [min_le_right η₁ η₂]⟩))
    simp only [sub_add_cancel, add_sub_cancel_right] at hB
    obtain ⟨C, hC⟩ := exists_bound_transition e (B₀ 0) B j w
    refine ⟨C, (hgB.and hB).mono fun n ⟨hn₀, h', hh', hn⟩ t ht => ?_⟩
    exact hC (A n) (hA n) (hA' n) (g n) (hg n) h' hh' t₀ t hn₀
      (fun v i x => hn t₀ ⟨min_le_right _ _, le_max_right _ _⟩ 0 v i x)
      (hn t ⟨(min_le_left _ _).trans ht.1, ht.2.trans (le_max_left _ _)⟩)
  obtain ⟨φ, w, hφ, hw, hconv⟩ := exists_subseq_tendstoUniformlyOn_jets_on hU hUc hA's hb
  have hcg : ConvergesInGauge e (fun n => A (φ n)) (fun n => g (φ n)) w U := hconv
  have hpt : ∀ j v i, ∀ t ∈ U, ∀ x, Tendsto
      (fun n => e.iteratedDeriv v (formVelocity^[j] (A' (φ n)) t i) x) atTop
      (𝓝 (e.iteratedDeriv v (formVelocity^[j] w t i) x)) := fun j v i t ht x =>
    (hconv {t} (singleton_subset_iff.2 ht) isCompact_singleton j v i).tendsto_at
      (x := (t, x)) ⟨mem_singleton t, mem_univ x⟩
  -- the limit is a solution
  have hwc : ∀ t ∈ U, IsConnection (w t) := fun t ht i =>
    ⟨(hw i).comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun x => ⟨ht, mem_univ _⟩,
      fun x => tendsto_nhds_unique ((Quaternion.continuous_re.tendsto _).comp (hpt 0 [] i t ht x))
        (tendsto_const_nhds.congr fun n => ((hA'c (φ n) t i).2 x).symm)⟩
  refine ⟨φ, hφ, fun n => g (φ n), fun n => hg _, w, ⟨hw, hwc, fun t ht => ?_⟩, hcg⟩
  funext a x
  refine tendsto_nhds_unique (hpt 1 [] a t ht x)
    ((hX.tendsto φ hφ t x (fun n => A' (φ n) t) (w t) (fun n => hA'c (φ n) t) (hwc t ht)
      (fun j => hcg.tendstoUniformly ht j) (fun b j => hpt 0 [b] j t ht x) a).congr'
      ((hφ.tendsto_atTop.eventually (hflow t t)).mono fun n hn => ?_))
  show _ = formVelocity (A' (φ n)) t a x
  rw [(isSmoothPath_gaugeTransform (e := e) (hA (φ n)) (hg (φ n))).2, hn t ⟨le_rfl, le_rfl⟩]
  exact congrFun (congrFun (hX.covariant (φ n) t _ _ (hA' (φ n) t) (hg (φ n))) a) x

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] [T2Space M] in
/-- Convergence in gauges is uniform convergence in the gauge distance on compact sets of times. -/
theorem ConvergesInGauge.eventually_dist_point_le {A : ℕ → ℝ → Form M} {g : ℕ → M → ℍ[ℝ]}
    {w : ℝ → Form M} {U : Set ℝ} (h : ConvergesInGauge e A g w U)
    (hA : ∀ n t, IsConnection (A n t)) (hg : ∀ n, g n ∈ gaugeGroup M) {K : Set ℝ} (hK : K ⊆ U)
    (hKc : IsCompact K) (hw : ∀ t ∈ K, IsConnection (w t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t (ht : t ∈ K),
      dist (GaugeSpace.point (e := e) (A n t) (hA n t)) (GaugeSpace.point (w t) (hw t ht)) ≤ ε := by
  filter_upwards [eventually_all.2 fun i =>
    Metric.tendstoUniformlyOn_iff.1 (h K hK hKc 0 [] i) ε hε] with n hn t ht
  rw [← GaugeSpace.point_gaugeTransform (hA n t) (hg n)]
  refine GaugeSpace.dist_point_le _ _ hε.le fun a x => ?_
  rw [norm_sub_rev, ← dist_eq_norm]
  exact (hn a (t, x) ⟨ht, mem_univ x⟩).le

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] in
/-- Convergence in gauges makes the norms of the velocities converge uniformly on compact sets of
times. -/
theorem ConvergesInGauge.eventually_norm_formVelocity {A : ℕ → ℝ → Form M} {g : ℕ → M → ℍ[ℝ]}
    {w : ℝ → Form M} {U : Set ℝ} (h : ConvergesInGauge e A g w U) (hA : ∀ n, IsSmoothPath (A n))
    (hg : ∀ n, g n ∈ gaugeGroup M) {K : Set ℝ} (hK : K ⊆ U) (hKc : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ K, ∀ a x,
      |‖formVelocity (A n) t a x‖ - ‖formVelocity w t a x‖| ≤ ε := by
  filter_upwards [eventually_all.2 fun i =>
    Metric.tendstoUniformlyOn_iff.1 (h K hK hKc 1 [] i) ε hε] with n hn t ht a x
  rw [← norm_star_mul_mul (hg n) x (formVelocity (A n) t a x),
    ← (isSmoothPath_gaugeTransform (e := e) (hA n) (hg n)).2]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [norm_sub_rev, ← dist_eq_norm]
  exact (hn a (t, x) ⟨ht, mem_univ x⟩).le

omit [CompactSpace M] [ConnectedSpace M] [T2Space M] in
/-- Convergence in gauges to a solution makes the norms of the vector field converge uniformly on
compact sets of times. -/
theorem ConvergesInGauge.eventually_norm_vectorField {A : ℕ → ℝ → Form M} {g : ℕ → M → ℍ[ℝ]}
    {w : ℝ → Form M} {U : Set ℝ} (h : ConvergesInGauge e A g w U) (hA : ∀ n, IsSmoothPath (A n))
    (hg : ∀ n, g n ∈ gaugeGroup M) {K : Set ℝ} (hK : K ⊆ U) (hKc : IsCompact K)
    (hflow : ∀ᶠ n in atTop, ∀ t ∈ K, formVelocity (A n) t = vectorField P π (A n t))
    (hw : ∀ t ∈ K, formVelocity w t = vectorField P π (w t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ K, ∀ a x,
      |‖vectorField P π (A n t) a x‖ - ‖vectorField P π (w t) a x‖| ≤ ε := by
  filter_upwards [h.eventually_norm_formVelocity hA hg hK hKc hε, hflow] with n hn hf t ht a x
  rw [← hf t ht, ← hw t ht]
  exact hn t ht a x

/-- **A solution on the line with bounded velocity and functional is a trajectory**, given the
interior bound and gaps at the critical points. -/
theorem exists_isFlowLine_of_bounded_velocity
    (hjet : HasJetBounds P π)
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    (hflow : ∀ t, formVelocity A t = vectorField P π (A t)) {V m : ℝ}
    (hV : ∀ t i x, ‖formVelocity A t i x‖ ≤ V)
    (hm : ∀ t, |perturbedChernSimons P π (A t)| ≤ m) :
    ∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P π, IsFlowLine P π α β A := by
  obtain ⟨B, hB⟩ := hjet V 3 1 one_pos
  refine exists_isFlowLine_of_bounded hA hA' hflow (B := B) (fun t => ?_) hm hgap
  obtain ⟨g, hg, hgB⟩ := hB A hA hA' (t - 1) (t + 2) (by linarith) (fun s _ => hflow s)
    fun s _ => hV s
  exact ⟨g, hg, fun s hs => hgB s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

end FarTopology.InstantonClosed

end
