/-
Derivatives along a frame of series of functions.
-/
import Canon.Lemmas.InstantonFloer.PerturbationSeries
import Canon.Lemmas.InstantonFloer.SeriesInFrame
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm

/-!
# Series along a frame

A series of smooth functions with summable bounds on the derivatives of every order along the
frame may be differentiated term by term along every word, and its square mean is at most the sum
of those of the terms.

* `FarTopology.InstantonClosed.iteratedDeriv_tsum`: derivatives term by term.
* `FarTopology.InstantonClosed.meanNorm_tsum_le`: the square mean of a series.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A series with a smooth sum and summable bounds of the values and of the first derivatives may
be differentiated along the frame term by term. -/
theorem deriv_tsum {f : ℕ → M → ℍ[ℝ]} {v : ℕ → ℝ} (hv : Summable v)
    (hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f i))
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ∑' i, f i x)
    (hb : ∀ i (w : List (Fin 3)), w.length ≤ 1 → ∀ x, ‖e.iteratedDeriv w (f i) x‖ ≤ v i)
    (a : Fin 3) (x : M) :
    e.deriv a (fun y => ∑' i, f i y) x = ∑' i, e.deriv a (f i) x := by
  set φ := extChartAt (𝓡 3) x
  set c := φ x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓡 3) x) _
    (mem_extChartAt_target x)
  set U := OpenPartialHomeomorph.univBall c r with hU
  have hUmem : ∀ z, U z ∈ ball c r := fun z => by
    rw [← OpenPartialHomeomorph.univBall_target c hr]
    exact U.map_source (by simp [hU, OpenPartialHomeomorph.univBall_source])
  set Φ := fun z => φ.symm (U z) with hΦdef
  have hΦ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ Φ :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).comp_contMDiff
      (contMDiff_iff_contDiff.2 OpenPartialHomeomorph.contDiff_univBall) fun z => hball (hUmem z)
  obtain ⟨C, -, hC⟩ := Manifold.exists_norm_iteratedFDeriv_comp_le (V := ℍ[ℝ]) e.isFrame hΦ
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) 1
  have hd : ∀ i z, HasFDerivAt (f i ∘ Φ) (fderiv ℝ (f i ∘ Φ) z) z := fun i z =>
    ((contMDiff_iff_contDiff.1 ((hf i).comp hΦ)).differentiable (by simp) z).hasFDerivAt
  have hbound : ∀ i, ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖fderiv ℝ (f i ∘ Φ) z‖ ≤ C * v i := fun i z hz => by
    rw [← norm_iteratedFDeriv_one]
    exact hC (f i) (hf i) z (ball_subset_closedBall hz) (v i) fun w hw => hb i w hw _
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_ball_self one_pos
  have hsum := hasFDerivAt_tsum_of_isPreconnected (hv.mul_left C) isOpen_ball
    (convex_ball _ _).isPreconnected (fun i z _ => hd i z) hbound h0
    (.of_norm_bounded hv fun i => hb i [] (by simp) (Φ 0)) h0
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ U.symm c
  have hUc : U.symm c = 0 := OpenPartialHomeomorph.univBall_symm_apply_center c r
  have key : ∀ (g : M → ℍ[ℝ]) (g' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]),
      HasFDerivAt (g ∘ Φ) g' 0 → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g →
        e.deriv a g x = g' (L (Manifold.chartVectorField (e.toFun a) x c)) := fun g g' hg' hg => by
    have h := frameDeriv_eq_fderiv_chart e hg a x (φ.map_source (mem_extChartAt_source x))
    rw [φ.left_inv (mem_extChartAt_source x)] at h
    refine h.trans ?_
    have hs : HasFDerivAt U.symm L c :=
      (((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hUc.symm ▸ hg').comp c hs
    have heq : (fun z => g (φ.symm z)) =ᶠ[𝓝 c] (g ∘ Φ) ∘ U.symm := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
      simp only [Function.comp_apply, hΦdef]
      rw [U.right_inv (by rwa [hU, OpenPartialHomeomorph.univBall_target c hr])]
    rw [(hcomp.congr_of_eventuallyEq heq).fderiv]
    rfl
  rw [key (fun y => ∑' i, f i y) _ (by exact hsum) hG]
  simp only [key _ _ (hd _ 0) (hf _)]
  refine ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℝ ℍ[ℝ]
    (L (Manifold.chartVectorField (e.toFun a) x c))) ?_
  exact .of_norm_bounded (hv.mul_left C) fun i => hbound i 0 h0

/-- **Derivatives of a series along words of the frame, term by term.** -/
theorem iteratedDeriv_tsum {f : ℕ → M → ℍ[ℝ]}
    (hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f i))
    (hb : ∀ m : ℕ, ∃ v : ℕ → ℝ, Summable v ∧
      ∀ i (w : List (Fin 3)), w.length ≤ m → ∀ x, ‖e.iteratedDeriv w (f i) x‖ ≤ v i)
    (w : List (Fin 3)) :
    e.iteratedDeriv w (fun x => ∑' i, f i x) = fun x => ∑' i, e.iteratedDeriv w (f i) x := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    change e.deriv a (e.iteratedDeriv u fun x => ∑' i, f i x) = _
    rw [ih]
    have hb' : ∀ m : ℕ, ∃ v : ℕ → ℝ, Summable v ∧ ∀ i (w : List (Fin 3)), w.length ≤ m → ∀ x,
        ‖e.iteratedDeriv w (e.iteratedDeriv u (f i)) x‖ ≤ v i := fun m => by
      obtain ⟨v, hv, hvb⟩ := hb (m + u.length)
      refine ⟨v, hv, fun i w hw x => ?_⟩
      rw [show e.iteratedDeriv w (e.iteratedDeriv u (f i)) = e.iteratedDeriv (w ++ u) (f i) from
        (List.foldr_append (f := e.deriv)).symm]
      exact hvb i _ (by simp only [List.length_append]; omega) x
    obtain ⟨v, hv, hvb⟩ := hb' 1
    funext x
    exact deriv_tsum hv (fun i => e.contMDiff_iteratedDeriv u (hf i))
      (e.contMDiff_tsum (fun i => e.contMDiff_iteratedDeriv u (hf i)) hb') hvb a x

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- **The square mean of a series is at most the sum of those of the terms.** -/
theorem meanNorm_tsum_le {f : ℕ → M → ℍ[ℝ]} {u v : ℕ → ℝ} (hf : ∀ i, Continuous (f i))
    (hu : Summable u) (hub : ∀ i x, ‖f i x‖ ≤ u i) (hv : Summable v)
    (hvb : ∀ i, meanNorm e.toFun (f i) ≤ v i) :
    meanNorm e.toFun (fun x => ∑' i, f i x) ≤ ∑' i, v i := by
  set W := meanNorm e.toFun (fun _ : M => (1 : ℝ))
  have hpart : ∀ N : ℕ,
      meanNorm e.toFun (fun x => ∑ i ∈ Finset.range N, f i x) ≤ ∑ i ∈ Finset.range N, v i := by
    intro N
    induction N with
    | zero => simp [meanNorm]
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact (meanNorm_add_le e.isFrame (u := fun x => ∑ i ∈ Finset.range N, f i x)
        (continuous_finsetSum _ fun i _ => hf i) (hf N)).trans (add_le_add ih (hvb N))
  have htail : ∀ N : ℕ, meanNorm e.toFun (fun x => ∑' i, f i x) ≤
      (∑ i ∈ Finset.range N, v i) + |∑' i, u (i + N)| * W := fun N => by
    have hsplit : (fun x => ∑' i, f i x) =
        (fun x => ∑ i ∈ Finset.range N, f i x) + fun x => ∑' i, f (i + N) x := funext fun x =>
      ((Summable.of_norm_bounded hu fun i => hub i x).sum_add_tsum_nat_add N).symm
    have hs : Summable fun i => u (i + N) := (summable_nat_add_iff N).2 hu
    have htc : Continuous fun x => ∑' i, f (i + N) x :=
      continuous_tsum (fun i => hf _) hs fun i x => hub _ x
    rw [hsplit]
    refine (meanNorm_add_le e.isFrame (continuous_finsetSum _ fun i _ => hf i) htc).trans
      (add_le_add (hpart N) (meanNorm_le_mul e.isFrame (g := fun _ : M => (1 : ℝ))
        continuous_const (abs_nonneg _) fun x => ?_))
    rw [norm_one, mul_one]
    exact (tsum_of_norm_bounded hs.hasSum fun i => hub _ x).trans (le_abs_self _)
  have hlim := hv.hasSum.tendsto_sum_nat.add
    ((tendsto_sum_nat_add u).abs.mul_const W)
  rw [abs_zero, zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim htail

end FarTopology.InstantonClosed

end
