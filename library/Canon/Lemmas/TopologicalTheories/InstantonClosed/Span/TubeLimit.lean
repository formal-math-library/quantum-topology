/-
Thin tubes round flat loops among the data of dense cylinder functions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.DiscVariation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.ImmersedLoop
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.TransportLimit

/-!
# Tubes among dense data

For flat loops at a point and an invariant function `h` some of the cylinder data of a
perturbation space have functions that tend to `h` with all derivatives, densities that tend to a
fixed one, solid tori with bounded velocities, and transports and variations round their loops
that tend to those along the given loops.

## Main results

* `FarTopology.InstantonClosed.exists_periodic_eq_flatLoop`: flat loops as periodic curves.
* `FarTopology.InstantonClosed.IsTubeSequence`, `exists_isTubeSequence`: the data.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed Metric

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {l : ℕ}

/-- A flat loop is the first turn of a smooth curve of period `2π` with the same transport and
variation, which rests near the time zero. -/
theorem exists_periodic_eq_flatLoop {x₀ : M} {c : ℝ → M} (hc : IsFlatPath x₀ x₀ c) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      (∀ τ, |τ| ≤ 1 → γ τ = x₀) ∧
      ∀ A b : Form M, IsConnection A → IsConnection b →
        curveTransport e A γ (2 * Real.pi) = curveTransport e A c 1 ∧
          curveVariation e A b γ (2 * Real.pi) = curveVariation e A b c 1 := by
  set h : ℝ → M := fun s => c (Int.fract s)
  have hev : ∀ (k : ℤ) (s : ℝ), (k : ℝ) - 1 / 3 < s → s < k + 4 / 3 → h s = c (s - k) := by
    intro k s h₁ h₂
    rcases lt_or_ge s k with hl | hl
    · rw [show h s = c (s - (k - 1)) from congrArg c (Int.fract_eq_iff.2
          ⟨by linarith, by linarith, k - 1, by push_cast; ring⟩),
        hc.2.2 _ (by linarith), hc.2.1 _ (by linarith)]
    rcases lt_or_ge s (k + 1) with hr | hr
    · exact congrArg c (Int.fract_eq_iff.2 ⟨by linarith, by linarith, k, by ring⟩)
    · rw [show h s = c (s - (k + 1)) from congrArg c (Int.fract_eq_iff.2
          ⟨by linarith, by linarith, k + 1, by push_cast; ring⟩),
        hc.2.1 _ (by linarith), hc.2.2 _ (by linarith)]
  have hh : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ h := fun s => by
    refine (hc.1.comp (contDiff_id.sub contDiff_const).contMDiff s).congr_of_eventuallyEq
      (f := fun r => c (r - (⌊s⌋ : ℝ))) ?_
    filter_upwards [Ioo_mem_nhds (show (⌊s⌋ : ℝ) - 1 / 3 < s by linarith [Int.floor_le s])
      (show s < ⌊s⌋ + 4 / 3 by linarith [Int.lt_floor_add_one s])] with r hr
    exact hev _ r hr.1 hr.2
  have hψ : ContDiff ℝ ∞ fun r : ℝ => r / (2 * Real.pi) := contDiff_id.div_const _
  refine ⟨h ∘ fun r => r / (2 * Real.pi), hh.comp hψ.contMDiff, fun τ => ?_, fun τ hτ => ?_,
    fun A b hA hb => ?_⟩
  · simp only [Function.comp_apply, h, add_div, div_self Real.two_pi_pos.ne', Int.fract_add_one]
  · have h2 : |τ / (2 * Real.pi)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      linarith [Real.two_le_pi]
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    show h (τ / (2 * Real.pi)) = x₀
    rw [hev 0 _ (by push_cast; linarith) (by push_cast; linarith),
      hc.2.1 _ (by push_cast; linarith)]
  obtain ⟨hT, hI⟩ := curveTransport_congr e hc.1 hA hb hh (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (fun τ hτ => by
      filter_upwards [Ioo_mem_nhds (show -(1 / 3) < τ by linarith [hτ.1])
        (show τ < 4 / 3 by linarith [hτ.2])] with r hr
      simpa using hev 0 r (by push_cast; linarith [hr.1]) (by push_cast; linarith [hr.2]))
    (τ := 1) (right_mem_Icc.2 zero_le_one)
  rw [curveTransport_comp e hh hA hψ, curveVariation_comp e hh hA hb hψ]
  simp [curveTransport_zero e hh hA, curveVariation_zero, hT, hI]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The loop through a point of the disc of a solid torus of cylinder data. -/
theorem contMDiff_line (D : CylinderData M) (j : Fin D.l) (y : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun r => D.q j r y :=
  (D.contMDiff_q j).comp (contDiff_id.prodMk contDiff_const).contMDiff

omit [IsManifold (𝓡 3) ∞ M] in
/-- The density of cylinder data vanishes outside the disc. -/
theorem density_eq_zero (D : CylinderData M) {y : EuclideanSpace ℝ (Fin 2)} (hy : ¬ ‖y‖ ≤ 1) :
    D.μ y = 0 := by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  exact hμ y (by linarith [not_le.1 hy])

omit [IsManifold (𝓡 3) ∞ M] in
/-- The density of cylinder data is integrable. -/
theorem integrable_density (D : CylinderData M) : Integrable D.μ :=
  D.contDiff_μ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun _ hy =>
      density_eq_zero D fun h => hy (mem_closedBall_zero_iff.2 h))

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The data of the indices `i k` have functions, densities and solid tori that tend, with the
error `ε k`, to `h`, to the density of the first data and to thin tubes round the loops `c`, with
velocities bounded through `C`. -/
structure IsTubeSequence (P : PerturbationSpace e) (c : Fin l → ℝ → M)
    (h : (Fin l → ℍ[ℝ]) → ℝ) (i : ℕ → ℕ) (hl : ∀ k, (P.data (i k)).l = l) (ε : ℕ → ℝ)
    (C : ℝ) : Prop where
  /-- The errors lie between zero and one. -/
  error_mem : ∀ k, 0 ≤ ε k ∧ ε k ≤ 1
  /-- The errors tend to zero. -/
  tendsto_error : Tendsto ε atTop (𝓝 0)
  /-- The bound is not negative. -/
  bound_nonneg : 0 ≤ C
  /-- The functions tend to `h` with all derivatives. -/
  near_function : ∀ k n, n ≤ k + 2 → ∀ w : Fin l → ℍ[ℝ], ‖w‖ ≤ 2 →
    ‖iteratedFDeriv ℝ n h w - iteratedFDeriv ℝ n
      (fun v : Fin l → ℍ[ℝ] => (P.data (i k)).h fun j => v (Fin.cast (hl k) j)) w‖ ≤ ε k
  /-- The densities tend to that of the first data. -/
  near_density : ∀ k y, |(P.data (i k)).μ y - (P.data 0).μ y| ≤ ε k
  /-- The values on the velocities are bounded. -/
  norm_alongCurve_le : ∀ k (b : Form M) (R : ℝ), (∀ a x, ‖b a x‖ ≤ R) → ∀ (j : Fin l)
    (y : EuclideanSpace ℝ (Fin 2)), ‖y‖ ≤ 1 → ∀ τ ∈ Icc 0 (2 * Real.pi),
      ‖alongCurve e b (fun r => (P.data (i k)).q (Fin.cast (hl k).symm j) r y) τ‖ ≤ C * R
  /-- The transports and variations tend to those along the loops. -/
  tendsto_discData : ∀ A b : Form M, IsConnection A → IsConnection b → ∀ y, ‖y‖ ≤ 1 →
    Tendsto (fun k => discData e A b
      (fun j => (P.data (i k)).q (Fin.cast (hl k).symm j)) y) atTop
      (𝓝 (fun j => curveTransport e A (c j) 1,
        fun j => -(curveTransport e A (c j) 1 * curveVariation e A b (c j) 1)))

/-- **Tubes among dense data.**  Some data of a perturbation space form a tube sequence round
given flat loops at a point for a given invariant function. -/
theorem exists_isTubeSequence (P : PerturbationSpace e) {x₀ : M} {c : Fin l → ℝ → M}
    (hc : ∀ j, IsFlatPath x₀ x₀ (c j)) {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hinv : ∀ (g : ℍ[ℝ]) (w : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * w j * star g) = h w) :
    ∃ (i : ℕ → ℕ) (hl : ∀ k, (P.data (i k)).l = l) (ε : ℕ → ℝ) (C : ℝ),
      IsTubeSequence e P c h i hl ε C := by
  choose γ hγ hper hrest hγc using fun j => exists_periodic_eq_flatLoop e (hc j)
  obtain ⟨q, hq, hqp, hqi, hqb, hqlim⟩ := exists_tori_tendsto e hγ hper
    ⟨1, one_pos, fun j j' τ hτ => by rw [hrest j τ hτ, hrest j' τ hτ]⟩
  set μ := (P.data 0).μ
  let D : ℕ → CylinderData M := fun n =>
    { l := l
      q := q n
      h := h
      μ := μ
      contMDiff_q := hq n
      periodic_q := hqp n
      immersion_q := hqi n
      base_q := hqb n
      contDiff_h := hh
      invariant_h := hinv
      contDiff_μ := (P.data 0).contDiff_μ
      nonneg_μ := (P.data 0).nonneg_μ
      support_μ := (P.data 0).support_μ
      integral_μ := (P.data 0).integral_μ }
  obtain ⟨N, ι, hι, hemb, hd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨hqι, C, hC⟩ := hqlim N ι hι
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_frameImage e hι hd
  set Φ : Fin N → M → ℝ := fun n x => ι x n
  have hΦ : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ n) := fun n =>
    ((contDiff_piLp 2).1 contDiff_id n).comp_contMDiff hι
  choose i hi using fun k : ℕ => P.dense (D k) N Φ hΦ (k + 2)
  choose hl hnear using hi
  set ε : ℕ → ℝ := fun k => 1 / ((↑(k + 2) : ℝ) + 1) with hεdef
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k =>
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) (k + 2)])
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
  set F : ℕ → CylinderData M := fun k => P.data (i k)
  -- velocities in the embedding
  have hline : ∀ (E : CylinderData M) (j : Fin E.l) (y : EuclideanSpace ℝ (Fin 2)),
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun r => E.q j r y := fun E j y =>
    (E.contMDiff_q j).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hcoord : ∀ (E : CylinderData M) (j : Fin E.l) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2))
      (n : Fin N), deriv (fun r => ι (E.q j r y)) τ n = fderiv ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Φ n (E.q j p.1 p.2)) (τ, y) (1, 0) :=
    fun E j τ y n => by
    have hs : DifferentiableAt ℝ (fun r => ι (E.q j r y)) τ :=
      (contMDiff_iff_contDiff.1 (hι.comp (hline E j y))).differentiable (by simp) τ
    exact (((PiLp.proj 2 (fun _ : Fin N => ℝ) n).hasFDerivAt.comp_hasDerivAt τ
      hs.hasDerivAt).unique (((contMDiff_iff_contDiff.1 ((hΦ n).comp
        (E.contMDiff_q j))).differentiable (by simp) (τ, y)).hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ y))))
  have hclose : ∀ k j τ y, ‖y‖ ≤ 1 → ∀ n,
      |ι ((F k).q (Fin.cast (hl k).symm j) τ y) n - ι (q k j τ y) n| ≤ ε k ∧
      |deriv (fun r => ι ((F k).q (Fin.cast (hl k).symm j) r y)) τ n -
        deriv (fun r => ι (q k j r y)) τ n| ≤ ε k := by
    intro k j τ y hy n
    refine ⟨?_, ?_⟩
    · have h := ((hnear k) 0 (Nat.zero_le _)).1 j n τ y hy
      rw [abs_sub_comm]
      refine le_trans (le_of_eq ?_) h.le
      rw [← Real.norm_eq_abs, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
        Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
    · have h := ((hnear k) 1 (by omega)).1 j n τ y hy
      rw [abs_sub_comm, hcoord (D k) j, hcoord,
        ← iteratedFDeriv_one_apply (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))),
        ← iteratedFDeriv_one_apply (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))),
        ← _root_.sub_apply, ← Real.norm_eq_abs]
      refine ((ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)).trans h.le
      simp [Prod.norm_def, F]
  have hsub : ∀ (k : ℕ) (u v : EuclideanSpace ℝ (Fin N)), (∀ n, |u n - v n| ≤ ε k) →
      ‖u - v‖ ≤ N * ε k := fun k u v huv => by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Nat.cast_nonneg _) (hε0 k).le, ?_⟩
    refine (Finset.sum_le_sum fun n _ => (?_ : _ ≤ ε k ^ 2)).trans ?_
    · rw [Real.norm_eq_abs, PiLp.sub_apply]
      exact pow_le_pow_left₀ (abs_nonneg _) (huv n) 2
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow two_ne_zero N)
        (sq_nonneg _)
  have hvel : ∀ k j, ∀ τ ∈ Icc 0 (2 * Real.pi), ∀ y, ‖y‖ ≤ 1 →
      ‖deriv (fun r => ι ((F k).q (Fin.cast (hl k).symm j) r y)) τ‖ ≤ C + N := by
    intro k j τ hτ y hy
    have h1 := (hsub k _ _ fun n => (hclose k j τ y hy n).2).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg N) (hε1 k))
    linarith [hC k j τ hτ y hy, norm_le_norm_add_norm_sub'
      (deriv (fun r => ι ((F k).q (Fin.cast (hl k).symm j) r y)) τ)
      (deriv (fun r => ι (q k j r y)) τ)]
  have hlimit : ∀ (u v : ℕ → EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin N)),
      (∀ k n, |u k n - v k n| ≤ ε k) → Tendsto v atTop (𝓝 w) → Tendsto u atTop (𝓝 w) := by
    intro u v w huv hv
    have h0 : Tendsto (fun k => u k - v k) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => hsub k _ _ (huv k)) (by simpa using hεlim.const_mul (N : ℝ))
    simpa using h0.add hv
  refine ⟨i, hl, ε, 3 * (K * (|C| + N)), fun k => ⟨(hε0 k).le, hε1 k⟩, hεlim, by positivity,
    fun k n hn w hw => (((hnear k) n hn).2.1 w hw).le, fun k y => ?_,
    fun k b R hR j y hy τ hτ => ?_, fun A b hA hb y hy => ?_⟩
  · have h := ((hnear k) 0 (Nat.zero_le _)).2.2 y
    rw [abs_sub_comm]
    refine le_trans (le_of_eq ?_) h.le
    rw [← Real.norm_eq_abs, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
      Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  · set γk : ℝ → M := fun r => (F k).q (Fin.cast (hl k).symm j) r y
    have hv : ‖frameImage e ι (γk τ) (frameSpeed e γk τ 1)‖ ≤ |C| + N := by
      rw [← (hasDerivAt_comp_frameImage e hι (hline (F k) _ y) τ).deriv]
      exact (hvel k j τ hτ y hy).trans (by linarith [le_abs_self C])
    rw [alongCurve_eq_frameSpeed]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum
      (g := fun _ => K * (|C| + N) * R) fun a _ => ?_)).trans (le_of_eq ?_)
    · rw [norm_smul]
      exact mul_le_mul (((norm_le_pi_norm (frameSpeed e γk τ 1) a).trans (hK (γk τ) _)).trans
        (mul_le_mul_of_nonneg_left hv hK0)) (hR a _) (norm_nonneg _)
        (mul_nonneg hK0 ((norm_nonneg _).trans hv))
    · simp
      ring
  · have hj : ∀ j, Tendsto (fun k =>
        (curveTransport e A (fun τ => (F k).q (Fin.cast (hl k).symm j) τ y) (2 * Real.pi),
          curveVariation e A b (fun τ => (F k).q (Fin.cast (hl k).symm j) τ y) (2 * Real.pi)))
        atTop (𝓝 (curveTransport e A (c j) 1, curveVariation e A b (c j) 1)) := fun j => by
      obtain ⟨hT, hI⟩ := hγc j A b hA hb
      rw [← hT, ← hI]
      exact tendsto_curveTransport e hι hemb.injective hd hA hb (hγ j)
        (fun k => hline (F k) _ y) Real.two_pi_pos.le
        (fun τ _ => hlimit _ _ _ (fun k n => (hclose k j τ y hy n).1) (hqι j τ y hy).1)
        (fun τ _ => hlimit _ _ _ (fun k n => (hclose k j τ y hy n).2) (hqι j τ y hy).2)
        (C := C + N) (Eventually.of_forall fun k τ hτ => hvel k j τ hτ y hy)
    exact (tendsto_pi_nhds.2 fun j => (hj j).fst_nhds).prodMk_nhds
      (tendsto_pi_nhds.2 fun j => ((hj j).fst_nhds.mul (hj j).snd_nhds).neg)

end FarTopology.InstantonClosed
