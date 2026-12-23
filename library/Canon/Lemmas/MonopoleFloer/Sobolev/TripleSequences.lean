/-
The triples in Coulomb gauge of a sequence of paths that converge in a Sobolev norm.
-/
import Canon.Lemmas.MonopoleFloer.Sobolev.CriticalPoints
import Canon.Lemmas.MonopoleFloer.Sobolev.CoulombBound
import Canon.Lemmas.MonopoleFloer.Sobolev.LocalBounds

/-!
# Sequences of paths in Coulomb gauge

The points of the Sobolev completions are given by Cauchy sequences of smooth configurations.  Let
paths of such points nearly move against the gradient.  Then their triples in Coulomb gauge converge
near each time, and the errors in the flow equation tend to zero.

## Main results

* `MonopoleFloer.IsSobolevTrajectory.exists_tendsto_triple`: the limits of the triples.
* `MonopoleFloer.IsSobolevTrajectory.exists_error`: the errors.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm contMDiff_slice jetNorm_add_le jetNorm_clm_le)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {k : ℕ} {c : ℕ → ℝ → BlownUp Y}
  {ξ : ℕ → ℝ → Y → ℝ}

/-- The norms of a function, as those of a one-form. -/
private theorem fieldNorm_function_le {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (k : ℕ) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    fieldNorm e k (fun y _ => f y, 0) ≤ 3 * (k + 1) * jetNorm e k f := by
  have h1 := fieldNorm_le_jetNorm he (h := (fun y _ => f y, 0))
    ⟨contMDiff_pi_space.2 fun _ => hf, contMDiff_const⟩ k
  simp only [Fin.sum_univ_three, jetNorm_zero he] at h1
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- **The triples in Coulomb gauge** of paths that converge near each time converge, too. -/
theorem IsSobolevTrajectory.exists_tendsto_triple {m : ℕ}
    (h : IsSobolevTrajectory e.isFrame u q (m + 4) c ξ) {θ : ℕ → ℝ → Y → ℝ}
    {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair} (hv : ∀ n, IsCoulombPath u (c n) (θ n) (v n))
    (hθ : ∀ r > 0, ∀ᶠ p : ℕ × ℕ in atTop, ∀ t, jetNorm e.toFun (m + 3) (θ p.2 t - θ p.1 t) < r ∧
      jetNorm e.toFun (m + 2) (fun y => deriv (fun s => θ p.2 s y - θ p.1 s y) t) < r) (t : ℝ) :
    ∃ y, Tendsto (fun p : ℕ × ℝ => hT.embed (m + 2) (v p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 y) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨R, hR⟩ := h.exists_fieldNorm_toPair_le t
  obtain ⟨R', hR'⟩ := exists_jetNorm_le_of_prod (fun n => (hv n).contMDiff)
    (((hθ 1 one_pos).prod_inl (𝓝 t)).mono fun p hp => (hp p.2).1)
  refine exists_tendsto_prod (fun n => hj.continuous_embed
    ((hv n).isSmoothFamily hu hu0 (h.isSmoothTangentPath n)) (m + 2)) fun r hr => ?_
  obtain ⟨C, hC, hC'⟩ := exists_norm_embed_triple_le hj (m + 2)
  have h1 {r : ℝ} (hr : 0 < r) := eventually_fieldNorm_gaugeField_exp_sub_lt (he := e.isFrame) hu
    hu0 (k := m + 2) (by omega) (l := atTop ×ˢ 𝓝 t)
    (p := fun p : (ℕ × ℕ) × ℝ => (c p.1.1 p.2).toPair)
    (p' := fun p => (c p.1.2 p.2).toPair) (f := fun p => θ p.1.1 p.2) (f' := fun p => θ p.1.2 p.2)
    (R := max R R') (fun p => (h.isConfiguration _ _).isSmoothField_toPair)
    (fun p => (h.isConfiguration _ _).isSmoothField_toPair)
    (fun p => contMDiff_slice (hv p.1.1).contMDiff p.2)
    (fun p => contMDiff_slice (hv p.1.2).contMDiff p.2) (by
      filter_upwards [tendsto_fst_prod.eventually hR, tendsto_fst_prod.eventually hR'] with p hp hp'
      exact ⟨(fieldNorm_mono (by omega) _).trans (hp.trans (le_max_left _ _)),
        hp'.trans (le_max_right _ _)⟩) (fun r hr => by
      filter_upwards [h.fieldNorm_toPair_lt t hr, (hθ r hr).prod_inl (𝓝 t)] with p hp hp'
      exact ⟨(fieldNorm_mono (by omega) _).trans_lt hp, (hp' p.2).1⟩) hr
  have hs : 0 < r / (2 * (C + 1)) := by positivity
  filter_upwards [h1 hs, (hθ (r / (2 * (C + 1)) / (3 * (m + 3))) (by
    positivity)).prod_inl (𝓝 t)] with p hp hp'
  have h2 := hC' (v p.1.1 p.2 - v p.1.2 p.2)
  rw [(hv p.1.1).symm_sub (hv p.1.2), map_sub, norm_sub_rev] at h2
  have hd (n : ℕ) (y : Y) : DifferentiableAt ℝ (fun s => θ n s y) p.2 :=
    ((hv n).contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff.differentiable
      (by simp) p.2
  have h3 := fieldNorm_function_le e.isFrame (m + 2)
    (f := fun y => deriv (fun s => θ p.1.2 s y - θ p.1.1 s y) p.2) (by
      simp only [fun y => deriv_fun_sub (hd p.1.2 y) (hd p.1.1 y)]
      exact (contMDiff_slice (FarTopology.InstantonClosed.contMDiff_timeDeriv
        (hv p.1.2).contMDiff) p.2).sub (contMDiff_slice
          (FarTopology.InstantonClosed.contMDiff_timeDeriv (hv p.1.1).contMDiff) p.2))
  have h4 : fieldNorm e.toFun (m + 2)
      (fun y _ => deriv (fun s => θ p.1.2 s y - θ p.1.1 s y) p.2, 0) < r / (2 * (C + 1)) := by
    refine h3.trans_lt ((mul_lt_mul_of_pos_left (hp' p.2).2 (by positivity)).trans_eq ?_)
    push_cast
    field_simp
    ring
  have hg (n : ℕ) := isSmoothField_gaugeField hn ((hv n).mem_gaugeGroup p.2)
    (h.isConfiguration n p.2).isSmoothField_toPair
  rw [toPair_gauge, toPair_gauge, fieldNorm_sub_comm e.isFrame (hg p.1.1) (hg p.1.2)] at h2
  have h5 : C * (r / (2 * (C + 1)) + r / (2 * (C + 1))) < r := by
    rw [← add_div, ← two_mul, mul_div_mul_left _ _ two_ne_zero, mul_div_assoc', div_lt_iff₀
      (by positivity)]
    nlinarith
  exact (h2.trans (mul_le_mul_of_nonneg_left (add_le_add h4.le hp.le) hC)).trans_lt h5

omit [ConnectedSpace Y] in
/-- **The errors in the flow equation** of the triples in Coulomb gauge tend to zero. -/
theorem IsSobolevTrajectory.exists_error (hq : IsTame e.isFrame u q)
    (h : IsSobolevTrajectory e.isFrame u q k c fun _ _ => 0) {θ : ℕ → ℝ → Y → ℝ}
    {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair} (hv : ∀ n, IsCoulombPath u (c n) (θ n) (v n))
    (hm : ∀ n t, ∫ y, θ n t y ∂frameVolume e.toFun = 0) {I : Set ℝ}
    (h2 : ∀ n, ∀ t ∈ I, ∀ y, iteratedDeriv 2 (fun s => θ n s y) t = orbitAdjoint e.isFrame u 0
      (fun y k => (c n t).form y k - 2 * frameDeriv e.toFun k (θ n t) y, 0) y) :
    ∃ d : ℕ → ℝ → FrameFields e.isFrame SpinorPair,
      (∀ n, ∀ t ∈ I, ∀ z, HasDerivAt (fun s => v n s z) (d n t z -
        extendedSection (coulombField e.isFrame u 1 q (extendedSection.symm ⇑(v n t))) z) t) ∧
      ∀ t, Tendsto (fun p : ℕ × ℝ => ‖d p.1 p.2‖) (atTop ×ˢ 𝓝 t) (𝓝 0) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  let V (n : ℕ) (t : ℝ) := velocityDefect e.isFrame u q (c n) 0 t
  have hV0 (n : ℕ) (t : ℝ) :
      V n t = tangentTimeDeriv (coordinates (c n)) t + blownGradient e.isFrame u q (c n t) :=
    velocityDefect_zero _ t
  have hV (n : ℕ) (t : ℝ) : IsSmoothField ((V n t).1, (V n t).2.2) := by
    have h1 := isSmoothField_slice (isSmoothFamily_timeDeriv (h.isSmoothTangentPath n).1 1) t
    have h3 := isSmoothField_slice (isSmoothFamily_blownGradient hu hu0 hq
      (h.isSmoothTangentPath n).1 (h.isSmoothTangentPath n).2).1 t
    have h4 : timeDeriv 1 (fun t => ((coordinates (c n) t).1, (coordinates (c n) t).2.2)) t =
        ((tangentTimeDeriv (coordinates (c n)) t).1,
          (tangentTimeDeriv (coordinates (c n)) t).2.2) := by
      rw [timeDeriv_one]
      exact Prod.ext (funext fun y => deriv_pi fun k => (contDiff_pi.1
        (contDiff_of_isSmoothFamily (h.isSmoothTangentPath n).1 y).1 k).differentiable (by simp) t)
          rfl
    rw [h4] at h1
    rw [hV0]
    exact ⟨h1.1.add h3.1, h1.2.add h3.2⟩
  let X (n : ℕ) (t : ℝ) : Field Y := ((V n t).1, (V n t).2.1 • (c n t).spinor +
    (1 + (c n t).radius) • (V n t).2.2)
  have hX (n : ℕ) (t : ℝ) : IsSmoothField (X n t) :=
    ⟨(hV n t).1, (((V n t).2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      (h.isConfiguration n t).1.2).add (((1 + (c n t).radius) •
        ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hV n t).2)⟩
  refine ⟨fun n t => pairSection e (isSmoothField_turnField hn ((hv n).mem_gaugeGroup t)
    (hX n t)), fun n t ht z => ?_, fun t => ?_⟩
  · exact (hv n).hasDerivAt_of_velocity hu hu0 hq (h.isSmoothTangentPath n) (h.isConfiguration n)
      (V := V n t) (by rw [hV0, add_sub_cancel_right]) (Or.inl rfl)
      ((hasDerivAt_integral e.isFrame (hv n).contMDiff t).unique (by
        simp only [hm]
        exact hasDerivAt_const t 0)) (h2 n t ht) z
  · obtain ⟨R, hR⟩ := h.exists_fieldNorm_toPair_le t
    refine Metric.tendsto_nhds.2 fun r hr => ?_
    filter_upwards [hR, h.velocity_lt t (r / (|R| + 1)) (by positivity)] with p hp hp'
    rw [dist_zero_right, norm_norm]
    have h1 := (norm_le_fieldNorm_of_le (w := pairSection e (isSmoothField_turnField hn
      ((hv p.1).mem_gaugeGroup p.2) (hX p.1 p.2))) rfl (isSmoothField_turnField hn
        ((hv p.1).mem_gaugeGroup p.2) (hX p.1 p.2)) fun y => by
          have h0 : 0 ≤ ∑ k, (turnField e.isFrame u (fun y => Complex.exp (θ p.1 p.2 y * Complex.I))
            (X p.1 p.2)).1 y k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
          simp only [Pi.zero_apply]
          linarith).trans_eq
              (fieldNorm_zero_turnField hu0 ((hv p.1).mem_gaugeGroup p.2) _)
    have h3 := fieldNorm_toPair_variation_le e.isFrame (h.isConfiguration p.1 p.2) (hV p.1 p.2)
    have h4 := ((radius_le_fieldNorm_toPair e.isFrame (h.isConfiguration p.1 p.2)).1.trans hp).trans
      (le_abs_self R)
    have h5 : |R| * (r / (|R| + 1)) + r / (|R| + 1) = r := by
      field_simp
    have h6 : (1 + (c p.1 p.2).radius) * fieldNorm e.toFun 0 ((V p.1 p.2).1, (V p.1 p.2).2.2) ≤
        |R| * (r / (|R| + 1)) :=
      mul_le_mul h4 hp'.1.le (Real.sqrt_nonneg _) (abs_nonneg R)
    exact (h1.trans h3).trans_lt ((add_lt_add_of_le_of_lt h6 hp'.2).trans_eq h5)

end MonopoleFloer
