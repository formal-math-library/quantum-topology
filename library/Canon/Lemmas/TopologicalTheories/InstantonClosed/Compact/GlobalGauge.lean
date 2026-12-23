/-
Global gauges bounded by the curvature along a subsequence of connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.RadialGauge
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Global gauges bounded by the curvature

A sequence of connections on a closed framed three-manifold with bounded curvature has a
subsequence with gauges in which the components are uniformly bounded.  The changes between
radial gauges have bounded derivatives, so along a subsequence they are uniformly close to those
of one connection of the sequence, and then the mean of the radial gauges against those of that
connection, over a partition of unity, has no zero.

* `FarTopology.InstantonClosed.exists_gauge_le_of_half_le_norm`: normalisation of an almost gauge.
* `FarTopology.InstantonClosed.exists_subseq_boundedGauge`: the gauges along a subsequence.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace BoundedContinuousFunction
open Set Metric Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A product of quaternion valued functions smooth at a point is smooth there. -/
theorem contMDiffAt_mul_star {f g : M → ℍ[ℝ]} {x : M}
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f x) (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g x) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => f z * star (g z)) x := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  exact contDiff_mul.contDiffAt.comp_contMDiffAt (hf.prodMk_space
    ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.contDiffAt.comp_contMDiffAt hg))

/-- The derivative of `u v⋆` along the frame. -/
theorem deriv_mul_star (a : Fin 3) {u v : M → ℍ[ℝ]} {x : M}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) u x) (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) v x) :
    e.deriv a (fun z => u z * star (v z)) x =
      e.deriv a u x * star (v x) + u x * star (e.deriv a v x) := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).toContinuousLinearMap
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => S (v z)) x :=
    S.differentiableAt.mdifferentiableAt.comp x hv
  refine (Manifold.frameDeriv_fun_bilin e.toFun a (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (F := u) (G := fun z => S (v z)) hu hs).trans ?_
  rw [Manifold.frameDeriv_clm_apply e.toFun a S hv]
  rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The inner product of a quaternion with its multiple by an imaginary one vanishes. -/
theorem inner_imaginary_mul {a : ℍ[ℝ]} (ha : a.re = 0) (q : ℍ[ℝ]) : ⟪q, a * q⟫ = 0 := by
  rw [Quaternion.inner_def, star_mul, ← mul_assoc, Quaternion.self_mul_star]
  simp [ha]

/-- The gauge transform by a unit function has the norm of the twisted derivative. -/
theorem norm_gaugeTransform_eq (A : Form M) {u : M → ℍ[ℝ]} {x : M} (hu : ‖u x‖ = 1) (a : Fin 3) :
    ‖gaugeTransform e u A a x‖ = ‖A a x * u x + e.deriv a u x‖ := by
  rw [gaugeTransform, mul_assoc, ← mul_add, norm_mul, norm_inv, hu, inv_one, one_mul]

/-- **Normalisation.**  A smooth function of norm at least one half whose twisted derivative is
bounded gives, divided by its norm, a gauge in which the connection is bounded. -/
theorem exists_gauge_le_of_half_le_norm {A : Form M} (hA : IsConnection A) {Q : M → ℍ[ℝ]}
    (hQ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Q) (hQn : ∀ x, 1 / 2 ≤ ‖Q x‖) {B : ℝ}
    (hB : ∀ a x, ‖A a x * Q x + e.deriv a Q x‖ ≤ B) :
    ∃ g ∈ gaugeGroup M, ∀ a x, ‖gaugeTransform e g A a x‖ ≤ 4 * B := by
  set N : M → ℝ := fun x => ‖Q x‖
  have hN0 : ∀ x, 0 < N x := fun x => lt_of_lt_of_le (by norm_num) (hQn x)
  have hNs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ N := fun x =>
    (contDiffAt_norm ℝ (norm_pos_iff.1 (hN0 x))).comp_contMDiffAt (hQ x)
  set G : M → ℍ[ℝ] := fun x => (N x)⁻¹ • Q x with hG
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G := fun x => by
    have hi : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun z => (N z)⁻¹) x :=
      (contDiffAt_inv ℝ (hN0 x).ne').comp_contMDiffAt (hNs x)
    exact hi.smul (hQ x)
  have hGn : ∀ x, ‖G x‖ = 1 := fun x => by
    rw [hG, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hN0 x)]
    exact inv_mul_cancel₀ (hN0 x).ne'
  refine ⟨G, ⟨hGs, hGn⟩, fun a x => ?_⟩
  rw [norm_gaugeTransform_eq A (hGn x)]
  set D := A a x * Q x + e.deriv a Q x
  set n' := Manifold.frameDeriv e.toFun a N x
  have hmd : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x := fun hf => (hf x).mdifferentiableAt (by simp)
  have hNd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) N x := (hNs x).mdifferentiableAt (by simp)
  have h1 : n' * N x + N x * n' = ⟪e.deriv a Q x, Q x⟫ + ⟪Q x, e.deriv a Q x⟫ := by
    have hl := Manifold.frameDeriv_fun_bilin e.toFun a (ContinuousLinearMap.mul ℝ ℝ) hNd hNd
    have hr := Manifold.frameDeriv_fun_bilin e.toFun a (innerSL ℝ (E := ℍ[ℝ])) (hmd hQ) (hmd hQ)
    have heq : (fun y => ContinuousLinearMap.mul ℝ ℝ (N y) (N y)) =
        fun y => innerSL ℝ (Q y) (Q y) :=
      funext fun y => (real_inner_self_eq_norm_mul_norm (Q y)).symm
    rw [heq] at hl
    exact hl.symm.trans hr
  have h2 : N x * n' = ⟪Q x, D⟫ := by
    rw [real_inner_comm (Q x) (e.deriv a Q x)] at h1
    rw [inner_add_right, inner_imaginary_mul ((hA a).2 x)]
    linarith
  have h3 : |n'| ≤ B := by
    refine le_of_mul_le_mul_left ?_ (hN0 x)
    rw [← abs_of_pos (hN0 x), ← abs_mul, h2, abs_of_pos (hN0 x)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB a x) (hN0 x).le)
  have h4 : e.deriv a Q x = n' • G x + N x • e.deriv a G x := by
    have h := Manifold.frameDeriv_fun_bilin e.toFun a
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]) hNd (hmd hGs)
    have heq : (fun y => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (N y) (G y)) =
        Q := funext fun y => smul_inv_smul₀ (hN0 y).ne' (Q y)
    rw [heq] at h
    exact h
  have h5 : N x • (A a x * G x + e.deriv a G x) = D - n' • G x := by
    simp only [D, h4, smul_add, ← mul_smul_comm]
    rw [show N x • G x = Q x from smul_inv_smul₀ (hN0 x).ne' (Q x)]
    abel
  have h6 : N x * ‖A a x * G x + e.deriv a G x‖ ≤ B + B := by
    rw [← abs_of_pos (hN0 x), ← Real.norm_eq_abs, ← norm_smul, h5]
    refine (norm_sub_le _ _).trans (add_le_add (hB a x) ?_)
    rw [norm_smul, hGn, mul_one]
    exact h3
  nlinarith [norm_nonneg (A a x * G x + e.deriv a G x), hQn x]

/-- Functions on an open set with derivatives along the frame bounded by one constant are
equicontinuous. -/
theorem exists_nhds_dist_lt {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (K : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ W ∈ 𝓝 x, ∀ g : M → ℍ[ℝ], ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g U →
      (∀ j, ∀ z ∈ U, ‖e.deriv j g z‖ ≤ K) → ∀ z ∈ W, dist (g x) (g z) < ε := by
  set χ := extChartAt (𝓡 3) x
  set y₀ := χ x
  have hT : IsOpen χ.target := Manifold.isOpen_extChartAt_target_of_boundaryless x
  have hopen : IsOpen (χ.target ∩ χ.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage hT hU
  obtain ⟨r, hr, hrT⟩ := nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds
    (⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩ :
      y₀ ∈ χ.target ∩ χ.symm ⁻¹' U))
  obtain ⟨D, hD⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    ((Manifold.contDiffOn_inverse_frameCoordinateFrame (p := x)
      (L := ContinuousLinearEquiv.refl ℝ _) e.isFrame fun y hy => (hrT hy).1).continuousOn)
  set L : ℝ := ∑ _j : Fin 3, |D| * |K| with hL
  refine ⟨(chartAt _ x).source ∩ χ ⁻¹' ball y₀ (min r (ε / (L + 1))),
    (isOpen_extChartAt_preimage x isOpen_ball).mem_nhds
      ⟨mem_chart_source _ x, mem_ball_self (lt_min hr (by positivity))⟩, fun g hg hgK z hz => ?_⟩
  set f := g ∘ χ.symm
  have hf : ContDiffOn ℝ ∞ f (closedBall y₀ r) :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp ((contMDiffOn_extChartAt_symm x).mono
      fun y hy => (hrT hy).1) fun y hy => (hrT hy).2)
  have hfd : ∀ y ∈ ball y₀ r, DifferentiableAt ℝ f y := fun y hy =>
    ((hf.mono ball_subset_closedBall).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)
  have hbound : ∀ y ∈ ball y₀ r, ‖fderiv ℝ f y‖ ≤ L := fun y hy => by
    have hyT := hrT (ball_subset_closedBall hy)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    conv_lhs =>
      rw [← (Manifold.isInvertible_frameCoordinateFrame (p := x)
        (L := ContinuousLinearEquiv.refl ℝ _) e.isFrame hyT.1).self_apply_inverse v,
        Manifold.frameCoordinateFrame_apply, map_sum]
    rw [hL, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_smul, norm_smul, mul_right_comm]
    refine mul_le_mul ((norm_le_pi_norm _ j).trans ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right ((hD y (ball_subset_closedBall hy)).trans (le_abs_self D))
        (norm_nonneg v)))) ?_ (norm_nonneg _) (by positivity)
    refine le_of_eq_of_le (congrArg norm ?_) ((hgK j _ hyT.2).trans (le_abs_self K))
    exact Manifold.fderiv_comp_extChartAt_symm_chartVectorField (e.toFun j) x hyT.1
      (((hg _ hyT.2).contMDiffAt (hU.mem_nhds hyT.2)).mdifferentiableAt (by simp))
  have hz2 : χ z ∈ ball y₀ r := ball_subset_ball (min_le_left _ _) hz.2
  have h := (convex_ball y₀ r).norm_image_sub_le_of_norm_fderiv_le hfd hbound
    (mem_ball_self hr) hz2
  have hfx : f y₀ = g x := congrArg g (χ.left_inv (mem_extChartAt_source x))
  have hfz : f (χ z) = g z := congrArg g (χ.left_inv (by rw [extChartAt_source]; exact hz.1))
  rw [hfx, hfz] at h
  rw [dist_comm, dist_eq_norm]
  refine h.trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 (ball_subset_ball (min_le_right _ _) hz.2)).le
      (by positivity)) ?_)
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Bounded gauges along a subsequence.**  A sequence of connections with bounded curvature has
a subsequence with gauges in which its components are bounded by one constant. -/
theorem exists_subseq_boundedGauge [T2Space M] [CompactSpace M] {A : ℕ → Form M}
    (hA : ∀ n, IsConnection (A n)) {C : ℝ} (hC : ∀ n a x, ‖starCurvature e (A n) a x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → M → ℍ[ℝ], (∀ n, g n ∈ gaugeGroup M) ∧ ∃ K : ℝ,
      ∀ n a x, ‖gaugeTransform e (g n) (A (φ n)) a x‖ ≤ K := by
  classical
  choose U hUo hUp K hK using fun p : M => exists_radialGauge_le e p C
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U fun p => (hUo p).mem_nhds (hUp p)
  have hcov : (univ : Set M) ⊆ ⋃ i : t, U i := fun x _ => by
    have hx : x ∈ (⊤ : Set M) := trivial
    rw [← ht] at hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 3) isClosed_univ
    (fun i : t => U i) (fun i => hUo i) hcov
  choose u hus hun huK using fun n (i : t) => hK i (A n) (hA n) fun a x => hC n a x
  have hu' : ∀ n (i : t), ∀ x ∈ U (i : M), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u n i) x := fun n i x hx =>
    (hus n i).contMDiffAt ((hUo i).mem_nhds hx)
  have hD : ∀ n (i : t) a, ∀ x ∈ U (i : M), ‖A n a x * u n i x + e.deriv a (u n i) x‖ ≤ |K i| :=
    fun n i a x hx => by
      rw [← norm_gaugeTransform_eq _ (hun n i x hx)]
      exact (huK n i a x hx).trans (le_abs_self _)
  -- the changes between the gauges
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  set T : t → t → Set M := fun i j => tsupport (f i) ∩ tsupport (f j)
  have hTc : ∀ i j, IsClosed (T i j) := fun i j => (isClosed_tsupport _).inter (isClosed_tsupport _)
  have : ∀ q : t × t, CompactSpace (T q.1 q.2) := fun q =>
    isCompact_iff_compactSpace.1 (hTc q.1 q.2).isCompact
  set X := Σ q : t × t, T q.1 q.2
  have hcont : ∀ n, Continuous fun p : X => star (u n p.1.1 p.2) * u n p.1.2 p.2 := fun n =>
    continuous_sigma fun q => continuous_iff_continuousAt.2 fun z =>
      (((hu' n q.1 z.1 (hf q.1 z.2.1)).continuousAt.star.mul
        (hu' n q.2 z.1 (hf q.2 z.2.2)).continuousAt)).comp continuous_subtype_val.continuousAt
  set F : ℕ → X →ᵇ ℍ[ℝ] := fun n => .mkOfCompact ⟨_, hcont n⟩
  have hF1 : ∀ n p, F n p ∈ closedBall (0 : ℍ[ℝ]) 1 := fun n p => by
    rw [mem_closedBall_zero_iff]
    show ‖star (u n p.1.1 p.2) * u n p.1.2 p.2‖ ≤ 1
    rw [norm_mul, norm_star, hun n _ _ (hf _ p.2.2.1), hun n _ _ (hf _ p.2.2.2), one_mul]
  have hequi : Equicontinuous ((↑) : range F → X → ℍ[ℝ]) := by
    rintro ⟨q, z, hz⟩
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨W, hW, hWg⟩ := exists_nhds_dist_lt (e := e) ((hUo q.1).inter (hUo q.2))
      ⟨hf q.1 hz.1, hf q.2 hz.2⟩ (|K q.1| + |K q.2|) hε
    rw [Sigma.nhds_mk, eventually_map]
    filter_upwards [continuous_subtype_val.tendsto ⟨z, hz⟩ hW] with w hw
    rintro ⟨_, n, rfl⟩
    refine hWg (fun y => star (u n q.1 y) * u n q.2 y) ?_ ?_ w hw
    · intro y hy
      have h1 := (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.contDiffAt.comp_contMDiffAt
        (hu' n q.1 y hy.1)
      exact (contDiff_mul.contDiffAt.comp_contMDiffAt
        (h1.prodMk_space (hu' n q.2 y hy.2))).contMDiffWithinAt
    · intro a y hy
      set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).toContinuousLinearMap
      have h1 := (hu' n q.1 y hy.1).mdifferentiableAt (n := ∞) (by simp)
      have hder : e.deriv a (fun y => star (u n q.1 y) * u n q.2 y) y =
          star (e.deriv a (u n q.1) y) * u n q.2 y + star (u n q.1 y) * e.deriv a (u n q.2) y := by
        refine (Manifold.frameDeriv_fun_bilin e.toFun a (ContinuousLinearMap.mul ℝ ℍ[ℝ])
          (F := fun y => S (u n q.1 y)) (S.differentiableAt.mdifferentiableAt.comp y h1)
          ((hu' n q.2 y hy.2).mdifferentiableAt (by simp))).trans ?_
        rw [Manifold.frameDeriv_clm_apply e.toFun a S h1]
        rfl
      have hsA := Quaternion.star_eq_neg.2 ((hA n a).2 y)
      rw [hder, show star (e.deriv a (u n q.1) y) * u n q.2 y +
          star (u n q.1 y) * e.deriv a (u n q.2) y =
        star (A n a y * u n q.1 y + e.deriv a (u n q.1) y) * u n q.2 y +
          star (u n q.1 y) * (A n a y * u n q.2 y + e.deriv a (u n q.2) y) by
        rw [star_add, star_mul, hsA]; noncomm_ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star, norm_star, hun n _ y hy.1, hun n _ y hy.2, mul_one,
        one_mul]
      exact add_le_add (hD n q.1 a y hy.1) (hD n q.2 a y hy.2)
  obtain ⟨F₀, -, φ, hφ, hlim⟩ := (BoundedContinuousFunction.arzela_ascoli _
    (isCompact_closedBall (0 : ℍ[ℝ]) 1) (range F)
    (by rintro _ p ⟨n, rfl⟩; exact hF1 n p) hequi).tendsto_subseq
      fun n => subset_closure (mem_range_self n)
  obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (1 / 2) (by norm_num)
  set N := φ n₀
  set ψ : ℕ → ℕ := fun n => φ (n + n₀)
  -- the mean of the gauges against those of the connection at `N`
  set w : ℕ → t → M → ℍ[ℝ] := fun n i z => u (ψ n) i z * star (u N i z)
  set Q : ℕ → M → ℍ[ℝ] := fun n z => ∑ i, f i z • w n i z
  have hw : ∀ n i, ∀ x ∈ tsupport (f i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w n i) x :=
    fun n i x hx => contMDiffAt_mul_star (hu' _ i x (hf i hx)) (hu' N i x (hf i hx))
  have hfw : ∀ n i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => f i z • w n i z := fun n i =>
    f.contMDiff_smul (hw n i)
  have hQ : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (Q n) := fun n =>
    contMDiff_finsetSum fun i _ => hfw n i
  have hsum : ∀ x, ∑ i, f i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (mem_univ x)
  have hQn : ∀ n x, 1 / 2 ≤ ‖Q n x‖ := by
    intro n x
    obtain ⟨i, hi⟩ := f.exists_pos_of_mem (mem_univ x)
    have hix : x ∈ tsupport (f i) := subset_tsupport _ hi.ne'
    have hiu := fun m => hun m i x (hf i hix)
    have hterm : ∀ j, ‖f j x • (star (u (ψ n) i x) * w n j x * u N i x - 1)‖ ≤
        f j x * (1 / 2) := by
      intro j
      rcases eq_or_ne (f j x) 0 with h0 | h0
      · simp [h0]
      have hjx : x ∈ tsupport (f j) := subset_tsupport _ h0
      have hju := fun m => hun m j x (hf j hjx)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (f.nonneg j x)]
      refine mul_le_mul_of_nonneg_left ?_ (f.nonneg j x)
      have hp := (BoundedContinuousFunction.dist_coe_le_dist (⟨(i, j), x, hix, hjx⟩ : X)).trans
        (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).le
      rw [dist_eq_norm] at hp
      change ‖star (u (ψ n) i x) * u (ψ n) j x - star (u N i x) * u N j x‖ ≤ 1 / 2 at hp
      have hone : ∀ q : ℍ[ℝ], ‖q‖ = 1 → q * star q = 1 ∧ star q * q = 1 := fun q hq => by
        rw [Quaternion.self_mul_star, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
          hq, one_mul]
        simp
      have hinv : star (u N i x) * u N j x * (star (u N j x) * u N i x) = 1 := by
        rw [mul_assoc, ← mul_assoc (u N j x), (hone _ (hju N)).1, one_mul, (hone _ (hiu N)).2]
      rw [show star (u (ψ n) i x) * w n j x * u N i x - 1 =
        (star (u (ψ n) i x) * u (ψ n) j x - star (u N i x) * u N j x) *
          (star (u N j x) * u N i x) by simp only [w, sub_mul, hinv, mul_assoc],
        norm_mul, norm_mul, norm_star, hju, hiu, one_mul, mul_one]
      exact hp
    have hh : star (u (ψ n) i x) * Q n x * u N i x - 1 =
        ∑ j, f j x • (star (u (ψ n) i x) * w n j x * u N i x - 1) := by
      simp only [Q, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul,
        Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    have h1 : ‖star (u (ψ n) i x) * Q n x * u N i x - 1‖ ≤ 1 / 2 := by
      rw [hh]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans_eq ?_)
      rw [← Finset.sum_mul, hsum, one_mul]
    have h2 : ‖star (u (ψ n) i x) * Q n x * u N i x‖ = ‖Q n x‖ := by
      rw [norm_mul, norm_mul, norm_star, hiu, hiu, one_mul, mul_one]
    have h3 := norm_sub_norm_le (1 : ℍ[ℝ]) (star (u (ψ n) i x) * Q n x * u N i x)
    rw [norm_one, h2, norm_sub_rev] at h3
    linarith
  -- the twisted derivative of the mean
  choose Bf hBf using fun i : t => isCompact_univ.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun a _ =>
      ((Manifold.contMDiff_frameDeriv (Manifold.contMDiff_totalSpace_of_isLocalFrameOn e.isFrame a)
        (f i).contMDiff).continuous.abs)).continuousOn
  obtain ⟨BN, hBN⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun a _ => (hA N a).1.continuous.norm).continuousOn
  set B := ∑ i : t, (|Bf i| + (|K i| + (|K i| + |BN|)))
  have hB : ∀ n a x, ‖A (ψ n) a x * Q n x + e.deriv a (Q n) x‖ ≤ B := by
    intro n a x
    have hd : e.deriv a (Q n) x = ∑ i, Manifold.frameDeriv e.toFun a (fun z => f i z • w n i z) x :=
      Manifold.frameDeriv_finsetSum e.toFun a Finset.univ fun i _ =>
        ((hfw n i) x).mdifferentiableAt (by simp)
    rw [hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hx : x ∈ tsupport (f i)
    · have hxU := hf i hx
      have hun' := hu' (ψ n) i x hxU
      have huN := hu' N i x hxU
      have hb := Manifold.frameDeriv_fun_bilin e.toFun a
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        ((f i).contMDiff.mdifferentiableAt (by simp) (x := x))
        ((hw n i x hx).mdifferentiableAt (by simp))
      simp only [ContinuousLinearMap.lsmul_apply] at hb
      have hwd : e.deriv a (w n i) x = e.deriv a (u (ψ n) i) x * star (u N i x) +
          u (ψ n) i x * star (e.deriv a (u N i) x) :=
        deriv_mul_star a (hun'.mdifferentiableAt (by simp)) (huN.mdifferentiableAt (by simp))
      rw [hb, show A (ψ n) a x * (f i x • w n i x) +
          (Manifold.frameDeriv e.toFun a (f i) x • w n i x +
            f i x • Manifold.frameDeriv e.toFun a (w n i) x) =
        Manifold.frameDeriv e.toFun a (f i) x • w n i x + f i x •
          ((A (ψ n) a x * u (ψ n) i x + e.deriv a (u (ψ n) i) x) * star (u N i x) +
            u (ψ n) i x * star (e.deriv a (u N i) x)) by
        rw [show Manifold.frameDeriv e.toFun a (w n i) x = e.deriv a (w n i) x from rfl, hwd]
        simp only [w, smul_add, add_mul, mul_smul_comm, mul_assoc]
        abel]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_mul, norm_star, hun _ i x hxU, hun _ i x hxU, one_mul, mul_one,
          Real.norm_eq_abs]
        exact ((Finset.single_le_sum (f := fun a => |Manifold.frameDeriv e.toFun a (f i) x|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
            (le_abs_self _)).trans ((hBf i x (mem_univ x)).trans (le_abs_self _))
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (f.nonneg i x)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (f.le_one i x)).trans ?_
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_star, norm_star, hun _ i x hxU, hun _ i x hxU, mul_one,
          one_mul]
        refine add_le_add (hD _ i a x hxU) ?_
        rw [show e.deriv a (u N i) x =
          (A N a x * u N i x + e.deriv a (u N i) x) - A N a x * u N i x by abel]
        refine (norm_sub_le _ _).trans (add_le_add (hD N i a x hxU) ?_)
        rw [norm_mul, hun _ i x hxU, mul_one]
        exact ((Finset.single_le_sum (f := fun a => ‖A N a x‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans
            (le_abs_self _)).trans ((hBN x (mem_univ x)).trans (le_abs_self _))
    · have h0 : (fun z => f i z • w n i z) =ᶠ[𝓝 x] fun _ => (0 : ℍ[ℝ]) :=
        ((notMem_tsupport_iff_eventuallyEq.1 hx)).mono fun z hz => by simp [hz]
      have hd0 : Manifold.frameDeriv e.toFun a (fun z => f i z • w n i z) x = 0 :=
        (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℍ[ℝ] => L (e.toFun a x)) h0.mfderiv_eq).trans
          (Manifold.frameDeriv_fun_const e.toFun a (0 : ℍ[ℝ]) x)
      rw [hd0, image_eq_zero_of_notMem_tsupport hx, zero_smul, mul_zero, add_zero, norm_zero]
      positivity
  choose g hg hgB using fun n => exists_gauge_le_of_half_le_norm (e := e) (hA (ψ n)) (hQ n)
    (hQn n) (hB n)
  exact ⟨ψ, hφ.comp fun _ _ h => Nat.add_lt_add_right h n₀, g, hg, 4 * B, hgB⟩

end FarTopology.InstantonClosed

end
