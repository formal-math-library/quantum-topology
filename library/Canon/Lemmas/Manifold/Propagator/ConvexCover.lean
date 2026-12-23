/-
Finite covers of a compact manifold whose intersections contract to each of their points.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Covers with contractible intersections

A compact manifold embedded in a Euclidean space meets the small balls of that space in sets
that are convex in charts.  The balls of one small radius give finitely many open sets covering
the manifold such that every nonempty finite intersection of them contracts smoothly, inside
itself, to any of its points.

## Main definitions and results

* `exists_convex_ball_preimage`: small balls pull back to convex sets under an immersion.
* `Manifold.ContractsToPoints I O`: `O` contracts smoothly inside itself to each of its points.
* `Manifold.exists_contractsToPoints_cover`: the covers.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

/-- Under an immersion of a finite-dimensional space into an inner product space the balls of
small radius pull back, near a point, to convex sets. -/
theorem exists_convex_ball_preimage {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : E → W} {z₀ : E}
    (hF : ContDiffAt ℝ ∞ F z₀) (hinj : Function.Injective (fderiv ℝ F z₀)) :
    ∃ ρ > 0, ∃ ε₀ > 0, ∀ (p : W) (ε : ℝ), ε ≤ ε₀ →
      Convex ℝ {z ∈ ball z₀ ρ | ‖F z - p‖ < ε} := by
  set D := fderiv ℝ F z₀
  obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith D.toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  obtain ⟨s, hs, happ⟩ := (hF.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
    (c := (2 * K)⁻¹) (Or.inr (by positivity))
  obtain ⟨L, v, hv, hL⟩ :=
    (hF.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hs hv) ((hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually
      (by exact_mod_cast ENat.one_ne_top)))
  set c : ℝ := (2 * K)⁻¹ with hcdef
  have hc : 0 < c := by positivity
  refine ⟨ρ, hρ, c ^ 2 / (2 * L + 2), by positivity, fun p ε hε => ?_⟩
  rintro z ⟨hz, hzp⟩ w ⟨hw, hwp⟩ a b ha hb hab
  have hm : a • z + b • w ∈ ball z₀ ρ := convex_ball z₀ ρ hz hw ha hb hab
  refine ⟨hm, ?_⟩
  set m := a • z + b • w with hmdef
  -- the lower bound on differences
  have hlow : c * ‖z - w‖ ≤ ‖F z - F w‖ := by
    have h1 : ‖F z - F w - D (z - w)‖ ≤ (((2 * K)⁻¹ : NNReal) : ℝ) * ‖z - w‖ :=
      happ z (hball hz).1.1 w (hball hw).1.1
    have h2 : ‖z - w‖ ≤ K * ‖D (z - w)‖ := by
      simpa [dist_eq_norm] using hanti.le_mul_dist (z - w) 0
    have h4 : (K : ℝ) * c = 1 / 2 := by
      rw [hcdef]
      field_simp
    push_cast at h1
    have h5 : ‖D (z - w)‖ ≤ ‖F z - F w‖ + ‖F z - F w - D (z - w)‖ := by
      have := norm_sub_le (F z - F w) (F z - F w - D (z - w))
      rwa [sub_sub_cancel] at this
    have h6 : 2 * (c * ‖z - w‖) ≤ ‖D (z - w)‖ := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, norm_nonneg (D (z - w))]
    linarith
  -- the Taylor remainder
  have hrem : ∀ y ∈ ball z₀ ρ, ‖F y - F m - fderiv ℝ F m (y - m)‖ ≤ L * ‖y - m‖ * ‖y - m‖ := by
    intro y hy
    have hseg : segment ℝ m y ⊆ ball z₀ ρ := (convex_ball z₀ ρ).segment_subset hm hy
    refine (convex_segment m y).norm_image_sub_le_of_norm_fderiv_le'
      (fun x hx => ContDiffAt.differentiableAt (n := 1) (hball (hseg hx)).2 one_ne_zero)
      (fun x hx => ?_)
      (left_mem_segment ℝ m y) (right_mem_segment ℝ m y)
    refine (hL.norm_sub_le (hball (hseg hx)).1.2 (hball hm).1.2).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) L.2
  set u : ℝ := a * b * ‖z - w‖ ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  set n : ℝ := ‖a • (F z - p) + b • (F w - p)‖ with hn
  have hb' : b = 1 - a := by linarith
  have hn2 : n ^ 2 < ε ^ 2 - c ^ 2 * u := by
    have hid : n ^ 2 = a * ‖F z - p‖ ^ 2 + b * ‖F w - p‖ ^ 2 - a * b * ‖F z - F w‖ ^ 2 := by
      obtain ⟨A, hA⟩ : ∃ A, A = F z - p := ⟨_, rfl⟩
      obtain ⟨A', hA'⟩ : ∃ A', A' = F w - p := ⟨_, rfl⟩
      rw [hn, show F z - F w = (F z - p) - (F w - p) by abel, ← hA, ← hA', norm_add_sq_real,
        norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, hb']
      ring
    have hlt : a * ‖F z - p‖ ^ 2 + b * ‖F w - p‖ ^ 2 < ε ^ 2 := by
      have hz2 := pow_lt_pow_left₀ hzp (norm_nonneg _) two_ne_zero
      have hw2 := pow_lt_pow_left₀ hwp (norm_nonneg _) two_ne_zero
      rcases ha.eq_or_lt with rfl | ha'
      · simpa [show b = 1 by linarith] using hw2
      · nlinarith
    have hsq : c ^ 2 * u ≤ a * b * ‖F z - F w‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlow 2
      calc c ^ 2 * u = a * b * (c * ‖z - w‖) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hnL : ‖F m - p‖ ≤ n + L * u := by
    have hR : F m - p = (a • (F z - p) + b • (F w - p)) -
        (a • (F z - F m - fderiv ℝ F m (z - m)) + b • (F w - F m - fderiv ℝ F m (w - m))) := by
      have hlin : a • fderiv ℝ F m (z - m) + b • fderiv ℝ F m (w - m) = 0 := by
        rw [← map_smul, ← map_smul, ← map_add, hmdef, hb']
        rw [show a • (z - (a • z + (1 - a) • w)) + (1 - a) • (w - (a • z + (1 - a) • w)) =
          (0 : E) by module, map_zero]
      rw [eq_neg_of_add_eq_zero_left hlin |> fun h => smul_sub a (F z - F m) _ |>.trans
        (by rw [h]), smul_sub b (F w - F m), hb']
      module
    have hzm : ‖z - m‖ = b * ‖z - w‖ := by
      rw [hmdef, show z - (a • z + b • w) = b • (z - w) by rw [hb']; module, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hb]
    have hwm : ‖w - m‖ = a * ‖z - w‖ := by
      rw [hmdef, show w - (a • z + b • w) = a • (w - z) by rw [hb']; module, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ha, norm_sub_rev]
    rw [hR]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hrem z hz) ha)
      (mul_le_mul_of_nonneg_left (hrem w hw) hb)).trans (le_of_eq ?_)
    rw [hzm, hwm, hu, hb']
    ring
  have hε0 : 0 < ε := (norm_nonneg _).trans_lt hzp
  rw [le_div_iff₀ (by positivity)] at hε
  refine hnL.trans_lt ?_
  by_contra! hge
  rcases le_or_gt ε ((L : ℝ) * u) with h | h
  · nlinarith [sq_nonneg n, mul_le_mul_of_nonneg_right hε hu0, mul_le_mul_of_nonneg_left h hε0.le,
      mul_nonneg hε0.le hu0]
  · have h2 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ ε - L * u) (by linarith : ε - L * u ≤ n) 2
    nlinarith [mul_le_mul_of_nonneg_right hε hu0, sq_nonneg ((L : ℝ) * u), mul_nonneg hε0.le hu0]

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The set `O` contracts smoothly inside itself to each of its points: for every `q ∈ O` a map
`G` keeps `O` inside itself at all times, is smooth there, is the identity at time `1` and
constant at time `0`, with value `q`. -/
def ContractsToPoints (O : Set M) : Prop :=
  ∀ q ∈ O, ∃ G : M × ℝ → M,
    (∀ x ∈ O, ∀ t : ℝ, G (x, t) ∈ O ∧ ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ G (x, t)) ∧
    (∀ x ∈ O, G (x, 1) = x) ∧ ∀ x ∈ O, G (x, 0) = q

variable {I}

/-- A set that contracts to its points is preconnected. -/
theorem ContractsToPoints.isPreconnected {O : Set M} (hO : ContractsToPoints I O) :
    IsPreconnected O := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact isPreconnected_empty
  obtain ⟨G, hG, h1, h0⟩ := hO q hq
  refine isPreconnected_of_forall q fun x hx => ?_
  have hc : ContinuousOn (fun t : ℝ => G (x, t)) (Icc 0 1) := fun t _ =>
    ((hG x hx t).2.continuousAt.comp (Continuous.prodMk_right x).continuousAt).continuousWithinAt
  refine ⟨(fun t : ℝ => G (x, t)) '' Icc 0 1, ?_, ⟨0, left_mem_Icc.2 zero_le_one, h0 x hx⟩,
    ⟨1, right_mem_Icc.2 zero_le_one, h1 x hx⟩, isPreconnected_Icc.image _ hc⟩
  rintro _ ⟨t, -, rfl⟩
  exact (hG x hx t).1

variable [IsManifold I ∞ M] [I.Boundaryless]

/-- A subset of a chart with convex image contracts to its points. -/
theorem contractsToPoints_of_convex {a : M} {O : Set M} (hO : O ⊆ (extChartAt I a).source)
    (hc : Convex ℝ (extChartAt I a '' O)) : ContractsToPoints I O := by
  intro q hq
  set φ := extChartAt I a
  let c : M × ℝ → E := fun p => φ q + Real.smoothTransition p.2 • (φ p.1 - φ q)
  have hkey : ∀ x ∈ O, ∀ t : ℝ, c (x, t) ∈ φ '' O := fun x hx t =>
    hc.add_smul_sub_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hx)
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨fun p => φ.symm (c p), fun x hx t => ⟨?_, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, hye⟩ := hkey x hx t
    show φ.symm (c (x, t)) ∈ O
    rw [← hye, φ.left_inv (hO hy)]
    exact hy
  · have htgt : c (x, t) ∈ φ.target := by
      obtain ⟨y, hy, hye⟩ := hkey x hx t
      rw [← hye]
      exact φ.map_source (hO hy)
    have hφ : ContMDiffAt I 𝓘(ℝ, E) ∞ φ x :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hO hx)
    have hcs : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ c (x, t) := by
      have h1 : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ => Real.smoothTransition p.2)
          (x, t) :=
        (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contMDiff.contMDiffAt.comp _
          contMDiffAt_snd
      exact contMDiffAt_const.add (h1.smul ((hφ.comp _ contMDiffAt_fst).sub contMDiffAt_const))
    exact ((contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds htgt)).comp _ hcs
  · show φ.symm (c (x, 1)) = x
    simp only [c, Real.smoothTransition.one, one_smul, add_sub_cancel]
    exact φ.left_inv (hO hx)
  · show φ.symm (c (x, 0)) = q
    simp only [c, Real.smoothTransition.zero, zero_smul, add_zero]
    exact φ.left_inv (hO hq)

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

variable (I M) in
/-- A compact manifold without boundary has a finite open cover all whose finite intersections
of at least one member contract to their points. -/
theorem exists_contractsToPoints_cover :
    ∃ (N : ℕ) (U : Fin N → Set M), (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      ∀ s : Finset (Fin N), s.Nonempty → ContractsToPoints I (⋂ i ∈ s, U i) := by
  obtain ⟨n, ι, hι, hιc, hιd⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  -- around every point small balls are convex in the chart
  have hloc : ∀ a : M, ∃ B : Set M, ∃ δ > 0, B ⊆ (extChartAt I a).source ∧
      ι ⁻¹' ball (ι a) (3 * δ) ⊆ B ∧ ∀ (t : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ), ε ≤ δ →
        Convex ℝ (extChartAt I a '' {x ∈ B | ∀ p ∈ t, ‖ι x - p‖ < ε}) := by
    intro a
    set φ := extChartAt I a
    have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ a) :=
      (contMDiffOn_extChartAt_symm a).contMDiffAt
        ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a))
    have hcomp := (hι (φ.symm (φ a))).comp (φ a) hsymm
    have hinj : Function.Injective (fderiv ℝ (ι ∘ φ.symm) (φ a)) := by
      have h : fderiv ℝ (ι ∘ φ.symm) (φ a) =
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι (φ.symm (φ a))).comp
            (mfderiv 𝓘(ℝ, E) I φ.symm (φ a)) := by
        rw [← mfderiv_eq_fderiv]
        exact mfderiv_comp (φ a) ((hι _).mdifferentiableAt (by simp))
          (hsymm.mdifferentiableAt (by simp))
      rw [h]
      refine (hιd _).comp ?_
      have := (isInvertible_mfderivWithin_extChartAt_symm
        (mem_extChartAt_target (I := I) a)).injective
      rwa [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at this
    obtain ⟨ρ, hρ, ε₀, hε₀, hconv⟩ :=
      exists_convex_ball_preimage (contMDiffAt_iff_contDiffAt.1 hcomp) hinj
    obtain ⟨ρ', hρ', hρ't⟩ := Metric.mem_nhds_iff.1
      ((isOpen_extChartAt_target (I := I) a).mem_nhds (mem_extChartAt_target a))
    set ρ'' := min ρ ρ'
    set B := φ.source ∩ φ ⁻¹' ball (φ a) ρ'' with hB
    have hBn : B ∈ 𝓝 a := inter_mem (extChartAt_source_mem_nhds a)
      ((continuousAt_extChartAt a).preimage_mem_nhds (ball_mem_nhds _ (lt_min hρ hρ')))
    obtain ⟨δ, hδ, hδB⟩ : ∃ δ > 0, ι ⁻¹' ball (ι a) δ ⊆ B := by
      rw [hιc.isEmbedding.isInducing.nhds_eq_comap,
        (nhds_basis_ball.comap ι).mem_iff] at hBn
      exact hBn
    refine ⟨B, min (δ / 3) ε₀, lt_min (by linarith) hε₀, inter_subset_left, ?_, ?_⟩
    · refine (preimage_mono (ball_subset_ball ?_)).trans hδB
      linarith [min_le_left (δ / 3) ε₀]
    · intro t ε hε
      have him : φ '' {x ∈ B | ∀ p ∈ t, ‖ι x - p‖ < ε} = ball (φ a) ρ'' ∩
          ⋂ p ∈ t, {z ∈ ball (φ a) ρ | ‖(ι ∘ φ.symm) z - p‖ < ε} := by
        ext z
        simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_iInter, hB, mem_preimage,
          Function.comp_apply]
        constructor
        · rintro ⟨x, ⟨⟨hx, hxb⟩, hxt⟩, rfl⟩
          exact ⟨hxb, fun p hp => ⟨ball_subset_ball (min_le_left _ _) hxb,
            by rw [φ.left_inv hx]; exact hxt p hp⟩⟩
        · rintro ⟨hz, hzt⟩
          have hzT := hρ't (ball_subset_ball (min_le_right _ _) hz)
          exact ⟨φ.symm z, ⟨⟨φ.map_target hzT, by rwa [φ.right_inv hzT]⟩,
            fun p hp => (hzt p hp).2⟩, φ.right_inv hzT⟩
      rw [him]
      exact (convex_ball _ _).inter
        (convex_iInter₂ fun p _ => hconv p ε (hε.trans (min_le_right _ _)))
  choose B δ hδ hBs hBδ hBc using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a => ι ⁻¹' ball (ι a) (δ a))
    (fun a => isOpen_ball.preimage hι.continuous)
    fun a _ => mem_iUnion.2 ⟨a, mem_ball_self (hδ a)⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun _ => ∅, fun _ => isOpen_empty, fun x => isEmptyElim x,
      fun s hs => hs.choose.elim0⟩
  have htne : t.Nonempty := by
    obtain ⟨x⟩ := hM
    obtain ⟨a, ha, -⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact ⟨a, ha⟩
  set ε := t.inf' htne δ with hεdef
  have hε : 0 < ε := (Finset.lt_inf'_iff _).2 fun a _ => hδ a
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subcover (fun p => ι ⁻¹' ball (ι p) ε)
    (fun p => isOpen_ball.preimage hι.continuous)
    fun p _ => mem_iUnion.2 ⟨p, mem_ball_self hε⟩
  let c := u.equivFin.symm
  refine ⟨u.card, fun i => ι ⁻¹' ball (ι (c i : M)) ε, fun i => isOpen_ball.preimage hι.continuous,
    fun x => ?_, fun s hs => ?_⟩
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hu (mem_univ x))
    exact ⟨c.symm ⟨p, hp⟩, by simpa using hxp⟩
  · rcases (⋂ i ∈ s, ι ⁻¹' ball (ι (c i : M)) ε).eq_empty_or_nonempty with h | ⟨q, hq⟩
    · rw [h]
      exact fun q hq => hq.elim
    obtain ⟨a, ha, hqa⟩ := mem_iUnion₂.1 (ht (mem_univ q))
    have hεa : ε ≤ δ a := Finset.inf'_le _ ha
    have hset : (⋂ i ∈ s, ι ⁻¹' ball (ι (c i : M)) ε) =
        {x ∈ B a | ∀ p ∈ (fun i => ι (c i : M)) '' s, ‖ι x - p‖ < ε} := by
      ext x
      simp only [mem_iInter, mem_preimage, mem_ball, dist_eq_norm, mem_ofPred_eq,
        forall_mem_image, Finset.mem_coe]
      refine ⟨fun hx => ⟨hBδ a ?_, fun i hi => hx i hi⟩, fun h i hi => h.2 hi⟩
      obtain ⟨i, hi⟩ := hs
      have h1 : dist (ι x) (ι (c i : M)) < ε := by rw [dist_eq_norm]; exact hx i hi
      have h2 : dist (ι q) (ι (c i : M)) < ε := mem_iInter₂.1 hq i hi
      have h3 : dist (ι q) (ι a) < δ a := hqa
      show dist (ι x) (ι a) < 3 * δ a
      linarith [dist_triangle (ι x) (ι q) (ι a), dist_triangle_right (ι x) (ι q) (ι (c i : M))]
    rw [hset]
    exact contractsToPoints_of_convex (fun x hx => hBs a hx.1)
      (hBc a _ ε hεa)

end Manifold
