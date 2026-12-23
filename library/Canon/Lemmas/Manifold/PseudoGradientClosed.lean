/-
Pseudo-gradients on closed manifolds.
-/
import Canon.Export.Manifold.PseudoGradient
import Canon.Lemmas.Bordism.MorseSurfaceBottom
import Canon.Lemmas.Bordism.MorseValues
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Riemannian.MaximumPrinciple
import Canon.Lemmas.Topology.FlowLimit

/-!
# Pseudo-gradients on closed manifolds

A pseudo-gradient on a closed manifold has finitely many zeros, and each of its orbits joins two of
them.  If there is just one zero of index zero, the manifold is connected.  The critical values can
be moved by adding a function that is constant near the zeros and does not decrease along the
field.

## Main results

* `Export.Manifold.IsMorseFunction.connectedSpace`: one minimum makes a compact manifold connected.
* `Export.Manifold.IsPseudoGradient.exists_tendsto`: the ends of the orbits.
* `Export.Manifold.IsPseudoGradient.add`: moving the critical values.
-/

open Filter Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The index vanishes at a local minimum. -/
theorem morseIndexB_eq_zero_of_isLocalMin {f : M → ℝ} {p : M}
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f p) (h : IsLocalMin f p) : morseIndexB (𝓡 n) f p = 0 := by
  have hp : (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p) = p := extChartAt_to_inv p
  have hg : ContDiffAt ℝ 2 (f ∘ (extChartAt (𝓡 n) p).symm) (extChartAt (𝓡 n) p p) := by
    have h1 := (contMDiffAt_iff.1 hf).2
    rwa [show range (𝓡 n) = univ from range_id, contDiffWithinAt_univ] at h1
  have hmin : IsLocalMin (f ∘ (extChartAt (𝓡 n) p).symm) (extChartAt (𝓡 n) p p) := by
    refine IsLocalMin.comp_continuous ?_ (continuousAt_extChartAt_symm p)
    rwa [hp]
  refine morseIndex_eq_zero_of_nonneg fun u => ?_
  have h2 := hmin.fderiv_fderiv_nonneg hg u
  rw [chartHessianB, show range (𝓡 n) = univ from range_id, fderivWithin_univ]
  simpa only [fderivWithin_univ] using h2

variable [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 n) x}

/-- The zeros of a pseudo-gradient are the critical points. -/
private theorem IsPseudoGradient.zero_iff (h : IsPseudoGradient n f X) (p : M) :
    X p = 0 ↔ IsCriticalPoint (𝓡 n) f p := by
  refine ⟨fun hp => ?_, h.eq_zero p⟩
  by_contra hc
  have h' := h.pos p hc
  rw [hp, map_zero] at h'
  exact lt_irrefl (0 : ℝ) h'

/-- A Morse function on a compact manifold with just one critical point of index zero is one on a
connected manifold. -/
theorem IsMorseFunction.connectedSpace [CompactSpace M] (hf : IsMorseFunction n f)
    (h : ∃! p, IsCriticalPoint (𝓡 n) f p ∧ morseIndexB (𝓡 n) f p = 0) : ConnectedSpace M := by
  obtain ⟨m, hm, huniq⟩ := h
  have key : ∀ U : Set M, IsClopen U → U.Nonempty → m ∈ U := by
    intro U hU hne
    obtain ⟨p, hpU, hp⟩ := hU.1.isCompact.exists_isMinOn hne hf.contMDiff.continuous.continuousOn
    have hmin : IsLocalMin f p := hp.isLocalMin (hU.2.mem_nhds hpU)
    rw [← huniq p ⟨isCriticalPoint_of_isLocalMin BoundarylessManifold.isInteriorPoint
      (hf.contMDiff.mdifferentiableAt (by simp)) hmin, morseIndexB_eq_zero_of_isLocalMin
      ((hf.contMDiff p).of_le (WithTop.coe_le_coe.2 le_top)) hmin⟩]
    exact hpU
  have : PreconnectedSpace M := by
    refine preconnectedSpace_iff_clopen.2 fun U hU => ?_
    by_contra hne
    rw [not_or] at hne
    exact key Uᶜ hU.compl (nonempty_compl.2 hne.2) (key U hU (nonempty_iff_ne_empty.2 hne.1))
  exact { toPreconnectedSpace := this, toNonempty := ⟨m⟩ }

/-- The zeros of a pseudo-gradient are isolated. -/
theorem IsPseudoGradient.eventually_ne_zero (h : IsPseudoGradient n f X) {p : M} (hp : X p = 0) :
    ∀ᶠ x in 𝓝[≠] p, X x ≠ 0 := by
  obtain ⟨e, he, ε, hpe, hep, hε, hform⟩ := h.normal_form p ((h.zero_iff p).1 hp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hpe), self_mem_nhdsWithin]
    with x hx hxp h0
  refine hxp (e.injOn hx hpe ?_)
  have h1 := (hform x hx).2
  rw [h0, map_zero] at h1
  rw [hep]
  refine PiLp.ext fun i => ?_
  have h2 : 0 = 2 * ε i * e x i := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h1
  have h3 : ε i ≠ 0 := by rcases hε i with h' | h' <;> simp [h']
  simpa [h3] using h2.symm

/-- A pseudo-gradient on a compact manifold has finitely many zeros. -/
theorem IsPseudoGradient.finite_zeros [CompactSpace M] (h : IsPseudoGradient n f X) :
    {p | X p = 0}.Finite := by
  have hZ : {p | X p = 0} = {p | IsCriticalPoint (𝓡 n) f p} := Set.ext h.zero_iff
  by_contra hinf
  obtain ⟨p, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_univ
    (subset_univ _)
  have hcl : IsClosed {p | X p = 0} := hZ ▸ isClosed_setOf_isCriticalPoint
    (h.isMorseFunction.contMDiff.of_le (by simp))
  have hp : X p = 0 := hcl.closure_subset_iff.2 Subset.rfl hacc.clusterPt.mem_closure
  rw [accPt_iff_frequently_nhdsNE] at hacc
  exact hacc ((h.eventually_ne_zero hp).mono fun y hy => hy)

/-- Every orbit of a pseudo-gradient on a closed manifold joins two zeros, and the function
increases from one to the other unless the orbit rests. -/
theorem IsPseudoGradient.exists_tendsto [T2Space M] [CompactSpace M] (h : IsPseudoGradient n f X)
    {φ : ℝ → M → M} (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x, IsMIntegralCurve (fun t => φ t x) X) (x : M) :
    ∃ p q, X p = 0 ∧ X q = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) ∧
      Tendsto (fun t => φ t x) atTop (𝓝 q) ∧ (X x ≠ 0 → f p < f x ∧ f x < f q) := by
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hadd, -, -, huniq⟩ := exists_contMDiff_flow h.contMDiff_field
    isCompact_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx trivial).elim
  have huniq' : ∀ γ : ℝ → M, IsMIntegralCurve γ X → ∀ t, γ t = Θ t (γ 0) := fun γ hγ t =>
    huniq γ (-(|t| + 1)) (|t| + 1) ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (hγ.isMIntegralCurveOn _) t (abs_lt.1 (lt_add_one _))
  have hfix : ∀ p, X p = 0 → ∀ t, Θ t p = p := fun p hp t =>
    (huniq' _ (isMIntegralCurve_const hp) t).symm
  have hder : ∀ y t, HasDerivAt (fun s => f (Θ s y))
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (Θ t y) (X (Θ t y))) t := fun y t => by
    have h1 : HasFDerivAt (fun s => f (Θ s y)) (show ℝ →L[ℝ] ℝ from
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (Θ t y)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Θ t y)))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((h.isMorseFunction.contMDiff.mdifferentiableAt
        (by simp)).hasMFDerivAt.comp t (hΘ y t))
    refine h1.hasDerivAt.congr_deriv ?_
    exact congrArg (fun u => (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (Θ t y) u))
      (one_smul ℝ (X (Θ t y)))
  have hmono : ∀ y, X y ≠ 0 → StrictMono fun t => f (Θ t y) := fun y hy =>
    strictMono_of_deriv_pos fun t => by
      rw [(hder y t).deriv]
      refine h.pos _ fun hc => hy ?_
      have h1 := hfix _ (h.eq_zero _ hc) (-t)
      rw [← hadd, neg_add_cancel, hΘ0] at h1
      rw [h1]
      exact h.eq_zero _ hc
  have hc : Continuous fun q : ℝ × M => Θ q.1 q.2 := hΘs.continuous
  obtain ⟨q, hq, hq'⟩ := exists_tendsto_of_strictMono_flow hc hadd
    h.isMorseFunction.contMDiff.continuous h.finite_zeros hfix hmono x
  obtain ⟨p, hp, hp'⟩ := exists_tendsto_of_strictMono_flow (Θ := fun t => Θ (-t))
    (g := fun y => -f y) (hc.comp (continuous_neg.prodMap continuous_id))
    (fun s t y => by rw [neg_add, hadd]) h.isMorseFunction.contMDiff.continuous.neg h.finite_zeros
    (fun p hp t => hfix p hp _)
    (fun y hy s t hst => neg_lt_neg (hmono y hy (neg_lt_neg hst))) x
  have e : (fun t => φ t x) = fun t => Θ t x := funext fun t => by
    rw [huniq' _ (hφ x) t, h0]
  rw [e]
  have hp2 : Tendsto (fun t => Θ t x) atBot (𝓝 p) := by
    simpa [Function.comp_def] using hp'.comp tendsto_neg_atBot_atTop
  have hfc := h.isMorseFunction.contMDiff.continuous
  refine ⟨p, q, hp, hq, hp2, hq', fun hx => ⟨?_, ?_⟩⟩
  · have h1 := (hmono x hx).monotone.le_of_tendsto ((hfc.tendsto p).comp hp2) (-1)
    have h2 := hmono x hx (show (-1 : ℝ) < 0 by norm_num)
    simp only [hΘ0] at h2
    exact h1.trans_lt h2
  · have h1 := (hmono x hx).monotone.ge_of_tendsto ((hfc.tendsto q).comp hq') 1
    have h2 := hmono x hx (show (0 : ℝ) < 1 by norm_num)
    simp only [hΘ0] at h2
    exact h2.trans_le h1

/-- Adding a function that is constant near the zeros and does not decrease along the field moves
the critical values and changes neither the zeros nor their indices. -/
theorem IsPseudoGradient.add (h : IsPseudoGradient n f X) {g : M → ℝ}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) (hloc : ∀ p, X p = 0 → ∀ᶠ x in 𝓝 p, g x = g p)
    (hmono : ∀ x, (0 : ℝ) ≤ mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g x (X x)) :
    IsPseudoGradient n (fun x => f x + g x) X ∧
      ∀ p, X p = 0 → morseIndexB (𝓡 n) (fun x => f x + g x) p = morseIndexB (𝓡 n) f p := by
  have : IsManifold (𝓡 n) 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hf := h.isMorseFunction.contMDiff
  have hev : ∀ p, X p = 0 → ∀ᶠ x in 𝓝 p, f x + g x = f x + g p := fun p hp =>
    (hloc p hp).mono fun x hx => by rw [hx]
  have hsum : ∀ x, (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun x => f x + g x) x (X x)) =
      (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)) +
        (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g x (X x)) := fun x =>
    DFunLike.congr_fun (mfderiv_add (hf.mdifferentiableAt (x := x) (by simp))
      (hg.mdifferentiableAt (x := x) (by simp))) (X x)
  have hcrit : ∀ p, IsCriticalPoint (𝓡 n) (fun x => f x + g x) p → X p = 0 := fun p hp => by
    by_contra hc
    have h1 := add_pos_of_pos_of_nonneg (h.pos p fun h' => hc (h.eq_zero p h')) (hmono p)
    exact h1.ne' ((hsum p).symm.trans (DFunLike.congr_fun hp.2 (X p)))
  refine ⟨⟨⟨hf.add hg, fun p hp => ?_⟩, h.contMDiff_field, fun x hx => ?_, fun p hp => ?_⟩,
    fun p hp => morseIndex_congr_add_const (hev p hp)⟩
  · exact (isNondegenerateCriticalPoint_congr_add_const BoundarylessManifold.isInteriorPoint
      ((hf p).of_le (WithTop.coe_le_coe.2 le_top)) (hev p (hcrit p hp))).2
        (h.isMorseFunction.nondegenerate p ((h.zero_iff p).1 (hcrit p hp)))
  · exact lt_of_lt_of_eq (add_pos_of_pos_of_nonneg (h.pos x fun h' => hx
      ((isCriticalPoint_congr_add_const (hev x (h.eq_zero x h'))).2 h')) (hmono x)) (hsum x).symm
  · obtain ⟨e, he, ε, hpe, hep, hε, hform⟩ := h.normal_form p ((h.zero_iff p).1 (hcrit p hp))
    obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.1 (hloc p (hcrit p hp))
    refine ⟨e.restr U, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 n)) he hU, ε, ?_, hep, hε,
      fun x hx => ?_⟩
    · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
      exact ⟨hpe, hpU⟩
    · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq] at hx
      refine ⟨?_, (hform x hx.1).2⟩
      rw [(hform x hx.1).1, show g x = g p from hUsub hx.2]
      exact add_right_comm _ _ _

end Export.Manifold
