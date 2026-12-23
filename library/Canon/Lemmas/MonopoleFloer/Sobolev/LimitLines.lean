/-
Limits of smooth paths that nearly solve the flow equation in Coulomb gauge are smooth solutions.
-/
import Canon.Lemmas.MonopoleFloer.Limits.SolutionLines
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Limits of approximate lines on the blow-up

Smooth paths of triples in Coulomb gauge may converge in one order of the scale only.  If the errors
in the flow equation tend to zero in square mean, then the limit is a smooth line.

## Main results

* `MonopoleFloer.hasDerivAt_of_tendsto_prod`: derivatives that converge jointly.
* `MonopoleFloer.IsCoulombFlow.exists_isSmoothLine_of_tendsto`: **limits are smooth lines**.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_timeDeriv contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.InstantonKnot (eq_of_forall_inner_basis)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Calculus

variable {E : Type*} [NormedAddCommGroup E]

/-- Functions that converge jointly in the index and the point converge at each point. -/
theorem tendsto_apply_of_prod {f : ℕ → ℝ → E} {t : ℝ} {x : E}
    (h : Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 x)) :
    Tendsto (fun n => f n t) atTop (𝓝 x) :=
  h.comp (tendsto_id.prodMk tendsto_const_nhds)

variable {I : Set ℝ} (hI : IsOpen I)
include hI

/-- The limit of functions that converge jointly in the index and the point is continuous. -/
theorem continuousOn_of_tendsto_prod {f : ℕ → ℝ → E} {g : ℝ → E}
    (h : ∀ t ∈ I, Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g t))) :
    ContinuousOn g I := fun t ht => by
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have h1 := Metric.tendsto_nhds.1 (h t ht) (ε / 2) (half_pos hε)
  filter_upwards [(eventually_swap_iff.1 h1).curry, hI.mem_nhds ht] with s hs hsI
  exact (le_of_tendsto ((tendsto_apply_of_prod (h s hsI)).dist tendsto_const_nhds)
    (hs.mono fun n hn => hn.le)).trans_lt (half_lt_self hε)

/-- **Derivatives that converge jointly** in the index and the time are those of the limit. -/
theorem hasDerivAt_of_tendsto_prod [NormedSpace ℝ E] {f f' : ℕ → ℝ → E} {g g' : ℝ → E}
    (hf : ∀ n, ∀ t ∈ I, HasDerivAt (f n) (f' n t) t)
    (hg : ∀ t ∈ I, Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (hg' : ∀ t ∈ I, Tendsto (fun p : ℕ × ℝ => f' p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g' t)))
    {t : ℝ} (ht : t ∈ I) : HasDerivAt g (g' t) t := by
  have h1 := hI.mem_nhds ht
  have h2 : ContinuousAt g' t := (continuousOn_of_tendsto_prod hI hg').continuousAt h1
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f := f) (f' := f') (l := atTop) ?_
    ((tendsto_snd.eventually_mem h1).mono fun p hp => hf p.1 p.2 hp)
    (mem_of_superset h1 fun s hs => hg s hs)
  refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 (hg' t ht) (ε / 2) (half_pos hε),
    tendsto_snd.eventually (Metric.tendsto_nhds.1 h2 (ε / 2) (half_pos hε))] with p hp hp'
  exact (dist_triangle_right _ _ (g' t)).trans_lt (by linarith)

end Calculus

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {ι P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {s : ℝ} {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N) {ε : P}
  [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include h hu hu0

/-- **Limits of approximate lines are smooth lines** on the blow-up. -/
theorem IsCoulombFlow.exists_isSmoothLine_of_tendsto {m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {v d : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v n t))
    (h0 : ∀ n t, (extendedSection.symm ⇑(v n t)).2.2 ≠ 0)
    (hd : ∀ n, ∀ t ∈ I, ∀ z, HasDerivAt (fun s => v n s z) (d n t z -
      extendedSection (coulombField e.isFrame u s (q ε) (extendedSection.symm ⇑(v n t))) z) t)
    (hd0 : ∀ t ∈ I, Tendsto (fun p : ℕ × ℝ => ‖d p.1 p.2‖) (atTop ×ˢ 𝓝 t) (𝓝 0))
    {y : ℝ → Completion (FrameFields e.isFrame SpinorPair)}
    (hy : ∀ t ∈ I, Tendsto (fun p : ℕ × ℝ => hT.embed (m + 2) (v p.1 p.2)) (atTop ×ˢ 𝓝 t)
      (𝓝 (y t)))
    (hJ : ∀ t ∈ I, J (y t) ≠ 0) {K : Set ℝ} (hK : IsClosed K) (hKI : K ⊆ I) :
    ∃ w, IsSmoothLine (fun _ => coulombField e.isFrame u s (q ε)) K w ∧
      ∀ t ∈ K, hT.embed (m + 2) (w t) = y t := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  -- the equation of the limit
  have hs (k : ι) (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun t => ⟪b k, y t⟫)
      (⟪b k, -N m ε (y t)⟫ - lam k * ⟪b k, y t⟫) t := by
    choose w hw hN using fun n t => h.exists_value ε (v n t) (h0 n t)
    have h1 (n : ℕ) (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun t => ⟪b k, hT.embed (m + 2) (v n t)⟫)
        (⟪b k, hT.embed (m + 2) (d n t)⟫ + (⟪b k, -N m ε (hT.embed (m + 2) (v n t))⟫ -
          lam k * ⟪b k, hT.embed (m + 2) (v n t)⟫)) t := by
      have h2 := hj.hasDerivAt_embed (hv n) (v := d n t - w n t) (t := t) (fun z =>
        (hd n t ht z).congr_deriv (by rw [FrameFields.coe_sub, Pi.sub_apply, hw])) (m + 2)
      refine ((hasDerivAt_const t (b k)).inner ℝ h2).congr_deriv ?_
      rw [inner_zero_left, add_zero, map_sub, inner_sub_right, hN, inner_neg_right, map_add,
        inner_add_right, h.inner_embed_freeOperator]
      ring
    have h2 (t : ℝ) (ht : t ∈ I) : Tendsto (fun p : ℕ × ℝ => ⟪b k, hT.embed (m + 2) (d p.1 p.2)⟫)
        (atTop ×ˢ 𝓝 t) (𝓝 0) := by
      simp only [SemilinearFlow.inner_embed_basis h.exists_eigenvector]
      rw [← mul_zero ((-lam k - hT.shiftConst) ^ (m + 2))]
      refine Tendsto.const_mul _ (squeeze_zero_norm (fun p => ?_) (hd0 t ht))
      refine (norm_inner_le_norm (b k) _).trans_eq ?_
      rw [b.orthonormal.1 k, one_mul, Completion.norm_coe]
    have h3 (t : ℝ) (ht : t ∈ I) : Tendsto (fun p : ℕ × ℝ => N m ε (hT.embed (m + 2) (v p.1 p.2)))
        (atTop ×ˢ 𝓝 t) (𝓝 (N m ε (y t))) :=
      (h.contDiffAt m ε (hJ t ht)).continuousAt.tendsto.comp (hy t ht)
    refine hasDerivAt_of_tendsto_prod (g := fun t => ⟪b k, y t⟫)
      (g' := fun t => ⟪b k, -N m ε (y t)⟫ - lam k * ⟪b k, y t⟫) hI h1 (fun t ht => ?_)
      (fun t ht => ?_) ht
    · have h4 : Tendsto (fun n => hT.embed (m + 2) (v n t)) atTop (𝓝 (y t)) :=
        tendsto_apply_of_prod (f := fun n t => hT.embed (m + 2) (v n t)) (hy t ht)
      exact (tendsto_const_nhds (x := b k)).inner (𝕜 := ℝ) h4
    · have h4 := (h2 t ht).add ((tendsto_const_nhds (x := b k)).inner (𝕜 := ℝ) (h3 t ht).neg |>.sub
        (((tendsto_const_nhds (x := b k)).inner (𝕜 := ℝ) (hy t ht)).const_mul (lam k)))
      rwa [zero_add] at h4
  obtain ⟨x, hxy, hx⟩ := ((h.isScaleField ε).shift m).exists_section hc hI
    (continuousOn_of_tendsto_prod hI (f := fun n t => hT.embed (m + 2) (v n t)) hy) hs hJ (m + 2)
  obtain ⟨w, hw, hwx⟩ := SemilinearFlow.exists_contDiff_embed hT hK hI hKI hx
  have hws := (hj.isSmoothFamily_iff hc).2 hw
  have hws' := contMDiff_timeDeriv hws
  have hwy (t : ℝ) (ht : t ∈ K) : (fun t => hT.embed (m + 2) (w t)) =ᶠ[𝓝 t] y := by
    filter_upwards [hwx t ht, hI.mem_nhds (hKI ht)] with r hr hrI
    rw [hr, hxy r hrI]
  let w' (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hws' t)
  have hwd (t : ℝ) (z : Y) : HasDerivAt (fun s => w s z) (w' t z) t :=
    FarTopology.InstantonClosed.hasDerivAt_timePartial hws t z
  refine ⟨w, ⟨hws, fun t z ht => ?_⟩, fun t ht => (hwy t ht).eq_of_nhds⟩
  have hyt := (hwy t ht).eq_of_nhds
  obtain ⟨r, hr, hN⟩ := h.exists_value ε (w t)
    ((h.apply_embed_eq_zero_iff hu0 (m + 2) (w t)).not.1 (by rw [hyt]; exact hJ t (hKI ht)))
  have h1 : hT.embed (m + 2) (w' t - freeOperator hn (w t)) = -N m ε (hT.embed (m + 2) (w t)) := by
    refine eq_of_forall_inner_basis (b := b) fun k => ?_
    have h2 := SemilinearFlow.isSolution_embed h.exists_eigenvector
      (fun t => hj.hasDerivAt_embed hws (hwd t) (m + 2)) k t
    have h3 := (hs k t (hKI ht)).congr_of_eventuallyEq
      ((hwy t ht).mono fun r hr => congrArg (fun x => ⟪b k, x⟫) hr)
    rw [← hyt] at h3
    exact sub_left_injective (h2.unique h3)
  rw [hN, ← map_neg] at h1
  have h2 := hT.embed_injective (m + 2) h1
  rw [neg_add, ← sub_eq_add_neg] at h2
  have h3 : w' t = -r := sub_left_injective h2
  refine (hwd t z).congr_deriv ?_
  rw [h3]
  exact congrArg (fun f => -f z) hr

end MonopoleFloer
