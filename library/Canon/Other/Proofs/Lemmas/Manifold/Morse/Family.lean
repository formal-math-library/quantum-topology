import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Degenerate critical points in smooth families of functions

In a family of functions on a manifold without boundary depending smoothly on a parameter the
pairs of a parameter and a point that is regular or a non-degenerate critical point form an open
set. So over a compact manifold the parameters of Morse functions form an open set.

## Main results

* `isOpen_setOf_critical_imp_nondegenerate`: no degenerate critical point is an open condition;
* `eventually_isMorseFunction`: being Morse is an open condition on the parameter.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : P → M → ℝ}

omit [IsManifold (𝓡 n) ∞ M] in
/-- A member of a smooth family is smooth. -/
theorem contMDiff_familyMember
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2) (a : P) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (K a) :=
  hK.comp (contMDiff_const.prodMk contMDiff_id)

omit [IsManifold (𝓡 n) ∞ M] in
/-- In a chart a smooth family is a smooth function of parameter and coordinates. -/
theorem contDiffOn_familyInChart
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) :
    ContDiffOn ℝ ∞ (fun q : P × EuclideanSpace ℝ (Fin n) => K q.1 (e.symm q.2))
      (univ ×ˢ e.target) := by
  intro q hq
  have h1 : ContMDiffAt 𝓘(ℝ, P × EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞
      (fun q : P × EuclideanSpace ℝ (Fin n) => e.symm q.2) q :=
    (contMDiffAt_symm_of_mem_maximalAtlas he hq.2).comp q contDiff_snd.contMDiff.contMDiffAt
  exact ((hK.contMDiffAt.comp q
    (contDiff_fst.contMDiff.contMDiffAt.prodMk h1)).contDiffAt).contDiffWithinAt

/-- The first two derivatives along the slices of a function of two variables, as functions of
both. -/
theorem continuousAt_fderiv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : P × E → ℝ} {q : P × E} (hg : ContDiffAt ℝ 2 g q) :
    ContinuousAt (fun q : P × E => (fderiv ℝ (fun y => g (q.1, y)) q.2,
      fderiv ℝ (fderiv ℝ fun y => g (q.1, y)) q.2)) q := by
  have h : ∀ᶠ q' in 𝓝 q, ContDiffAt ℝ 2 g q' := hg.eventually (by simp)
  set D1 : P × E → E →L[ℝ] ℝ := fun q' => (fderiv ℝ g q').comp (.inr ℝ P E)
  have e1 : (fun q' : P × E => fderiv ℝ (fun y => g (q'.1, y)) q'.2) =ᶠ[𝓝 q] D1 :=
    h.mono fun q' hq' => (HasFDerivAt.comp (g := g) q'.2 (hq'.differentiableAt
      (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) q'.1 q'.2)).fderiv
  have hD1 : ContDiffAt ℝ 1 D1 q :=
    (hg.fderiv_right (m := 1) le_rfl).clm_comp contDiffAt_const
  have e2 : (fun q' : P × E => fderiv ℝ (fderiv ℝ fun y => g (q'.1, y)) q'.2) =ᶠ[𝓝 q]
      fun q' => (fderiv ℝ D1 q').comp (.inr ℝ P E) := by
    filter_upwards [e1.eventuallyEq_nhds, hD1.eventually (by simp)] with q' hq' hd
    have hsl : fderiv ℝ (fun y => g (q'.1, y)) =ᶠ[𝓝 q'.2] fun y => D1 (q'.1, y) :=
      (Continuous.prodMk_right q'.1).continuousAt.eventually hq'
    rw [hsl.fderiv_eq]
    exact (HasFDerivAt.comp (g := D1) q'.2 (hd.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q'.1 q'.2)).fderiv
  exact ContinuousAt.prodMk (hD1.continuousAt.congr e1.symm)
    (((hD1.fderiv_right (m := 0) (by simp)).continuousAt.clm_comp
      continuousAt_const).congr e2.symm)

/-- In a smooth family the pairs at which there is no degenerate critical point form an open
set. -/
theorem isOpen_setOf_critical_imp_nondegenerate
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2) :
    IsOpen {q : P × M | IsCriticalPoint (𝓡 n) (K q.1) q.2 →
      IsNondegenerateCriticalPoint (𝓡 n) (K q.1) q.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨a, x⟩ hax
  set E := EuclideanSpace ℝ (Fin n)
  set e := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have h2 : ∀ b, ∀ y : M, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 (K b) y := fun b y =>
    ((contMDiff_familyMember hK b).of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt
  set g : P × E → ℝ := fun q => K q.1 (e.symm q.2)
  have hcrit : ∀ b, ∀ y ∈ e.source, (IsCriticalPoint (𝓡 n) (K b) y ↔
      fderiv ℝ (fun w => g (b, w)) (e y) = 0) := fun b y hy => by
    rw [isCriticalPoint_iff_fderiv_extend_eq_zero he hy BoundarylessManifold.isInteriorPoint
      (h2 b y)]
    simp [g, comp_def]
    rfl
  have hnd : ∀ b, ∀ y ∈ e.source, (IsNondegenerateCriticalPoint (𝓡 n) (K b) y ↔
      fderiv ℝ (fun w => g (b, w)) (e y) = 0 ∧
        Injective (fderiv ℝ (fderiv ℝ fun w => g (b, w)) (e y))) := fun b y hy => by
    rw [isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hy
      BoundarylessManifold.isInteriorPoint (h2 b y)]
    refine and_congr (by simp [g, comp_def]; rfl) ?_
    rw [injective_iff_map_eq_zero]
    simp [g, comp_def, DFunLike.ext_iff]
    rfl
  have hx := mem_chart_source E x
  have hg : ContDiffAt ℝ 2 g (a, e x) :=
    ((contDiffOn_familyInChart hK he).contDiffAt ((isOpen_univ.prod e.open_target).mem_nhds
      ⟨trivial, e.map_source hx⟩)).of_le (WithTop.coe_le_coe.2 le_top)
  have hmap : Tendsto (fun q : P × M => (q.1, e q.2)) (𝓝 (a, x)) (𝓝 (a, e x)) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (x := (a, x)) (e.continuousAt hx) continuousAt_snd)
  have hev : ∀ᶠ q in 𝓝 (a, e x), fderiv ℝ (fun w => g (q.1, w)) q.2 ≠ 0 ∨
      Injective (fderiv ℝ (fderiv ℝ fun w => g (q.1, w)) q.2) := by
    by_cases hc : IsCriticalPoint (𝓡 n) (K a) x
    · refine ((continuousAt_fderiv_slice hg).snd.eventually
        (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)).mono fun q hq => .inr hq
      exact ((hnd a x hx).1 (hax hc)).2
    · refine ((continuousAt_fderiv_slice hg).fst.eventually_ne ?_).mono fun q hq => .inl hq
      exact fun h => hc ((hcrit a x hx).2 h)
  filter_upwards [hmap.eventually hev, continuousAt_snd.eventually (e.open_source.mem_nhds hx)]
    with q hq hqs hcq
  exact (hnd _ _ hqs).2 ⟨(hcrit _ _ hqs).1 hcq, hq.resolve_left fun h => h ((hcrit _ _ hqs).1 hcq)⟩

/-- Being Morse is an open condition on the parameter of a smooth family on a compact
manifold. -/
theorem eventually_isMorseFunction [CompactSpace M]
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2) {a : P}
    (ha : IsMorseFunction (𝓡 n) (K a)) : ∀ᶠ b in 𝓝 a, IsMorseFunction (𝓡 n) (K b) :=
  (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun b x => IsCriticalPoint (𝓡 n) (K b) x → IsNondegenerateCriticalPoint (𝓡 n) (K b) x)
    fun x _ => (isOpen_setOf_critical_imp_nondegenerate hK).mem_nhds
      (x := (a, x)) (ha.2 x)).mono fun b hb =>
    ⟨contMDiff_familyMember hK b, fun x hx => hb x (mem_univ x) hx⟩

end Canon
