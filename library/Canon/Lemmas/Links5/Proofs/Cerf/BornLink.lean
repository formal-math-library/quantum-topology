/-
The attaching links before and after the birth of a 1-handle and a 2-handle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.SmallBirth
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.FourModel
import Canon.Lemmas.Links5.Proofs.Cerf.BornPath
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.Manifold.MorsePostcomp

/-!
# Attaching links before and after a birth

A function on a closed four-manifold which is regular at the level zero and has critical points of
index at most one below it is the cut of an attaching link, with any solid tori in the level.  This
is so for the function after a birth of a 1-handle and a 2-handle at the level if it is so before.

## Main definitions

* `Links5.Cerf.linkOfCut`: the attaching link with a given cut and given solid tori.

## Main results

* `Links5.Cerf.IsHandleCut.of_isBirth`: the cut after a birth.
-/

open Set Filter Function Metric Canon HandleCalculus HandleCalculus.BirthModel
open Published5.Cerf (IsTubeFamily AttachingLink)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {G G' : M → ℝ} {a : ℝ}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The second derivative depends on the germ alone. -/
theorem chartHessianB_congr {x : M} (h : G' =ᶠ[𝓝 x] G) :
    Manifold.chartHessianB (𝓡 4) G' x = Manifold.chartHessianB (𝓡 4) G x := by
  have h1 : Tendsto (extChartAt (𝓡 4) x).symm (𝓝[range (𝓡 4)] (extChartAt (𝓡 4) x x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range (I := 𝓡 4) x).le
  have h2 : G' ∘ (extChartAt (𝓡 4) x).symm =ᶠ[𝓝[range (𝓡 4)] (extChartAt (𝓡 4) x x)]
      G ∘ (extChartAt (𝓡 4) x).symm := h1.eventually h
  simp only [Manifold.chartHessianB, h2.fderivWithin.fderivWithin_eq_of_mem (mem_range_self _)]

/-- The function is the cut of attaching links: smooth and regular at the level zero, with critical
points of index at most one below it. -/
structure IsHandleCut (G : M → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G
  /-- The level is regular. -/
  not_isCriticalPoint : ∀ x, G x = 0 → ¬Manifold.IsCriticalPoint (𝓡 4) G x
  /-- The critical points below the level are non-degenerate of index at most one. -/
  of_neg : ∀ p, Manifold.IsCriticalPoint (𝓡 4) G p → G p < 0 →
    Manifold.IsNondegenerateCriticalPointB (𝓡 4) G p ∧ Manifold.morseIndexB (𝓡 4) G p ≤ 1

/-- The condition on critical points below the level depends on the germ alone. -/
theorem IsHandleCut.of_eventuallyEq (hG : IsHandleCut G) {x : M} (h : G' =ᶠ[𝓝 x] G)
    (hx : Manifold.IsCriticalPoint (𝓡 4) G' x) (hx0 : G' x < 0) :
    Manifold.IsNondegenerateCriticalPointB (𝓡 4) G' x ∧ Manifold.morseIndexB (𝓡 4) G' x ≤ 1 := by
  obtain ⟨⟨h1, -, h2⟩, h3⟩ := hG.of_neg x
    ⟨hx.1.congr_of_eventuallyEq h.symm, h.mfderiv_eq.symm.trans hx.2⟩ (h.self_of_nhds ▸ hx0)
  rw [← chartHessianB_congr h] at h2
  refine ⟨⟨h1, hx, h2⟩, ?_⟩
  rw [Manifold.morseIndexB, chartHessianB_congr h]
  exact h3

omit [IsManifold (𝓡 4) ∞ M] in
/-- The value at a new critical point. -/
theorem apply_axisPoint (h : IsBirth (n := 3) G G' 1 a 0 φ) {u : ℝ} (hu : u ^ 2 = 1) :
    G' (φ.symm (axisPoint 3 u)) = a * (-(2 / 3) * u) := by
  have ht := h.axisPoint_mem_target hu
  rw [h.eq_height _ (φ.map_target ht), φ.right_inv ht, height_axisPoint _ hu, add_zero]

/-- The new critical point below the level is non-degenerate of index one. -/
theorem isNondegenerate_axisPoint (h : IsBirth (n := 3) G G' 1 a 0 φ)
    (hG' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G') :
    Manifold.IsNondegenerateCriticalPointB (𝓡 4) G' (φ.symm (axisPoint 3 1)) ∧
      Manifold.morseIndexB (𝓡 4) G' (φ.symm (axisPoint 3 1)) = 1 := by
  have ht := h.axisPoint_mem_target (one_pow 2)
  obtain ⟨hc, A, hA⟩ := h.exists_chartHessian_eq hG' (.inl rfl)
  rw [if_pos rfl] at hA
  refine ⟨(Manifold.isNondegenerateCriticalPoint_iff_comp_of_isLocalDiffeomorphAt
    (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas h.mem_atlas ht) (.of_forall fun y => hG' y)).2
      ⟨(Manifold.isCriticalPoint_iff_comp_of_isLocalDiffeomorphAt
        (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas h.mem_atlas ht)
          ((hG' _).mdifferentiableAt (by simp))).1 hc, fun v hv => ?_⟩,
    morseIndexB_eq_of_chartHessian (by norm_num) hA⟩
  have hd : Differentiable ℝ (height (n := 3) (morseSign 1) 0) :=
    (contDiff_height _ 0).differentiable (by simp)
  have hev : G' ∘ φ.symm =ᶠ[𝓝 (axisPoint 3 1)] fun q => a * height (morseSign 1) 0 q := by
    filter_upwards [φ.open_target.mem_nhds ht] with q hq
    rw [comp_apply, h.eq_height _ (φ.map_target hq), φ.right_inv hq, add_zero]
  have hD : fderiv ℝ (fun q => a * height (n := 3) (morseSign 1) 0 q) =
      fun q => a • fderiv ℝ (height (morseSign 1) 0) q := funext fun q => fderiv_const_mul (hd q) a
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (height (n := 3) (morseSign 1) 0)) (axisPoint 3 1) :=
    ((contDiff_height _ 0).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      (by simp) _
  refine ⟨WithLp.toLp 2 (Fin.cons (v 0) fun i => morseSign 1 i * v i.succ), ?_⟩
  rw [hev.fderiv.fderiv_eq, hD, fderiv_fun_const_smul hd2]
  simp only [FunLike.coe_smul, Pi.smul_apply, (fderiv_height_point _ 0 (one_pow 2)).2, smul_eq_mul]
  refine mul_ne_zero h.scale_pos.ne' ?_
  have h1 : 0 < ‖v‖ ^ 2 := by
    have := norm_pos_iff.2 hv
    positivity
  rw [norm_sq_eq] at h1
  have h2 : ∑ i : Fin 3, 2 * morseSign 1 i * (v i.succ * (morseSign 1 i * v i.succ)) =
      2 * transSq v := by
    rw [transSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by linear_combination 2 * v i.succ ^ 2 * morseSign_sq 1 i
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [h2]
  nlinarith

/-- A birth adds a critical point of index one below the level and one above it. -/
theorem IsHandleCut.of_isBirth [T2Space M] (hG : IsHandleCut G) (h : IsBirth (n := 3) G G' 1 a 0 φ)
    (hG' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G') : IsHandleCut G' := by
  have ha := h.scale_pos
  refine ⟨hG', fun x hx0 hx => ?_, fun x hx hx0 => ?_⟩
  · rcases h.eq_or_of_isCriticalPoint hG' hx with rfl | rfl | ⟨-, hev, hc⟩
    · rw [apply_axisPoint h (one_pow 2)] at hx0
      linarith
    · rw [apply_axisPoint h (by norm_num)] at hx0
      linarith
    · exact hG.not_isCriticalPoint x (hev.self_of_nhds.symm.trans hx0) hc
  · rcases h.eq_or_of_isCriticalPoint hG' hx with rfl | rfl | ⟨-, hev, hc⟩
    · exact (isNondegenerate_axisPoint h hG').imp_right le_of_eq
    · rw [apply_axisPoint h (by norm_num)] at hx0
      linarith
    · exact hG.of_eventuallyEq hev hx hx0

/-- A positive multiple is a cut too. -/
theorem IsHandleCut.const_mul (hG : IsHandleCut G) {μ : ℝ} (hμ : 0 < μ) :
    IsHandleCut fun x => μ * G x := by
  have hg : ∀ t : ℝ, HasDerivAt (fun t => μ * t) μ t := fun t => by
    simpa using (hasDerivAt_id t).const_mul μ
  have hd : ∀ t : ℝ, deriv (fun t => μ * t) t = μ := fun t => (hg t).deriv
  have hgs : ∀ t : ℝ, ContDiffAt ℝ 2 (fun t => μ * t) t := fun t =>
    (contDiff_const.mul contDiff_id).contDiffAt
  have hG2 : ∀ x, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) 2 G x := fun x =>
    (hG.contMDiff x).of_le (WithTop.coe_le_coe.2 le_top)
  have hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡 4) (fun x => μ * G x) x ↔
      Manifold.IsCriticalPoint (𝓡 4) G x := fun x =>
    Manifold.isCriticalPoint_postcomp_iff (g := fun t => μ * t)
      ((hG.contMDiff x).mdifferentiableAt (by simp)) (hg _).differentiableAt
      ((hd _).trans_ne hμ.ne')
  refine ⟨contMDiff_const.mul hG.contMDiff, fun x hx0 hx =>
    hG.not_isCriticalPoint x ((mul_eq_zero.1 hx0).resolve_left hμ.ne') ((hcrit x).1 hx),
    fun x hx hx0 => ?_⟩
  have hx' := (hcrit x).1 hx
  obtain ⟨h1, h2⟩ := hG.of_neg x hx' (by
    by_contra! h
    exact hx0.not_ge (mul_nonneg hμ.le h))
  exact ⟨(Manifold.isNondegenerateCriticalPointB_postcomp_iff (g := fun t => μ * t) (hG2 x) (hgs _)
    ((hd _).trans_ne hμ.ne')).2 h1, (Manifold.morseIndexB_postcomp (g := fun t => μ * t) (hG2 x)
      (hgs _) ((hd _).symm ▸ hμ) hx').trans_le h2⟩

/-- A function with the signs of a cut and its germs at the critical points is a cut. -/
theorem IsHandleCut.of_signs (hG : IsHandleCut G) (hG' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G')
    (h : ∀ x, Manifold.IsCriticalPoint (𝓡 4) G' x → G' =ᶠ[𝓝 x] G) : IsHandleCut G' :=
  ⟨hG', fun x hx0 hx => hG.not_isCriticalPoint x ((h x hx).self_of_nhds.symm.trans hx0)
    ⟨hx.1.congr_of_eventuallyEq (h x hx).symm, (h x hx).mfderiv_eq.symm.trans hx.2⟩,
    fun x hx hx0 => hG.of_eventuallyEq (h x hx) hx hx0⟩

variable [T2Space M]

/-- The cut of an attaching link. -/
theorem isHandleCut (N : AttachingLink M) : IsHandleCut N.cut where
  contMDiff := N.contMDiff_cut
  not_isCriticalPoint x hx h := by
    obtain ⟨v, hv⟩ := (N.isRegularValue_cut x hx).2 (1 : ℝ)
    exact one_ne_zero (α := ℝ) (hv.symm.trans (DFunLike.congr_fun h.2 v))
  of_neg p hp hp0 := ⟨N.isNondegenerate_of_neg p hp hp0, N.index_le_one_of_neg p hp hp0⟩

/-- The attaching link with a given cut and given solid tori. -/
def linkOfCut [CompactSpace M] (hG : IsHandleCut G) {n : ℕ} {T : Fin n → ℝ × ℂ → M}
    (hT : IsTubeFamily G T) : AttachingLink M where
  cut := G
  contMDiff_cut := hG.contMDiff
  isRegularValue_cut x hx := by
    have hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G x := (hG.contMDiff x).mdifferentiableAt (by simp)
    let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) G x
    exact ⟨hd, (D : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ).surjective fun h =>
      hG.not_isCriticalPoint x hx ⟨hd, ContinuousLinearMap.coe_injective h⟩⟩
  isCompact_nonpos := (isClosed_le hG.contMDiff.continuous continuous_const).isCompact
  isNondegenerate_of_neg p hp hp0 := (hG.of_neg p hp hp0).1
  index_le_one_of_neg p hp hp0 := (hG.of_neg p hp hp0).2
  numTubes := n
  tube := T
  isTubeFamily := hT

end Links5.Cerf
