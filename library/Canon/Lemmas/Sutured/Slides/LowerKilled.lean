/-
Balanced diagrams with one surface kill each other's circles.
-/
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.DiagramOfField.Circles
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Lemmas.Sutured.GeneratorSpinc.Trajectory
import Canon.Lemmas.Sutured.LevelNearBoundary
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Canon.Lemmas.Sutured.Slides.SideRetraction
import Canon.Sutured.DiagramMove

/-!
# Diagrams with one surface kill each other's circles

A balanced diagram has a height flow on each side of its surface, in which the circles of that
side are the points descending to the zeros.  For two diagrams with the same surface the flows
have the same sides, so every lower circle of one of them contracts on the lower side of the
other and is killed by its lower circles; the upper circles likewise.

## Main results

* `Sutured.BalancedDiagram.isKilledBy_lower`, `Sutured.BalancedDiagram.isKilledBy_upper`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A function that increases along the field at the interior points that are not zeros has no
local minimum at the centre of a saddle chart. -/
theorem IsSaddleChart.frequently_lt {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {p : M} {k : Fin 3}
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (hΦ : IsSaddleChart v p k Φ)
    {g : M → ℝ} (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g)
    (hpos : ∀ q ∈ (𝓡∂ 3).interior M, v q ≠ 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (v q))) :
    ∃ᶠ q in 𝓝 p, g q < g p := by
  refine frequently_iff.2 fun {U} hU => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 <| inter_mem
    (Φ.open_target.mem_nhds hΦ.zero_mem_target)
    ((Φ.continuousAt_symm hΦ.zero_mem_target).preimage_mem_nhds (hΦ.symm_zero.symm ▸ hU))
  set x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k (ε / 2) with hx
  have hflow : ∀ s, saddleFlow k s x = Real.exp (-s) • x :=
    saddleFlow_eq_smul_of_axis fun i hi => by simp [hx, hi]
  have hmem : ∀ s ≥ (0 : ℝ), saddleFlow k s x ∈ Metric.ball 0 ε := fun s hs => by
    rw [hflow, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hx,
      PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact (mul_le_of_le_one_left (half_pos hε).le (Real.exp_le_one_iff.2 (by linarith))).trans_lt
      (half_lt_self hε)
  refine ⟨Φ.symm x, (hball (saddleFlow_zero k x ▸ hmem 0 le_rfl)).2, ?_⟩
  set c := fun s => g (Φ.symm (saddleFlow k s x))
  have hd : ∀ s ≥ (0 : ℝ), HasDerivAt c (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g
      (Φ.symm (saddleFlow k s x)) (v (Φ.symm (saddleFlow k s x)))) s := fun s hs =>
    Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hg _).mdifferentiableAt (by simp))
      (hΦ.hasMFDerivAt_symm_saddleFlow (hball (hmem s hs)).1)
  have hmono : StrictMonoOn c (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    have hs' : 0 ≤ s := interior_subset (s := Ici (0 : ℝ)) hs
    rw [(hd s hs').deriv]
    refine hpos _ (hΦ.subset_interior (Φ.map_target (hball (hmem s hs')).1)) fun h0 => ?_
    have h1 := hΦ.reading _ (Φ.map_target (hball (hmem s hs')).1)
    rw [h0, map_zero, Φ.right_inv (hball (hmem s hs')).1] at h1
    have h2 : saddleSign k k * saddleFlow k s x k = 0 :=
      (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z k) h1).symm
    have h3 : -(Real.exp (-s) * (ε / 2)) = 0 := by
      rw [← h2]; simp [saddleFlow_apply, saddleSign, hx]
    linarith [mul_pos (Real.exp_pos (-s)) (half_pos hε)]
  have hlim : Tendsto c atTop (𝓝 (g p)) := by
    have h1 : Tendsto (fun s => saddleFlow k s x) atTop (𝓝 0) := by
      simpa [hflow] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul_const x
    have h2 := (hg.continuous.tendsto _).comp
      ((Φ.continuousAt_symm hΦ.zero_mem_target).tendsto.comp h1)
    rwa [hΦ.symm_zero] at h2
  calc g (Φ.symm x) = c 0 := by simp [c, saddleFlow_zero]
    _ < c 1 := hmono self_mem_Ici (show (0 : ℝ) ≤ 1 from zero_le_one) zero_lt_one
    _ ≤ g p := ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun s hs =>
      (hmono.monotoneOn (show (0 : ℝ) ≤ 1 from zero_le_one) (zero_le_one.trans hs) hs))

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace BalancedDiagram

variable (D : BalancedDiagram γ)

/-- The height has no local minimum at a zero of index one. -/
theorem frequently_height_lt_lowerZero (i : Fin D.size) :
    ∃ᶠ q in 𝓝 (D.lowerZero i), D.height q < D.height (D.lowerZero i) := by
  obtain ⟨Φ, hΦ, -⟩ := (D.isGradientLike.2.2.2.2.1 i).1.exists_isSaddleChart
    (v := D.field) isOpen_univ (mem_univ _) fun _ _ => rfl
  exact hΦ.frequently_lt D.isGradientLike.2.1 fun q hq h0 => D.height_deriv_pos hq h0

/-- The height has no local maximum at a zero of index two. -/
theorem frequently_lt_height_upperZero (j : Fin D.size) :
    ∃ᶠ q in 𝓝 (D.upperZero j), -D.height q < -D.height (D.upperZero j) := by
  obtain ⟨Φ, hΦ, -⟩ := (D.isGradientLike.2.2.2.2.2.1 j).1.exists_isSaddleChart_neg
    (v := fun q => -D.field q) isOpen_univ (mem_univ _) fun _ _ => rfl
  refine hΦ.frequently_lt D.isGradientLike.2.1.neg fun q hq h0 => ?_
  rw [show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => -D.height q) q =
    -mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q from mfderiv_neg]
  show (0 : ℝ) < -(mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (-D.field q))
  rw [map_neg, neg_neg]
  exact D.height_deriv_pos hq (neg_ne_zero.1 h0)

/-- A point at the bottom level is in `R₋`, one at the top level in `R₊`. -/
theorem mem_rMinus_or_rPlus {q : M} (hq : |D.height q| = 1) :
    q ∈ γ.rMinus ∧ D.height q = -1 ∨ q ∈ γ.rPlus ∧ D.height q = 1 := by
  have hb := D.isGradientLike.2.2.2.2.2.2.1.1
  have hqb : q ∈ (𝓡∂ 3).boundary M := by
    rw [← ModelWithCorners.compl_interior]
    exact fun hi => (D.isGradientLike.abs_lt_one_of_interior
      (fun _ h0 => D.isGradientLike.abs_lt_one_of_zero h0) hi).ne hq
  obtain ⟨-, hm, hp, -⟩ := D.isGradientLike.2.2.2.2.2.2.1
  by_cases hR : q ∈ γ.rPlus ∪ γ.rMinus
  · exact hR.elim (fun h => Or.inr ⟨h, hp q h⟩) fun h => Or.inl ⟨h, hm q h⟩
  · obtain ⟨c, t, -, -, rfl, hd⟩ := D.exists_annulus_direction hqb hR
    refine absurd ?_ hd.ne'
    rcases (abs_eq zero_le_one).1 hq with e | e
    · exact (show IsLocalMax (D.height ∘ c) t from Eventually.of_forall fun s => by
        show D.height (c s) ≤ D.height (c t); rw [e]; exact (hb (c s)).2).deriv_eq_zero
    · exact (show IsLocalMin (D.height ∘ c) t from Eventually.of_forall fun s => by
        show D.height (c t) ≤ D.height (c s); rw [e]; exact (hb (c s)).1).deriv_eq_zero

/-- The height flows of a balanced diagram on the two sides of its surface, along the field itself
where the height is at most `s` in absolute value, a range that holds all zeros. -/
theorem exists_isSideFlow : ∃ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M) (s : ℝ),
    0 ≤ s ∧ s < 1 ∧ (∀ q, |D.height q| ≤ s → v q = D.field q) ∧
      (∀ q, D.field q = 0 → |D.height q| < s) ∧
      Slides.IsSideFlow D.inclusion D.lower D.lowerZero v D.height Θ ∧
      Slides.IsSideFlow D.inclusion D.upper D.upperZero (fun q => -v q) (fun q => -D.height q)
        fun t q => Θ (-t) q := by
  have hgl := D.isGradientLike
  obtain ⟨-, -, -, hzero, hlz, huz, -, -, -⟩ := id hgl
  set T := range D.lowerZero ∪ range D.upperZero
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ ∀ q ∈ T, |D.height q| < s := by
    have hT : T.Finite := (finite_range _).union (finite_range _)
    have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ s ∧ ∀ q ∈ T, |D.height q| < s :=
      Filter.Eventually.and (nhdsWithin_le_nhds (Ici_mem_nhds one_pos))
        (hT.eventually_all.2 fun q hq =>
        nhdsWithin_le_nhds
          (eventually_gt_nhds (hgl.abs_lt_one_of_zero ((hzero q).2 hq))))
    obtain ⟨s, ⟨h0, hT⟩, h1⟩ := (hev.and eventually_mem_nhdsWithin).exists
    exact ⟨s, h0, h1, hT⟩
  obtain ⟨v, Θ, h, hvw, hv0⟩ :=
    hgl.exists_heightFlow D.tori_eq_empty hs0 hs1 fun q => hgl.abs_lt_one_of_zero
  have hz : ∀ q, v q = 0 → |D.height q| < 1 → q ∈ T := fun q hq hlt =>
    (hzero q).1 (((hv0 q).1 hq).resolve_left hlt.not_ge)
  have hcircle : ∀ {C : Fin D.size → Circle → D.Surface},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (C i)) → ∀ i, IsEmbedding (C i) :=
    fun hC i => (hC i).isEmbedding
  refine ⟨v, Θ, s, hs0, hs1, hvw, fun q hq => hs q ((hzero q).1 hq),
    ⟨h, D.isEmbedding, D.range_inclusion, fun q h0 h1 h2 => ?_, fun i => (hlz i).1.1,
    fun i => (hlz i).2, D.frequently_height_lt_lowerZero, hcircle D.lower_isSmoothEmbedding,
    D.lower_pairwise_disjoint, fun i => ?_⟩, ⟨h.neg, D.isEmbedding, ?_, fun q h0 h1 h2 => ?_,
    fun j => (huz j).1.1, fun j => neg_neg_of_pos (huz j).2, D.frequently_lt_height_upperZero,
    hcircle D.upper_isSmoothEmbedding, D.upper_pairwise_disjoint, fun j => ?_⟩⟩
  · refine (hz q h0 (abs_lt.2 ⟨h1, h2.trans_lt one_pos⟩)).resolve_right ?_
    rintro ⟨j, rfl⟩
    linarith [(huz j).2]
  · rw [D.range_lower i, D.range_inclusion, ← h.ascendingTrace_eq hs0 hvw
      (fun c t hc => hgl.mfderiv_nonneg_of_curve hc) (hs _ (Or.inl ⟨i, rfl⟩)).le]
    exact Set.ext fun q => and_assoc
  · simp only [neg_eq_zero]
    exact D.range_inclusion
  · refine (hz q (neg_eq_zero.1 h0) (abs_lt.2 ⟨by linarith, by linarith⟩)).resolve_left ?_
    rintro ⟨i, rfl⟩
    linarith [(hlz i).2]
  · rw [D.range_upper j, D.range_inclusion, ← h.neg.ascendingTrace_eq (w := fun q => -D.field q)
      hs0 (fun q hq => congrArg Neg.neg (hvw q (by simpa using hq)))
      (fun c t hc => hgl.mfderiv_nonneg_of_curve_neg hc)
      (by simpa using (hs _ (Or.inr ⟨j, rfl⟩)).le)]
    exact Set.ext fun q => and_assoc.trans mem_ascendingTrace_neg.symm

/-- If two balanced diagrams have the same surface, the lower circles of one are killed by the
lower circles of the other. -/
theorem isKilledBy_lower (D D' : BalancedDiagram γ) (h : range D'.inclusion = range D.inclusion)
    (j : Fin D'.size) :
    Slides.IsKilledBy (fun i => range (D.lower i)) (D.inclusion ⁻¹' range (D'.lowerInM j)) := by
  obtain ⟨v, Θ, s, -, -, -, -, H, -⟩ := D.exists_isSideFlow
  obtain ⟨v', Θ', s', -, -, -, -, H', -⟩ := D'.exists_isSideFlow
  refine H.isKilledBy H' h (fun q hq => ?_) j
  obtain ⟨hb, hm, -, -⟩ := D.isGradientLike.2.2.2.2.2.2.1
  have hq' := hq.antisymm (D'.isGradientLike.2.2.2.2.2.2.1.1 q).1
  rcases D'.mem_rMinus_or_rPlus (q := q) (by rw [hq']; norm_num) with h1 | h1
  · rw [hm q h1.1]; norm_num
  · linarith [h1.2]

/-- If two balanced diagrams have the same surface, the upper circles of one are killed by the
upper circles of the other. -/
theorem isKilledBy_upper (D D' : BalancedDiagram γ) (h : range D'.inclusion = range D.inclusion)
    (j : Fin D'.size) :
    Slides.IsKilledBy (fun i => range (D.upper i)) (D.inclusion ⁻¹' range (D'.upperInM j)) := by
  obtain ⟨v, Θ, s, -, -, -, -, -, H⟩ := D.exists_isSideFlow
  obtain ⟨v', Θ', s', -, -, -, -, -, H'⟩ := D'.exists_isSideFlow
  refine H.isKilledBy H' h (fun q hq => ?_) j
  obtain ⟨hb, -, hp, -⟩ := D.isGradientLike.2.2.2.2.2.2.1
  have hq' : D'.height q = 1 :=
    (D'.isGradientLike.2.2.2.2.2.2.1.1 q).2.antisymm (by linarith)
  rcases D'.mem_rMinus_or_rPlus (q := q) (by rw [hq']; norm_num) with h1 | h1
  · linarith [h1.2]
  · rw [hp q h1.1]; norm_num

end BalancedDiagram

end Sutured

end
