/-
A fibre chart rescaled to a round disc, and the order of the heights of two branches nearby.
-/
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Skein.Fibred.Fragmentation
import Canon.Lemmas.Skein.Fibred.HalfTwist

/-!
# Fibre charts over round discs

The moves of marked diagrams on a surface take place in the closed disc of a chart of the
surface, the preimage of the closed unit disc of the plane (`Diagram.MarkedDiagram.disc`).  An
event of the shadows of a family of curves takes place in a small round disc of the base chart
of a fibre chart.  This file turns the second kind of disc into the first.

## Main results

* `Skein.Fibred.IsFibreChart.exists_disc`: a fibre chart `(e, ψ)` and a round disc of radius `R`
  about the point `x` of the plane give a fibre chart `(e₁, ψ₁)` whose base chart is `e` followed
  by the similarity `y ↦ R⁻¹ • (y - x)`, so that its closed disc is the part of the surface over
  the round disc; the order of the heights of two points is the same in both charts.
* `Skein.Fibred.IsFibreChart.exists_pos_forall_chartHeight_lt`: if one point of a jointly smooth
  family of curves is higher than another in a fibre chart, it stays higher at all nearby times
  and parameters.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The similarity `y ↦ R⁻¹ • (y - x)` of the plane, which maps the round disc of radius `R`
about `x` onto the unit disc, as a homeomorphism. -/
def discSimilarity (x : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (Homeomorph.addRight (-x)).trans (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))

/-- The similarity of a round disc at a point. -/
theorem discSimilarity_apply (x : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (y : EuclideanSpace ℝ (Fin 2)) : discSimilarity x hR y = R⁻¹ • (y - x) := by
  rw [sub_eq_add_neg]
  rfl

/-- The inverse of the similarity of a round disc at a point. -/
theorem discSimilarity_symm_apply (x : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin 2)) : (discSimilarity x hR).symm z = x + R • z := by
  apply (discSimilarity x hR).injective
  rw [Homeomorph.apply_symm_apply, discSimilarity_apply, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hR.ne', one_smul]

/-- The inverse of the similarity of a round disc maps the closed unit disc onto the round
disc. -/
theorem discSimilarity_symm_image_closedBall (x : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) :
    (discSimilarity x hR).symm '' Metric.closedBall 0 1 = Metric.closedBall x R := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [discSimilarity_symm_apply, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.le]
    have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    nlinarith
  · intro hw
    refine ⟨discSimilarity x hR w, ?_, Homeomorph.symm_apply_apply _ w⟩
    rw [discSimilarity_apply, mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR, mul_one]
    exact mem_closedBall_iff_norm.1 hw

/-- **A fibre chart over a round disc.**  Let `(e, ψ)` be a fibre chart, `x` a point of the
plane and `R > 0`.  Then the base chart `e` followed by the similarity `y ↦ R⁻¹ • (y - x)` of
the plane is the base chart of a fibre chart: its domain is the domain of `e`, its closed disc
is the part of the surface which `e` maps into the closed round disc of radius `R` about `x`,
and of two points of the image of `ψ` the one which is higher in the chart `ψ` is higher in the
new chart. -/
theorem IsFibreChart.exists_disc (h : IsFibreChart o p e ψ) (x : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (hR : 0 < R) :
    ∃ (e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ₁ : EuclideanSpace ℝ (Fin 3) → M),
      IsFibreChart o p e₁ ψ₁ ∧ e₁.source = e.source ∧
      (∀ y ∈ e.source, e₁ y = R⁻¹ • (e y - x)) ∧
      Diagram.MarkedDiagram.disc e₁ = e.symm '' Metric.closedBall x R ∧
      ∀ y ∈ range ψ, ∀ y' ∈ range ψ,
        (chartHeight ψ₁ y < chartHeight ψ₁ y' ↔ chartHeight ψ y < chartHeight ψ y') := by
  set ψ₁ : EuclideanSpace ℝ (Fin 3) → M := fun q => ψ (planeLift x + R • q) with hψ₁
  have hb : IsOrientedBall o ψ₁ :=
    IsOrientedBall.comp_affine_of_injective ⟨h.contMDiff, h.preserves, h.injective.injOn⟩
      h.injective (planeLift x) hR
  have hinj : Function.Injective ψ₁ := fun q q' hqq' =>
    smul_right_injective _ hR.ne' (add_left_cancel (h.injective hqq'))
  -- the points of the old chart in the new one
  have hpre : ∀ q, ψ₁ (R⁻¹ • (q - planeLift x)) = ψ q := by
    intro q
    show ψ (planeLift x + R • R⁻¹ • (q - planeLift x)) = ψ q
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  have hfc : IsFibreChart o p (e.transHomeomorph (discSimilarity x hR)) ψ₁ := by
    refine ⟨?_, hb.1, hb.2.1, hinj, fun q => h.isInteriorPoint _, fun q => ?_,
      fun y hy hpy => ?_⟩
    · change (discSimilarity x hR).symm ⁻¹' e.target = univ
      rw [h.target_eq, preimage_univ]
    · change p (ψ (planeLift x + R • q)) = e.symm ((discSimilarity x hR).symm !₂[q 0, q 1])
      rw [h.proj, discSimilarity_symm_apply]
      congr 1
      ext i
      fin_cases i <;> simp [planeLift]
    · obtain ⟨q, rfl⟩ := h.mem_range y hy hpy
      exact ⟨R⁻¹ • (q - planeLift x), hpre q⟩
  have hheight : ∀ q, chartHeight ψ₁ (ψ q) = R⁻¹ * chartHeight ψ (ψ q) := by
    intro q
    have h1 : chartHeight ψ₁ (ψ q) = (R⁻¹ • (q - planeLift x)) 2 := by
      rw [← hpre q, chartHeight, Function.leftInverse_invFun hinj]
    have h2 : chartHeight ψ (ψ q) = q 2 := by
      rw [chartHeight, Function.leftInverse_invFun h.injective]
    rw [h1, h2]
    simp [planeLift]
  refine ⟨e.transHomeomorph (discSimilarity x hR), ψ₁, hfc, rfl, fun y _ => ?_, ?_, ?_⟩
  · exact discSimilarity_apply x hR (e y)
  · show (e.symm ∘ (discSimilarity x hR).symm) '' Metric.closedBall 0 1 =
      e.symm '' Metric.closedBall x R
    rw [image_comp, discSimilarity_symm_image_closedBall]
  · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
    rw [hheight q, hheight q']
    exact mul_lt_mul_iff_right₀ (inv_pos.2 hR)

/-- **The order of the heights of two branches is stable.**  Let `C` be a jointly smooth family
of curves and `(e, ψ)` a fibre chart whose image contains the points `C c i s₁` and `C c j s₂`,
the first of them higher than the second.  Then at all times near `c` and all parameters near
`s₁` and `s₂` the point of the curve `i` is higher than the point of the curve `j`. -/
theorem IsFibreChart.exists_pos_forall_chartHeight_lt (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {C : ℝ → Fin n → ℝ → M}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2) {c s₁ s₂ : ℝ}
    {i j : Fin n} (h1 : C c i s₁ ∈ range ψ) (h2 : C c j s₂ ∈ range ψ)
    (hlt : chartHeight ψ (C c j s₂) < chartHeight ψ (C c i s₁)) :
    ∃ η > 0, ∀ u u' s s', |u - c| < η → |u' - c| < η → |s - s₁| < η → |s' - s₂| < η →
      chartHeight ψ (C u' j s') < chartHeight ψ (C u i s) := by
  -- the height is continuous where the curves are in the chart
  have hcontH : ∀ (l : Fin n) (s : ℝ), C c l s ∈ range ψ →
      ContinuousAt (fun q : ℝ × ℝ => chartHeight ψ (C q.1 l q.2)) (c, s) := by
    intro l s hX
    have k1 : ContinuousAt (fun y => EuclideanSpace.proj (2 : Fin 3) (fibreInv ψ y))
        (C c l s) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.comp
        (hψ.contMDiffAt_fibreInv hX).continuousAt
    have k2 : ContinuousAt (chartHeight ψ) (C c l s) := by
      refine k1.congr ?_
      filter_upwards [hψ.isOpen_range.mem_nhds hX] with y hy
      exact (hψ.chartHeight_eq hy).symm
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ => C q.1 l q.2) (g := chartHeight ψ)
      k2 (hC l).continuous.continuousAt
  have hcont : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      chartHeight ψ (C z.1.1 i z.1.2) - chartHeight ψ (C z.2.1 j z.2.2)) ((c, s₁), (c, s₂)) :=
    (ContinuousAt.comp (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1)
        (g := fun q : ℝ × ℝ => chartHeight ψ (C q.1 i q.2)) (hcontH i s₁ h1)
        continuousAt_fst).sub
      (ContinuousAt.comp (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2)
        (g := fun q : ℝ × ℝ => chartHeight ψ (C q.1 j q.2)) (hcontH j s₂ h2)
        continuousAt_snd)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually (lt_mem_nhds (sub_pos.2 hlt)))
  refine ⟨η, hη, fun u u' s s' hu hu' hs hs' => sub_pos.1 (hball (y := ((u, s), (u', s'))) ?_)⟩
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    Real.dist_eq]
  exact max_lt (max_lt hu hs) (max_lt hu' hs')

end Skein.Fibred
