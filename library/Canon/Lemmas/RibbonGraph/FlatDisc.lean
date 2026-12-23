/-
Flat discs across a ribbon of a drawing, as embedded discs of the manifold.
-/
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Flat discs across a ribbon of a drawing

A flat disc of space, inside the domain of a drawing of a ribbon graph, which meets the diagram
only at its centre, a point of a ribbon, is carried by the embedding of the drawing to an
embedded disc of the manifold, crossed once by the graph.

* `RibbonGraphB.mem_closedBall_iff_sq_add_sq_le_one`: the closed unit disc of the complex plane,
  in real coordinates.
* `RibbonGraphB.InManifold.Drawing.exists_embedding_of_flatDisc`: the embedding of a
  neighbourhood of the flat unit disc that a flat disc across a ribbon of a drawing and a third
  vector, which forms a right-handed basis with its two radii, determine.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The closed unit disc of the complex plane in real coordinates: `w` lies in it exactly when
`(re w)² + (im w)² ≤ 1`. -/
theorem mem_closedBall_iff_sq_add_sq_le_one (w : ℂ) :
    w ∈ Metric.closedBall (0 : ℂ) 1 ↔ w.re ^ 2 + w.im ^ 2 ≤ 1 := by
  have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [mem_closedBall_zero_iff, ← h1]
  exact (sq_le_one_iff₀ (norm_nonneg w)).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

namespace InManifold

/-- **Flat discs are embedded discs.**  Let the flat disc `{p + x u + y v : x² + y² ≤ 1}` lie in
the domain of a drawing and meet the diagram only at its centre `p`, the point of parameter `s`
of the ribbon `ρ`, and let `n` be a vector such that `(u, v, n)` is a right-handed basis of
space.  Then the embedding of the drawing, after the affine map `q ↦ p + q₁ u + q₂ v + q₃ n` of
space, is an orientation-preserving embedding `β` of an open set that contains the flat unit
disc; the image of the flat unit disc meets the graph only at `β 0`; and whenever `c n` is the
velocity of the ribbon in its direction, the point `β 0` with the image of `(0, 0, c)` under the
differential of `β` as its tangent vector is a coloured point of the graph, for the colour of
the ribbon. -/
theorem Drawing.exists_embedding_of_flatDisc (P : Drawing C o)
    (ρ : Fin P.diagram.graph.ribbons) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {u v n : ℝ × ℝ × ℝ}
    (hdisc : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      P.diagram.strand ρ s + x • u + y • v ∈ P.diagram.support → x = 0 ∧ y = 0)
    (hnhd : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → P.diagram.strand ρ s + x • u + y • v ∈ P.nhd)
    (hdet : 0 < det3 u v n) :
    ∃ (N : Set (ℝ × ℝ × ℝ)) (β : ℝ × ℝ × ℝ → M), IsOpen N ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1, (w.re, w.im, 0) ∈ N) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β N ∧ InjOn β N ∧
      (∀ p ∈ N,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ P.graph.support → w = 0) ∧
      (∀ x y : ℝ, β (x, y, 0) = P.chart (P.diagram.strand ρ s + x • u + y • v)) ∧
      ∀ c : ℝ, c • n = outward (P.diagram.graph.dir ρ) • deriv (P.diagram.strand ρ) s →
        ∃ ν : TangentSpace I (β 0),
          (⟨β 0, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 (0, 0, c), ν, P.diagram.colouring.ribbon ρ⟩ :
            Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ P.graph.strands := by
  set p : ℝ × ℝ × ℝ := P.diagram.strand ρ s with hp
  set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => p + frameMap u v n q with hA
  have hAdisc : ∀ x y : ℝ, A (x, y, 0) = p + x • u + y • v := by
    intro x y
    simp only [hA, frameMap_apply, zero_smul, add_zero]
    rw [add_assoc]
  have hAc : ContDiff ℝ ∞ A := contDiff_const.add (frameMap u v n).contDiff
  have hA0 : A 0 = p := by simp [hA]
  have hpn : p ∈ P.nhd := by
    have := hnhd 0 0 (by norm_num)
    simpa using this
  have hAd : ∀ q, fderiv ℝ A q = frameMap u v n := by
    intro q
    rw [hA, fderiv_const_add]
    exact (frameMap u v n).fderiv
  have hchart : ∀ q ∈ A ⁻¹' P.nhd, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (A q) :=
    fun q hq => (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hq)).mdifferentiableAt
      (by simp)
  refine ⟨A ⁻¹' P.nhd, P.chart ∘ A, P.isOpen_nhd.preimage hAc.continuous, ?_, ?_, ?_, ?_, ?_,
    fun x y => congrArg P.chart (hAdisc x y), ?_⟩
  · intro w hw
    show A (w.re, w.im, 0) ∈ P.nhd
    rw [hAdisc]
    exact hnhd _ _ ((mem_closedBall_iff_sq_add_sq_le_one w).1 hw)
  · exact P.contMDiffOn_chart.comp hAc.contMDiff.contMDiffOn fun q hq => hq
  · intro q hq q' hq' hqq
    exact injective_add_frameMap p hdet (P.injOn_chart hq hq' hqq)
  · intro q hq
    exact (P.preservesAt_chart (A q) hq).comp (preservesAt_add_frameMap p hdet q) (hchart q hq)
      (hAc.differentiable (by simp) q).mdifferentiableAt
  · intro w hw hmem
    have hw' := (mem_closedBall_iff_sq_add_sq_le_one w).1 hw
    have hmem' : P.chart (A (w.re, w.im, 0)) ∈ P.graph.support := hmem
    rw [hAdisc] at hmem'
    obtain ⟨h1, h2⟩ := hdisc _ _ hw' ((P.chart_mem_support_iff (hnhd _ _ hw')).1 hmem')
    exact Complex.ext h1 h2
  · intro c hc
    have hz₀ : (P.diagram.strand ρ s, ((1 : ℝ) * outward (P.diagram.graph.dir ρ)) •
        deriv (P.diagram.strand ρ) s, (1 : ℝ) • P.diagram.framing ρ s +
        (0 : ℝ) • deriv (P.diagram.strand ρ) s, P.diagram.colouring.ribbon ρ) ∈
        P.diagram.figure.1 :=
      ⟨ρ, s, ⟨hs.1.le, hs.2.le⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    have hd : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (P.chart ∘ A) 0 (0, 0, c) : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand ρ s)
          (((1 : ℝ) * outward (P.diagram.graph.dir ρ)) • deriv (P.diagram.strand ρ) s) := by
      rw [mfderiv_comp_apply_of_eq hA0
        ((P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hpn)).mdifferentiableAt
          (by simp)) (hAc.differentiable (by simp) 0), hAd, frameMap_apply]
      simp only [zero_smul, zero_add, one_mul, hc]
      rfl
    refine ⟨(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand ρ s)
      ((1 : ℝ) • P.diagram.framing ρ s + (0 : ℝ) • deriv (P.diagram.strand ρ) s) : E), ?_⟩
    refine ⟨_, hz₀, ?_⟩
    exact sigma_tangent_ext (congrArg P.chart hA0.symm) (Prod.ext hd.symm rfl)

end InManifold

end RibbonGraphB
