/-
Systems of arcs in the thickened ball with the same end points are homotopic.
-/
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Manifold.Models.ClosedBall

/-!
# Arcs in a thickened ball are homotopic

The thickened ball `Dⁿ × [0, 1]` is convex, so two systems of arcs in it with the same end
points are homotopic relative to the end points, along straight segments.

## Main results

* `Clasper.diskSegment`: the point dividing the segment between two points of `Dⁿ × [0, 1]` in
  a given ratio.
* `Clasper.curveHomotopic_closedBall`: two continuous systems of arcs in `Dⁿ × [0, 1]`, without
  closed curves, that have the same end points are homotopic relative to the end points.
-/

namespace Clasper

open Set

/-- The point `(1 - u) p + u q` of the thickened ball `Dⁿ × [0, 1]`, for two of its points `p`,
`q` and `u` in `[0, 1]`. -/
noncomputable def diskSegment (n : ℕ) (u : unitInterval)
    (p q : Manifold.ClosedBall n × unitInterval) : Manifold.ClosedBall n × unitInterval :=
  (Manifold.ClosedBall.mk ((1 - (u : ℝ)) • p.1.val + (u : ℝ) • q.1.val)
      (mem_closedBall_zero_iff.1 ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (mem_closedBall_zero_iff.2 p.1.norm_val_le) (mem_closedBall_zero_iff.2 q.1.norm_val_le)
        (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel 1 (u : ℝ)))),
    ⟨(1 - (u : ℝ)) * p.2 + (u : ℝ) * q.2,
      (convex_Icc (0 : ℝ) 1) p.2.2 q.2.2 (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel 1 (u : ℝ))⟩)

theorem diskSegment_zero (n : ℕ) (p q : Manifold.ClosedBall n × unitInterval) :
    diskSegment n 0 p q = p := by
  refine Prod.ext (Manifold.ClosedBall.ext ?_) (Subtype.ext ?_)
  · simp [diskSegment, Manifold.ClosedBall.val_mk]
  · simp [diskSegment]

theorem diskSegment_one (n : ℕ) (p q : Manifold.ClosedBall n × unitInterval) :
    diskSegment n 1 p q = q := by
  refine Prod.ext (Manifold.ClosedBall.ext ?_) (Subtype.ext ?_)
  · simp [diskSegment, Manifold.ClosedBall.val_mk]
  · simp [diskSegment]

theorem diskSegment_self (n : ℕ) (u : unitInterval) (p : Manifold.ClosedBall n × unitInterval) :
    diskSegment n u p p = p := by
  refine Prod.ext (Manifold.ClosedBall.ext ?_) (Subtype.ext ?_)
  · simp only [diskSegment, Manifold.ClosedBall.val_mk]
    rw [← add_smul, sub_add_cancel, one_smul]
  · simp only [diskSegment]
    ring

theorem continuous_diskSegment (n : ℕ) :
    Continuous fun z : unitInterval × (Manifold.ClosedBall n × unitInterval) ×
      (Manifold.ClosedBall n × unitInterval) => diskSegment n z.1 z.2.1 z.2.2 := by
  have hu : Continuous fun z : unitInterval × (Manifold.ClosedBall n × unitInterval) ×
      (Manifold.ClosedBall n × unitInterval) => ((z.1 : unitInterval) : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous fun z : unitInterval × (Manifold.ClosedBall n × unitInterval) ×
      (Manifold.ClosedBall n × unitInterval) => z.2.1.1.val :=
    Manifold.ClosedBall.continuous_val.comp (continuous_fst.comp (continuous_fst.comp
      continuous_snd))
  have hq : Continuous fun z : unitInterval × (Manifold.ClosedBall n × unitInterval) ×
      (Manifold.ClosedBall n × unitInterval) => z.2.2.1.val :=
    Manifold.ClosedBall.continuous_val.comp (continuous_fst.comp (continuous_snd.comp
      continuous_snd))
  have hp2 : Continuous fun z : unitInterval × (Manifold.ClosedBall n × unitInterval) ×
      (Manifold.ClosedBall n × unitInterval) => ((z.2.1.2 : unitInterval) : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
  have hq2 : Continuous fun z : unitInterval × (Manifold.ClosedBall n × unitInterval) ×
      (Manifold.ClosedBall n × unitInterval) => ((z.2.2.2 : unitInterval) : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  refine Continuous.prodMk ?_ ?_
  · refine Manifold.ClosedBall.isEmbedding_val.continuous_iff.2 ?_
    exact ((continuous_const.sub hu).smul hp).add (hu.smul hq)
  · exact Continuous.subtype_mk (((continuous_const.sub hu).mul hp2).add (hu.mul hq2)) _

/-- Two continuous systems of arcs in the thickened ball `Dⁿ × [0, 1]`, without closed curves,
that have the same end points are homotopic relative to the end points: move each point along
the straight segment. -/
theorem curveHomotopic_closedBall {n a : ℕ}
    {S S' : CurveParam a 0 → Manifold.ClosedBall n × unitInterval}
    (hS : Continuous S) (hS' : Continuous S')
    (h0 : ∀ i, S (Sum.inl (i, 0)) = S' (Sum.inl (i, 0)))
    (h1 : ∀ i, S (Sum.inl (i, 1)) = S' (Sum.inl (i, 1))) : CurveHomotopic S S' := by
  refine ⟨fun s x => diskSegment n (Set.projIcc 0 1 zero_le_one s) (S x) (S' x), ?_, ?_, ?_,
    fun s i => ⟨?_, ?_⟩, ?_⟩
  · have hproj : Continuous fun z : ℝ × CurveParam a 0 =>
        Set.projIcc (0 : ℝ) 1 zero_le_one z.1 := continuous_projIcc.comp continuous_fst
    exact (continuous_diskSegment n).comp (hproj.prodMk
      ((hS.comp continuous_snd).prodMk (hS'.comp continuous_snd)))
  · funext x
    show diskSegment n (Set.projIcc 0 1 zero_le_one 0) (S x) (S' x) = S x
    rw [Set.projIcc_left]
    exact diskSegment_zero n _ _
  · funext x
    show diskSegment n (Set.projIcc 0 1 zero_le_one 1) (S x) (S' x) = S' x
    rw [Set.projIcc_right]
    exact diskSegment_one n _ _
  · show diskSegment n _ (S (Sum.inl (i, 0))) (S' (Sum.inl (i, 0))) = S (Sum.inl (i, 0))
    rw [← h0 i]
    exact diskSegment_self n _ _
  · show diskSegment n _ (S (Sum.inl (i, 1))) (S' (Sum.inl (i, 1))) = S (Sum.inl (i, 1))
    rw [← h1 i]
    exact diskSegment_self n _ _
  · rintro s x y (⟨rfl⟩ | ⟨h, -⟩)
    · rfl
    · rename_i p q
      exact p.1.elim0

end Clasper
