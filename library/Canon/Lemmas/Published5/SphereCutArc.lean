/-
Straight arcs of ribbon graphs in bordisms.
-/
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Published5.SphereSum

/-!
# Straight arcs of ribbon graphs in bordisms

* `CGP.CobordismGraph.tangent_ne_zero`: the ribbons of a graph in a bordism are immersed.
* `Published5.IsSphereSum.IsArc.mem_support_iff`: the points of the graph in a ball that holds a
  straight arc.
* `Published5.IsSphereSum.IsArc.exists_diameter`: the closed unit ball meets the graph in a
  diameter.
-/

open CGP Metric QuantumGroup.UnrolledSl2 RibbonGraphB Set
open scoped ContDiff Manifold

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- The tangent vectors of the ribbons of a graph in a bordism are not zero. -/
theorem CGP.CobordismGraph.tangent_ne_zero {T : CobordismGraph (S := S) (S' := S') W}
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r} (hz : z ∈ T.figure.1) : z.2.1 ≠ 0 := by
  have hfe : T.figure.1 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 := Prod.fst_iSup _
  obtain ⟨h, _, ⟨⟨k, s, hs, a, ha, b, -, c, rfl⟩, hc⟩, rfl⟩ := mem_iUnion.1 (hfe.subset hz)
  have hq : T.diagram.strand k s ∈ T.nhd :=
    T.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨k, s, hs, rfl⟩), hc⟩
  obtain ⟨A, hA, -⟩ := T.preservesAt_chart h (T.diagram.strand k s) hq
  refine fun h0 => smul_ne_zero (mul_ne_zero ha.ne' ?_)
    ((T.diagram.framing_independent k s hs).ne_zero 0)
    (A.injective ((hA _).trans (h0.trans (map_zero A).symm)))
  cases T.diagram.graph.dir k <;> simp [outward]

namespace Published5.IsSphereSum.IsArc

variable {T : CobordismGraph (S := S) (S' := S') W} {i : EuclideanSpace ℝ (Fin 3) → W.carrier}
  {V : WeightModuleB r} {p v : EuclideanSpace ℝ (Fin 3)}

/-- The direction of an arc of a graph in a bordism is not zero. -/
theorem direction_ne_zero (h : IsArc i T.figure (some V) p v) : p ≠ 0 := by
  rintro rfl
  refine CobordismGraph.tangent_ne_zero
    (h.1.superset ⟨_, ⟨V, rfl, 0, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩).1 ?_
  exact (congrArg (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) i _) (smul_zero (1 : ℝ))).trans (map_zero _)

/-- In a ball that holds a straight arc, the points of the graph are those of the arc. -/
theorem mem_support_iff (h : IsArc i T.figure (some V) p v)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ i) (hinj : Function.Injective i)
    {x : EuclideanSpace ℝ (Fin 3)} : i x ∈ T.support ↔ ∃ t : ℝ, x = t • p := by
  have hint : i x ∉ (𝓡∂ (2 + 1)).boundary W.carrier := fun hb =>
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      (((hi x).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  rw [CobordismGraph.support, T.iUnion_chart_image_support_eq]
  constructor
  · rintro (((⟨z, hz, hzx⟩ | hx) | ⟨y, -, hy⟩) | ⟨y, -, hy⟩)
    · obtain ⟨_, ⟨Y, -, t, a, -, b, -, c, rfl⟩, rfl⟩ := h.1.subset ⟨hz, x, hzx.symm⟩
      exact ⟨t, (hinj hzx).symm⟩
    · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
      exact absurd ⟨x, rfl⟩ (disjoint_left.1 (h.2 w hw) hx)
    · exact absurd (hy ▸ BordismB.inEnd_mem_boundary _ y) hint
    · exact absurd (hy ▸ BordismB.outEnd_mem_boundary _ y) hint
  · rintro ⟨t, rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨_, (h.1.superset
      ⟨_, ⟨V, rfl, t, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩).1, rfl⟩))

/-- In a ball that holds a straight arc, the closed unit ball meets the graph in a diameter, which
has the colour of the arc. -/
theorem exists_diameter (h : IsArc i T.figure (some V) p v)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ i) (hinj : Function.Injective i) :
    ∃ e ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      {x ∈ closedBall 0 1 | i x ∈ T.support} = segment ℝ (-e) e ∧
        ∀ z ∈ T.figure.1, z.1 ∈ i '' closedBall 0 1 → z.2.2.2 = V := by
  have hp : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 h.direction_ne_zero
  have he : ‖‖p‖⁻¹ • p‖ = 1 := norm_smul_inv_norm h.direction_ne_zero
  refine ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.2 he, Set.ext fun x => ?_, ?_⟩
  · constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨t, rfl⟩ := (h.mem_support_iff hi hinj).1 hx'
      have ht : |t * ‖p‖| ≤ 1 := by
        simpa [norm_smul, abs_mul] using hx
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      refine ⟨(1 - t * ‖p‖) / 2, (1 + t * ‖p‖) / 2, by linarith, by linarith, by ring, ?_⟩
      rw [smul_neg, ← neg_smul, ← add_smul, smul_smul]
      congr 1
      field_simp
      ring
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have hx : a • -(‖p‖⁻¹ • p) + b • ‖p‖⁻¹ • p = (b - a) • ‖p‖⁻¹ • p := by module
      rw [hx]
      refine ⟨?_, (h.mem_support_iff hi hinj).2 ⟨(b - a) * ‖p‖⁻¹, smul_smul _ _ _⟩⟩
      rw [mem_closedBall_zero_iff, norm_smul, he, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  · rintro z hz ⟨x, -, hxz⟩
    obtain ⟨_, ⟨Y, hY, t, a, -, b, -, c, rfl⟩, rfl⟩ := h.1.subset ⟨hz, x, hxz⟩
    exact (Option.mem_some_iff.1 hY).symm

end Published5.IsSphereSum.IsArc
