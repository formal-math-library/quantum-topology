/-
Trajectories and a surface in normal position over a diagram.
-/
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Sutured.Decomposition.Adapted
import Canon.Lemmas.Sutured.Decomposition.Outer.NormalPart
import Canon.Lemmas.Sutured.GeneratorSpinc.Trajectory

/-!
# Trajectories crossing a surface in normal position

Let a decomposing surface be in normal position over a region of the surface of a balanced
diagram.  The zeros of the field are off the surface, the field has non-negative normal part along
it, positive in the interior, and the trajectory through a crossing of a lower and an upper circle
meets the surface exactly when the crossing is in the region, and then at one time.

## Main results

* `Sutured.BalancedDiagram.IsAdaptedTo.normalPart_field_nonneg`: the normal part of the field.
* `Sutured.BalancedDiagram.IsAdaptedTo.notMem_carrier_of_field_eq_zero`: the zeros are off it.
* `Sutured.BalancedDiagram.IsAdaptedTo.mem_interior_region`,
  `Sutured.BalancedDiagram.IsAdaptedTo.existsUnique_time`: the crossings of trajectories.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A point of a decomposing surface is interior to the manifold exactly when it is interior to
the surface. -/
theorem DecomposingSurface.tube_mem_interior_iff (S : DecomposingSurface γ) (x : S.Surface) :
    S.tube (x, 0) ∈ (𝓡∂ 3).interior M ↔ x ∈ (𝓡∂ 2).interior S.Surface := by
  rw [← ModelWithCorners.compl_boundary, ← ModelWithCorners.compl_boundary, mem_compl_iff,
    mem_compl_iff, S.isDecomposingTube.2.2.2.1 (x, 0)]

namespace BalancedDiagram

variable {D : BalancedDiagram γ}

omit [CompactSpace M] in
/-- Two integral curves of a smooth field on the segment between `0` and `t` that agree at `t`
agree at `0`. -/
private theorem apply_zero_eq_of_apply_eq {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M))
    {g h : ℝ → M} {t : ℝ} (hg : IsMIntegralCurveOn g v (uIcc 0 t))
    (hh : IsMIntegralCurveOn h v (uIcc 0 t)) (ht : g t = h t) : g 0 = h 0 := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  rcases le_total t 0 with h0 | h0
  · rw [uIcc_of_ge h0] at hg hh
    exact Manifold.eqOn_Icc_of_isMIntegralCurveOn hg hh
      (fun s _ => hv.contMDiffAt.of_le (by simp)) ht (right_mem_Icc.2 h0)
  · rw [uIcc_of_le h0] at hg hh
    have hsub : ∀ s ∈ Icc (-t) 0, s * (-1) ∈ Icc 0 t := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hv' : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        fun q => (⟨q, ((-1 : ℝ) • v) q⟩ : TangentBundle (𝓡∂ 3) M) :=
      hv.const_smul_section
    have := Manifold.eqOn_Icc_of_isMIntegralCurveOn ((hg.comp_mul (-1)).mono hsub)
      ((hh.comp_mul (-1)).mono hsub) (fun s _ => hv'.contMDiffAt.of_le (by simp))
      (by simpa using ht) (right_mem_Icc.2 (neg_nonpos.2 h0))
    simpa using this

/-- A point of a trajectory that is also a point of an integral curve places its starting point on
that curve. -/
theorem inclusion_eq_of_mem_trajectory {p : D.Surface} {t s : ℝ} {c : ℝ → M}
    (hc : IsMIntegralCurve c D.field) (h : (t, c s) ∈ D.trajectory p) :
    D.inclusion p = c (s - t) := by
  obtain ⟨c', hc', hc0, hct⟩ := h
  have h := apply_zero_eq_of_apply_eq D.isGradientLike.1 hc'
    ((hc.comp_add (s - t)).isMIntegralCurveOn _) (by simpa using hct)
  simpa [hc0] using h

namespace IsAdaptedTo

variable {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}

/-- The field crosses the interior of the surface positively. -/
theorem normalPart_field_pos (ha : D.IsAdaptedTo C S) {x : S.Surface}
    (hx : x ∈ (𝓡∂ 2).interior S.Surface) : 0 < S.normalPart x (D.field (S.tube (x, 0))) := by
  have hi := (S.tube_mem_interior_iff x).2 hx
  obtain ⟨p, hp, t, ht⟩ := ha.exists_trajectory _ ⟨⟨(x, 0), rfl, rfl⟩, hi⟩
  obtain ⟨a, hapos, hav⟩ := ha.positive x p hp t ht hi
  rw [← hav, S.normalPart_mfderiv x a]
  exact hapos

/-- Along the surface the field has non-negative normal part. -/
theorem normalPart_field_nonneg (ha : D.IsAdaptedTo C S) (x : S.Surface) :
    0 ≤ S.normalPart x (D.field (S.tube (x, 0))) := by
  have hc : Continuous fun y => S.normalPart y (D.field (S.tube (y, 0))) :=
    S.continuous_normalPart continuous_id
      (D.isGradientLike.1.continuous.comp
        (S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const)))
  exact closure_minimal (fun y hy => (ha.normalPart_field_pos hy).le)
    (isClosed_le continuous_const hc) (((𝓡∂ 2).dense_interior (M := S.Surface)) x)

/-- The zeros of the field are off the surface. -/
theorem notMem_carrier_of_field_eq_zero (ha : D.IsAdaptedTo C S) {q : M} (h0 : D.field q = 0) :
    q ∉ S.carrier := fun hq => by
  obtain ⟨-, -, -, hzero, hlow, hup, -⟩ := D.isGradientLike
  have hqi : q ∈ (𝓡∂ 3).interior M := by
    rcases (hzero q).1 h0 with ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [(hlow k).1.1, (hup k).1.1]
  obtain ⟨p, -, t, ht⟩ := ha.exists_trajectory q ⟨hq, hqi⟩
  have hconst : IsMIntegralCurve (fun _ : ℝ => q) D.field := fun s => by
    show HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun _ : ℝ => q) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (D.field q))
    rw [h0, ContinuousLinearMap.smulRight_zero]
    exact hasMFDerivAt_const q s
  have hp : D.height q = 0 := by
    rw [← inclusion_eq_of_mem_trajectory (s := 0) hconst ht]
    exact (D.range_inclusion.subset ⟨p, rfl⟩).2
  rcases (hzero q).1 h0 with ⟨k, rfl⟩ | ⟨k, rfl⟩
  exacts [(hlow k).2.ne hp, (hup k).2.ne' hp]

/-- A crossing of a lower and an upper circle in the region is in its interior. -/
theorem mem_interior_of_mem_region (ha : D.IsAdaptedTo C S) {p : D.Surface} {i j : Fin D.size}
    (hi : p ∈ range (D.lower i)) (hj : p ∈ range (D.upper j)) (hp : p ∈ C.region) :
    p ∈ interior C.region := by
  by_contra h
  rcases ha.frontier_eq.subset ⟨subset_closure hp, h⟩ with hA | hB
  · exact disjoint_left.1 (ha.disjoint_upper j) hj hA
  · exact disjoint_left.1 (ha.disjoint_lower i) hi hB

variable {p : D.Surface} {c : ℝ → M}

/-- A trajectory through a point of the diagram surface that meets the surface starts in the
interior of the region. -/
theorem mem_interior_region (ha : D.IsAdaptedTo C S) (hc : IsMIntegralCurve c D.field)
    (hc0 : c 0 = D.inclusion p) (hint : ∀ t, c t ∈ (𝓡∂ 3).interior M)
    (hmono : StrictMono (D.height ∘ c)) {s : ℝ} (hs : c s ∈ S.carrier) :
    p ∈ interior C.region := by
  obtain ⟨p', hp', t, ht⟩ := ha.exists_trajectory _ ⟨hs, hint s⟩
  have he := inclusion_eq_of_mem_trajectory hc ht
  have hst : s - t = 0 := hmono.injective <| by
    show D.height (c (s - t)) = D.height (c 0)
    rw [← he, hc0, (D.range_inclusion.subset ⟨p', rfl⟩).2,
      (D.range_inclusion.subset ⟨p, rfl⟩).2]
  rw [hst, hc0] at he
  rwa [← D.isEmbedding.injective he]

/-- A trajectory through the interior of the region crosses the surface at one time. -/
theorem existsUnique_time (ha : D.IsAdaptedTo C S) (hc : IsMIntegralCurve c D.field)
    (hc0 : c 0 = D.inclusion p) (hint : ∀ t, c t ∈ (𝓡∂ 3).interior M)
    (hp : p ∈ interior C.region) :
    ∃! t, c t ∈ S.carrier := by
  obtain ⟨⟨t, q⟩, ⟨⟨c', hc', hc0', hct'⟩, hq⟩, huniq⟩ := ha.existsUnique_crossing p hp
  have hmem : ∀ s, c s ∈ S.carrier → (s, c s) = (t, q) := fun s hs =>
    huniq _ ⟨⟨c, hc.isMIntegralCurveOn _, hc0, rfl⟩, hs, hint s⟩
  refine ⟨t, ?_, fun s hs => (Prod.ext_iff.1 (hmem s hs)).1⟩
  -- the two curves agree at the time of the crossing
  have hct : c t = q := by
    refine Eq.trans ?_ hct'
    have hg : IsMIntegralCurveOn (fun u => c' (u + t)) D.field (uIcc 0 (-t)) :=
      (hc'.comp_add t).mono fun u hu => show u + t ∈ uIcc 0 t by
        rcases le_total t 0 with h0 | h0
        · rw [uIcc_of_le (neg_nonneg.2 h0)] at hu
          rw [uIcc_of_ge h0]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · rw [uIcc_of_ge (neg_nonpos.2 h0)] at hu
          rw [uIcc_of_le h0]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have := apply_zero_eq_of_apply_eq D.isGradientLike.1 hg
      ((hc.comp_add t).isMIntegralCurveOn _) (by simp [hc0, hc0'])
    simpa using this.symm
  show c t ∈ S.carrier
  rw [hct]
  exact hq.1

end IsAdaptedTo

end BalancedDiagram

end Sutured
