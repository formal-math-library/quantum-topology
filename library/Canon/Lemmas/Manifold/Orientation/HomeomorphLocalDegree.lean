/-
The local degree of an orientation-preserving homeomorphism read through differentiable maps.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Topology.LocalDegree

/-!
# Orientation-preserving homeomorphisms between differentiable coordinates

A map of a vector space that is deformed to an affine isomorphism, with the base point the only
point sent to its image, is composed with two differentiable maps.  If the composite of the three
derivatives has positive determinant, the composite map has local degree one.

## Main results

* `isOrientationPreservingAt_comp_of_deformation`: this criterion.
* `IsOrientationPreservingAt.of_segment_ne_zero`: two maps of which one has local degree one and
  which are joined by segments off the origin both have local degree one.
* `IsOrientationPreservingAt.det_pos`: a linear isomorphism of local degree one has positive
  determinant, in any norm.
-/

open Set Filter Metric Module
open scoped Topology

/-- If `g` preserves orientation at `x` and, near `x`, no segment from `g y - g x` to
`g' y - g' x` passes through the origin, then `g'` preserves orientation at `x`. -/
theorem IsOrientationPreservingAt.of_segment_ne_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {g g' : V → V} {x : V}
    (h : IsOrientationPreservingAt g x) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g' y)
    (hne : ∀ᶠ y in 𝓝 x, y ≠ x →
      ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • (g y - g x) + t • (g' y - g' x) ≠ 0) :
    IsOrientationPreservingAt g' x := by
  have hgc := h.eventually_continuousAt
  obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, hom⟩ := h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hgc.and (hc.and hne))
  obtain ⟨φ', ψ', hφ', hψ', hom'⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ hψ hom (min_le_left ε δ)
  have hb : ∀ y ∈ ball x (min ε δ), dist y x < δ := fun y hy =>
    (mem_ball.1 hy).trans_le (min_le_right _ _)
  obtain ⟨a, b, ha, hbb, hab⟩ := NonvanishingHomotopy.exists_homotopic_of_segment
    (S := ball x (min ε δ) \ {x}) (f₀ := fun y => g y - g x) (f₁ := fun y => g' y - g' x)
    (fun y hy => ((hball (hb y hy.1)).1.sub continuousAt_const).continuousWithinAt)
    (fun y hy => ((hball (hb y hy.1)).2.1.sub continuousAt_const).continuousWithinAt)
    (fun t ht y hy => (hball (hb y hy.1)).2.2 hy.2 t ht)
  refine ⟨hc.self_of_nhds, min ε δ, lt_min hε hδ, b, ψ', hbb, hψ', hab.symm.trans ?_⟩
  have : a = φ' := ContinuousMap.ext fun y => Subtype.ext ((ha y).trans (hφ' y).symm)
  rw [this]
  exact hom'

/-- A linear map of nonzero determinant which preserves orientation at the origin has positive
determinant. -/
theorem IsOrientationPreservingAt.det_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : V →L[ℝ] V} (hL : L.det ≠ 0) {x : V}
    (h : IsOrientationPreservingAt L x) : 0 < L.det := by
  refine (lt_or_gt_of_ne hL).resolve_left fun hneg => ?_
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let L' := (e : V →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V))).comp
    (L.comp (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ V)) →L[ℝ] V))
  refine not_isOrientationPreservingAt_of_hasFDerivAt (L := L') L'.hasFDerivAt ?_ (h.conj e)
  exact (LinearMap.det_conj (L : V →ₗ[ℝ] V) e.toLinearEquiv).trans_lt hneg

/-- **Local degree one through differentiable coordinates.**  Let `F : E → E'` be deformed on a
neighbourhood of `a p` to the affine isomorphism with linear part `A`, through maps sending only
`a p` to `F (a p)`, and let `a`, `b` be continuous near the relevant points and differentiable
there, with the derivative of `a` bijective.  If the product `Db ∘ A ∘ Da` has positive
determinant, then `b ∘ F ∘ a` preserves orientation at `p`. -/
theorem isOrientationPreservingAt_comp_of_deformation
    {V E E' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F : E → E'} {a : V → E} {b : E' → V} {p : V} {A : E ≃ₗ[ℝ] E'} {U : Set E} {G : E × ℝ → E'}
    (hU : U ∈ 𝓝 (a p)) (hG : ContinuousOn G (U ×ˢ Icc (0 : ℝ) 1))
    (hGv : ∀ v ∈ U, G (v, 0) = F v ∧ G (v, 1) - F (a p) = A (v - a p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G (v, t) = F (a p) ↔ v = a p)
    {Da : V ≃L[ℝ] E} (ha : HasFDerivAt a (Da : V →L[ℝ] E) p)
    (hac : ∀ᶠ v in 𝓝 p, ContinuousAt a v)
    {Db : E' →L[ℝ] V} (hb : HasFDerivAt b Db (F (a p)))
    (hbc : ∀ᶠ w in 𝓝 (F (a p)), ContinuousAt b w)
    (hdet : 0 < LinearMap.det ((Db : E' →ₗ[ℝ] V) ∘ₗ (A : E →ₗ[ℝ] E') ∘ₗ
      (Da.toLinearEquiv : V →ₗ[ℝ] E))) :
    IsOrientationPreservingAt (b ∘ F ∘ a) p := by
  have : FiniteDimensional ℝ E' := A.finiteDimensional
  let Ac : E ≃L[ℝ] E' := A.toContinuousLinearEquiv
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hp0 : a p ∈ U := mem_of_mem_nhds hU
  have hG0 : ContinuousAt (fun v => Ac.symm (F v)) (a p) := by
    have h1 : ContinuousOn (fun v => G (v, 0)) U :=
      hG.comp (continuousOn_id.prodMk continuousOn_const) fun v hv => ⟨hv, by norm_num⟩
    refine Ac.symm.continuous.continuousAt.comp ((h1.continuousAt hU).congr ?_)
    filter_upwards [hU] with v hv using (hGv v hv).1
  -- the middle map, corrected by `A`, has local degree one
  have hg : IsOrientationPreservingAt (fun v => Ac.symm (F v)) (a p) := by
    refine isOrientationPreservingAt_of_homotopy hG0 hε
      (fun t v => Ac.symm (G (v, t) - F (a p))) ?_ ?_ ?_ ?_
    · refine Ac.symm.continuous.comp_continuousOn (ContinuousOn.sub ?_ continuousOn_const)
      exact hG.comp (continuousOn_snd.prodMk continuousOn_fst) fun q hq => ⟨hball hq.2.1, hq.1⟩
    · intro v hv
      rw [(hGv v (hball hv.1)).1, map_sub]
    · intro v hv
      rw [(hGv v (hball hv.1)).2.1]
      exact A.symm_apply_apply _
    · intro t ht v hv h0
      refine hv.2 (((hGv v (hball hv.1)).2.2 t ht).1 ?_)
      exact sub_eq_zero.1 (Ac.symm.map_eq_zero_iff.1 h0)
  -- the inner map, corrected by its derivative
  have ha' : IsOrientationPreservingAt (fun v => Da.symm (a v)) p := by
    refine isOrientationPreservingAt_of_hasFDerivAt_id ?_ ?_
    · have h1 := (Da.symm : E →L[ℝ] V).hasFDerivAt.comp p ha
      rwa [Da.coe_symm_comp_coe] at h1
    · filter_upwards [hac] with v hv using Da.symm.continuous.continuousAt.comp hv
  have hm : IsOrientationPreservingAt (fun v => Da.symm (Ac.symm (F (Da v)))) (Da.symm (a p)) :=
    hg.conj Da.symm
  -- the outer map
  have hq : Ac (Da (Da.symm (Ac.symm (F (Da (Da.symm (a p))))))) = F (a p) := by simp
  have hb' : IsOrientationPreservingAt (fun v => b (Ac (Da v)))
      (Da.symm (Ac.symm (F (Da (Da.symm (a p)))))) := by
    refine isOrientationPreservingAt_of_hasFDerivAt
      (L := Db.comp ((Ac : E →L[ℝ] E').comp (Da : V →L[ℝ] E))) ?_ ?_ hdet
    · exact HasFDerivAt.comp (g := b) _ (by rw [hq]; exact hb)
        ((Ac : E →L[ℝ] E').comp (Da : V →L[ℝ] E)).hasFDerivAt
    · have hc : Continuous fun v => Ac (Da v) := Ac.continuous.comp Da.continuous
      have hbc' : ∀ᶠ w in 𝓝 (Ac (Da (Da.symm (Ac.symm (F (Da (Da.symm (a p)))))))),
          ContinuousAt b w := by rw [hq]; exact hbc
      filter_upwards [hc.continuousAt.eventually hbc'] with v hv
      exact ContinuousAt.comp (g := b) hv hc.continuousAt
  refine ((IsOrientationPreservingAt.comp (g := fun v => Da.symm (Ac.symm (F (Da v)))) hb' hm).comp
    (g := fun v => Da.symm (a v)) ha').congr (Filter.Eventually.of_forall fun v => ?_)
  simp
