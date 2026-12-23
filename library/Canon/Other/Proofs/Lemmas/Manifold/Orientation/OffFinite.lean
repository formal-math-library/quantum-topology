import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Homeomorphisms smooth off finitely many points

A homeomorphism which is a diffeomorphism preserving orientations off a finite set preserves them
topologically everywhere: the local degree is constant on connected open sets of a chart.

## Main results

* `isTopologicallyOrientationPreserving_of_finite`.
-/

noncomputable section

open Module Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {o : ManifoldOrientation (𝓡 n) M}

/-- Near its centre the preferred chart carries the orientation to the constant one. -/
theorem eventually_preservesOrientationAt_chartAt (x : M) :
    ∀ᶠ y in 𝓝 x, PreservesOrientationAt o (ManifoldOrientation.ofVectorSpace (o.orient x))
      (chartAt (EuclideanSpace ℝ (Fin n)) x) y := by
  filter_upwards [o.eventually_preserves x,
    (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ x)] with y hy hs
  show PreservesOrientation (differential (𝓡 n) (𝓡 n)
    (chartAt (EuclideanSpace ℝ (Fin n)) x) y).toLinearMap
    (o.orient y) (o.orient x)
  rw [differential, mfderiv_chartAt_eq_tangentCoordChange hs]
  exact hy

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T1Space M] [NeZero n] {o' : ManifoldOrientation (𝓡 n) N}

/-- A homeomorphism which, off a finite set, is a local diffeomorphism preserving orientations
preserves them topologically. -/
theorem isTopologicallyOrientationPreserving_of_finite (h : M ≃ₜ N) {P : Set M} (hP : P.Finite)
    (hd : ∀ x ∉ P, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ h x)
    (ho : ∀ x ∉ P, PreservesOrientationAt o o' h x) :
    IsTopologicallyOrientationPreserving o o' h := by
  refine ⟨h.continuous, fun x _ => ?_⟩
  obtain ⟨L, hL⟩ := exists_preservesOrientation (o.orient x) (o'.orient (h x))
  refine ⟨L, hL, ?_⟩
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) (h x)
  set g := fun v => L.symm (c' (h (c.symm v)))
  have hg : (fun v => L.symm (extChartAt (𝓡 n) (h x) (h ((extChartAt (𝓡 n) x).symm v)))) = g := by
    funext v; simp [g, c, c']
  have hx : extChartAt (𝓡 n) x x = c x := by simp [c]
  rw [hg, hx]
  -- A neighbourhood of `x` with all that is needed.
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1
    (((c.open_source.eventually_mem (mem_chart_source _ x)).and
      (h.continuous.continuousAt.eventually (c'.open_source.eventually_mem
        (mem_chart_source _ (h x))))).and
      ((eventually_preservesOrientationAt_chartAt (o := o) x).and
        (h.continuous.continuousAt.eventually
          (eventually_preservesOrientationAt_chartAt (o := o') (h x)))))
  have hev : c.target ∩ c.symm ⁻¹' (W ∩ (P \ {x})ᶜ) ∈ 𝓝 (c x) := by
    refine inter_mem (c.open_target.mem_nhds (c.map_source (mem_chart_source _ x))) ?_
    refine (c.continuousAt_symm (c.map_source (mem_chart_source _ x))).preimage_mem_nhds ?_
    rw [c.left_inv (mem_chart_source _ x)]
    exact inter_mem (hWo.mem_nhds hxW)
      ((hP.sdiff.isClosed.isOpen_compl).mem_nhds fun hh => hh.2 rfl)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hmem : ∀ v ∈ ball (c x) R, v ∈ c.target ∧ c.symm v ∈ W := fun v hv =>
    ⟨(hball hv).1, (hball hv).2.1⟩
  have hc : ContinuousOn g (ball (c x) R) :=
    (L.symm.continuous.comp_continuousOn (c'.continuousOn.comp
      (h.continuous.comp_continuousOn (c.continuousOn_symm.mono fun v hv => (hmem v hv).1))
      fun v hv => (hW _ (hmem v hv).2).1.2))
  have hi : InjOn g (ball (c x) R) := fun v hv w hw e => by
    have e' := h.injective (c'.injOn (hW _ (hmem v hv).2).1.2 (hW _ (hmem w hw).2).1.2
      (L.symm.injective e))
    exact c.symm.injOn (hmem v hv).1 (hmem w hw).1 e'
  -- A point of the chart other than the centre.
  set u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (R / 2)
  have hu : ‖u‖ = R / 2 := by simp [u, abs_of_pos hR]
  set q := c x + u
  have hq : q ∈ ball (c x) R := by
    rw [mem_ball, dist_eq_norm]; simp [q, hu]; linarith
  have hy : c.symm q ∉ P := fun hh => (hball hq).2.2 ⟨hh, fun e => by
    have := congrArg c (mem_singleton_iff.1 e)
    rw [c.right_inv (hmem q hq).1] at this
    simp [q] at this
    rw [this] at hu
    simp at hu
    linarith⟩
  obtain ⟨⟨hys, hys'⟩, hyo, hyo'⟩ := hW _ (hmem q hq).2
  set oE := ManifoldOrientation.ofVectorSpace (o.orient x)
  set oF := ManifoldOrientation.ofVectorSpace (o'.orient (h x))
  have hcd : ∀ {z}, z ∈ c.source → MDifferentiableAt (𝓡 n) (𝓡 n) c z := fun hz =>
    mdifferentiableAt_atlas (I := 𝓡 n) (chart_mem_atlas _ x) hz
  have hcd' : MDifferentiableAt (𝓡 n) (𝓡 n) c' (h (c.symm q)) :=
    mdifferentiableAt_atlas (I := 𝓡 n) (chart_mem_atlas _ (h x)) hys'
  have hcsd : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm q :=
    mdifferentiableAt_atlas_symm (I := 𝓡 n) (chart_mem_atlas _ x) (hmem q hq).1
  have hsymm : PreservesOrientationAt oE o c.symm q := by
    have := hyo.of_comp_right ((preservesOrientationAt_id (o := o) (c.symm q)).congr
      (eventually_of_mem (c.open_source.mem_nhds hys) fun z hz => c.left_inv hz))
      ((c.right_inv (hmem q hq).1).symm ▸ hcsd) (hcd hys)
    rwa [c.right_inv (hmem q hq).1] at this
  have hd1 : MDifferentiableAt (𝓡 n) (𝓡 n) h (c.symm q) :=
    (hd _ hy).mdifferentiableAt (by simp)
  have hcomp : PreservesOrientationAt oE oF (c' ∘ (h ∘ c.symm)) q :=
    PreservesOrientationAt.comp (g := c') (f := h ∘ c.symm) hyo'
      (PreservesOrientationAt.comp (g := h) (f := c.symm) (ho _ hy) hsymm hd1 hcsd) hcd'
      (hd1.comp q hcsd)
  have hLd : MDifferentiableAt (𝓡 n) (𝓡 n) L.symm ((c' ∘ (h ∘ c.symm)) q) :=
    L.symm.differentiableAt.mdifferentiableAt
  have hgo : PreservesOrientationAt oE oE g q := by
    refine PreservesOrientationAt.comp (g := L.symm) (o' := oF) ?_ hcomp hLd
      (hcd'.comp q (hd1.comp q hcsd))
    show PreservesOrientation (differential (𝓡 n) (𝓡 n) L.symm _).toLinearMap
      (o'.orient (h x)) (o.orient x)
    rw [differential, mfderiv_eq_fderiv, L.symm.fderiv]
    exact hL.symm fun y => L.apply_symm_apply y
  have hgd : DifferentiableAt ℝ g q :=
    mdifferentiableAt_iff_differentiableAt.1 (hLd.comp q (hcd'.comp q (hd1.comp q hcsd)))
  have hgo' : PreservesOrientation (fderiv ℝ g q).toLinearMap (o.orient x) (o.orient x) := by
    have := hgo
    unfold PreservesOrientationAt differential at this
    rwa [mfderiv_eq_fderiv] at this
  let D : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective (fderiv ℝ g q).toLinearMap hgo'.bijective).toContinuousLinearEquiv
  have hD : (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ g q := rfl
  have hdeg : IsOrientationPreservingAt g q :=
    (isOrientationPreservingAt_iff_det_pos (L := D) (hD ▸ hgd.hasFDerivAt)
      (eventually_of_mem (isOpen_ball.mem_nhds hq) fun v hv =>
        hc.continuousAt (isOpen_ball.mem_nhds hv))).2
      (hD ▸ (preservesOrientation_self_iff_det_pos _ _).1 hgo')
  rw [isOrientationPreservingAt_iff] at hdeg ⊢
  exact (hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball _ _).isPreconnected hc hi
    hq (mem_ball_self hR)).1 hdeg

end Canon
