import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Reading a manifold in another model space

If a homeomorphism `h : H ≃ₜ H'` of model spaces covers a linear equivalence `e : E ≃L E'` of the
model vector spaces of `I` and `J`, then every manifold on `(E, H)` is one on `(E', H')`: the
charts are followed by `h`. For instance a product of Euclidean spaces becomes a Euclidean space.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']

/-- The space `M` with its charts followed by the homeomorphism `h` of model spaces. -/
def ChartTransport (_h : H ≃ₜ H') (M : Type*) : Type _ := M

namespace ChartTransport

variable {h : H ≃ₜ H'} {M : Type*}

/-- The point of the transported manifold given by a point of `M`. -/
def mk (h : H ≃ₜ H') : M ≃ ChartTransport h M := Equiv.refl M

instance [TopologicalSpace M] : TopologicalSpace (ChartTransport h M) :=
  inferInstanceAs (TopologicalSpace M)

instance [TopologicalSpace M] [T2Space M] : T2Space (ChartTransport h M) :=
  inferInstanceAs (T2Space M)

instance [TopologicalSpace M] [CompactSpace M] : CompactSpace (ChartTransport h M) :=
  inferInstanceAs (CompactSpace M)

instance [TopologicalSpace M] [ConnectedSpace M] : ConnectedSpace (ChartTransport h M) :=
  inferInstanceAs (ConnectedSpace M)

instance [IsEmpty M] : IsEmpty (ChartTransport h M) :=
  inferInstanceAs (IsEmpty M)

instance [TopologicalSpace M] [ChartedSpace H M] : ChartedSpace H' (ChartTransport h M) where
  atlas := (fun c : OpenPartialHomeomorph M H => c.trans h.toOpenPartialHomeomorph) '' atlas H M
  chartAt x := (chartAt H (show M from x)).trans h.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source H (show M from x), mem_univ _⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas H (show M from x), rfl⟩

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {e : E ≃L[ℝ] E'}

theorem range_eq (hJ : ∀ x, J (h x) = e (I x)) : range J = e '' range I := by
  rw [← range_comp, ← EquivLike.range_comp (f := J) h]
  exact congrArg range (funext hJ)

theorem symm_apply (hJ : ∀ x, J (h x) = e (I x)) {y : E'} (hy : y ∈ range J) :
    J.symm y = h (I.symm (e.symm y)) := by
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨x, rfl⟩ := h.surjective z
  rw [J.left_inv, hJ, e.symm_apply_apply, I.left_inv]

variable [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The transported manifold is a manifold. -/
theorem isManifold [IsManifold I n M] (hJ : ∀ x, J (h x) = e (I x)) :
    IsManifold J n (ChartTransport h M) := by
  refine isManifold_of_contDiffOn J n (ChartTransport h M) ?_
  rintro _ _ ⟨c₁, h₁, rfl⟩ ⟨c₂, h₂, rfl⟩
  have hc := ((contDiffGroupoid n I).compatible h₁ h₂).1
  have hmap : MapsTo e.symm
      (J.symm ⁻¹' ((c₁.trans h.toOpenPartialHomeomorph).symm.trans
        (c₂.trans h.toOpenPartialHomeomorph)).source ∩ range J)
      (I.symm ⁻¹' (c₁.symm.trans c₂).source ∩ range I) := by
    rintro y ⟨hy, hr⟩
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, symm_apply hJ hr] at hy
      simpa [OpenPartialHomeomorph.trans_source] using hy
    · rw [range_eq hJ] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      rwa [e.symm_apply_apply]
  refine (e.contDiff.comp_contDiffOn (hc.comp e.symm.contDiff.contDiffOn hmap)).congr ?_
  rintro y ⟨hy, hr⟩
  rw [comp_apply, comp_apply, symm_apply hJ hr]
  change J (h (c₂ (c₁.symm (h.symm (h (I.symm (e.symm y))))))) = _
  rw [h.symm_apply_apply, hJ]
  rfl

/-- The identity from a manifold to its transport is a diffeomorphism. -/
def diffeomorph [IsManifold I n M] (hJ : ∀ x, J (h x) = e (I x)) :
    M ≃ₘ^n⟮I, J⟯ ChartTransport h M where
  toEquiv := mk h
  contMDiff_toFun x := by
    refine contMDiffWithinAt_iff'.2 ⟨continuous_id.continuousWithinAt, ?_⟩
    refine e.contDiff.contDiffWithinAt.congr_of_mem (fun y hy ↦ ?_) ?_
    · change J (h (chartAt H x ((extChartAt I x).symm y))) = e y
      rw [hJ]
      exact congrArg e ((extChartAt I x).right_inv hy.1)
    · refine ⟨(extChartAt I x).map_source (mem_extChartAt_source x), ?_⟩
      rw [mem_preimage, extChartAt_to_inv]
      exact ⟨mem_univ _, mem_extChartAt_source (I := J) (mk h x)⟩
  contMDiff_invFun x := by
    refine contMDiffWithinAt_iff'.2 ⟨continuous_id.continuousWithinAt, ?_⟩
    refine e.symm.contDiff.contDiffWithinAt.congr_of_mem (fun y hy ↦ ?_) ?_
    · obtain ⟨ht, hr⟩ : J.symm y ∈ ((chartAt H (show M from x)).trans
          h.toOpenPartialHomeomorph).target ∧ y ∈ range J := by
        have := hy.1
        rw [extChartAt_target] at this
        exact this
      change I (chartAt H (show M from x)
        ((chartAt H (show M from x)).symm (h.symm (J.symm y)))) = e.symm y
      rw [symm_apply hJ hr, h.symm_apply_apply,
        (chartAt H (show M from x)).right_inv (by simpa [symm_apply hJ hr] using ht)]
      refine I.right_inv ?_
      rw [range_eq hJ] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      rwa [e.symm_apply_apply]
    · refine ⟨(extChartAt J x).map_source (mem_extChartAt_source (I := J) x), ?_⟩
      rw [mem_preimage, extChartAt_to_inv]
      exact ⟨mem_univ _, mem_extChartAt_source (I := I) ((mk h).symm x)⟩

@[simp]
theorem diffeomorph_apply [IsManifold I n M] (hJ : ∀ x, J (h x) = e (I x)) (x : M) :
    (diffeomorph (n := n) hJ x : ChartTransport h M) = mk h x :=
  rfl

end ChartTransport

end Canon
