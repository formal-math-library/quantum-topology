import Canon.Lemmas.Port.Topology.Plane.JordanSchoenflies
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Punctured surfaces are connected, circles cut the sphere

Removing finitely many points from a connected open subset of a manifold of dimension at least
two leaves it connected. With the Jordan curve theorem of the plane this shows that a circle in
the two-sphere disconnects it.
-/

noncomputable section

open Set Metric Function
open scoped Topology Manifold

namespace Port

section Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- A ball without its centre is connected in dimension at least two. -/
theorem isPreconnected_ball_diff_center (hE : 1 < Module.rank ℝ E) (c : E) (r : ℝ) :
    IsPreconnected (ball c r \ {c}) := by
  have h : ball c r \ {c} =
      (fun p : ℝ × E => c + p.1 • p.2) '' (Ioo 0 r ×ˢ sphere (0 : E) 1) := by
    ext y
    constructor
    · rintro ⟨hy, hne⟩
      have hy' : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      refine ⟨(‖y - c‖, ‖y - c‖⁻¹ • (y - c)), ⟨⟨hy', by simpa [dist_eq_norm] using hy⟩, ?_⟩, ?_⟩
      · simp [norm_smul, hy'.ne']
      · simp [smul_smul, mul_inv_cancel₀ hy'.ne']
    · rintro ⟨⟨t, v⟩, ⟨⟨ht0, htr⟩, hv⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      refine ⟨by simpa [dist_eq_norm, norm_smul, hv, abs_of_pos ht0] using htr, fun h => ?_⟩
      have h0 : t • v = 0 := by simpa using h
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact ht0.ne' h1
      · simp [h1] at hv
  rw [h]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere hE 0 1)).image _ (by fun_prop)

/-- A connected open subset of a manifold of dimension at least two stays connected when a point
is removed. -/
theorem isPreconnected_diff_singleton [T1Space M] (hE : 1 < Module.rank ℝ E) {U : Set M}
    (hU : IsOpen U) (hc : IsPreconnected U) (x : M) : IsPreconnected (U \ {x}) := by
  rcases em (x ∈ U) with hxU | hxU
  swap
  · rwa [sdiff_singleton_eq_self hxU]
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hn : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) := Filter.inter_mem (e.open_target.mem_nhds
    (e.map_source hx)) ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds
      (hU.mem_nhds (by rwa [e.left_inv hx])))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn
  set W := e.symm '' ball (e x) r with hW
  have hWo : IsOpen W :=
    e.symm.isOpen_image_of_subset_source isOpen_ball (hball.trans inter_subset_left)
  have hxW : x ∈ W := ⟨e x, mem_ball_self hr, e.left_inv hx⟩
  have hWx : IsPreconnected (W \ {x}) := by
    have : W \ {x} = e.symm '' (ball (e x) r \ {e x}) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hne⟩
        exact ⟨z, ⟨hz, fun h => hne (by rw [h]; exact e.left_inv hx)⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun h => hne ((e.right_inv (hball hz).1).symm.trans (congrArg e h))⟩
    rw [this]
    exact (isPreconnected_ball_diff_center hE _ _).image _ (e.symm.continuousOn.mono
      (sdiff_subset.trans (hball.trans inter_subset_left)))
  have hWU : W ⊆ U := by rintro _ ⟨z, hz, rfl⟩; exact (hball hz).2
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsub hdisj
  wlog huW : W \ {x} ⊆ u generalizing u v
  · rcases isPreconnected_iff_subset_of_disjoint.1 hWx u v hu hv
      ((sdiff_subset_sdiff_left hWU).trans hsub) (subset_eq_empty (inter_subset_inter_left _
        (sdiff_subset_sdiff_left hWU)) hdisj) with h | h
    · exact absurd h huW
    · exact (this v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h).symm
  have hv' : IsOpen (v \ {x}) := hv.sdiff isClosed_singleton
  have hcov : U ⊆ (u \ {x} ∪ W) ∪ (v \ {x}) := fun y hy => by
    rcases eq_or_ne y x with rfl | hne
    · exact Or.inl (Or.inr hxW)
    · rcases hsub ⟨hy, hne⟩ with h' | h'
      · exact Or.inl (Or.inl ⟨h', hne⟩)
      · exact Or.inr ⟨h', hne⟩
  have hdis : U ∩ ((u \ {x} ∪ W) ∩ (v \ {x})) = ∅ := by
    rw [eq_empty_iff_forall_notMem] at hdisj ⊢
    rintro y ⟨hy, hyu, hyv, hne⟩
    refine hdisj y ⟨⟨hy, hne⟩, ?_, hyv⟩
    rcases hyu with h' | h'
    · exact h'.1
    · exact huW ⟨h', hne⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hc _ _
    ((hu.sdiff isClosed_singleton).union hWo) hv' hcov hdis with h | h
  · left
    rintro y ⟨hy, hne⟩
    rcases h hy with h' | h'
    · exact h'.1
    · exact huW ⟨h', hne⟩
  · exact absurd (h hxU).2 (by simp)

/-- A connected open subset of a manifold of dimension at least two stays connected when finitely
many points are removed. -/
theorem isPreconnected_diff_finite [T1Space M] (hE : 1 < Module.rank ℝ E) {U s : Set M}
    (hU : IsOpen U) (hc : IsPreconnected U) (hs : s.Finite) : IsPreconnected (U \ s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using hc
  | @insert a s _ hs ih =>
    rw [← union_singleton, ← sdiff_sdiff]
    exact isPreconnected_diff_singleton hE (hU.sdiff hs.isClosed) ih a

end Puncture

end Port

end
