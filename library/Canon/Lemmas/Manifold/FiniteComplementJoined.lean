/-
Removing finitely many points from a manifold of dimension at least two keeps components joined.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Joining points in the complement of a finite set

In a space modelled on a real normed space of dimension at least two, two points outside a
finite set which lie in one connected component are joined by a path outside the finite set.

## Main results

* `Manifold.joinedIn_compl_finite`: the statement above.
-/

open Set Filter Topology Metric

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A punctured open ball around the centre is path connected in dimension at least two. -/
private theorem isPathConnected_ball_diff_center (hE : 1 < Module.rank ℝ E) (c : E) {δ : ℝ}
    (hδ : 0 < δ) : IsPathConnected (ball c δ \ {c}) := by
  have h : ball c δ \ {c} =
      (fun p : ℝ × E => c + p.1 • p.2) '' (Ioo 0 δ ×ˢ sphere (0 : E) 1) := by
    ext z
    constructor
    · rintro ⟨hz, hzc⟩
      have hne : z - c ≠ 0 := sub_ne_zero.2 hzc
      rw [mem_ball, dist_eq_norm] at hz
      refine ⟨(‖z - c‖, ‖z - c‖⁻¹ • (z - c)), ⟨⟨norm_pos_iff.2 hne, hz⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
      · simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne)]
    · rintro ⟨⟨t, v⟩, ⟨⟨ht0, ht⟩, hv⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
          Real.norm_of_nonneg ht0.le]
        exact ht
      · intro h0
        have h1 : t • v = 0 := by simpa using h0
        rcases smul_eq_zero.1 h1 with h2 | h2
        · exact ht0.ne' h2
        · simp [h2] at hv
  rw [h]
  exact (((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 hδ)).prod
    (isPathConnected_sphere hE 0 zero_le_one)).image (by fun_prop)

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace E M]

/-- In a space modelled on a real normed space of dimension at least two, a point outside a
finite set `F` is joined outside `F` to every point of its connected component outside `F`. -/
theorem joinedIn_compl_finite (hE : 1 < Module.rank ℝ E) {F : Set M} (hF : F.Finite) {x y : M}
    (hx : x ∉ F) (hy : y ∉ F) (hxy : y ∈ connectedComponent x) : JoinedIn Fᶜ x y := by
  -- a neighbourhood of each point, punctured and path connected in the complement of `F`
  have hnhd : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U \ {p} ⊆ Fᶜ ∧
      IsPathConnected (U \ {p}) ∧ IsPathConnected U := by
    intro p
    set e := chartAt E p
    have hep : p ∈ e.source := mem_chart_source E p
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (F \ {p})ᶜ) :=
      e.isOpen_inter_preimage_symm (hF.subset sdiff_subset).isClosed.isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen (e p)
      ⟨e.map_source hep, by simp [e.left_inv hep]⟩
    have hinj : InjOn e.symm (ball (e p) δ) := e.symm.injOn.mono fun z hz => (hball hz).1
    have hp : e.symm '' (ball (e p) δ \ {e p}) = e.symm '' ball (e p) δ \ {p} := by
      rw [hinj.image_sdiff, inter_eq_right.2 (singleton_subset_iff.2 (mem_ball_self hδ)),
        image_singleton, e.left_inv hep]
    refine ⟨e.symm '' ball (e p) δ, e.isOpen_image_symm_of_subset_target isOpen_ball
      fun z hz => (hball hz).1, ⟨e p, mem_ball_self hδ, e.left_inv hep⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨z, hz, rfl⟩, hzp⟩ hzF
      exact (hball hz).2 ⟨hzF, hzp⟩
    · rw [← hp]
      exact (isPathConnected_ball_diff_center hE (e p) hδ).image'
        (e.continuousOn_symm.mono fun z hz => (hball hz.1).1)
    · exact (isPathConnected_ball hδ).image'
        (e.continuousOn_symm.mono fun z hz => (hball hz).1)
  choose U hUo hpU hUF hUd hUc using hnhd
  -- the points near which `x` reaches
  let P : Set M := {p | ∃ q ∈ U p \ {p}, JoinedIn Fᶜ x q}
  have hiff : ∀ p, p ∈ P ↔ ∀ q ∈ U p \ {p}, JoinedIn Fᶜ x q := fun p =>
    ⟨fun ⟨q₀, hq₀, h⟩ q hq => h.trans (((hUd p).joinedIn q₀ hq₀ q hq).mono (hUF p)),
      fun h => ⟨_, (hUd p).nonempty.some_mem, h _ (hUd p).nonempty.some_mem⟩⟩
  have hmeet : ∀ p q, q ∈ U p → ∃ z, z ∈ U q \ {q} ∧ z ∈ U p \ {p} := by
    intro p q hq
    by_cases hqp : q = p
    · subst hqp
      exact ⟨_, (hUd q).nonempty.some_mem, (hUd q).nonempty.some_mem⟩
    have hVo : IsOpen (U q ∩ (U p \ {p})) := (hUo q).inter ((hUo p).sdiff isClosed_singleton)
    by_contra h0
    push Not at h0
    have hsub : U q ∩ (U p \ {p}) = {q} :=
      Subset.antisymm (fun z hz => by_contra fun hzq => h0 z ⟨hz.1, hzq⟩ hz.2)
        (singleton_subset_iff.2 ⟨hpU q, hq, hqp⟩)
    obtain ⟨z, hz, hzq⟩ := (hUd q).nonempty
    exact hzq ((hUc q).isConnected.isPreconnected.subset_isClopen
      ⟨isClosed_singleton, hsub ▸ hVo⟩ ⟨q, hpU q, rfl⟩ hz)
  have hPo : IsOpen P := isOpen_iff_mem_nhds.2 fun p hp =>
    mem_of_superset ((hUo p).mem_nhds (hpU p)) fun q hq => by
      obtain ⟨z, hzq, hzp⟩ := hmeet p q hq
      exact ⟨z, hzq, (hiff p).1 hp z hzp⟩
  have hPc : IsClosed P := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun p hp =>
    mem_of_superset ((hUo p).mem_nhds (hpU p)) fun q hq hqP => by
      obtain ⟨z, hzq, hzp⟩ := hmeet p q hq
      exact hp ⟨z, hzp, (hiff q).1 hqP z hzq⟩
  have hfull : ∀ p ∉ F, U p ⊆ Fᶜ := fun p hp q hq => by
    by_cases hqp : q = p
    · rwa [hqp]
    · exact hUF p ⟨hq, hqp⟩
  have hxP : x ∈ P := by
    obtain ⟨q, hq⟩ := (hUd x).nonempty
    exact ⟨q, hq, ((hUc x).joinedIn x (hpU x) q hq.1).mono (hfull x hx)⟩
  obtain ⟨q, hq, hj⟩ := (IsClopen.connectedComponent_subset ⟨hPc, hPo⟩ hxP hxy : y ∈ P)
  exact hj.trans (((hUc y).joinedIn q hq.1 y (hpU y)).mono (hfull y hy))

end Manifold
