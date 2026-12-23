/-
A point of a disc tending to the mark.
-/
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Neck
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Presented
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.CoordinateSystem

/-!
# The collision limit

When the point tends to the mark and the curves with their discs tend to one, the curves with the
further mark tend to that curve with a sphere glued at the mark.

## Main results

* `StableMappingClass.Recon.DiscCurve.tendsto_mk_addPoint_zero`.
* `StableMappingClass.Recon.tendsto_mk_of_collision`: a point of one curve tending to a mark.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace DiscCurve

variable {g m : ℕ} {i : Fin (m + 1)} {D : DiscCurve g (m + 1) i}

/-- **The collision limit.** -/
theorem tendsto_mk_addPoint_zero {α : Type*} {l : Filter α} {D' : α → DiscCurve g (m + 1) i}
    (hD : ∀ ε > (0 : ℝ), ∀ᶠ a in l, ∃ H : D.curve.carrier ≃ₜ (D' a).curve.carrier, IsDiscMap ε H)
    {t : α → ℂ} (ht : Tendsto t l (𝓝 0)) (hta : ∀ a, t a ≠ 0 ∧ ‖t a‖ ≤ 2)
    (pt : StableNodalCurve.Moduli 0 3) :
    Tendsto (fun a => StableNodalCurve.Moduli.mk ((D' a).addPoint (t a) (hta a).1 (hta a).2)) l
      (𝓝 (moduliSection g i pt (StableNodalCurve.Moduli.mk D.curve))) := by
  obtain ⟨C, hC, hP⟩ := exists_presented_bubble D.nodes_eq i pt
  obtain ⟨ζ, hζ, hi⟩ := D.exists_markCoord
  rw [hC]
  refine (tendsto_mk_of_isPresented (node := fun _ : Unit => (Sum.inl (D.curve.mark i),
    Sum.inr (OnePoint.infty : OnePoint ℂ))) hP (fun a b _ => Subsingleton.elim a b)
    (isCoordinateSystem_bubbleCoord hζ hi)
    (l := l.map fun a => (D' a).addPoint (t a) (hta a).1 (hta a).2)
    fun r hr ε hε => ?_).comp tendsto_map
  have hsmall : ∀ᶠ a in l, 8 * ‖t a‖ < r ^ 2 := by
    have h : Tendsto (fun a => 8 * ‖t a‖) l (𝓝 0) := by simpa using ht.norm.const_mul 8
    exact h.eventually (gt_mem_nhds (pow_pos hr.1 2))
  rw [eventually_map]
  filter_upwards [hD ε hε, hsmall] with a ⟨H, hH⟩ hta'
  exact ⟨_, isNearlyWithinBy_collisionMap hH hε.le (hta a).1 (hta a).2 hr.1 hr.2 hta' hζ hi⟩

end DiscCurve

/-- A mark of a smooth curve has a coordinate disc free of the other marks. -/
theorem exists_discCurve {g n : ℕ} {C : StableNodalCurve g n} (hC : C.nodes = 0) (i : Fin n) :
    ∃ D : DiscCurve g n i, D.curve = C := by
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem C.injective_mark
  have hu : ∀ u ∈ closedBall (0 : ℂ) 2,
      (affineHomeomorph 0 (R := 2) (by norm_num)).symm u ∈ closedBall (0 : ℂ) 1 := fun u hu => by
    show (2 : ℂ)⁻¹ * (-0 + u) ∈ closedBall (0 : ℂ) 1
    rw [mem_closedBall_zero_iff, neg_zero, zero_add, norm_mul, norm_inv, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hu]
  refine ⟨⟨C, hC, (z i).transHomeomorph (affineHomeomorph 0 (R := 2) (by norm_num)),
    transHomeomorph_affine_mem_maximalAtlas (hz.1 i).1 _ _, (hz.1 i).2.1, ?_,
    fun u hu' => (hz.1 i).2.2.2 (hu u hu'), fun j hj => ?_⟩, rfl⟩
  · show 0 + (2 : ℂ) * z i (C.mark i) = 0
    rw [(hz.1 i).2.2.1, mul_zero, add_zero]
  · rintro ⟨u, hu', he⟩
    exact Set.disjoint_left.1 (hz.2 hj.symm) ⟨_, hu u hu', he⟩
      ⟨0, mem_closedBall_self zero_le_one, by
        rw [← (hz.1 j).2.2.1, (z j).left_inv (hz.1 j).2.1]⟩

variable {g m : ℕ}

/-- **A point of one smooth curve tending to a mark.**  The curves with the point as further mark
tend to the curve with a sphere glued at the mark. -/
theorem tendsto_mk_of_collision {C : StableNodalCurve g (m + 1)} (hC : C.nodes = 0)
    (i : Fin (m + 1)) (pt : StableNodalCurve.Moduli 0 3) {α : Type*} {l : Filter α}
    {w : α → C.carrier} (hw : Tendsto w l (𝓝[≠] C.mark i)) {E : α → StableNodalCurve g (m + 2)}
    (hE : ∀ᶠ a in l, IsPresented (E a) ∅ (Fin.snoc C.mark (w a))) :
    Tendsto (fun a => StableNodalCurve.Moduli.mk (E a)) l
      (𝓝 (moduliSection g i pt (StableNodalCurve.Moduli.mk C))) := by
  classical
  obtain ⟨D, rfl⟩ := exists_discCurve hC i
  have := D.curve.compactSpace
  let t : α → ℂ := fun a =>
    if D.chart (w a) ≠ 0 ∧ ‖D.chart (w a)‖ ≤ 2 ∧ w a ∈ D.chart.source then D.chart (w a)
    else 1
  have hta : ∀ a, t a ≠ 0 ∧ ‖t a‖ ≤ 2 := fun a => by
    simp only [t]
    split_ifs with h
    exacts [⟨h.1, h.2.1⟩, ⟨one_ne_zero, by simp⟩]
  have h0 : Tendsto (fun a => D.chart (w a)) l (𝓝 0) := by
    rw [← D.chart_mark]
    exact (D.chart.continuousAt D.mark_mem).tendsto.comp (hw.mono_right nhdsWithin_le_nhds)
  have hev : ∀ᶠ a in l, t a = D.chart (w a) ∧ D.point (t a) = w a := by
    filter_upwards [(hw.mono_right nhdsWithin_le_nhds).eventually
        (D.chart.open_source.mem_nhds D.mark_mem),
      hw.eventually self_mem_nhdsWithin, h0.norm.eventually
        (gt_mem_nhds (show ‖(0 : ℂ)‖ < 2 by simp))] with a hs hne hlt
    have hne' : D.chart (w a) ≠ 0 := fun h =>
      hne (D.chart.injOn hs D.mark_mem (h.trans D.chart_mark.symm))
    have ht : t a = D.chart (w a) := if_pos ⟨hne', hlt.le, hs⟩
    exact ⟨ht, by rw [ht]; exact D.chart.left_inv hs⟩
  have hlim := DiscCurve.tendsto_mk_addPoint_zero (D := D) (D' := fun _ => D) (t := t) (l := l)
    (fun ε hε => Eventually.of_forall fun _ => ⟨Homeomorph.refl _, contMDiff_id,
      hasDilatationLE_of_isOpenEmbedding mdifferentiable_id IsOpenEmbedding.id univ hε.le,
      fun _ => rfl, fun _ _ => rfl⟩)
    (h0.congr' (hev.mono fun a ha => ha.1.symm)) hta pt
  refine hlim.congr' ?_
  filter_upwards [hev, hE] with a ha hEa
  refine IsPresented.mk_eq (P := ∅) (Q := ∅) (m := Fin.snoc D.curve.mark (w a)) ?_ hEa rfl
    fun _ => rfl
  have hP : (D.addPoint (t a) (hta a).1 (hta a).2).nodePairs = ∅ :=
    range_eq_empty_iff.2 ⟨fun k => (Fin.cast D.nodes_eq k).elim0⟩
  have h := hP ▸ isPresented_self (D.addPoint (t a) (hta a).1 (hta a).2)
  rw [← ha.2]
  exact h

end StableMappingClass.Recon
