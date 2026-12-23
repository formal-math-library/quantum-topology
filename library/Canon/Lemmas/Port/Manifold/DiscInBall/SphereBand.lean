import Canon.Lemmas.Port.Manifold.DiscInBall.Coordinates
import Canon.Lemmas.Port.Manifold.JordanDisc
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Canon.Lemmas.Port.Topology.RadialExtension

/-!
# Straightening an embedded band on the sphere

An embedded band on the 2-sphere is carried to the standard band about the equator by a
homeomorphism of space that preserves norms: each of its two edges bounds a disc away from the
band, by the Jordan–Schoenflies theorem.
-/

noncomputable section

open Set Metric Function
open scoped Topology

namespace Port.DiscInBall

/-- A continuous injection of the unit sphere into itself extends to a homeomorphism of space
that preserves norms. -/
theorem exists_homeomorph_of_injOn_sphere {f : Space → Space} (hf : ContinuousOn f (sphere 0 1))
    (hfi : InjOn f (sphere 0 1)) (hfn : ∀ x : Space, ‖x‖ = 1 → ‖f x‖ = 1) :
    ∃ e : Space ≃ₜ Space, (∀ x, ‖e x‖ = ‖x‖) ∧ ∀ x : Space, ‖x‖ = 1 → e x = f x := by
  let φ : sphere (0 : Space) 1 → sphere (0 : Space) 1 := fun x =>
    ⟨f x, mem_sphere_zero_iff_norm.2 (hfn _ (mem_sphere_zero_iff_norm.1 x.2))⟩
  have hφ : Continuous φ :=
    (hf.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  have hφi : Injective φ := fun x y h => Subtype.ext (hfi x.2 y.2 (congrArg Subtype.val h))
  set g := radialMap φ
  have hgc : Continuous g := continuous_radialMap hφ
  have hgi : Injective g := by
    intro x y h
    have hn : ‖x‖ = ‖y‖ := by rw [← norm_radialMap φ x, ← norm_radialMap φ y]; exact congrArg _ h
    by_cases hx : x = 0
    · rw [hx] at hn ⊢
      exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
    · have hy : y ≠ 0 := fun hy => hx (norm_eq_zero.1 (by rw [hn, hy, norm_zero]))
      simp only [g, radialMap, dif_neg hx, dif_neg hy, ← hn] at h
      have := congrArg Subtype.val (hφi (Subtype.ext (smul_right_injective Space
        (norm_ne_zero_iff.2 hx) h)))
      exact smul_right_injective Space (inv_ne_zero (norm_ne_zero_iff.2 hx)) this
  have hopen : IsOpen (range g) := by
    rw [← image_univ]
    exact isOpen_image_of_continuousOn_injOn isOpen_univ hgc.continuousOn hgi.injOn
  have hclosed : IsClosed (range g) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have hmem : y ∈ closure (g '' closedBall 0 (‖y‖ + 1)) := by
      refine mem_closure_iff.2 fun O hO hyO => ?_
      obtain ⟨z, ⟨hzO, hzb⟩, x, rfl⟩ := mem_closure_iff.1 hy (O ∩ ball 0 (‖y‖ + 1))
        (hO.inter isOpen_ball) ⟨hyO, by simp⟩
      exact ⟨g x, hzO, x, mem_closedBall_zero_iff.2 (by
        rw [← norm_radialMap φ x]; exact (mem_ball_zero_iff.1 hzb).le), rfl⟩
    rw [((isCompact_closedBall _ _).image hgc).isClosed.closure_eq] at hmem
    exact image_subset_range _ _ hmem
  have hsurj : range g = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, 0, rfl⟩
  have hφs : Surjective φ := fun y => by
    obtain ⟨x, hx⟩ := hsurj.symm.subset (mem_univ (y : Space))
    have hx1 : ‖x‖ = 1 := by
      rw [← norm_radialMap φ x]
      exact (congrArg _ hx).trans (mem_sphere_zero_iff_norm.1 y.2)
    refine ⟨⟨x, mem_sphere_zero_iff_norm.2 hx1⟩, Subtype.ext ?_⟩
    rw [← hx]
    exact (radialMap_coe φ ⟨x, _⟩).symm
  have : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let e := radialHomeomorph
    (hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hφs⟩))
  exact ⟨e, norm_radialHomeomorph _, fun x hx =>
    radialHomeomorph_coe _ ⟨x, mem_sphere_zero_iff_norm.2 hx⟩⟩

end Port.DiscInBall
