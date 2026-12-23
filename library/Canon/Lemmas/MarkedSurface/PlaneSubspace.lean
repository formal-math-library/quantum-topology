/-
Subspaces of the plane: their planar charts and their embedded discs, seen in the plane.
-/
import Canon.MarkedSurface.Skein
import Canon.Lemmas.MarkedSurface.RoundCircle
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Planar charts and discs of a subspace of the plane

A subspace `X` of the plane `ℂ`, such as the closed unit disc or the closed upper half-plane, is
a surface with boundary.  By invariance of domain a planar chart of `X` is a chart of the plane,
and an embedded closed disc of `X` meets the topological boundary of `X` at most in its boundary
circle.

* `MarkedSurface.isOpen_image_val_source`: the domain of a planar chart of `X` is open in the
  plane.
* `MarkedSurface.PlanarAt.image_val`: the local shape of a subset of `X` in a planar chart of `X`
  is its local shape in the plane.
* `MarkedSurface.IsDisk.mem_interior_of_mem_diff`: the points of an embedded closed disc of `X`
  off its boundary circle are interior points of `X`.
* `MarkedSurface.IsDisk.norm_lt_one_of_mem_diff`: in the closed unit disc these points have
  norm less than `1`.
-/

open Set Topology

namespace MarkedSurface

variable {X : Set ℂ}

/-- The domain of a planar chart of a subspace `X` of the plane is open in the plane: it is the
image of an open subset of the plane under a continuous injective map into the plane. -/
theorem isOpen_image_val_source (e : OpenPartialHomeomorph X ℂ) :
    IsOpen (Subtype.val '' e.source) := by
  have hc : ContinuousOn (fun w : ℂ => (e.symm w : ℂ)) e.target :=
    continuous_subtype_val.comp_continuousOn e.continuousOn_symm
  have hinj : InjOn (fun w : ℂ => (e.symm w : ℂ)) e.target := fun a ha b hb hab =>
    e.symm.injOn ha hb (Subtype.ext hab)
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn e.open_target hc hinj
  have heq : (fun w : ℂ => (e.symm w : ℂ)) '' e.target = Subtype.val '' e.source := by
    rw [← e.symm_image_target_eq_source, image_image]
  rwa [heq] at hopen

/-- The local shape of a subset `K` of a subspace `X` of the plane in a planar chart of `X` is
the local shape of `K` in the plane. -/
theorem PlanarAt.image_val {K : Set X} {p : X} {A : Set ℂ} (h : PlanarAt K p A) :
    PlanarAt (Subtype.val '' K) (p : ℂ) A := by
  obtain ⟨e, hp, hp0, hKe⟩ := h
  have hV := isOpen_image_val_source e
  have hVX : Subtype.val '' e.source ⊆ X := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hmem : ∀ x : X, (x : ℂ) ∈ Subtype.val '' e.source ↔ x ∈ e.source := fun x =>
    ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hsymm : ∀ x : X, (x : ℂ) ∈ Subtype.val '' e.source →
      (subtypeChart X hV hVX p).symm (x : ℂ) = x := fun x hx =>
    (subtypeChart X hV hVX p).left_inv hx
  have hsource : ∀ z : ℂ, z ∈ ((subtypeChart X hV hVX p).symm.trans e).source →
      ∃ x : X, x ∈ e.source ∧ (x : ℂ) = z := by
    rintro z ⟨⟨x, hx, rfl⟩, -⟩
    exact ⟨x, hx, rfl⟩
  refine ⟨(subtypeChart X hV hVX p).symm.trans e, ?_, ?_, ?_⟩
  · refine ⟨⟨p, hp, rfl⟩, ?_⟩
    change (subtypeChart X hV hVX p).symm (p : ℂ) ∈ e.source
    rwa [hsymm p ⟨p, hp, rfl⟩]
  · change e ((subtypeChart X hV hVX p).symm (p : ℂ)) = 0
    rwa [hsymm p ⟨p, hp, rfl⟩]
  · rw [image_inter_source_eq_iff] at hKe ⊢
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hsource z hz
    change (x : ℂ) ∈ Subtype.val '' K ↔ e ((subtypeChart X hV hVX p).symm (x : ℂ)) ∈ A
    rw [hsymm x ⟨x, hx, rfl⟩, ← hKe x hx]
    exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hxK => ⟨x, hxK, rfl⟩⟩

/-- The points of an embedded closed disc of a subspace `X` of the plane that are not on its
boundary circle are interior points of `X`: the open disc is embedded in the plane, so that its
image is open in the plane. -/
theorem IsDisk.mem_interior_of_mem_diff {B C : Set X} (h : IsDisk B C) {x : X}
    (hx : x ∈ B \ C) : (x : ℂ) ∈ interior X := by
  classical
  obtain ⟨f, hf, rfl, rfl⟩ := h
  obtain ⟨⟨z, rfl⟩, hxC⟩ := hx
  have hz1 : ‖(z : ℂ)‖ < 1 :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h1 => hxC ⟨z, h1, rfl⟩
  let γ : ℂ → ℂ := fun w => if hw : w ∈ Metric.closedBall (0 : ℂ) 1 then (f ⟨w, hw⟩ : ℂ) else 0
  have hγ : ∀ w : Metric.closedBall (0 : ℂ) 1, γ w = f w := fun w => dif_pos w.2
  have hc : ContinuousOn γ (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Metric.closedBall (0 : ℂ) 1).domRestrict γ = fun w => (f w : ℂ) :=
      funext fun w => hγ w
    rw [hres]
    exact continuous_subtype_val.comp hf.continuous
  have hinj : InjOn γ (Metric.closedBall 0 1) := by
    intro a ha b hb hab
    have hab' : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
      apply Subtype.ext
      rw [← hγ ⟨a, ha⟩, ← hγ ⟨b, hb⟩]
      exact hab
    exact congrArg Subtype.val (hf.injective hab')
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn Metric.isOpen_ball
    (hc.mono Metric.ball_subset_closedBall) (hinj.mono Metric.ball_subset_closedBall)
  refine interior_maximal ?_ hopen ⟨(z : ℂ), mem_ball_zero_iff.2 hz1, hγ z⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [hγ ⟨w, Metric.ball_subset_closedBall hw⟩]
  exact (f _).2

/-- The points of an embedded closed disc of the closed unit disc that are not on its boundary
circle have norm less than `1`: the embedded disc meets the unit circle at most in its boundary
circle. -/
theorem IsDisk.norm_lt_one_of_mem_diff {B C : Set (Metric.closedBall (0 : ℂ) 1)}
    (h : IsDisk B C) {x : Metric.closedBall (0 : ℂ) 1} (hx : x ∈ B \ C) : ‖(x : ℂ)‖ < 1 := by
  have h1 := h.mem_interior_of_mem_diff hx
  rwa [interior_closedBall (0 : ℂ) one_ne_zero, mem_ball_zero_iff] at h1

end MarkedSurface
