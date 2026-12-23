import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.PlaneCircle
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Manifold
import Canon.Other.Proofs.Manifold.HeegaardSplitting

/-!
# A pair of pants in the plane

The round disc with two round holes is bounded by its three circles.
-/

noncomputable section

open Metric Set Module
open scoped Manifold

namespace Canon.Floer.Heegaard.Examples

/-- The centres of the two holes. -/
def holeCentre (i : Fin 2) : E2 := complexToE2 (3 * ((i : ℕ) + 1 : ℂ))

/-- The disc of radius `8` without two unit discs, in the plane. -/
def planePants : Set E2 := complexToE2 '' discWithHoles 2

/-- The pants as the standard disc with two holes. -/
def planePantsHomeomorph : planePants ≃ₜ discWithHoles 2 :=
  (complexToE2.toHomeomorph.image (discWithHoles 2)).symm

theorem planePants_eq :
    planePants = closedBall 0 8 \ (ball (holeCentre 0) 1 ∪ ball (holeCentre 1) 1) := by
  have hu : (⋃ i : Fin 2, ball (3 * ((i : ℂ) + 1)) (1 : ℝ)) =
      ball (3 * (((0 : Fin 2) : ℕ) + 1 : ℂ)) 1 ∪ ball (3 * (((1 : Fin 2) : ℕ) + 1 : ℂ)) 1 := by
    ext z
    simp [Fin.exists_fin_two]
  rw [planePants, discWithHoles, hu, image_sdiff complexToE2.injective, image_union,
    complexToE2.image_ball, complexToE2.image_ball, complexToE2.image_closedBall, map_zero]
  congr 2
  norm_num

theorem norm_holeCentre (i : Fin 2) : ‖holeCentre i‖ = 3 * ((i : ℕ) + 1) := by
  rw [holeCentre, complexToE2.norm_map, show (3 * ((i : ℕ) + 1 : ℂ)) =
    ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem dist_holeCentre : dist (holeCentre 0) (holeCentre 1) = 3 := by
  rw [holeCentre, holeCentre, complexToE2.dist_map, dist_eq_norm]
  norm_num

theorem le_dist_holes (p : E2) : 3 ≤ dist p (holeCentre 0) + dist p (holeCentre 1) := by
  have := dist_triangle_left (holeCentre 0) (holeCentre 1) p
  rw [dist_holeCentre] at this
  exact this

theorem sub_le_norm (p : E2) (i : Fin 2) :
    3 * ((i : ℕ) + 1 : ℝ) - dist p (holeCentre i) ≤ ‖p‖ ∧
      ‖p‖ ≤ 3 * ((i : ℕ) + 1 : ℝ) + dist p (holeCentre i) := by
  rw [← norm_holeCentre i, dist_eq_norm]
  constructor
  · linarith [norm_sub_norm_le (holeCentre i) p, norm_sub_rev p (holeCentre i)]
  · linarith [norm_sub_norm_le p (holeCentre i)]

theorem interior_planePants :
    interior planePants =
      ball 0 8 \ (closedBall (holeCentre 0) 1 ∪ closedBall (holeCentre 1) 1) := by
  rw [planePants_eq, sdiff_eq, interior_inter, interior_compl, closure_union,
    closure_ball _ one_ne_zero, closure_ball _ one_ne_zero, interior_closedBall _ (by norm_num)]
  rfl

/-- The points of the pants that are not interior lie on the three circles. -/
theorem planePants_diff_interior :
    planePants \ interior planePants =
      sphere (holeCentre 0) 1 ∪ sphere (holeCentre 1) 1 ∪ sphere 0 8 := by
  rw [interior_planePants, planePants_eq]
  ext p
  have h3 := le_dist_holes p
  have h4 := sub_le_norm p 0
  have h5 := sub_le_norm p 1
  simp only [mem_sdiff, mem_union, mem_closedBall, mem_ball, mem_sphere, dist_zero_right,
    not_and, not_or, not_lt, not_le, Fin.val_zero, Fin.val_one] at *
  push_cast at h4 h5
  constructor
  · rintro ⟨⟨h8, ha, hb⟩, h⟩
    rcases h8.lt_or_eq with h8 | h8
    · by_contra hh
      simp only [not_or] at hh
      exact (lt_of_le_of_ne hb (Ne.symm hh.1.2)).not_ge
        (h h8 (lt_of_le_of_ne ha (Ne.symm hh.1.1)))
    · exact Or.inr h8
  · rintro ((h | h) | h) <;>
      refine ⟨⟨by linarith, by linarith, by linarith⟩, fun h8 hh => ?_⟩ <;>
      linarith [hh]

/-- The manifold boundary of a disc with holes in the plane consists of its points that are not
interior. -/
theorem image_manifoldBoundary_planeHoles (g : ℕ) :
    Subtype.val '' manifoldBoundary 2 (complexToE2 '' discWithHoles g) =
      complexToE2 '' discWithHoles g \ interior (complexToE2 '' discWithHoles g) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, fun h => hq (mem_manifoldInterior_subtype h)⟩
  · rintro ⟨hp, hint⟩
    refine ⟨⟨p, hp⟩, ?_, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨e, r, hr, hze, he⟩ := exists_chart_discWithHoles hz
    let e' : OpenPartialHomeomorph E2 E2 :=
      (complexToE2.toHomeomorph.symm.toOpenPartialHomeomorph ≫ₕ e) ≫ₕ
        complexToE2.toHomeomorph.toOpenPartialHomeomorph
    have hsrc : complexToE2 z ∈ e'.source := by
      simpa [e', complexToE2.symm_apply_apply] using hze
    have he' : ∀ x ∈ e'.source,
        x ∈ (complexToE2 '' discWithHoles g) ↔ e' x ∈ closedBall (0 : E2) r := by
      intro x hx
      have hx' : complexToE2.symm x ∈ e.source := by simpa [e'] using hx
      have : x ∈ (complexToE2 '' discWithHoles g) ↔ complexToE2.symm x ∈ discWithHoles g := by
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa using hy
        · exact fun h => ⟨_, h, complexToE2.apply_symm_apply x⟩
      rw [this, he _ hx', mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      show _ ↔ ‖complexToE2 (e (complexToE2.symm x))‖ ≤ r
      rw [complexToE2.norm_map]
    have : Nonempty (complexToE2 '' discWithHoles g) := ⟨⟨_, z, hz, rfl⟩⟩
    have : Nonempty (closedBall (0 : E2) r) := ⟨⟨0, mem_closedBall_self hr.le⟩⟩
    let G := restrictSets e' (complexToE2 '' discWithHoles g) (closedBall (0 : E2) r) he'
    have hG : (⟨complexToE2 z, z, hz, rfl⟩ : (complexToE2 '' discWithHoles g)) ∈ G.source := hsrc
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff G hG,
      mem_manifoldBoundary_convex_iff (convex_closedBall _ _) isClosed_closedBall
        (by rw [interior_closedBall _ hr.ne']; exact nonempty_ball.2 hr),
      frontier_closedBall _ hr.ne']
    have hval : (G ⟨complexToE2 z, z, hz, rfl⟩).1 = e' (complexToE2 z) := by
      have hb := mem_closedBall_zero_iff.1 ((he' _ hsrc).1 ⟨z, hz, rfl⟩)
      simp [G, restrictSets]
      rw [dif_pos hb]
    rw [hval, mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.1 ((he' _ hsrc).1 ⟨z, hz, rfl⟩)) ?_
    by_contra hlt
    refine hint (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [e'.open_source.mem_nhds hsrc, (e'.continuousAt hsrc).preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (not_le.1 hlt)))] with x hx hx'
    exact (he' x hx).2 (ball_subset_closedBall hx')

/-- The manifold boundary of the pants consists of the three circles. -/
theorem image_manifoldBoundary_planePants :
    Subtype.val '' manifoldBoundary 2 planePants =
      sphere (holeCentre 0) 1 ∪ sphere (holeCentre 1) 1 ∪ sphere 0 8 := by
  rw [← planePants_diff_interior]
  exact image_manifoldBoundary_planeHoles 2

end Canon.Floer.Heegaard.Examples

end
