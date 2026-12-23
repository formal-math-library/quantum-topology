/-
The handle `D² × D²` as a four-manifold, with the solid torus along which it is attached.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The handle `D² × D²`

The product of two closed discs is the closed unit ball of the supremum norm of `ℂ × ℂ`, so it is
a compact 4-manifold with boundary the unit sphere of that norm.  The part of the boundary where
the second coordinate is nonzero is a copy of `S¹ × ℂ`, by
`(u, w) ↦ (w / m, u / m)` with `m = max 1 ‖w‖`, whose unit part is `D² × S¹`.

## Main results

* `FarTopology.CG.isTopologicalManifold_handle`, `FarTopology.CG.boundary_handle`.
* `FarTopology.CG.handleTorus`, `FarTopology.CG.isEmbedding_handleTorus`: the solid torus.
-/

open Set Metric Topology TopManifold

noncomputable section

namespace FarTopology.CG

/-- The handle `D² × D²`, as the unit ball of the supremum norm. -/
abbrev Handle : Type := ↥(closedBall (0 : ℂ × ℂ) 1)

/-- The first coordinate of a point of the handle has norm at most `1`. -/
theorem norm_fst_handle (p : Handle) : ‖p.1.1‖ ≤ 1 :=
  (norm_fst_le p.1).trans (mem_closedBall_zero_iff.1 p.2)

/-- The second coordinate of a point of the handle has norm at most `1`. -/
theorem norm_snd_handle (p : Handle) : ‖p.1.2‖ ≤ 1 :=
  (norm_snd_le p.1).trans (mem_closedBall_zero_iff.1 p.2)

/-- The handle is the closed ball of `ℝ⁴`, the sphere of the norm going to the round sphere. -/
theorem exists_handleHomeomorph :
    ∃ e : Handle ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ p, ‖(e p).1‖ = 1 ↔ ‖p.1‖ = 1 := by
  obtain ⟨L⟩ : Nonempty ((ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      simp [Complex.finrank_real_complex])
  set s := L '' closedBall 0 1 with hs
  have hsc : Convex ℝ s := (convex_closedBall _ _).linear_image L.toLinearEquiv.toLinearMap
  have hsi : (interior s).Nonempty := by
    rw [hs]
    refine ⟨L 0, interior_mono (image_mono ball_subset_closedBall) ?_⟩
    have ho : IsOpen (L '' ball 0 1) := L.toHomeomorph.isOpenMap _ isOpen_ball
    rw [ho.interior_eq]
    exact mem_image_of_mem _ (mem_ball_self one_pos)
  have hsb : Bornology.IsBounded s :=
    ((isCompact_closedBall (0 : ℂ × ℂ) 1).image L.continuous).isBounded
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hsc
    hsi hsb
  have hclosed : IsClosed s := ((isCompact_closedBall (0 : ℂ × ℂ) 1).image L.continuous).isClosed
  rw [hclosed.closure_eq] at hcl
  have hfront : frontier s = L '' sphere 0 1 := by
    rw [hs]
    exact (L.toHomeomorph.image_frontier _).symm.trans
      (by rw [frontier_closedBall (0 : ℂ × ℂ) one_ne_zero]; rfl)
  set g := L.toHomeomorph.trans h
  have himg : g '' closedBall 0 1 = closedBall 0 1 := by
    rw [← hcl, hs, ← image_comp]; rfl
  have hsph : g '' sphere 0 1 = sphere 0 1 := by
    rw [← hfr, hfront, ← image_comp]; rfl
  refine ⟨(g.image _).trans (Homeomorph.setCongr himg), fun p => ?_⟩
  show ‖g p.1‖ = 1 ↔ _
  rw [← mem_sphere_zero_iff_norm, ← hsph, g.injective.mem_set_image, mem_sphere_zero_iff_norm]

/-- The handle is a 4-manifold. -/
theorem isTopologicalManifold_handle : IsTopologicalManifold 4 Handle := by
  obtain ⟨e, -⟩ := exists_handleHomeomorph
  exact isTopologicalManifold_closedBall.of_homeomorph e.symm

/-- The boundary of the handle is the sphere of the supremum norm. -/
theorem boundary_handle : boundary 4 Handle = {p | ‖p.1‖ = 1} := by
  obtain ⟨e, he⟩ := exists_handleHomeomorph
  rw [← preimage_boundary e, boundary_closedBall]
  ext p
  exact he p

/-- The solid torus of the handle, extended to `S¹ × ℂ`. -/
def handleTorus : C(Circle × ℂ, Handle) :=
  ⟨fun q => ⟨(((max 1 ‖q.2‖)⁻¹ : ℝ) • q.2, ((max 1 ‖q.2‖)⁻¹ : ℝ) • (q.1 : ℂ)), by
    rw [mem_closedBall_zero_iff, Prod.norm_mk, norm_smul, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (inv_nonneg.2 (le_max_of_le_left zero_le_one))]
    exact max_le (inv_mul_le_one_of_le₀ (le_max_right _ _) (le_max_of_le_left zero_le_one))
      (inv_le_one_of_one_le₀ (le_max_left _ _))⟩,
    by
      have h : Continuous fun q : Circle × ℂ => (max 1 ‖q.2‖)⁻¹ :=
        (by fun_prop : Continuous fun q : Circle × ℂ => max 1 ‖q.2‖).inv₀ fun q =>
          (lt_max_of_lt_left one_pos).ne'
      exact ((h.smul (by fun_prop)).prodMk (h.smul (by fun_prop))).subtype_mk _⟩

/-- The coordinates of the point of the solid torus over `(u, w)`. -/
theorem coe_handleTorus (q : Circle × ℂ) : (handleTorus q).1 =
    (((max 1 ‖q.2‖)⁻¹ : ℝ) • q.2, ((max 1 ‖q.2‖)⁻¹ : ℝ) • (q.1 : ℂ)) := rfl

/-- On the unit part the solid torus is `(w, u)`. -/
theorem handleTorus_of_norm_le {q : Circle × ℂ} (h : ‖q.2‖ ≤ 1) :
    (handleTorus q).1 = (q.2, (q.1 : ℂ)) := by
  simp [coe_handleTorus, max_eq_left h]

/-- The solid torus misses the plane where the second coordinate is `0`. -/
theorem handleTorus_snd_ne_zero (q : Circle × ℂ) : (handleTorus q).1.2 ≠ 0 :=
  smul_ne_zero (inv_ne_zero (lt_max_of_lt_left one_pos).ne') (Circle.coe_ne_zero _)

/-- The solid torus lies on the sphere of the norm. -/
theorem norm_handleTorus (q : Circle × ℂ) : ‖(handleTorus q).1‖ = 1 := by
  rw [coe_handleTorus, Prod.norm_mk, norm_smul, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (inv_nonneg.2 (le_max_of_le_left zero_le_one))]
  rcases le_total ‖q.2‖ 1 with h | h
  · simp [h]
  · rw [max_eq_right h, inv_mul_cancel₀ (zero_lt_one.trans_le h).ne',
      max_eq_left (inv_le_one_of_one_le₀ h)]

/-- The solid torus lies in the boundary of the handle. -/
theorem range_handleTorus_subset : range handleTorus ⊆ boundary 4 Handle := by
  rw [boundary_handle]
  exact range_subset_iff.2 norm_handleTorus

/-- The direction of the second coordinate recovers the circle factor. -/
theorem isEmbedding_handleTorus : IsEmbedding handleTorus := by
  let d : {p : Handle // p.1.2 ≠ 0} → Circle × ℂ := fun p =>
    (⟨(‖p.1.1.2‖⁻¹ : ℝ) • p.1.1.2, by
      simp [Submonoid.unitSphere, p.2]⟩,
      (‖p.1.1.2‖⁻¹ : ℝ) • p.1.1.1)
  have hn : Continuous fun p : {p : Handle // p.1.2 ≠ 0} => (‖p.1.1.2‖⁻¹ : ℝ) :=
    (by fun_prop : Continuous fun p : {p : Handle // p.1.2 ≠ 0} => ‖p.1.1.2‖).inv₀ fun p =>
      norm_ne_zero_iff.2 p.2
  have hd : Continuous d :=
    ((hn.smul (by fun_prop)).subtype_mk _).prodMk (hn.smul (by fun_prop))
  have hl : Function.LeftInverse d fun q => ⟨handleTorus q, handleTorus_snd_ne_zero q⟩ := by
    intro q
    have hm : 0 < max 1 ‖q.2‖ := lt_max_of_lt_left one_pos
    have he : ‖(handleTorus q).1.2‖⁻¹ = max 1 ‖q.2‖ := by
      rw [coe_handleTorus, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (inv_nonneg.2 hm.le), inv_inv]
    refine Prod.ext (Circle.ext ?_) ?_
    · show (‖(handleTorus q).1.2‖⁻¹ : ℝ) • (handleTorus q).1.2 = _
      rw [he, coe_handleTorus]
      exact smul_inv_smul₀ hm.ne' _
    · show (‖(handleTorus q).1.2‖⁻¹ : ℝ) • (handleTorus q).1.1 = _
      rw [he, coe_handleTorus]
      exact smul_inv_smul₀ hm.ne' _
  exact IsEmbedding.subtypeVal.comp
    (hl.isEmbedding hd (handleTorus.continuous.subtype_mk _))

/-- The image of the unit part is `D² × S¹`. -/
theorem image_handleTorus_le :
    handleTorus '' {q | ‖q.2‖ ≤ 1} = {p | ‖p.1.2‖ = 1} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    show ‖(handleTorus q).1.2‖ = 1
    rw [handleTorus_of_norm_le hq, Circle.norm_coe]
  · intro hp
    refine ⟨(⟨p.1.2, mem_sphere_zero_iff_norm.2 hp⟩, p.1.1), norm_fst_handle p,
      Subtype.ext ?_⟩
    rw [handleTorus_of_norm_le (norm_fst_handle p)]

/-- The part of the boundary outside the open solid torus is `S¹ × D²`. -/
theorem boundary_handle_diff :
    boundary 4 Handle \ handleTorus '' {q | ‖q.2‖ < 1} = {p | ‖p.1.1‖ = 1} := by
  rw [boundary_handle]
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    by_contra h
    have h1 : ‖p.1.1‖ < 1 := lt_of_le_of_ne (norm_fst_handle p) h
    have h2 : ‖p.1.2‖ = 1 := by
      have hp' : max ‖p.1.1‖ ‖p.1.2‖ = 1 := by rw [← Prod.norm_def]; exact hp
      rcases max_choice ‖p.1.1‖ ‖p.1.2‖ with e | e <;> rw [e] at hp'
      · exact absurd hp' h
      · exact hp'
    refine hn ⟨(⟨p.1.2, mem_sphere_zero_iff_norm.2 h2⟩, p.1.1), h1, Subtype.ext ?_⟩
    rw [handleTorus_of_norm_le h1.le]
  · intro h
    have h : ‖p.1.1‖ = 1 := h
    refine ⟨?_, ?_⟩
    · show ‖p.1‖ = 1
      rw [Prod.norm_def, h, max_eq_left (norm_snd_handle p)]
    · rintro ⟨q, hq, rfl⟩
      rw [handleTorus_of_norm_le (le_of_lt hq)] at h
      exact (show ‖q.2‖ < 1 from hq).ne h

end FarTopology.CG
