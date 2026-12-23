import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HugArc

/-!
# Arcs across a triangle back to one side

An arc across the standard triangle with both ends on one open side bounds, with the segment
between its ends, a disc in the triangle, and a face carries this disc injectively into the
surface.

## Main results

* `Canon.exists_sideDisc`
* `Canon.IdealTriangulation.injOn_face_interior_union_side`
-/

noncomputable section

open Set Metric Function Fin.CommRing

namespace Canon

/-- An arc across the triangle from an open side back to it bounds a disc with the segment
between its ends, whose open part is open in the plane. -/
theorem exists_sideDisc {u : ℝ → EuclideanPlane} (hc : ContinuousOn u (Icc 0 1))
    (hi : InjOn u (Icc 0 1)) (hm : MapsTo u (Ioo 0 1) stdTriangleInterior) {k : Fin 3}
    (h0 : u 0 ∈ stdTriangleSide k) (h1 : u 1 ∈ stdTriangleSide k) :
    ∃ G : ℂ → EuclideanPlane, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' sphere 0 1 = u '' Icc 0 1 ∪ segment ℝ (u 0) (u 1) ∧
      G '' ball 0 1 ⊆ stdTriangleInterior ∧ IsOpen (G '' ball 0 1) := by
  obtain ⟨s₀, hs₀, e₀⟩ := (sidePath_image k).superset h0
  obtain ⟨s₁, hs₁, e₁⟩ := (sidePath_image k).superset h1
  wlog h : s₀ ≤ s₁ generalizing u s₀ s₁
  · have hmap : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨G, hG⟩ := this (u := fun t => u (1 - t)) (hc.comp (by fun_prop) hmap)
      (hi.comp (sub_right_injective.injOn) hmap)
      (fun t ht => hm ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simpa using h1)
      (by simpa using h0) s₁ hs₁ (by simpa using e₁) s₀ hs₀ (by simpa using e₀) (le_of_not_ge h)
    refine ⟨G, ?_⟩
    simpa [← image_image u (fun t : ℝ => 1 - t), segment_symm] using hG
  have hne : s₀ < s₁ := h.lt_of_ne fun e =>
    zero_ne_one (hi (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (e₀.symm.trans ((congrArg (sidePath k) e).trans e₁)))
  have hrim : ∀ θ ∈ Icc (0 : ℝ) 1, rimPeriodic ((k : ℕ) + θ) = sidePath k θ := fun θ hθ => by
    simpa using rimPeriodic_intCast_add ((k : ℕ) : ℤ) hθ
  obtain ⟨G, hGc, hGi, hGs, hGb, hGo⟩ := exists_disc_of_rim_ends hc hi hm
    (a := (k : ℕ) + s₀) (b := (k : ℕ) + s₁) (by linarith) (by linarith [hs₀.1, hs₁.2])
    (by rw [hrim _ (Ioo_subset_Icc_self hs₀), e₀]) (by rw [hrim _ (Ioo_subset_Icc_self hs₁), e₁])
  refine ⟨G, hGc, hGi, ?_, hGb, hGo⟩
  rw [hGs, ← e₀, ← e₁, segment_eq_image]
  congr 1
  rw [← image_const_add_Icc, image_image]
  have himg : (fun θ : ℝ => (1 - θ) * s₀ + θ * s₁) '' Icc 0 1 = Icc s₀ s₁ := by
    simpa [segment_eq_Icc h] using (segment_eq_image ℝ s₀ s₁).symm
  rw [image_congr fun θ hθ => hrim θ (Icc_subset_Icc hs₀.1.le hs₁.2.le hθ), ← himg, image_image]
  refine image_congr fun θ _ => ?_
  simp only [sidePath]
  module

/-- A face is injective on its open triangle with one open side. -/
theorem IdealTriangulation.injOn_face_interior_union_side {S : MarkedSurface}
    (T : IdealTriangulation S) (f : Fin T.numFaces) (k : Fin 3) :
    InjOn (T.face f) (stdTriangleInterior ∪ stdTriangleSide k) := by
  rintro z (hz | hz) w (hw | hw) e
  · exact T.face_injOn f hz hw e
  · exact (T.eq_of_face_eq_interior (stdTriangleSide_subset k hw) hz e.symm).2.symm
  · exact (T.eq_of_face_eq_interior (stdTriangleSide_subset k hz) hw e).2
  · exact (T.face_side f k).injOn hz hw e

end Canon

end
