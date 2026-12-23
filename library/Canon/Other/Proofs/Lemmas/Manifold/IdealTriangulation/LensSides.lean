import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceLens

/-!
# The two sides of a lens

A graph over a segment of one side cuts the triangle in two. An arc of the open triangle that
avoids the graph and has a point below it has its ends on the boundary in that segment only.
-/

noncomputable section

open scoped Topology
open Set

namespace Canon

/-- The point of given position and height is the one with these differences of coordinates. -/
lemma diamondPoint_eq_of_coord {k : Fin 3} {x τ : ℝ} (h : |x| + τ ≤ 1) {z : EuclideanPlane}
    (hx : stdTriangleCoord (k + 1) z - stdTriangleCoord k z = x)
    (hτ : 3 * stdTriangleCoord (k + 2) z = τ) : diamondPoint k id x τ = z := by
  have h₁ := coord_sub_coord_diamondPoint k h
  have h₂ := (stdTriangleCoord_diamondPoint k (θ := id) (x := x) (τ := τ) rfl).2.2
  have s₁ := sum_stdTriangleCoord z
  have s₂ := sum_stdTriangleCoord (diamondPoint k id x τ)
  refine eq_of_stdTriangleCoord_eq fun j => ?_
  fin_cases k <;> fin_cases j <;> simp [Fin.add_def] at * <;> linarith

/-- **The sides of a lens**: an arc of the open triangle that avoids the graph of `h` and has a
point below it meets the boundary only in the segment under the graph. -/
theorem exists_end_eq_of_lens {k : Fin 3} {lo hi : ℝ} (hlo : -1 ≤ lo) (hhi : hi ≤ 1) {h : ℝ → ℝ}
    (hh : Continuous h) (hpos : ∀ x ∈ Ioo lo hi, 0 < h x ∧ |x| + h x < 1)
    (hzero : ∀ x ∉ Ioo lo hi, h x = 0) {z : ℝ → EuclideanPlane} {u v : ℝ} (huv : u < v)
    (hc : ContinuousOn z (Icc u v)) (hz : MapsTo z (Ioo u v) stdTriangleInterior)
    (havoid : ∀ s ∈ Ioo u v, ∀ x ∈ Ioo lo hi, z s ≠ diamondPoint k id x (h x))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc u v)
    (hstart : ∃ x ∈ Ioo lo hi, ∃ y ∈ Ico 0 (h x), z s₀ = diamondPoint k id x y)
    {e : ℝ} (he : e ∈ Icc u v) (hne : z e ∉ stdTriangleInterior) :
    ∃ x ∈ Icc lo hi, z e = diamondPoint k id x 0 := by
  set X : ℝ → ℝ := fun s => stdTriangleCoord (k + 1) (z s) - stdTriangleCoord k (z s)
  set Y : ℝ → ℝ := fun s => 3 * stdTriangleCoord (k + 2) (z s)
  have hXc : ContinuousOn X (Icc u v) :=
    ((continuous_stdTriangleCoord _).comp_continuousOn hc).sub
      ((continuous_stdTriangleCoord _).comp_continuousOn hc)
  have hgc : ContinuousOn (fun s => Y s - h (X s)) (Icc u v) :=
    (((continuous_stdTriangleCoord _).comp_continuousOn hc).const_smul (3 : ℝ)).sub
      (hh.comp_continuousOn hXc)
  have hcl : closure (Ioo u v) = Icc u v := closure_Ioo huv.ne
  have hY : ∀ s ∈ Ioo u v, 0 < Y s := fun s hs =>
    mul_pos three_pos (mem_stdTriangleInterior_iff_coord.1 (hz hs) _)
  -- the arc does not cross the graph
  have hg : ∀ s ∈ Ioo u v, Y s - h (X s) ≠ 0 := by
    intro s hs h0
    have hx : X s ∈ Ioo lo hi := by
      by_contra hx
      rw [hzero _ hx] at h0
      linarith [hY s hs]
    refine havoid s hs _ hx (diamondPoint_eq_of_coord (hpos _ hx).2.le rfl ?_).symm
    show Y s = h (X s)
    linarith
  obtain ⟨x₀, hx₀, y₀, hy₀, hzs⟩ := hstart
  have hle₀ : |x₀| + y₀ ≤ 1 := by linarith [(hpos x₀ hx₀).2, hy₀.2]
  have hneg₀ : Y s₀ - h (X s₀) < 0 := by
    have hX₀ : X s₀ = x₀ := by simp only [X, hzs, coord_sub_coord_diamondPoint k hle₀]
    have hY₀ : Y s₀ = y₀ := by
      simp only [Y, hzs, (stdTriangleCoord_diamondPoint k rfl).2.2]
      ring
    rw [hX₀, hY₀]
    linarith [hy₀.2]
  have hbelow : ∀ s ∈ Ioo u v, Y s - h (X s) < 0 := by
    obtain ⟨s₁, hs₁, hneg₁⟩ : ∃ s ∈ Ioo u v, Y s - h (X s) < 0 := by
      by_contra! hn
      exact hneg₀.not_ge (le_on_closure (f := fun _ => (0 : ℝ)) hn continuousOn_const
        (hcl ▸ hgc) (hcl.symm ▸ hs₀))
    intro s hs
    by_contra! hn
    obtain ⟨r, hr, hr0⟩ := isPreconnected_Ioo.intermediate_value hs₁ hs
      (hgc.mono Ioo_subset_Icc_self) ⟨hneg₁.le, hn⟩
    exact hg r hr hr0
  -- at the end, in the closure of the part below
  have hXe : X e ∈ Icc lo hi := by
    have himg : X '' Ioo u v ⊆ Ioo lo hi := by
      rintro _ ⟨s, hs, rfl⟩
      by_contra hx
      have := hbelow s hs
      rw [hzero _ hx] at this
      linarith [hY s hs]
    exact closure_minimal (himg.trans Ioo_subset_Icc_self) isClosed_Icc
      (((hXc e he).mono Ioo_subset_Icc_self).mem_closure_image (hcl.symm ▸ he))
  have htri : z e ∈ stdTriangle :=
    closure_minimal ((image_subset_iff.2 hz).trans fun w hw => stdTriangleInterior_subset hw)
      isCompact_stdTriangle.isClosed
      (((hc e he).mono Ioo_subset_Icc_self).mem_closure_image (hcl.symm ▸ he))
  have hge : Y e ≤ h (X e) := by
    have := le_on_closure (g := fun _ => (0 : ℝ)) (fun s hs => (hbelow s hs).le)
      (hcl ▸ hgc) continuousOn_const (hcl.symm ▸ he)
    linarith
  rcases (mul_nonneg three_pos.le ((mem_stdTriangle_iff_coord.1 htri) (k + 2)) :
    0 ≤ Y e).eq_or_lt with h0 | hpos'
  · exact ⟨X e, hXe, (diamondPoint_eq_of_coord
      (by linarith [abs_le.2 ⟨hlo.trans hXe.1, hXe.2.trans hhi⟩]) rfl h0.symm).symm⟩
  · have hx : X e ∈ Ioo lo hi := by
      by_contra hx
      rw [hzero _ hx] at hge
      linarith
    have hlt : |X e| + Y e < 1 := by linarith [(hpos _ hx).2]
    refine absurd (mem_stdTriangleInterior_iff_coord.2 fun j => ?_) hne
    have hsum : stdTriangleCoord k (z e) + stdTriangleCoord (k + 1) (z e) +
        stdTriangleCoord (k + 2) (z e) = 1 := by
      have := sum_stdTriangleCoord (z e)
      fin_cases k <;> simp [Fin.add_def] at * <;> linarith
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (show |X e| < 1 - Y e by linarith)
    simp only [X, Y] at h₁ h₂ hpos'
    rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨
      j = k + 2 by decide) j k with rfl | rfl | rfl <;>
      linarith

end Canon

end
