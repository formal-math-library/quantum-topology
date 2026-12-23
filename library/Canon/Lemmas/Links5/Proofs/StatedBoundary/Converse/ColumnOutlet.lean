/-
A slot inside a column at the edge.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Converse.TurnCurves
import Canon.Lemmas.Links5.Proofs.StatedBoundary.SlotChart
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Reframe
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Outlet

/-!
# A slot inside a column

The column of a boundary relation of framed curves contains a slot over the whole half plane, whose
coordinates are those of the column near the model.

## Main results

* `Links5.exists_columnOutlet`: the slot, with all that lies outside the column.
-/

open Set Skein
open Canon.Skein (FramedPoint IsPositiveHalfPlaneChart IsColumn IsHeightGap column halfBox
  halfPlanePoint scalePoint)
open Canon.Skein.Splitting (Outlet Slot)
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}
  {c r : ℝ} {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)}

/-- **A slot in a column at the edge.** The framing of the fixed part is halved, as the vectors of a
slot have a quarter of its length. -/
theorem exists_columnOutlet (hψ : IsPositiveHalfPlaneChart o.toOther ψ)
    (hK : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hg : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (hE : ∀ e ∈ E, e.1 ∉ column (ψ ∘ halfPlanePoint) c r '' halfBox) :
    ∃ O : Outlet o.toOther, O.rest = scalePoint (1 / 2) '' K ∧ O.restEnds = E ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |y| ≤ 1 / 4 →
        O.frame (x, y, 1 / 2 - y / 2) = scalePoint (1 / 2) (colFrame ψ c r (slantPoint x y)) := by
  obtain ⟨hr, hbot, htop, hdis⟩ := hK
  set κ₀ : ℝ → ℝ := scaledCompress 0 (5 / 6) (3 / 5)
  set κ₁ : ℝ → ℝ := scaledCompress 0 (1 / 4) 1
  have b₀ (x : ℝ) : κ₀ x < 3 := by
    have h := abs_scaledCompress_sub_lt (m := 0) (w := 5 / 6) (ε := 3 / 5) (by norm_num)
      (by norm_num) x
    rw [sub_zero] at h
    exact (le_abs_self _).trans_lt (h.trans_eq (by norm_num))
  have b₁ (y : ℝ) : |κ₁ y| < 1 := by
    have h := abs_scaledCompress_sub_lt (m := 0) (w := 1 / 4) (ε := 1) (by norm_num) one_pos y
    rw [sub_zero] at h
    exact h.trans_eq (by norm_num)
  have e₀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : κ₀ x = x :=
    scaledCompress_of_abs_le (by norm_num) (by norm_num)
      (by rw [sub_zero, abs_of_nonneg hx.1]; linarith [hx.2])
  have e₁ (y : ℝ) (hy : |y| ≤ 1 / 4) : κ₁ y = y :=
    scaledCompress_of_abs_le (by norm_num) one_pos (by rw [sub_zero]; linarith)
  let W : Slot o.toOther :=
    { chart := fun p => ψ (halfPlanePt (κ₀ (p.1 0)) (κ₁ (p.1 1)))
      center := c
      size := 2 * r
      positive := isPositiveHalfPlaneChart_comp
        (Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart hψ) (contDiff_scaledCompress _ _ _)
        (contDiff_scaledCompress _ _ _) (deriv_scaledCompress_pos (by norm_num) (by norm_num))
        (deriv_scaledCompress_pos (by norm_num) one_pos) (e₀ 0 (by norm_num)) b₀
        fun y => (b₁ y).trans (by norm_num)
      size_pos := by positivity
      bottom := by linarith
      top := by linarith }
  have hs (x y z : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      W.surf x y = ψ (halfPlanePoint !₂[x, κ₁ y, z]) := by
    show ψ (halfPlanePt (κ₀ (max x 0)) (κ₁ y)) = _
    rw [max_eq_left hx.1, e₀ x hx]
    rfl
  have hin : W.inner ⊆ column (ψ ∘ halfPlanePoint) c r '' halfBox := by
    rintro _ ⟨⟨x, y, z⟩, ⟨hx, hz⟩, rfl⟩
    refine ⟨!₂[x, κ₁ y, 2 * z - 1], ⟨hx.1, fun i => ?_⟩,
      Prod.ext (hs x y _ ⟨hx.1, hx.2.le⟩).symm ?_⟩
    · fin_cases i
      · exact (abs_of_nonneg hx.1).trans_lt hx.2
      · exact b₁ y
      · exact abs_lt.2 (show -1 < 2 * z - 1 ∧ 2 * z - 1 < 1 from
          ⟨by linarith [show 0 < z from hz.1], by linarith [show z < 1 from hz.2]⟩)
    · show c + r * (2 * z - 1) = c + 2 * r * (z - 1 / 2)
      ring
  refine ⟨{ toSlot := W
            rest := scalePoint (1 / 2) '' K
            restEnds := E
            avoids := ?_
            avoids_ends := fun e he h => hE e he (hin h)
            gap := ?_ }, rfl, rfl, fun x hx y hy => ?_⟩
  · rintro _ ⟨k, hk, rfl⟩ h
    exact hdis.notMem_of_mem_left (mem_image_of_mem _ hk) (hin h)
  · rintro _ ⟨k, hk, rfl⟩ h hh
    refine hg k hk ?_ (Ioo_subset_Ioo (by linarith) (by linarith)
      (show k.height ∈ Ioo (c - 2 * r / 4) (c + 2 * r / 4) from hh))
    have e : W.surf 0 0 = ψ (halfPlanePoint 0) := by
      rw [hs 0 0 0 (by norm_num), e₁ 0 (by norm_num)]
      congr 2
      ext i
      fin_cases i <;> rfl
    rwa [← e]
  · show Canon.Skein.vertPoint (W.surf x y) (c + 2 * r * (1 / 2 - y / 2 - 1 / 2)) (2 * r / 4) = _
    rw [hs x y (-y) hx, e₁ y hy]
    refine Canon.Skein.framedPoint_ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
    · show c + 2 * r * (1 / 2 - y / 2 - 1 / 2) = c + r * -y
      ring
    · show (0 : EuclideanSpace ℝ (Fin 2)) = (1 / 2 : ℝ) • 0
      rw [smul_zero]
    · show 2 * r / 4 = 1 / 2 * r
      ring

end Links5
