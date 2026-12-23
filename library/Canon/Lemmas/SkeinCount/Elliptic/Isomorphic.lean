/-
No two curves about an elliptic crossing are isomorphic.
-/
import Canon.Lemmas.SkeinCount.Elliptic.Family

/-!
# The curves about an elliptic crossing up to isomorphism

The curves are graphs over parts of the plane. So an isomorphism between two of them preserves the
coordinate in the plane.

## Main result

* `SkeinsOnBranes.Elliptic.eq_of_isomorphic`: isomorphic curves of the family are equal.
-/

noncomputable section

open Set
open Canon.Models.CayleyDisc Canon.Models.Annulus
open BorderedRiemannSurface.Ring

namespace SkeinsOnBranes.Elliptic

theorem recover_discMap (t : ℝ) (v : ℂ) : recover (discMap t v) = v :=
  recover_graph _ _ _

theorem recover_ringMap (r : ℝ) (v : ℂ) : recover (ringMap r v) = v :=
  recover_graph _ _ _

theorem nodes_smoothed_eq_empty_iff {g : ℝ} : (smoothed g).nodes = ∅ ↔ g ≠ 0 := by
  by_cases h : g = 0
  · rw [h, smoothed_zero]
    simp
  · rw [smoothed, if_neg h]
    simp [h]

/-- The centre of the disc tells its parameter. -/
theorem eq_of_discMap_zero {t t' : ℝ} (h : discMap t 0 = discMap t' 0) : t = t' := by
  have h0 : Disc.shrink 0 = 0 := smul_zero _
  have h1 := expand_discMap t 0
  rw [h0, h, ← h0, expand_discMap] at h1
  have h2 := congrFun h1 2
  simpa [ellipticBranch] using h2.symm

theorem not_isomorphic_disc_smoothed (t g : ℝ) :
    ¬ (disc t ∅ (isNodeSet_empty _)).Isomorphic (smoothed g) := fun h => by
  have hg : g ≠ 0 := nodes_smoothed_eq_empty_iff.1 (h.nodes_eq_empty_iff.1 rfl)
  rw [smoothed, if_neg hg] at h
  obtain ⟨e, -, he, -⟩ := h
  have h1 := congrArg recover (he Disc.middle)
  refine toPlane_ne_zero _ (e Disc.middle) ((recover_ringMap _ _).symm.trans (h1.trans ?_))
  exact (recover_discMap _ _).trans Disc.val_middle

theorem radius_le {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : (annulus r).Isomorphic (annulus r')) :
    radius r' ≤ radius r := by
  obtain ⟨e, -, he, -⟩ := h
  have h1 := congrArg recover (he (0, 0))
  have h2 : toPlane (width r') (e (0, 0)) = toPlane (width r) (0, 0) :=
    (recover_ringMap _ _).symm.trans (h1.trans (recover_ringMap _ _))
  have h3 := (toPlane_mem_ring (width_pos hr') (e (0, 0))).1
  rw [h2, norm_toPlane, exp_neg_width hr'] at h3
  refine h3.trans_eq ?_
  rw [← exp_neg_width hr]
  simp

theorem eq_of_radius_eq {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : radius r = radius r') :
    r = r' := by
  have h1 := congrArg (· ^ 2) h
  simp only [radius_sq] at h1
  rw [div_eq_div_iff (by positivity) (by positivity)] at h1
  exact (sq_eq_sq₀ hr.le hr'.le).1 (by linarith)

/-- **No two of the curves are isomorphic.** -/
theorem eq_of_isomorphic (c c' : ℝ ⊕ Ici (0 : ℝ)) (h : (curve c).Isomorphic (curve c')) :
    c = c' := by
  rcases c with t | g <;> rcases c' with t' | g'
  · obtain ⟨e, -, he, -⟩ := h
    have h1 : discMap t' (val (e Disc.middle)) = discMap t (val Disc.middle) := he Disc.middle
    have h2 := congrArg recover h1
    rw [recover_discMap, recover_discMap] at h2
    rw [h2, Disc.val_middle] at h1
    exact congrArg Sum.inl (eq_of_discMap_zero h1.symm)
  · exact absurd h (not_isomorphic_disc_smoothed t g')
  · exact absurd h.symm (not_isomorphic_disc_smoothed t' g)
  · refine congrArg Sum.inr (Subtype.ext ?_)
    have h' : (smoothed g).Isomorphic (smoothed g') := h
    have hn := h'.nodes_eq_empty_iff
    rw [nodes_smoothed_eq_empty_iff, nodes_smoothed_eq_empty_iff] at hn
    rcases (mem_Ici.1 g.2).eq_or_lt with hg | hg
    · exact hg.symm.trans (not_not.1 (hn.not.1 (not_not.2 hg.symm))).symm
    · have hg' := (mem_Ici.1 g'.2).lt_of_ne' (hn.1 hg.ne')
      rw [smoothed_of_pos hg, smoothed_of_pos hg'] at h'
      have h1 := Real.exp_injective (eq_of_radius_eq (Real.exp_pos _) (Real.exp_pos _)
        ((radius_le (Real.exp_pos _) (Real.exp_pos _) h'.symm).antisymm
          (radius_le (Real.exp_pos _) (Real.exp_pos _) h')))
      field_simp at h1
      linarith

end SkeinsOnBranes.Elliptic
