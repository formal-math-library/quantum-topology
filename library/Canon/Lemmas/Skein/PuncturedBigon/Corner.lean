/-
The standard punctured bigon on the closed annulus: the two arcs of its presenting graph and
their reverses can be moved into the boundary.
-/
import Canon.Lemmas.Skein.PuncturedBigon.Model
import Canon.Lemmas.Skein.PuncturedBigon.Surface

/-!
# The arcs of the standard punctured bigon move into the boundary

The arcs `alpha` and `beta` of the curve of `Canon.Lemmas.Skein.PuncturedBigon.Model` join the
middle points of the two boundary edges of the standard punctured bigon
`Skein.PuncturedBigonModel.surface`.  The arc `alpha` and its reverse can be moved into the arc
of the boundary circle with the angles in `[0, 3]`, the union of the two boundary edges and of
the boundary puncture with the angles in `(1, 2)`.  The arc `beta` and its reverse can be moved
into the arc with the angles in `[2, 2 π + 1]`, the union of the two boundary edges and of the
other boundary puncture.

## Main statements

* `Skein.PuncturedBigonModel.exists_slide_alpha`,
  `Skein.PuncturedBigonModel.exists_slide_beta`: the arcs can be moved into the boundary.
* `Skein.PuncturedBigonModel.exists_slide_alpha_symm`,
  `Skein.PuncturedBigonModel.exists_slide_beta_symm`: the same for their reverses.
-/

open Set Real unitInterval Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace Skein.PuncturedBigonModel

/-- The union of the first edge, the open arc with the angles in `(1, 2)` and the second edge
is the arc of the circle `circle × {0}` with the angles in `[0, 3]`. -/
theorem union_top' : (edgeL : Set Annulus) ∪ annulusPt '' Ioo 1 2 ∪ edgeR =
    annulusPt '' Icc 0 3 := by
  rw [← union_top]
  ext x
  simp only [mem_union]
  tauto

/-- The union of the second edge, the open arc with the angles in `(3, 2 π)` and the first edge
is the arc of the circle `circle × {0}` with the angles in `[2, 2 π + 1]`. -/
theorem union_bottom' : (edgeR : Set Annulus) ∪ annulusPt '' Ioo 3 (2 * π) ∪ edgeL =
    annulusPt '' Icc 2 (2 * π + 1) := by
  rw [← union_bottom]
  ext x
  simp only [mem_union]
  tauto

/-- The middle point of the first boundary edge is the point at the angle `1 / 2`. -/
theorem param_edgeL_half :
    surface.param edgeL ⟨1 / 2, by norm_num, by norm_num⟩ = annulusPt (1 / 2) :=
  param_edgeL _

/-- The middle point of the second boundary edge is the point at the angle `5 / 2`. -/
theorem param_edgeR_half :
    surface.param edgeR ⟨1 / 2, by norm_num, by norm_num⟩ = annulusPt (5 / 2) := by
  rw [param_edgeR]
  norm_num

/-- The two middle points of the boundary edges are different. -/
theorem annulusPt_half_ne : annulusPt (1 / 2) ≠ annulusPt (5 / 2) := fun h => by
  have := injOn_annulusPt (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 6 by constructor <;> norm_num)
    (show (5 / 2 : ℝ) ∈ Icc (0 : ℝ) 6 by constructor <;> norm_num) h
  norm_num at this

/-- The reverse of the arc `alpha` is the arc of the curve from `1 / 2` up to `5 / 2`. -/
theorem alpha_symm (t : I) : alpha (σ t) = arc (1 / 2) (5 / 2) t :=
  arc_symm _ _ t

/-- The reverse of the arc `beta` is the arc of the curve from `2 π + 1 / 2` down to
`5 / 2`. -/
theorem beta_symm (t : I) : beta (σ t) = arc (2 * π + 1 / 2) (5 / 2) t :=
  arc_symm _ _ t

/-- The reverse of the arc `beta` has the same points as `beta`. -/
theorem range_beta_symm : range (fun t => beta (σ t)) = range beta :=
  unitInterval.symm_bijective.surjective.range_comp beta

/-- The reverse of the arc `alpha` has the same points as `alpha`. -/
theorem range_alpha_symm : range (fun t => alpha (σ t)) = range alpha :=
  unitInterval.symm_bijective.surjective.range_comp alpha

/-- The arc `alpha` can be moved into the arc of the circle `circle × {0}` with the angles in
`[0, 3]`, through injective maps with its end points. -/
theorem exists_slide_alpha : ∃ K : I × I → Annulus, Continuous K ∧ (∀ t, K (0, t) = alpha t) ∧
    (∀ u, K (u, 0) = alpha 0 ∧ K (u, 1) = alpha 1) ∧
    (∀ u, Function.Injective fun t => K (u, t)) ∧ ∀ t : I, K (1, t) ∈ annulusPt '' Icc 0 3 :=
  exists_slide_Icc graphLevel_exp_five_half graphLevel_exp_half (by norm_num)
    (by
      have hpi := Real.pi_gt_three
      rw [abs_lt]
      constructor <;> linarith)
    (by constructor <;> norm_num) (by constructor <;> norm_num)

/-- The arc `beta` can be moved into the arc of the circle `circle × {0}` with the angles in
`[2, 2 π + 1]`, through injective maps with its end points. -/
theorem exists_slide_beta : ∃ K : I × I → Annulus, Continuous K ∧ (∀ t, K (0, t) = beta t) ∧
    (∀ u, K (u, 0) = beta 0 ∧ K (u, 1) = beta 1) ∧
    (∀ u, Function.Injective fun t => K (u, t)) ∧
    ∀ t : I, K (1, t) ∈ annulusPt '' Icc 2 (2 * π + 1) := by
  have hpi := Real.pi_gt_three
  exact exists_slide_Icc graphLevel_exp_five_half graphLevel_exp_two_pi_add_half
    (by intro h; linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith)

/-- The reverse of the arc `alpha` can be moved into the arc of the circle `circle × {0}` with
the angles in `[0, 3]`, through injective maps with its end points. -/
theorem exists_slide_alpha_symm : ∃ K : I × I → Annulus, Continuous K ∧
    (∀ t, K (0, t) = alpha (σ t)) ∧ (∀ u, K (u, 0) = alpha (σ 0) ∧ K (u, 1) = alpha (σ 1)) ∧
    (∀ u, Function.Injective fun t => K (u, t)) ∧ ∀ t : I, K (1, t) ∈ annulusPt '' Icc 0 3 := by
  simp only [alpha_symm]
  exact exists_slide_Icc graphLevel_exp_half graphLevel_exp_five_half (by norm_num)
    (by
      have hpi := Real.pi_gt_three
      rw [abs_lt]
      constructor <;> linarith)
    (by constructor <;> norm_num) (by constructor <;> norm_num)

/-- The reverse of the arc `beta` can be moved into the arc of the circle `circle × {0}` with
the angles in `[2, 2 π + 1]`, through injective maps with its end points. -/
theorem exists_slide_beta_symm : ∃ K : I × I → Annulus, Continuous K ∧
    (∀ t, K (0, t) = beta (σ t)) ∧ (∀ u, K (u, 0) = beta (σ 0) ∧ K (u, 1) = beta (σ 1)) ∧
    (∀ u, Function.Injective fun t => K (u, t)) ∧
    ∀ t : I, K (1, t) ∈ annulusPt '' Icc 2 (2 * π + 1) := by
  have hpi := Real.pi_gt_three
  simp only [beta_symm]
  exact exists_slide_Icc graphLevel_exp_two_pi_add_half graphLevel_exp_five_half
    (by intro h; linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith)

/-- The reverse of the arc `alpha` meets the boundary of the annulus only at its end points. -/
theorem alpha_symm_mem_boundary {t : I} (h : alpha (σ t) ∈ (𝓡∂ 2).boundary Annulus) :
    t = 0 ∨ t = 1 := by
  rcases alpha_mem_boundary h with h1 | h1
  · exact Or.inr (unitInterval.symm_eq_zero.1 h1)
  · exact Or.inl (unitInterval.symm_eq_one.1 h1)

/-- The reverse of the arc `beta` meets the boundary of the annulus only at its end points. -/
theorem beta_symm_mem_boundary {t : I} (h : beta (σ t) ∈ (𝓡∂ 2).boundary Annulus) :
    t = 0 ∨ t = 1 := by
  rcases beta_mem_boundary h with h1 | h1
  · exact Or.inr (unitInterval.symm_eq_zero.1 h1)
  · exact Or.inl (unitInterval.symm_eq_one.1 h1)

/-- The arc `alpha` and the reverse of the arc `beta` meet only at their end points. -/
theorem alpha_eq_beta_symm {s t : I} (h : alpha s = beta (σ t)) :
    (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  rcases alpha_eq_beta h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, Or.inr (unitInterval.symm_eq_zero.1 h2)⟩
  · exact ⟨Or.inr h1, Or.inl (unitInterval.symm_eq_one.1 h2)⟩

/-- The middle point of the arc `beta` is not a point of the arc `alpha`. -/
theorem beta_half_notMem_range_alpha :
    beta ⟨1 / 2, by norm_num, by norm_num⟩ ∉ range alpha := by
  rintro ⟨s, hs⟩
  rcases alpha_eq_beta hs with ⟨-, h2⟩ | ⟨-, h2⟩
  · have := congrArg Subtype.val h2
    norm_num at this
  · have := congrArg Subtype.val h2
    norm_num at this

end Skein.PuncturedBigonModel
