import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Canon.Lemmas.StatementNotions.PLManifold.Square

/-!
# The interior of the square

## Main results

* `PLBlob.square.notMem_range_incl_iff`: the interior is a ball in the maximum norm.
* `PLBlob.square.isPreconnected_compl_range_incl`: it is connected, also without the centre.
-/

open Set Topology

noncomputable section

namespace PLBlob.square

/-- The centre of the square. -/
def centre : square := ⟨fun _ => 2⁻¹, fun _ => by norm_num, fun _ => by norm_num⟩

/-- The interior points are those at distance less than `1 / 2` from the centre, in the maximum
norm. -/
theorem notMem_range_incl_iff {x : square} :
    x ∉ range square.incl ↔ x.1 ∈ Metric.ball centre.1 2⁻¹ := by
  have h (i : Fin 2) : 0 ≤ x.1 i := x.2.1 i
  have h' (i : Fin 2) : x.1 i ≤ 1 := x.2.2 i
  refine (not_congr ((Manifold.mem_range_incl_iff.trans
    (mem_boundarySet_iff (P := cube 2) x).symm).trans
      (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) x.2))).trans ?_
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)]
  push Not
  refine forall_congr' fun i => ?_
  rw [Real.dist_eq, abs_lt]
  show x.1 i ≠ 0 ∧ x.1 i ≠ 1 ↔ -2⁻¹ < x.1 i - 2⁻¹ ∧ x.1 i - 2⁻¹ < 2⁻¹
  constructor
  · rintro ⟨h0, h1⟩
    have := (h i).lt_of_ne' h0
    have := (h' i).lt_of_ne h1
    constructor <;> norm_num <;> linarith
  · rintro ⟨h0, h1⟩
    constructor
    · intro h; rw [h] at h0; norm_num at h0
    · intro h; rw [h] at h1; norm_num at h1

/-- The interior of the square is connected, also without the centre. -/
theorem isPreconnected_compl_range_incl :
    IsPreconnected (range square.incl)ᶜ ∧ IsPreconnected ((range square.incl)ᶜ \ {centre}) := by
  have h : Subtype.val '' (range square.incl)ᶜ = Metric.ball centre.1 2⁻¹ := by
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact notMem_range_incl_iff.1 hx
    · have h (i : Fin 2) := abs_lt.1 ((dist_le_pi_dist x centre.1 i).trans_lt hx)
      have hx' : x ∈ cube 2 := ⟨fun i => ?_, fun i => ?_⟩
      · exact ⟨⟨x, hx'⟩, notMem_range_incl_iff.2 hx, rfl⟩
      · have h : -2⁻¹ < x i - 2⁻¹ := (h i).1
        exact (by linarith : (0 : ℝ) ≤ x i)
      · have h : x i - 2⁻¹ < 2⁻¹ := (h i).2
        exact (by linarith : x i ≤ 1)
  constructor
  · refine (IsInducing.subtypeVal.isPreconnected_image (s := (range square.incl)ᶜ)).1 ?_
    rw [h]
    exact (convex_ball _ _).isPreconnected
  · refine (IsInducing.subtypeVal.isPreconnected_image (s := (range square.incl)ᶜ \ {centre})).1 ?_
    rw [image_sdiff Subtype.val_injective, h, image_singleton]
    exact Metric.isPreconnected_ball_diff_center (by simp) _ _

end PLBlob.square
