import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The complement of closed curves and links in space

The cone over finitely many curves from a point is too thin to fill space, so any two points off
the curves are joined by a path of two segments off them.
-/

noncomputable section

open Set Metric

namespace Port

/-- The complement in space of finitely many closed continuously differentiable curves is path
connected. -/
theorem isPathConnected_compl_curves {ι : Type*} [Finite ι]
    (c : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (hper : ∀ i, Function.Periodic (c i) 1) : IsPathConnected (⋃ i, range (c i))ᶜ := by
  have hd : ∀ x : EuclideanSpace ℝ (Fin 3),
      Dense (⋃ i, range fun z : ℝ × ℝ => x + z.2 • (c i z.1 - x))ᶜ := fun x => by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun i => ?_) (show (2 : ENNReal) < _ by simp; norm_num)
    refine le_trans (ContDiff.dimH_range_le ?_) (le_of_eq (by simp))
    exact contDiff_const.add (contDiff_snd.smul (((hc i).comp contDiff_fst).sub contDiff_const))
  have hseg : ∀ x ∈ (⋃ i, range (c i))ᶜ, ∀ z,
      z ∈ (⋃ i, range fun w : ℝ × ℝ => x + w.2 • (c i w.1 - x))ᶜ →
        JoinedIn (⋃ i, range (c i))ᶜ x z := fun x hx z hz => by
    refine JoinedIn.of_segment_subset fun y hy => ?_
    rw [segment_eq_image'] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    intro hy
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hy
    rcases eq_or_ne u 0 with rfl | hu0
    · exact hx (by simpa using hy)
    · refine hz (mem_iUnion.2 ⟨i, (s, u⁻¹), ?_⟩)
      simp only [hs, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hu0, one_smul,
        add_sub_cancel]
  have hopen : IsOpen (⋃ i, range (c i))ᶜ := (isCompact_iUnion fun i =>
    (hper i).compact_of_continuous one_ne_zero (hc i).continuous).isClosed.isOpen_compl
  have hne : (⋃ i, range (c i))ᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := (hd 0).nonempty
    refine ⟨z, fun h => hz ?_⟩
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, (s, 1), by simp [hs]⟩
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, fun y hy => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y hy
  obtain ⟨z, hz, hzy⟩ := (hd x).exists_dist_lt y hε
  refine (hseg x hx z hz).trans (JoinedIn.of_segment_subset ?_).symm
  exact fun w hw => hball ((convex_ball y ε).segment_subset (mem_ball_self hε)
    (mem_ball'.2 hzy) hw)

namespace Link

variable (L : Link)

/-- The complement of a link in space is path connected. -/
theorem isPathConnected_complement : IsPathConnected L.complement :=
  isPathConnected_compl_curves L.curve (fun i => (L.smooth i).of_le (by simp)) L.periodic

end Link

end Port

end
