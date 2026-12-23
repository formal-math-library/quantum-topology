import Canon.Other.Proofs.Lemmas.Manifold.SmoothAnnulus
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# The marked annulus

The annulus with two marked points on one of its boundary circles.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Module

namespace Canon

/-- The annulus with two opposite marked points on its bottom circle and none on its top. -/
def markedAnnulus : MarkedSurface where
  carrier := SmoothAnnulus
  orientation := SmoothAnnulus.orientation
  marked := open Classical in
    {SmoothAnnulus.point 0 ⟨0, by norm_num⟩, SmoothAnnulus.point (1 / 2) ⟨0, by norm_num⟩}

namespace markedAnnulus

open SmoothAnnulus

lemma height_of_mem {z : SmoothAnnulus} (h : z ∈ markedAnnulus.marked) : height z = 0 := by
  classical
  have h' : z ∈ ({point 0 ⟨0, by norm_num⟩, point (1 / 2) ⟨0, by norm_num⟩} :
      Finset SmoothAnnulus) := by
    refine Eq.mp ?_ h
    congr!
  rcases Finset.mem_insert.1 h' with rfl | h'
  exacts [rfl, (Finset.mem_singleton.1 h') ▸ rfl]

lemma boundaryMarked : markedAnnulus.BoundaryMarked := fun _ hz =>
  mem_boundary_iff.2 (.inl (height_of_mem hz))

lemma two_le_card : 2 ≤ markedAnnulus.marked.card := by
  classical
  refine le_of_eq (Finset.card_pair ?_).symm
  intro h
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq_iff_sub_mem.1 (congrArg angle h)
  simp at hn
  have : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast this
  omega

lemma connectedSpace : ConnectedSpace markedAnnulus.carrier :=
  inferInstanceAs (ConnectedSpace SmoothAnnulus)

/-- The top circle has no marked point. -/
lemma not_isPuncturedBordered : ¬markedAnnulus.IsPuncturedBordered := fun ⟨_, h⟩ => by
  let x : markedAnnulus.carrier := SmoothAnnulus.point 0 ⟨1, by norm_num⟩
  have hx : x ∈ markedAnnulus.boundary := mem_boundary_iff.2 (.inr rfl)
  obtain ⟨p, hp, hpc⟩ := h x hx
  have hC := isPreconnected_connectedComponentIn (x := x) (F := markedAnnulus.boundary)
  obtain ⟨c, hc, hch⟩ := hC.intermediate_value hpc (mem_connectedComponentIn hx)
    continuous_height.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (height p) (height x) by
      rw [height_of_mem hp, show height x = 1 from rfl]; norm_num)
  rcases mem_boundary_iff.1 (connectedComponentIn_subset _ _ hc) with h' | h' <;>
    rw [hch] at h' <;> norm_num at h'

end markedAnnulus

end Canon
