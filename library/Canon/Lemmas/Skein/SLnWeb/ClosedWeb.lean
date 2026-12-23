/-
The end points of a stated n-web are its points on the walls.
-/
import Canon.Skein.SLn.Web

/-!
# End points of `n`-webs

The end points of an `n`-web over the surface `S` are the points that it has over the boundary of
`S`.  So the closed webs are those in the interior of the thickened surface.

## Main results

* `Skein.FramedWeb.iUnion_states`: the end points are the points on the walls.
* `Skein.FramedWeb.isClosed_iff_disjoint`: closed webs do not meet the walls.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The base points of the framed points of a curve are the points of the curve. -/
private theorem fst_image_framedPoints (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (s : Set ℝ) : Sigma.fst '' framedPoints F s = (fun t => (F t).proj) '' s := by
  ext p
  constructor
  · rintro ⟨_, ⟨t, ht, a, b, c, -, -, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩

variable [IsManifold I ∞ S] {n : ℕ}

namespace FramedWeb

/-- **The end points of a web are its points over the boundary of the surface.** -/
theorem iUnion_states (W : FramedWeb I S n) :
    ⋃ k, W.states k = W.carrier ∩ I.boundary S ×ˢ univ := by
  obtain ⟨nC, nE, c, e, s, h, hF, -, hs⟩ := W.exists_param
  have hi {p : S × ℝ} (hp : p.1 ∈ I.boundary S) (hp' : p.1 ∈ I.interior S) : False :=
    I.disjoint_interior_boundary.notMem_of_mem_left hp' hp
  ext p
  simp only [carrier, hF, webFrames, image_union, image_iUnion, fst_image_framedPoints, hs,
    webStates, mem_iUnion, mem_inter_iff, mem_union, mem_prod, mem_univ, and_true]
  constructor
  · rintro ⟨k, hp, x, rfl, -⟩
    refine ⟨.inr ⟨x.1, endTime x.2, ?_, rfl⟩, hp⟩
    cases x.2 <;> simp [endTime]
  · rintro ⟨⟨i, t, -, rfl⟩ | ⟨j, t, ht, rfl⟩, hp⟩
    · exact (hi hp ((h.1 i).2.2 t)).elim
    · obtain rfl | rfl | ht' := eq_endpoints_or_mem_Ioo_of_mem_Icc ht
      · exact ⟨s j false, hp, (j, false), rfl, rfl⟩
      · exact ⟨s j true, hp, (j, true), rfl, rfl⟩
      · exact (hi hp ((h.2.1 j).2 t ht')).elim

/-- **A web is closed if and only if it does not meet the walls**, that is, if it is contained in
the interior of the thickened surface. -/
theorem isClosed_iff_disjoint {W : FramedWeb I S n} :
    W.IsClosed ↔ Disjoint W.carrier (I.boundary S ×ˢ univ) := by
  rw [disjoint_iff_inter_eq_empty, ← iUnion_states, iUnion_eq_empty]
  rfl

end FramedWeb

end Skein
