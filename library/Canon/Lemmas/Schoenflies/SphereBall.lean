/-
The generalized Schoenflies theorem inside a sphere, relative to a connected set.
-/
import Canon.Lemmas.Schoenflies.Bounded
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Balls in a sphere bounded by a bicollared sphere

In the `n`-sphere, `n ≥ 2`, a bicollared `(n-1)`-sphere bounds a closed ball which avoids any
given non-empty preconnected set off it.

Route: stereographic projection from a point of the set turns this into
`Schoenflies.exists_ball_of_bicollar` in coordinate space; the preconnected set cannot meet the
inside of the ball obtained, as it contains the pole.

## Main results

* `Schoenflies.exists_ball_sphere_disjoint`
-/

open Set Metric Topology

noncomputable section

namespace Schoenflies

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [Fact (Module.finrank ℝ F = n + 1)]

/-- A bicollar can be shrunk, keeping its middle, so as to avoid a given point off the middle. -/
theorem exists_bicollar_avoiding {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {c : S × ℝ → X} (hc : IsOpenEmbedding c) {p : X} (hp : p ∉ range fun s => c (s, 0)) :
    ∃ c' : S × ℝ → X, IsOpenEmbedding c' ∧ (∀ s, c' (s, 0) = c (s, 0)) ∧ p ∉ range c' := by
  obtain ⟨δ, hδ, hδp⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q : S × ℝ, c q = p → δ ≤ |q.2| := by
    by_cases h : ∃ q, c q = p
    · obtain ⟨⟨s, t⟩, rfl⟩ := h
      exact ⟨|t|, abs_pos.2 fun ht => hp ⟨s, by simp [ht]⟩,
        fun q hq => by rw [hc.injective hq]⟩
    · exact ⟨1, one_pos, fun q hq => absurd ⟨q, hq⟩ h⟩
  have hu : IsOpenEmbedding (OpenPartialHomeomorph.univBall (0 : ℝ) δ) :=
    (OpenPartialHomeomorph.univBall (0 : ℝ) δ).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _)
  refine ⟨c ∘ Prod.map id (OpenPartialHomeomorph.univBall (0 : ℝ) δ),
    hc.comp (IsOpenEmbedding.id.prodMap hu), fun s => ?_, ?_⟩
  · simp [OpenPartialHomeomorph.univBall_apply_zero]
  · rintro ⟨⟨s, t⟩, h⟩
    have ht : OpenPartialHomeomorph.univBall (0 : ℝ) δ t ∈ ball (0 : ℝ) δ := by
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hδ]
      exact (OpenPartialHomeomorph.univBall (0 : ℝ) δ).map_source (by simp)
    have hle : δ ≤ |OpenPartialHomeomorph.univBall (0 : ℝ) δ t| := hδp _ h
    exact absurd (mem_ball_zero_iff.1 ht) (not_lt.2 hle)

/-- **A bicollared sphere in a sphere bounds a ball off a connected set.** In the `n`-sphere,
`n ≥ 2`, let `c` be a bicollar of an `(n-1)`-sphere and `K` a non-empty preconnected set off that
sphere. Then the sphere is the boundary of an embedded closed ball disjoint from `K`. -/
theorem exists_ball_sphere_disjoint (hn : 1 < n)
    {c : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → sphere (0 : F) 1} (hc : IsOpenEmbedding c)
    {K : Set (sphere (0 : F) 1)} (hK : IsPreconnected K) (hne : K.Nonempty)
    (hd : Disjoint (range fun s => c (s, 0)) K) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : F) 1, IsEmbedding f ∧
      f '' {q | ‖(q : EuclideanSpace ℝ (Fin n))‖ = 1} = (range fun s => c (s, 0)) ∧
      Disjoint (range f) K := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c', hc', hc0, hcp⟩ := exists_bicollar_avoiding hc (disjoint_right.1 hd hp)
  set e := stereographic' n p with he
  have hes : e.source = {p}ᶜ := stereographic'_source p
  have het : e.target = univ := stereographic'_target p
  have hcs : ∀ q, c' q ∈ e.source := fun q => hes.symm.subset fun h => hcp ⟨q, h⟩
  have hd' : IsOpenEmbedding (e ∘ c') := by
    refine .of_continuous_injective_isOpenMap
      (e.continuousOn.comp_continuous hc'.continuous hcs)
      (fun q q' hqq => hc'.injective (e.injOn (hcs _) (hcs _) hqq)) fun V hV => ?_
    rw [image_comp]
    exact e.isOpen_image_of_subset_source (hc'.isOpenMap V hV)
      (image_subset_iff.2 fun q _ => hcs _)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  obtain ⟨f, hf, hfo, hfs⟩ := exists_ball_of_bicollar hrank hd'
  have hsym : IsOpenEmbedding e.symm := e.symm.isOpenEmbedding (by rw [e.symm_source, het])
  have hS : e.symm '' (f '' {x | ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1}) =
      range fun s => c (s, 0) := by
    rw [hfs, ← range_comp]
    exact congrArg range (funext fun s => (e.left_inv (hcs (s, 0))).trans (hc0 s))
  refine ⟨e.symm ∘ f, hsym.isEmbedding.comp hf, by rw [image_comp, hS], ?_⟩
  have hclosed : IsClosed (range (e.symm ∘ f)) :=
    (isCompact_range (hsym.continuous.comp hf.continuous)).isClosed
  rw [disjoint_comm, ← subset_compl_iff_disjoint_right]
  refine (hK.subset_or_subset hclosed.isOpen_compl
    (hsym.isOpenMap _ hfo) ?_ fun x hx => ?_).resolve_right fun h => ?_
  · rw [← image_comp]
    exact disjoint_compl_left.mono_right (image_subset_range _ _)
  · by_cases hxf : x ∈ range (e.symm ∘ f)
    · obtain ⟨q, rfl⟩ := hxf
      refine Or.inr ⟨f q, mem_image_of_mem f ?_, rfl⟩
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.2) fun hq => ?_
      exact disjoint_left.1 hd (hS.subset ⟨f q, mem_image_of_mem f hq, rfl⟩) hx
    · exact Or.inl hxf
  · obtain ⟨y, -, hy⟩ := h hp
    exact hes.subset (e.map_target (het.symm ▸ mem_univ y) : e.symm y ∈ e.source) hy

end Schoenflies
