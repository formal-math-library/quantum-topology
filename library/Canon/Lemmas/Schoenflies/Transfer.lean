/-
Transfer of balls bounded by bicollared 2-spheres along open embeddings: from Euclidean 3-space to
the 3-sphere.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Transfer of balls bounded by bicollared spheres

A 2-sphere with a bicollar that lies in an open piece of a space bounds a ball in the space as
soon as it bounds one in the piece.  So every bicollared 2-sphere of a space bounds a ball when
each of them lies in an open copy of a space in which every bicollared 2-sphere bounds a ball.
In the 3-sphere every bicollared 2-sphere misses a point, and the complement of a point is a copy
of `ℝ³`; hence the property passes from `ℝ³` to the 3-sphere.

The statements are written out in terms of Mathlib alone.  A subset `S` of a space bounds a ball
when there is an embedding of the closed unit ball of `ℝ³` that carries the open unit ball onto an
open set and the unit sphere onto `S`; a bicollared 2-sphere is the image of `S² × {0}` under an
open embedding of `S² × ℝ`.

## Main results

* `Manifold3.exists_ball_image`: open embeddings preserve bounding a ball.
* `Manifold3.exists_ball_of_bicollar_of_isOpenEmbedding`: the covering criterion.
* `Manifold3.exists_ball_of_bicollar_sphere_of_euclidean`: if every bicollared 2-sphere in `ℝ³`
  bounds a ball, then so does every bicollared 2-sphere in `S³`.
-/

open Set Topology Metric

namespace Manifold3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Bounding a ball is preserved by open embeddings: if `S` bounds a ball in `M` and `j : M → N`
is an open embedding, then `j '' S` bounds a ball in `N`. -/
theorem exists_ball_image {S : Set M}
    (h : ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = S)
    {j : M → N} (hj : IsOpenEmbedding j) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = j '' S := by
  obtain ⟨f, hf, ho, rfl⟩ := h
  refine ⟨j ∘ f, hj.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]; exact hj.isOpenMap _ ho
  · rw [image_comp]

/-- Every bicollared 2-sphere of `N` bounds a ball as soon as each of them lies in the image of an
open embedding of a fixed space `M` in which every bicollared 2-sphere bounds a ball. -/
theorem exists_ball_of_bicollar_of_isOpenEmbedding
    (hM : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c →
      ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f ∧
        IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
          f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun x => c (x, 0))
    (h : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N, IsOpenEmbedding c →
      ∃ j : M → N, IsOpenEmbedding j ∧ range c ⊆ range j)
    (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N) (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun x => c (x, 0) := by
  obtain ⟨j, hj, hcj⟩ := h c hc
  choose c' hc' using fun q => hcj (mem_range_self q)
  have hcomp : j ∘ c' = c := funext hc'
  have hc'emb : IsOpenEmbedding c' := by
    refine IsOpenEmbedding.of_comp c' hj ?_
    rw [hcomp]; exact hc
  have := exists_ball_image (hM c' hc'emb) hj
  convert this using 6
  ext y
  simp only [mem_range, mem_image]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨c' (x, 0), ⟨x, rfl⟩, hc' (x, 0)⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, (hc' (x, 0)).symm⟩

/-- An open embedding of `X × ℝ` into a compact space misses a point: the product with the line
is not compact. -/
theorem exists_notMem_range_of_isOpenEmbedding_prod_real {X : Type*} [TopologicalSpace X]
    [Nonempty X] [CompactSpace N] {c : X × ℝ → N} (hc : IsOpenEmbedding c) :
    ∃ p : N, p ∉ range c := by
  by_contra hall
  have hsurj : Function.Surjective c := fun p => by
    by_contra hp
    exact hall ⟨p, hp⟩
  let e : X × ℝ ≃ₜ N := (Equiv.ofBijective c ⟨hc.injective, hsurj⟩).toHomeomorphOfIsInducing
    hc.isEmbedding.isInducing
  have : CompactSpace (X × ℝ) := e.symm.compactSpace
  have : CompactSpace ℝ := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have hcomp : IsCompact (range (Prod.snd : X × ℝ → ℝ)) := isCompact_range continuous_snd
    rw [Prod.snd_surjective.range_eq] at hcomp
    exact isCompact_univ_iff.mp hcomp
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ) this

/-- If every bicollared 2-sphere in `ℝ³` bounds a ball, then so does every bicollared 2-sphere in
the 3-sphere: such a sphere misses a point, and the complement of a point is a copy of `ℝ³` by
stereographic projection. -/
theorem exists_ball_of_bicollar_sphere_of_euclidean
    (h : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding c →
        ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3),
          IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
            f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun x => c (x, 0))
    (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun x => c (x, 0) := by
  refine exists_ball_of_bicollar_of_isOpenEmbedding h (fun c hc => ?_) c hc
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨p, hp⟩ := exists_notMem_range_of_isOpenEmbedding_prod_real hc
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let e := stereographic' 3 p
  have hsrc : e.symm.source = univ := by simp [e]
  refine ⟨e.symm, e.symm.isOpenEmbedding hsrc, ?_⟩
  have hrange : range e.symm = {p}ᶜ := by
    rw [← image_univ, ← hsrc, e.symm.image_source_eq_target]
    simp [e]
  rw [hrange]
  intro y hy
  rw [mem_compl_singleton_iff]
  rintro rfl
  exact hp hy

end Manifold3
