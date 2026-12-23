/-
Homeomorphisms in the coordinates of finitely many cubes.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.HomeoSpace

/-!
# Homeomorphisms with given linear parts

Finitely many cubes cover a compact manifold.  In their coordinates a piecewise-linear
homeomorphism and its inverse are given by finitely many affine maps.

## Main definitions

* `PLBlob.CubeAtlas X ι`: cubes whose interiors cover the manifold `X`.
* `PLBlob.HasPieces Λ n f`: the map `f` is made of affine maps with linear parts in `Λ`, at most
  `n` with each of them.
* `PLBlob.HomeoSpace.withPieces A Λ n`: the homeomorphisms that are so made, together with their
  inverses, in the coordinates of the cubes.
-/

open Set Topology

noncomputable section

namespace PLBlob

/-- The map `f` is made of affine maps with linear parts in `Λ`, at most `n` with each of them. -/
def HasPieces {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {C : Set V}
    (Λ : Finset (V →ₗ[ℝ] W)) (n : ℕ) (f : C → W) : Prop :=
  ∃ c : Λ × Fin n → W, ∀ x : C, ∃ j, f x = j.1.1 x + c j

variable {k : ℕ}

/-- Piecewise-linear cubes in a manifold, indexed by `ι`, whose interiors cover it. -/
structure CubeAtlas (X : Manifold k) (ι : Type*) where
  /-- The cubes. -/
  piece : ι → Set (Fin X.ambientDim → ℝ)
  piece_subset (i : ι) : piece i ⊆ X.carrier
  /-- Their coordinates. -/
  chart (i : ι) : PLHomeo (piece i) (cube k)
  exists_mem_nhdsWithin (x : X) : ∃ i, piece i ∈ 𝓝[X.carrier] x.1

/-- Finitely many cubes are enough. -/
theorem exists_cubeAtlas (X : Manifold k) : ∃ r, Nonempty (CubeAtlas X (Fin r)) := by
  choose B hB hBx e using fun x : X => X.isLocallyCube x x.2
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => interior (Subtype.val ⁻¹' B x))
    fun x _ => interior_mem_nhds.2 (preimage_coe_mem_nhds_subtype.2 (hBx x))
  refine ⟨t.card, ⟨fun i => B (t.equivFin.symm i), fun i => hB _, fun i => (e _).some, fun x => ?_⟩⟩
  obtain ⟨y, hy, hx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  exact ⟨t.equivFin ⟨y, hy⟩, by
    simpa using preimage_coe_mem_nhds_subtype.1 (mem_interior_iff_mem_nhds.1 hx)⟩

namespace CubeAtlas

variable {X : Manifold k} {ι : Type*} (A : CubeAtlas X ι)

/-- The point with given coordinates. -/
def point (i : ι) (u : cube k) : X := ⟨(A.chart i).symm u, A.piece_subset i (Subtype.coe_prop _)⟩

theorem isPL_point (i : ι) : IsPL (A.point i) :=
  (isPL_inclusion (A.piece_subset i)).comp (A.chart i).symm.isPL

theorem exists_point_eq (x : X) : ∃ i u, A.point i u = x := by
  obtain ⟨i, hi⟩ := A.exists_mem_nhdsWithin x
  exact ⟨i, A.chart i ⟨x, mem_of_mem_nhdsWithin x.2 hi⟩, Subtype.ext (by simp [point])⟩

end CubeAtlas

/-- The homeomorphisms that, like their inverses, are made of affine maps with linear parts in `Λ`,
at most `n` with each of them, in the coordinates of the cubes `A`. -/
def HomeoSpace.withPieces {X : Manifold (k + 1)} {ι : Type*} (A : CubeAtlas X ι)
    (Λ : Finset ((Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin X.ambientDim → ℝ))) (n : ℕ) : Set (HomeoSpace X) :=
  {h | ∀ i, HasPieces Λ n (fun u => (h (A.point i u)).1) ∧
    HasPieces Λ n fun u => (h.toHomeomorph.symm (A.point i u)).1}

end PLBlob

end
