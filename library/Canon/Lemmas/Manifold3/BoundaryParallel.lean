/-
Elementary facts about boundary-parallel subsets.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Boundary-parallel subsets: first properties

`Manifold3.IsBoundaryParallelRel B S` asks for an embedded product region `S × [0,1]` that starts
at `S`, ends in `B` and whose side over `S ∩ B` stays in `B`; `Manifold3.IsBoundaryParallel S` is
the case of the boundary `B = TopManifold.boundary 3 M` of the ambient space.

## Main statements

* `Manifold3.isBoundaryParallelRel_empty_boundary_iff`: only the empty subset is parallel into
  the empty set.
* `Manifold3.IsBoundaryParallelRel.exists_homeomorph_subset`: a subset parallel into `B` is
  homeomorphic to a subset of `B`, the far end of the product region.
* `Manifold3.IsBoundaryParallelRel.joinedIn`: two points of `B` in a subset parallel into `B`
  that are joined by a path in the subset are joined by a path in `B`.
* `Manifold3.IsBoundaryParallelRel.exists_isotopy`: the inclusion of a subset parallel into `B`
  moves through embeddings to an embedding into `B`, its points of `B` staying there.
* `Manifold3.isBoundaryParallelRel_image_iff`: invariance under homeomorphisms of the ambient
  space.
* `Manifold3.isBoundaryParallelRel_slice`: a level `F × {a}`, `a < 1`, of a product `F × [0,1]`
  is parallel to the top.
* `Manifold3.not_isBoundaryParallelRel_of_vertical_segment`: if `B` meets no level of
  `F × [0,1]` strictly between `0` and `1`, a subset containing a vertical segment `{x} × [0,1]`
  is not parallel into `B`.
* `Manifold3.isBoundaryParallel_iff_of_boundary_eq`, `Manifold3.isBoundaryParallel_image_iff`,
  `Manifold3.isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty`: the same for the boundary of
  the ambient space.
-/

open Topology unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {B S : Set M}

/-- The empty subset is boundary-parallel. -/
theorem isBoundaryParallelRel_empty (B : Set M) : IsBoundaryParallelRel B (∅ : Set M) :=
  ⟨fun p => p.1.2.elim, IsEmbedding.of_subsingleton _, fun s => s.2.elim, fun s => s.2.elim,
    fun s => s.2.elim⟩

/-- A nonempty boundary-parallel subset needs a nonempty boundary. -/
theorem IsBoundaryParallelRel.nonempty_boundary (h : IsBoundaryParallelRel B S) (hS : S.Nonempty) :
    B.Nonempty := by
  obtain ⟨f, -, -, h1, -⟩ := h
  obtain ⟨s, hs⟩ := hS
  exact ⟨f (⟨s, hs⟩, 1), h1 ⟨s, hs⟩⟩

/-- With respect to an empty boundary (a closed manifold) only the empty subset is
boundary-parallel. -/
theorem isBoundaryParallelRel_empty_boundary_iff :
    IsBoundaryParallelRel (∅ : Set M) S ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hS
    exact (h.nonempty_boundary (Set.nonempty_iff_ne_empty.2 hS)).ne_empty rfl
  · rintro rfl
    exact isBoundaryParallelRel_empty ∅

/-- Enlarging the boundary by points off the subset keeps it boundary-parallel. -/
theorem IsBoundaryParallelRel.mono {B' : Set M} (h : IsBoundaryParallelRel B S) (hB : B ⊆ B')
    (hS : S ∩ B' ⊆ B) : IsBoundaryParallelRel B' S := by
  obtain ⟨f, hf, h0, h1, hside⟩ := h
  exact ⟨f, hf, h0, fun s => hB (h1 s), fun s hs t => hB (hside s (hS ⟨s.2, hs⟩) t)⟩

/-- A boundary-parallel subset is homeomorphic to a subset of the boundary: the far end of the
product region. -/
theorem IsBoundaryParallelRel.exists_homeomorph_subset (h : IsBoundaryParallelRel B S) :
    ∃ T : Set M, T ⊆ B ∧ Nonempty (S ≃ₜ T) := by
  obtain ⟨f, hf, -, h1, -⟩ := h
  have he : IsEmbedding fun s : S => f (s, 1) :=
    hf.comp (isEmbedding_prodMkLeft (1 : I))
  refine ⟨Set.range fun s : S => f (s, 1), ?_, ⟨he.toHomeomorph⟩⟩
  rintro _ ⟨s, rfl⟩
  exact h1 s

/-- The inclusion of a boundary-parallel subset moves through embeddings to an embedding into
the boundary, and the points of the subset on the boundary stay on the boundary all the time:
the subset can be isotoped into the boundary. -/
theorem IsBoundaryParallelRel.exists_isotopy (h : IsBoundaryParallelRel B S) :
    ∃ H : S × I → M, Continuous H ∧ (∀ t : I, IsEmbedding fun s : S => H (s, t)) ∧
      (∀ s : S, H (s, 0) = s) ∧ (∀ s : S, H (s, 1) ∈ B) ∧
      ∀ s : S, (s : M) ∈ B → ∀ t : I, H (s, t) ∈ B := by
  obtain ⟨f, hf, h0, h1, hside⟩ := h
  exact ⟨f, hf.continuous, fun t => hf.comp (isEmbedding_prodMkLeft t), h0, h1, hside⟩

/-- Two points of a boundary-parallel subset that lie on the boundary and are joined by a path
in the subset are joined by a path in the boundary. -/
theorem IsBoundaryParallelRel.joinedIn (h : IsBoundaryParallelRel B S) {x y : M}
    (hxy : JoinedIn S x y) (hx : x ∈ B) (hy : y ∈ B) : JoinedIn B x y := by
  obtain ⟨f, hf, h0, h1, hside⟩ := h
  have hc : Continuous f := hf.continuous
  -- the side of the product region joins a boundary point of `S` to its far end
  have key : ∀ s : S, (s : M) ∈ B → JoinedIn B (s : M) (f (s, 1)) := fun s hs =>
    ⟨{ toFun := fun t => f (s, t)
       continuous_toFun := hc.comp (by fun_prop)
       source' := h0 s
       target' := rfl }, fun t => hside s hs t⟩
  have hxS : x ∈ S := hxy.source_mem
  have hyS : y ∈ S := hxy.target_mem
  obtain ⟨γ, hγ⟩ := hxy
  -- the far end of the product region over a path of `S`
  have far : JoinedIn B (f (⟨x, hxS⟩, 1)) (f (⟨y, hyS⟩, 1)) :=
    ⟨{ toFun := fun t => f (⟨γ t, hγ t⟩, 1)
       continuous_toFun := hc.comp (by fun_prop)
       source' := by simp
       target' := by simp }, fun t => h1 _⟩
  exact ((key ⟨x, hxS⟩ hx).trans far).trans (key ⟨y, hyS⟩ hy).symm

/-- Homeomorphisms of the ambient space carry boundary-parallel subsets to boundary-parallel
subsets. -/
theorem IsBoundaryParallelRel.image {N : Type*} [TopologicalSpace N] (φ : M ≃ₜ N)
    (h : IsBoundaryParallelRel B S) : IsBoundaryParallelRel (φ '' B) (φ '' S) := by
  obtain ⟨f, hf, h0, h1, hside⟩ := h
  refine ⟨fun p => φ (f ((φ.image S).symm p.1, p.2)), ?_, fun s => ?_, fun s => ?_,
    fun s hs t => ?_⟩
  · exact φ.isEmbedding.comp (hf.comp ((φ.image S).symm.isEmbedding.prodMap IsEmbedding.id))
  · change φ (f ((φ.image S).symm s, 0)) = s
    rw [h0]
    exact congrArg Subtype.val ((φ.image S).apply_symm_apply s)
  · exact Set.mem_image_of_mem φ (h1 _)
  · refine Set.mem_image_of_mem φ (hside _ ?_ t)
    have h2 : φ ((φ.image S).symm s : M) = s :=
      congrArg Subtype.val ((φ.image S).apply_symm_apply s)
    obtain ⟨b, hb, hbs⟩ := hs
    have h3 : ((φ.image S).symm s : M) = b := φ.injective (h2.trans hbs.symm)
    rw [h3]
    exact hb

/-- Being boundary-parallel is invariant under homeomorphisms of the ambient space. -/
theorem isBoundaryParallelRel_image_iff {N : Type*} [TopologicalSpace N] (φ : M ≃ₜ N) :
    IsBoundaryParallelRel (φ '' B) (φ '' S) ↔ IsBoundaryParallelRel B S := by
  refine ⟨fun h => ?_, fun h => h.image φ⟩
  have key : ∀ A : Set M, φ.symm '' (φ '' A) = A := fun A => by
    rw [Set.image_image]
    simp
  have h' := h.image φ.symm
  rwa [key, key] at h'

section Product

variable {F : Type*} [TopologicalSpace F]

/-- In a product `F × [0,1]` the level `F × {a}` with `0 ≤ a < 1` is parallel to the top
`F × {1}`, with respect to every boundary `B` that contains the top and, over each point `x`
with `(x, a) ∈ B`, the vertical segment from `(x, a)` up to the top. -/
theorem isBoundaryParallelRel_slice (B : Set (F × I)) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (htop : ∀ x : F, (x, (1 : I)) ∈ B)
    (hside : ∀ (x : F) (t : I), a ≤ (t : ℝ) → (x, (⟨a, ha0, ha1.le⟩ : I)) ∈ B → (x, t) ∈ B) :
    IsBoundaryParallelRel B {p : F × I | (p.2 : ℝ) = a} := by
  -- the level is a copy of `F`
  let e : {p : F × I | (p.2 : ℝ) = a} ≃ₜ F :=
    { toFun := fun s => s.1.1
      invFun := fun x => ⟨(x, ⟨a, ha0, ha1.le⟩), rfl⟩
      left_inv := fun s => Subtype.ext (Prod.ext rfl (Subtype.ext (Eq.symm s.2)))
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  -- the affine map of `[0,1]` onto `[a,1]`
  have hmem : ∀ t : I, a + (t : ℝ) * (1 - a) ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  let g : I → I := fun t => ⟨a + (t : ℝ) * (1 - a), hmem t⟩
  have hg : IsEmbedding g := by
    refine (Continuous.isClosedEmbedding (Continuous.subtype_mk (by fun_prop) _) ?_).isEmbedding
    intro t t' htt
    have h1 : a + (t : ℝ) * (1 - a) = a + (t' : ℝ) * (1 - a) := congrArg Subtype.val htt
    have h2 : (1 - a) ≠ 0 := by linarith
    exact Subtype.ext (mul_right_cancel₀ h2 (by linarith))
  refine ⟨Prod.map e g, e.isEmbedding.prodMap hg, fun s => ?_, fun s => ?_, fun s hs t => ?_⟩
  · refine Prod.ext rfl (Subtype.ext ?_)
    change a + ((0 : I) : ℝ) * (1 - a) = ((s : F × I).2 : ℝ)
    rw [s.2]
    simp
  · have h1 : g 1 = 1 := Subtype.ext (by change a + ((1 : I) : ℝ) * (1 - a) = ((1 : I) : ℝ); simp)
    change ((s : F × I).1, g 1) ∈ B
    rw [h1]
    exact htop _
  · refine hside _ (g t) ?_ ?_
    · change a ≤ a + (t : ℝ) * (1 - a)
      nlinarith [t.2.1]
    · have h2 : ((s : F × I).1, (⟨a, ha0, ha1.le⟩ : I)) = (s : F × I) :=
        Prod.ext rfl (Subtype.ext (Eq.symm s.2))
      have h3 : ((s : F × I).1, (⟨a, ha0, ha1.le⟩ : I)) ∈ B := by
        rw [h2]
        exact hs
      exact h3

/-- If the boundary `B` of `F × [0,1]` lies in the two ends `F × {0}` and `F × {1}`, a subset that
contains a vertical segment `{x} × [0,1]` with both end points on `B` is not boundary-parallel:
its boundary points would be joined inside `B`. -/
theorem not_isBoundaryParallelRel_of_vertical_segment {B S : Set (F × I)}
    (hB : B ⊆ {p : F × I | p.2 = 0 ∨ p.2 = 1}) (x : F) (hx : ∀ t : I, (x, t) ∈ S)
    (h0 : (x, (0 : I)) ∈ B) (h1 : (x, (1 : I)) ∈ B) : ¬ IsBoundaryParallelRel B S := by
  intro h
  have hS : JoinedIn S (x, (0 : I)) (x, (1 : I)) :=
    ⟨{ toFun := fun t => (x, t)
       continuous_toFun := by fun_prop
       source' := rfl
       target' := rfl }, hx⟩
  obtain ⟨γ, hγ⟩ := h.joinedIn hS h0 h1
  have hc : Continuous fun t : I => ((γ t).2 : ℝ) := by fun_prop
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (((γ 0).2 : I) : ℝ) (((γ 1).2 : I) : ℝ) := by
    rw [γ.source, γ.target]
    constructor <;> norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hc hmem
  have ht' : ((γ t).2 : ℝ) = 1 / 2 := ht
  rcases hB (hγ t) with h2 | h2
  · have h3 : ((γ t).2 : ℝ) = 0 := by rw [h2]; rfl
    linarith
  · have h3 : ((γ t).2 : ℝ) = 1 := by rw [h2]; rfl
    linarith

end Product

section Boundary

variable {N : Type*} [TopologicalSpace N]

/-- A subset is boundary-parallel if and only if it is parallel into the boundary of the ambient
space, however that boundary is described. -/
theorem isBoundaryParallel_iff_of_boundary_eq (hB : TopManifold.boundary 3 M = B) :
    IsBoundaryParallel S ↔ IsBoundaryParallelRel B S := by
  subst hB
  rfl

/-- In a space with empty boundary, such as a closed 3-manifold, only the empty subset is
boundary-parallel. -/
theorem isBoundaryParallel_iff_eq_empty_of_boundary_eq_empty
    (h : TopManifold.boundary 3 M = ∅) : IsBoundaryParallel S ↔ S = ∅ :=
  (isBoundaryParallel_iff_of_boundary_eq h).trans isBoundaryParallelRel_empty_boundary_iff

/-- The image of a boundary-parallel subset under a homeomorphism is boundary-parallel. -/
theorem IsBoundaryParallel.image (φ : M ≃ₜ N) (h : IsBoundaryParallel S) :
    IsBoundaryParallel (φ '' S) :=
  (isBoundaryParallel_iff_of_boundary_eq (TopManifold.image_boundary φ).symm).mpr
    (IsBoundaryParallelRel.image φ h)

/-- Homeomorphisms preserve and reflect boundary-parallel subsets. -/
theorem isBoundaryParallel_image_iff (φ : M ≃ₜ N) :
    IsBoundaryParallel (φ '' S) ↔ IsBoundaryParallel S := by
  rw [isBoundaryParallel_iff_of_boundary_eq (TopManifold.image_boundary φ).symm,
    isBoundaryParallelRel_image_iff]
  rfl

end Boundary

end Manifold3
