/-
The standard simplex as an ordered and oriented simplicial complex, for tests.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# The standard simplex

The simplicial complex of all faces of the simplex spanned by the standard basis vectors
`e_0, …, e_n` of `ℝ^(n+1)`, with its vertices in the order `e_0 < e_1 < ⋯ < e_n` of their numbers
and the orientation for which the vertices in increasing order are positive.

* `Geometry.SimplicialComplex.StandardSimplex.complex`: the complex.
* `Geometry.SimplicialComplex.StandardSimplex.vertexEquiv`: the numbering `i ↦ e_i` of its
  vertices.
* `Geometry.SimplicialComplex.StandardSimplex.vertexOrder`: the linear order of its vertices, by
  their numbers.
* `Geometry.SimplicialComplex.StandardSimplex.top`: its `n`-simplex, the only one
  (`eq_top`, `uniqueSimplices`); there is no simplex of larger dimension (`isEmpty_simplices`).
* `Geometry.SimplicialComplex.StandardSimplex.orientation`: the orientation in dimension `n` with
  value `1` on the vertices in increasing order (`orientation_top`).
* `Geometry.SimplicialComplex.StandardSimplex.zeroOrientation`: in a dimension above `n`, where
  there are no simplices, the orientation that is zero.
-/

namespace Geometry.SimplicialComplex.StandardSimplex

variable (n : ℕ)

/-- The standard basis vectors of `ℝ^(n+1)`. -/
noncomputable def verts : Finset (Fin (n + 1) → ℝ) :=
  Finset.univ.image fun i : Fin (n + 1) => Pi.single i (1 : ℝ)

/-- The points are the standard basis of `ℝ^(n+1)`. -/
theorem coe_verts :
    (verts n : Set (Fin (n + 1) → ℝ)) = Set.range (Pi.basisFun ℝ (Fin (n + 1))) := by
  ext x
  simp [verts, Pi.basisFun_apply]

/-- The standard basis vectors are affinely independent. -/
theorem affineIndependent_verts :
    AffineIndependent ℝ (fun x => x : ↥(verts n : Set (Fin (n + 1) → ℝ)) → Fin (n + 1) → ℝ) := by
  rw [coe_verts]
  exact (Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.affineIndependent.range

/-- The standard simplex: the simplex spanned by the standard basis of `ℝ^(n+1)`, with all its
faces. -/
noncomputable def complex : SimplicialComplex ℝ (Fin (n + 1) → ℝ) :=
  SimplicialComplex.ofErase {s | s ⊆ verts n}
    (fun _ hs => (affineIndependent_verts n).mono (Finset.coe_subset.2 hs))
    (fun _ _ h hs => Finset.Subset.trans h hs)
    (fun _ hs _ ht =>
      (AffineIndependent.convexHull_inter (s := verts n) (affineIndependent_verts n) hs ht).ge)

/-- The faces of the standard simplex are the non-empty sets of standard basis vectors. -/
theorem mem_faces (s : Finset (Fin (n + 1) → ℝ)) :
    s ∈ (complex n).faces ↔ s ∈ ({t | t ⊆ verts n} : Set (Finset (Fin (n + 1) → ℝ))) \ {∅} :=
  Iff.rfl

/-- The `i`-th standard basis vector as a vertex of the standard simplex. -/
noncomputable def vertex (i : Fin (n + 1)) : (complex n).vertices :=
  ⟨Pi.single i 1, SimplicialComplex.mem_vertices.2 ((mem_faces n _).2
    ⟨Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.singleton_ne_empty _⟩)⟩

/-- The vertices are distinct. -/
theorem vertex_injective : Function.Injective (vertex n) := by
  intro i j h
  by_contra hij
  have h' := congrFun (congrArg Subtype.val h) i
  simp [vertex, hij] at h'

/-- Every vertex of the standard simplex is a standard basis vector. -/
theorem vertex_surjective : Function.Surjective (vertex n) := by
  intro x
  have hx := Finset.singleton_subset_iff.1
    ((mem_faces n _).1 (SimplicialComplex.mem_vertices.1 x.2)).1
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
  exact ⟨i, Subtype.ext hi⟩

/-- The numbering of the vertices of the standard simplex: the vertex number `i` is the `i`-th
standard basis vector. -/
noncomputable def vertexEquiv : Fin (n + 1) ≃ (complex n).vertices :=
  Equiv.ofBijective (vertex n) ⟨vertex_injective n, vertex_surjective n⟩

/-- The vertices of the standard simplex, ordered by their numbers: the `i`-th standard basis
vector is below the `j`-th one exactly if `i < j`. -/
@[reducible] noncomputable def vertexOrder : LinearOrder (complex n).vertices :=
  LinearOrder.lift' (vertexEquiv n).symm (vertexEquiv n).symm.injective

/-- The vertices, read in `ℝ^(n+1)`, are the standard basis. -/
theorem map_vertex :
    (Finset.univ.image (vertex n)).map (Function.Embedding.subtype _) = verts n := by
  ext x
  simp [vertex, verts]

/-- The `n`-simplex of the standard simplex. -/
noncomputable def top : (complex n).Simplices n :=
  ⟨Finset.univ.image (vertex n), by
    rw [map_vertex]
    exact (mem_faces n _).2 ⟨Finset.Subset.refl _, Finset.nonempty_iff_ne_empty.1
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩⟩,
    by rw [Finset.card_image_of_injective _ (vertex_injective n), Finset.card_univ,
      Fintype.card_fin]⟩

/-- The vertices of every simplex are vertices of the `n`-simplex. -/
theorem subset_top {m : ℕ} (s : (complex n).Simplices m) : s.1 ⊆ (top n).1 := fun x _ => by
  obtain ⟨i, rfl⟩ := vertex_surjective n x
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The standard simplex has one `n`-simplex. -/
theorem eq_top (s : (complex n).Simplices n) : s = top n :=
  Subtype.ext (Finset.eq_of_subset_of_card_le (subset_top n s)
    ((top n).2.2.trans s.2.2.symm).le)

/-- The `n`-simplices of the standard simplex form a one-element type. -/
@[reducible] noncomputable def uniqueSimplices : Unique ((complex n).Simplices n) :=
  ⟨⟨top n⟩, eq_top n⟩

/-- The standard simplex has no simplex of dimension above `n`. -/
theorem isEmpty_simplices {m : ℕ} (h : n < m) : IsEmpty ((complex n).Simplices m) :=
  ⟨fun s => absurd (Finset.card_le_card (subset_top n s)) (by
    rw [s.2.2, (top n).2.2]
    omega)⟩

section Orientation

attribute [local instance] vertexOrder

/-- The vertices of the `n`-simplex in increasing order, as points of `ℝ^(n+1)`. -/
noncomputable def pos (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  ((top n).1.orderEmbOfFin (top n).2.2 i).1

/-- The ordered vertices are distinct. -/
theorem pos_injective : Function.Injective (pos n) := fun _ _ h =>
  ((top n).1.orderEmbOfFin (top n).2.2).injective (Subtype.ext h)

/-- The standard basis vectors are the ordered vertices. -/
theorem mem_verts_iff (x : Fin (n + 1) → ℝ) : x ∈ verts n ↔ ∃ i, pos n i = x := by
  rw [← map_vertex, Finset.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ Set.range ((top n).1.orderEmbOfFin (top n).2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hv
    obtain ⟨i, rfl⟩ := hv'
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, Finset.orderEmbOfFin_mem (top n).1 (top n).2.2 i, rfl⟩

open scoped Classical in
/-- The matrix of a family of `n + 1` points relative to the ordered vertices: its entry at
`(i, j)` is `1` if the `j`-th point is the `i`-th vertex, and `0` otherwise. -/
noncomputable def incidence (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => if f j = pos n i then 1 else 0

/-- The matrix of the ordered vertices is the identity. -/
theorem incidence_pos : incidence n (pos n) = 1 := by
  ext i j
  simp [incidence, (pos_injective n).eq_iff, Matrix.one_apply, eq_comm]

/-- Permuting the points permutes the columns of their matrix. -/
theorem incidence_comp (f : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) :
    incidence n (f ∘ σ) = (incidence n f).submatrix id σ :=
  rfl

/-- The vertices of an ordered `n`-face are the ordered vertices, permuted. -/
theorem exists_perm_of_isOrderedFace {f : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hf : (complex n).IsOrderedFace f) : ∃ π : Equiv.Perm (Fin (n + 1)), f = pos n ∘ π := by
  have h : ∀ j, ∃ i, pos n i = f j := fun j =>
    (mem_verts_iff n _).1
      (((mem_faces n _).1 hf.2).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  choose p hp using h
  have hinj : Function.Injective p := fun j j' hjj' =>
    hf.1 ((hp j).symm.trans ((congrArg (pos n) hjj').trans (hp j')))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj), funext fun j => (hp j).symm⟩

/-- A family of points is an ordered face exactly if a permutation of it is. -/
theorem isOrderedFace_comp_iff (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (complex n).IsOrderedFace (f ∘ σ) ↔ (complex n).IsOrderedFace f := by
  have himg : Finset.univ.image (f ∘ σ) = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨j, h⟩ => ⟨σ j, h⟩, fun ⟨j, h⟩ => ⟨σ.symm j, by rw [σ.apply_symm_apply, h]⟩⟩
  rw [IsOrderedFace, IsOrderedFace, himg, Function.Injective.of_comp_iff' f σ.bijective]

open scoped Classical in
/-- The orientation of the standard simplex in dimension `n` whose value on a family of `n + 1`
points is the sign of the permutation that takes the vertices in increasing order to it, and `0`
if the family is not an ordered face. -/
noncomputable def orientation : (complex n).Orientation n where
  toFun f := if (complex n).IsOrderedFace f then (incidence n f).det else 0
  toFun_eq_zero f hf := if_neg hf
  toFun_eq_one_or f hf := by
    obtain ⟨π, rfl⟩ := exists_perm_of_isOrderedFace n hf
    rw [if_pos hf, incidence_comp, incidence_pos, Matrix.det_permute', Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  toFun_comp_perm f σ := by
    by_cases hf : (complex n).IsOrderedFace f
    · rw [if_pos ((isOrderedFace_comp_iff n f σ).2 hf), if_pos hf, incidence_comp,
        Matrix.det_permute']
      simp
    · rw [if_neg (mt (isOrderedFace_comp_iff n f σ).1 hf), if_neg hf, mul_zero]
  opposite a b g hab _ ha hb := by
    obtain ⟨π, hπ⟩ := exists_perm_of_isOrderedFace n ha
    obtain ⟨π', hπ'⟩ := exists_perm_of_isOrderedFace n hb
    have hs : ∀ j : Fin n, π j.succ = π' j.succ := fun j =>
      pos_injective n ((congrFun hπ j.succ).symm.trans (congrFun hπ' j.succ))
    have h0 : π'.symm (π 0) = 0 := by
      rcases Fin.eq_zero_or_eq_succ (π'.symm (π 0)) with h | ⟨j, hj⟩
      · exact h
      · have h1 : π 0 = π j.succ := by rw [hs, ← hj, π'.apply_symm_apply]
        exact absurd (π.injective h1) (Fin.succ_ne_zero j).symm
    have hab' : a = b := by
      have h1 := congrFun hπ 0
      have h2 := congrFun hπ' 0
      simp only [Fin.cons_zero, Function.comp_apply] at h1 h2
      have h3 := congrArg π' h0
      rw [π'.apply_symm_apply] at h3
      rw [h1, h2, h3]
    exact absurd hab' hab

/-- The vertices of the `n`-simplex in increasing order are an ordered face. -/
theorem isOrderedFace_pos : (complex n).IsOrderedFace (pos n) := by
  refine ⟨pos_injective n, (mem_faces n _).2 ⟨fun x hx => ?_, ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact (mem_verts_iff n _).2 ⟨i, rfl⟩
  · exact Finset.nonempty_iff_ne_empty.1 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩

open scoped Classical in
/-- The orientation is `1` on the vertices of the `n`-simplex in increasing order. -/
theorem orientation_top :
    (orientation n).toFun (fun i => ((top n).1.orderEmbOfFin (top n).2.2 i : Fin (n + 1) → ℝ)) =
      1 := by
  change (if (complex n).IsOrderedFace (pos n) then (incidence n (pos n)).det else 0) = 1
  rw [if_pos (isOrderedFace_pos n), incidence_pos, Matrix.det_one]

end Orientation

/-- In a dimension above `n` the standard simplex has no ordered face. -/
theorem not_isOrderedFace {m : ℕ} (h : n < m) (f : Fin (m + 1) → Fin (n + 1) → ℝ) :
    ¬(complex n).IsOrderedFace f := fun hf => by
  have h1 := Finset.card_le_card ((mem_faces n _).1 hf.2).1
  rw [Finset.card_image_of_injective _ hf.1, Finset.card_univ, Fintype.card_fin, verts,
    Finset.card_image_of_injective _ (fun i j hij => by
      by_contra hne
      have := congrFun hij i
      simp [hne] at this), Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- In a dimension above `n`, where the standard simplex has no simplex, the orientation that is
zero. -/
def zeroOrientation {m : ℕ} (h : n < m) : (complex n).Orientation m where
  toFun _ := 0
  toFun_eq_zero _ _ := rfl
  toFun_eq_one_or f hf := absurd hf (not_isOrderedFace n h f)
  toFun_comp_perm _ _ := (mul_zero _).symm
  opposite _ _ _ _ _ ha := absurd ha (not_isOrderedFace n h _)

end Geometry.SimplicialComplex.StandardSimplex
