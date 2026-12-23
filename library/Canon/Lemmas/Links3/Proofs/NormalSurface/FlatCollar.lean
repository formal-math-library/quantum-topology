import Canon.Lemmas.NormalSurface.Gluing.CoordinatesUnique
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Lemmas.NormalSurfaces.Crushing.FlatCollar
import Canon.NormalSurface.Basic
import Canon.Topology.ThreeManifold.TwoSided

/-!
# The collar and the squares of a flat surface

The collar of a flat surface with a choice of sides is a bicollar of the surface, and the number of
squares that is read off from the coordinates of a surface is a normal coordinate of it.

## Main results

* `exists_bicollar_eq_flatCollar`: the collar is a bicollar.
* `squares_eq_normalCoord`: the number of squares for the normal coordinates of a surface.
* `squares_eq_ncard`: the same number for a surface in a glued space.
-/

open NormalSurface NormalSurfaces Set

namespace Published3.Links.FlatSurface

/-- The collar of a flat surface with a choice of sides is a bicollar of its inclusion. -/
theorem exists_bicollar_eq_flatCollar {τ : Type} [Finite τ] {g : TetrahedralGluing τ}
    {x : τ × Fin 10 → ℕ} {ν : τ × Fin 10 × ℕ → ZMod 2} {η : ℝ} (hx : IsFlatCoordinates g x)
    (hν : IsSideChoice g x ν) (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ B : (⟨Subtype.val, continuous_subtype_val⟩ : C(flatSurface x g, g.space)).Bicollar,
      ⇑B.toFun = flatCollar g x ν η := by
  obtain ⟨h, -, h0⟩ := hx.isOpenEmbedding_flatCollar hν hη hη'
  exact ⟨⟨⟨flatCollar g x ν η, h.continuous⟩, h, h0⟩, rfl⟩

/-- If the entries of `x` for triangles and squares are the normal coordinates of the subset `S` of
a triangulated space, the number of squares read off from `x` is the normal coordinate of `S` for
this type of squares. -/
theorem squares_eq_normalCoord {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (S : Set X)
    {x : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 10 → ℕ}
    (hx : ∀ s (k : Fin 7), x (s, k.castLE (by norm_num)) = T.normalCoord S (s, k))
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) (k : Fin 3) :
    squares x s k = T.normalCoord S (s, ⟨k + 4, by omega⟩) :=
  hx s ⟨k + 4, by omega⟩

/-- For a surface in a glued space with the coordinates `x`, the number of squares read off from `x`
is the number of the connected components of its part in the tetrahedron that are squares of the
type, as in the definition of the normal coordinates. -/
theorem squares_eq_ncard {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space}
    {x : τ × Fin 10 → ℕ} (hx : g.HasPieceCoordinates S x) (t : τ) (k : Fin 3) :
    squares x t k = {δ | δ ∈ TriangulationB.pieces (g.tetrahedronPart t S) ∧
      IsPieceOfType ⟨k + 4, by omega⟩ δ}.ncard := by
  obtain ⟨D, hD, hdisj, hpart⟩ := hx t
  have hne : ∀ p q, (D p ∩ D q).Nonempty → p = q := fun p q h => by
    by_contra hpq
    exact h.ne_empty (disjoint_iff_inter_eq_empty.1 (hdisj hpq))
  have hcomp : ∀ p, ∀ y ∈ D p, connectedComponentIn (g.tetrahedronPart t S) y = D p := by
    intro p y hy
    rw [hpart, ← sUnion_range]
    refine connectedComponentIn_sUnion_eq (finite_range D) ?_ ?_ ?_ (mem_range_self p) hy
    · rintro _ ⟨q, rfl⟩
      exact (isPieceOfType_topology (hD q)).2.1
    · rintro _ ⟨q, rfl⟩
      exact (isPieceOfType_topology (hD q)).2.2
    · rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ h
      exact congrArg D (hne q r h)
  let l : Fin 10 := ⟨k + 4, by omega⟩
  have hset : {δ | δ ∈ TriangulationB.pieces (g.tetrahedronPart t S) ∧ IsPieceOfType l δ} =
      (fun i : Fin (x (t, l)) => D ⟨l, i⟩) '' univ := by
    ext δ
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hδ⟩
      obtain ⟨⟨m, i⟩, hi⟩ := mem_iUnion.1 (hpart ▸ hy)
      rw [hcomp _ y hi] at hδ ⊢
      obtain rfl : m = l := (hD ⟨m, i⟩).unique hδ
      exact ⟨i, mem_univ i, rfl⟩
    · rintro ⟨i, -, rfl⟩
      obtain ⟨⟨y, hy⟩, -⟩ := isPieceOfType_topology (hD ⟨l, i⟩)
      exact ⟨⟨y, hpart ▸ mem_iUnion_of_mem _ hy, (hcomp _ y hy).symm⟩, hD ⟨l, i⟩⟩
  rw [hset, ncard_image_of_injective, ncard_univ, Nat.card_fin]
  intro i j (hij : D ⟨l, i⟩ = D ⟨l, j⟩)
  obtain ⟨⟨y, hy⟩, -⟩ := isPieceOfType_topology (hD ⟨l, i⟩)
  exact eq_of_heq (Sigma.mk.inj_iff.1 (hne ⟨l, i⟩ ⟨l, j⟩ ⟨y, hy, hij ▸ hy⟩)).2

end Published3.Links.FlatSurface
