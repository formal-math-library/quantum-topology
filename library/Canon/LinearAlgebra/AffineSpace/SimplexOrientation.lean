import Canon.Lemmas.LinearAlgebra.AffineSpace.EdgeVectorPerm
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Data.Real.Basic

/-!
# Oriented simplices and the orientation induced by an order of the vertices

An oriented `n`-simplex in a real affine space is an `n`-simplex, given by its `n + 1` affinely
independent vertices, together with a class of orderings of the vertices, where two orderings are
in the same class when they differ by an even permutation (`Affine.OrientedSimplex`).  An ordering
`p₀, …, pₙ` of the vertices orients the tangent space of the simplex, the same at all its points,
by making the edge vectors `p₁ - p₀, …, pₙ - p₀` a positively oriented basis; orderings in the same
class give the same orientation, which is `Affine.OrientedSimplex.orientation`.
-/

open Module

noncomputable section

namespace Affine

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {n : ℕ}

/-- The classes of orderings of a set `s` of `n + 1` points.  An ordering of `s` is a listing
`e 0, …, e n` of its points without repetition; the orderings `e` and `e'` are in the same class
when the permutation that carries the place of each point in `e` to its place in `e'` is even,
which is to say that an even permutation of the points carries one ordering to the other. -/
def OrientedSimplex.orderingSetoid (s : Set P) (n : ℕ) : Setoid (Fin (n + 1) ≃ s) where
  r e e' := Equiv.Perm.sign (e.trans e'.symm) = 1
  iseqv :=
    ⟨fun e => by rw [Equiv.self_trans_symm]; exact Equiv.Perm.sign_refl,
      fun {e e'} h => by
        have h' : e'.trans e.symm = (e.trans e'.symm).symm := rfl
        rw [h', Equiv.Perm.sign_symm, h],
      fun {e e' e''} h h' => by
        have h'' : e.trans e''.symm = (e.trans e'.symm).trans (e'.trans e''.symm) := by
          ext i
          simp
        rw [h'', Equiv.Perm.sign_trans, h, h', one_mul]⟩

variable (P) in
/-- An oriented `n`-simplex in a real affine space `P`: the simplex with a set `s` of `n + 1`
affinely independent points as its vertices, together with a class of orderings of the vertices,
two orderings being in the same class when an even permutation of the vertices carries one to
the other. -/
def OrientedSimplex (n : ℕ) : Type _ :=
  Σ s : {s : Set P // AffineIndependent ℝ ((↑) : s → P)},
    Quotient (OrientedSimplex.orderingSetoid (s : Set P) n)

namespace OrientedSimplex

/-- The set of vertices of an oriented simplex. -/
abbrev vertices (K : OrientedSimplex P n) : Set P :=
  K.1

/-- The class of orderings of the vertices of an oriented simplex. -/
abbrev orderClass (K : OrientedSimplex P n) : Quotient (orderingSetoid K.vertices n) :=
  K.2

/-- The vertices of an oriented simplex are affinely independent. -/
theorem independent (K : OrientedSimplex P n) : AffineIndependent ℝ ((↑) : K.vertices → P) :=
  K.1.2

/-- The vertices of a simplex, listed in an order, are an affinely independent family. -/
theorem affineIndependent_coe (K : OrientedSimplex P n) (e : Fin (n + 1) ≃ K.vertices) :
    AffineIndependent ℝ fun i => (e i : P) :=
  K.independent.comp_embedding e.toEmbedding

/-- A listing of the vertices of a simplex has the set of vertices as its range. -/
theorem range_coe (K : OrientedSimplex P n) (e : Fin (n + 1) ≃ K.vertices) :
    Set.range (fun i => (e i : P)) = K.vertices :=
  Set.ext fun x => ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- The tangent space of an `n`-simplex has dimension `n`. -/
theorem finrank_vectorSpan (K : OrientedSimplex P n) (e : Fin (n + 1) ≃ K.vertices) :
    finrank ℝ (vectorSpan ℝ K.vertices) = n := by
  have h := (K.affineIndependent_coe e).finrank_vectorSpan (Fintype.card_fin (n + 1))
  rwa [K.range_coe e] at h

/-- The tangent space of a simplex has finite dimension. -/
theorem finiteDimensional_vectorSpan (K : OrientedSimplex P n) (e : Fin (n + 1) ≃ K.vertices) :
    FiniteDimensional ℝ (vectorSpan ℝ K.vertices) :=
  K.range_coe e ▸ finiteDimensional_vectorSpan_range ℝ fun i => (e i : P)

/-- The edge vectors from the first vertex of an ordering to the others are linearly
independent. -/
theorem linearIndependent_vsub (K : OrientedSimplex P n) (e : Fin (n + 1) ≃ K.vertices) :
    LinearIndependent ℝ fun i : Fin n =>
      (⟨(e i.succ : P) -ᵥ (e 0 : P), vsub_mem_vectorSpan ℝ (e i.succ).2 (e 0).2⟩ :
        vectorSpan ℝ K.vertices) :=
  have hli (p : Fin (n + 1) → P) (hp : AffineIndependent ℝ p) :
      LinearIndependent ℝ fun i : Fin n => p i.succ -ᵥ p 0 :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ p 0).1 hp).comp
      (fun i => ⟨i.succ, Fin.succ_ne_zero i⟩)
      fun _ _ hij => Fin.succ_injective _ (congrArg Subtype.val hij)
  LinearIndependent.of_comp (vectorSpan ℝ K.vertices).subtype
    (hli (fun i => (e i : P)) (K.affineIndependent_coe e))

/-- The basis `(p₁ - p₀, …, pₙ - p₀)` of the tangent space `vectorSpan ℝ {p₀, …, pₙ}` of a
simplex, for an ordering `p₀, …, pₙ` of its vertices: the edge vectors from the first vertex to
the others, in their order. -/
def edgeBasis (K : OrientedSimplex P n) (e : Fin (n + 1) ≃ K.vertices) :
    Basis (Fin n) ℝ (vectorSpan ℝ K.vertices) :=
  have : FiniteDimensional ℝ (vectorSpan ℝ K.vertices) := K.finiteDimensional_vectorSpan e
  basisOfLinearIndependentOfCardEqFinrank'
    (fun i => ⟨(e i.succ : P) -ᵥ (e 0 : P), vsub_mem_vectorSpan ℝ (e i.succ).2 (e 0).2⟩)
    (K.linearIndependent_vsub e) ((Fintype.card_fin n).trans (K.finrank_vectorSpan e).symm)

/-- The `i`-th vector of the edge basis is the edge from the first vertex of the ordering to the
vertex in place `i + 1`. -/
theorem coe_edgeBasis (K : OrientedSimplex P n) (e : Fin (n + 1) ≃ K.vertices) (i : Fin n) :
    (K.edgeBasis e i : V) = (e i.succ : P) -ᵥ (e 0 : P) := by
  simp [edgeBasis]

/-- The edge basis of an ordering of the vertices has, with respect to the edge basis of another
ordering, the determinant `1` or `-1`: the signature of the permutation between the two. -/
theorem det_edgeBasis (K : OrientedSimplex P n) (e e' : Fin (n + 1) ≃ K.vertices) :
    (K.edgeBasis e).det (K.edgeBasis e') = ((Equiv.Perm.sign (e.trans e'.symm) : ℤ) : ℝ) := by
  let w : Fin (n + 1) → vectorSpan ℝ K.vertices := fun k =>
    ⟨(e k : P) -ᵥ (e 0 : P), vsub_mem_vectorSpan ℝ (e k).2 (e 0).2⟩
  have hw : ∀ i : Fin n, w i.succ - w 0 = K.edgeBasis e i := fun i =>
    Subtype.ext (by simp [w, coe_edgeBasis])
  have h := (K.edgeBasis e).det_sub_perm w hw (e'.trans e.symm)
  have hs : e'.trans e.symm = (e.trans e'.symm).symm := rfl
  rw [hs, Equiv.Perm.sign_symm] at h
  rw [← h]
  congr 1
  funext i
  apply Subtype.ext
  simp [w, coe_edgeBasis]

/-- Two orderings of the vertices give edge bases with the same orientation exactly when they
differ by an even permutation. -/
theorem orientation_edgeBasis_eq_iff (K : OrientedSimplex P n)
    (e e' : Fin (n + 1) ≃ K.vertices) :
    (K.edgeBasis e).orientation = (K.edgeBasis e').orientation ↔
      Equiv.Perm.sign (e.trans e'.symm) = 1 := by
  rw [Basis.orientation_eq_iff_det_pos, det_edgeBasis]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.trans e'.symm)) with h | h <;> rw [h] <;>
    norm_num

/-- The orientation of an oriented `n`-simplex as an orientation of its tangent space
`vectorSpan ℝ {p₀, …, pₙ}`, the same at every point of the simplex: the one for which the edge
vectors `(p₁ - p₀, …, pₙ - p₀)` are a positively oriented basis, where `p₀, …, pₙ` is any
ordering of the vertices in the class of the oriented simplex.

The source takes the simplex in `ℝ^N` and numbers its vertices from `1`; here it lies in any
affine space over a real vector space, and the vertices are numbered from `0`.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.40
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.41

Convention: an oriented simplex is `Affine.OrientedSimplex`, in any real affine space, an ordering being a listing of the vertices from 0; this is the orientation of the tangent space that its class induces; in an ordered triangulation the simplices get theirs by `Geometry.SimplicialComplex.faceOrientation`.
-/
def orientation (K : OrientedSimplex P n) : Orientation ℝ (vectorSpan ℝ K.vertices) (Fin n) :=
  Quotient.lift (fun e => (K.edgeBasis e).orientation)
    (fun e e' h => (K.orientation_edgeBasis_eq_iff e e').2 h) K.orderClass

end OrientedSimplex

end Affine
