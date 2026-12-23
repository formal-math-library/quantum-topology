import Canon.LinearAlgebra.AffineSpace.SimplexOrientation
import Canon.Topology.PiecewiseLinear.OrientedTriangulation
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# Tests for oriented simplices and their orientation

An oriented simplex is a set of affinely independent points with a class of orderings.

* Classes: every oriented simplex is given by an ordering of its vertices; it has `n + 1`
  vertices and a tangent space of dimension `n`; two orderings give the same oriented simplex
  exactly when an even permutation of the vertices carries one to the other.
* Orientation: a basis of the tangent space is positively oriented exactly when its determinant
  with respect to the edge vectors is positive; two orderings induce the same orientation exactly
  when they are in the same class, and opposite orientations otherwise, so that exchanging two
  vertices reverses the orientation and turning the vertices of a triangle cyclically keeps it;
  in positive dimension the oriented simplices with given vertices are two, one for each
  orientation of the tangent space; a point has the positive orientation.
* Examples: the simplex `0, b 0, …, b (n - 1)` of a basis `b` has the orientation of `b`, and in
  the plane the triangle `0, e₂, e₁` the orientation opposite to the standard one; on the real
  line the segment from `a` to `b` has the standard orientation exactly when `a < b`; in the
  octahedron with the vertices `±e₁, ±e₂, ±e₃` ordered by the height function `h (±eᵢ) = ±(i + 1)`
  the face `e₁, e₂, e₃` gets the orientation of the boundary of the octahedron and the face
  `-e₁, e₂, e₃` the opposite one.
* Link: in a simplicial complex with linearly ordered vertices a face receives the orientation
  induced by its vertices in increasing order, and this is the orientation that
  `Geometry.SimplicialComplex.faceOrientation` gives the face.
-/

namespace Affine.OrientedSimplex

open Module

section General

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {n : ℕ}

/-- The oriented simplex with the affinely independent set `s` of vertices and the class of the
ordering `e` of `s`. -/
abbrev ofOrdering {s : Set P} (hs : AffineIndependent ℝ ((↑) : s → P)) (e : Fin (n + 1) ≃ s) :
    OrientedSimplex P n :=
  ⟨⟨s, hs⟩, ⟦e⟧⟩

/-- The oriented simplex with the vertices of `K` and the class of the ordering `e`. -/
abbrev withOrdering (K : OrientedSimplex P n) (e : Fin (n + 1) ≃ K.vertices) : OrientedSimplex P n :=
  ofOrdering K.independent e

/-- Every oriented simplex is given by an ordering of its vertices. -/
theorem exists_withOrdering_eq (K : OrientedSimplex P n) : ∃ e, K.withOrdering e = K := by
  obtain ⟨e, he⟩ := Quotient.exists_rep K.orderClass
  exact ⟨e, Sigma.ext rfl (heq_of_eq he)⟩

/-- An oriented `n`-simplex has `n + 1` vertices. -/
theorem ncard_vertices (K : OrientedSimplex P n) : K.vertices.ncard = n + 1 := by
  obtain ⟨e, -⟩ := exists_withOrdering_eq K
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The tangent space of an oriented `n`-simplex has dimension `n`. -/
theorem finrank_vectorSpan_vertices (K : OrientedSimplex P n) :
    finrank ℝ (vectorSpan ℝ K.vertices) = n := by
  obtain ⟨e, -⟩ := exists_withOrdering_eq K
  exact K.finrank_vectorSpan e

/-- Two orderings of the vertices give the same oriented simplex exactly when the permutation
between them is even. -/
theorem withOrdering_eq_iff (K : OrientedSimplex P n) (e e' : Fin (n + 1) ≃ K.vertices) :
    K.withOrdering e = K.withOrdering e' ↔ Equiv.Perm.sign (e.trans e'.symm) = 1 := by
  constructor
  · intro h
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  · intro h
    have h' : (⟦e⟧ : Quotient (orderingSetoid K.vertices n)) = ⟦e'⟧ := Quotient.sound h
    exact Sigma.ext rfl (heq_of_eq h')

/-- A permutation `τ` of the vertices carries an ordering to one that gives the same oriented
simplex exactly when `τ` is even. -/
theorem withOrdering_trans_eq_iff (K : OrientedSimplex P n) [Fintype K.vertices]
    [DecidableEq K.vertices] (e : Fin (n + 1) ≃ K.vertices) (τ : Equiv.Perm K.vertices) :
    K.withOrdering (e.trans τ) = K.withOrdering e ↔ Equiv.Perm.sign τ = 1 := by
  rw [withOrdering_eq_iff, Equiv.Perm.sign_trans_trans_symm]

/-- A basis of the tangent space is positively oriented for the ordering `e` of the vertices
exactly when its determinant with respect to the edge vectors of `e` is positive. -/
theorem orientation_withOrdering_eq_iff_det_pos (K : OrientedSimplex P n)
    (e : Fin (n + 1) ≃ K.vertices) (b : Basis (Fin n) ℝ (vectorSpan ℝ K.vertices)) :
    (K.withOrdering e).orientation = b.orientation ↔ 0 < (K.edgeBasis e).det b :=
  Basis.orientation_eq_iff_det_pos _ _

/-- Two orderings of the vertices induce the same orientation of the tangent space exactly when
the permutation between them is even. -/
theorem orientation_withOrdering_eq_iff (K : OrientedSimplex P n)
    (e e' : Fin (n + 1) ≃ K.vertices) :
    (K.withOrdering e).orientation = (K.withOrdering e').orientation ↔
      Equiv.Perm.sign (e.trans e'.symm) = 1 :=
  K.orientation_edgeBasis_eq_iff e e'

/-- Two orderings of the vertices induce opposite orientations of the tangent space exactly when
the permutation between them is odd. -/
theorem orientation_withOrdering_eq_neg_iff (K : OrientedSimplex P n)
    (e e' : Fin (n + 1) ≃ K.vertices) :
    (K.withOrdering e).orientation = -(K.withOrdering e').orientation ↔
      Equiv.Perm.sign (e.trans e'.symm) = -1 := by
  have h := Basis.orientation_ne_iff_eq_neg (K.edgeBasis e') (K.withOrdering e).orientation
  have h' := orientation_withOrdering_eq_iff K e e'
  have h1 : (K.withOrdering e).orientation = -(K.withOrdering e').orientation ↔
      (K.withOrdering e).orientation ≠ (K.withOrdering e').orientation := h.symm
  rw [h1, ne_eq, h']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.trans e'.symm)) with h2 | h2 <;> rw [h2] <;>
    decide

/-- Two orderings of the vertices give the same oriented simplex exactly when they induce the
same orientation of the tangent space: the orientation does not depend on the ordering in the
class, and it determines the class. -/
theorem withOrdering_eq_iff_orientation_eq (K : OrientedSimplex P n)
    (e e' : Fin (n + 1) ≃ K.vertices) :
    K.withOrdering e = K.withOrdering e' ↔
      (K.withOrdering e).orientation = (K.withOrdering e').orientation := by
  rw [withOrdering_eq_iff, orientation_withOrdering_eq_iff]

/-- A permutation `τ` of the vertices carries an ordering to one that induces the same
orientation of the tangent space exactly when `τ` is even. -/
theorem orientation_withOrdering_trans_eq_iff (K : OrientedSimplex P n) [Fintype K.vertices]
    [DecidableEq K.vertices] (e : Fin (n + 1) ≃ K.vertices) (τ : Equiv.Perm K.vertices) :
    (K.withOrdering (e.trans τ)).orientation = (K.withOrdering e).orientation ↔
      Equiv.Perm.sign τ = 1 := by
  rw [← withOrdering_eq_iff_orientation_eq, withOrdering_trans_eq_iff]

/-- Exchanging two vertices in an ordering reverses the induced orientation. -/
theorem orientation_withOrdering_swap (K : OrientedSimplex P n) (e : Fin (n + 1) ≃ K.vertices)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    (K.withOrdering ((Equiv.swap i j).trans e)).orientation = -(K.withOrdering e).orientation := by
  rw [orientation_withOrdering_eq_neg_iff]
  have h : ((Equiv.swap i j).trans e).trans e.symm = Equiv.swap i j := by
    ext k
    simp
  rw [h, Equiv.Perm.sign_swap hij]

/-- Turning the three vertices of a triangle cyclically keeps the oriented triangle. -/
theorem withOrdering_finRotate_three (K : OrientedSimplex P 2) (e : Fin 3 ≃ K.vertices) :
    K.withOrdering ((finRotate 3).trans e) = K.withOrdering e := by
  rw [withOrdering_eq_iff]
  have h : ((finRotate 3).trans e).trans e.symm = finRotate 3 := by
    ext k
    simp
  rw [h, sign_finRotate]
  rfl

/-- Turning the three vertices of a triangle cyclically keeps the induced orientation. -/
theorem orientation_withOrdering_finRotate_three (K : OrientedSimplex P 2)
    (e : Fin 3 ≃ K.vertices) :
    (K.withOrdering ((finRotate 3).trans e)).orientation = (K.withOrdering e).orientation :=
  (withOrdering_eq_iff_orientation_eq K _ e).1 (withOrdering_finRotate_three K e)

/-- In positive dimension each orientation of the tangent space is induced by an ordering of the
vertices. -/
theorem exists_orientation_withOrdering_eq (K : OrientedSimplex P n) (hn : n ≠ 0)
    (o : Orientation ℝ (vectorSpan ℝ K.vertices) (Fin n)) :
    ∃ e, (K.withOrdering e).orientation = o := by
  obtain ⟨e, -⟩ := exists_withOrdering_eq K
  have hcard : Fintype.card (Fin n) = finrank ℝ (vectorSpan ℝ K.vertices) :=
    (Fintype.card_fin n).trans (K.finrank_vectorSpan e).symm
  have : FiniteDimensional ℝ (vectorSpan ℝ K.vertices) := K.finiteDimensional_vectorSpan e
  rcases o.eq_or_eq_neg (K.withOrdering e).orientation hcard with h | h
  · exact ⟨e, h.symm⟩
  · have : NeZero n := ⟨hn⟩
    exact ⟨(Equiv.swap 0 1).trans e, h ▸ orientation_withOrdering_swap K e Fin.zero_ne_one'⟩

/-- In positive dimension there are exactly two oriented simplices with given vertices: every
ordering of the vertices gives the oriented simplex of the ordering `e` or that of `e` with its
first two vertices exchanged, and these two are different. -/
theorem withOrdering_eq_or_eq_swap (K : OrientedSimplex P n) (hn : n ≠ 0)
    (e e' : Fin (n + 1) ≃ K.vertices) :
    haveI : NeZero n := ⟨hn⟩
    (K.withOrdering e' = K.withOrdering e ∨
        K.withOrdering e' = K.withOrdering ((Equiv.swap 0 1).trans e)) ∧
      K.withOrdering ((Equiv.swap 0 1).trans e) ≠ K.withOrdering e := by
  have : NeZero n := ⟨hn⟩
  have hs : ((Equiv.swap (0 : Fin (n + 1)) 1).trans e).trans e.symm = Equiv.swap 0 1 := by
    ext k
    simp
  have h01 : Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) 1) = -1 :=
    Equiv.Perm.sign_swap Fin.zero_ne_one'
  refine ⟨?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (e'.trans e.symm)) with h | h
    · exact Or.inl ((withOrdering_eq_iff K e' e).2 h)
    · refine Or.inr ((withOrdering_eq_iff K e' _).2 ?_)
      have h2 : e'.trans ((Equiv.swap (0 : Fin (n + 1)) 1).trans e).symm =
          (e'.trans e.symm).trans (Equiv.swap 0 1) := by
        ext k
        simp [Equiv.symm_swap]
      rw [h2, Equiv.Perm.sign_trans, h, h01]
      rfl
  · rw [Ne, withOrdering_eq_iff, hs, h01]
    decide

/-- A point, the simplex of dimension `0`, has the positive orientation. -/
theorem orientation_eq_positiveOrientation (K : OrientedSimplex P 0) :
    K.orientation = positiveOrientation := by
  obtain ⟨e, he⟩ := exists_withOrdering_eq K
  rw [← he]
  exact Basis.orientation_isEmpty _

end General

section Ordered

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {n : ℕ}

/-- The oriented simplex of a simplex with ordered vertices `p₀, …, pₙ`: the set of the vertices
with the class of the ordering `p₀, …, pₙ`. -/
noncomputable abbrev ofSimplex (s : Affine.Simplex ℝ P n) : OrientedSimplex P n :=
  ofOrdering s.independent.range (Equiv.ofInjective s.points s.independent.injective)

/-- Two orderings, of the vertices of two oriented simplices with the same vertices, give the
same oriented simplex exactly when the permutation between them is even. -/
theorem withOrdering_eq_withOrdering_iff (K K' : OrientedSimplex P n)
    (h : K'.vertices = K.vertices) (e : Fin (n + 1) ≃ K.vertices)
    (e' : Fin (n + 1) ≃ K'.vertices) :
    K'.withOrdering e' = K.withOrdering e ↔
      Equiv.Perm.sign (e'.trans ((Equiv.setCongr h).trans e.symm)) = 1 := by
  obtain ⟨⟨s, hs⟩, c⟩ := K
  obtain ⟨⟨s', hs'⟩, c'⟩ := K'
  change s' = s at h
  subst h
  exact withOrdering_eq_iff ⟨⟨s', hs⟩, c⟩ e' e

/-- A reordering of the vertices of a simplex gives the same oriented simplex exactly when it is
an even permutation. -/
theorem ofSimplex_reindex_eq_iff (s : Affine.Simplex ℝ P n) (σ : Equiv.Perm (Fin (n + 1))) :
    ofSimplex (s.reindex σ) = ofSimplex s ↔ Equiv.Perm.sign σ = 1 := by
  have h := withOrdering_eq_withOrdering_iff (ofSimplex s) (ofSimplex (s.reindex σ))
    (Affine.Simplex.reindex_range_points s σ)
    (Equiv.ofInjective s.points s.independent.injective)
    (Equiv.ofInjective (s.reindex σ).points (s.reindex σ).independent.injective)
  have hσ : (Equiv.ofInjective (s.reindex σ).points (s.reindex σ).independent.injective).trans
      ((Equiv.setCongr (Affine.Simplex.reindex_range_points s σ)).trans
        (Equiv.ofInjective s.points s.independent.injective).symm) = σ.symm :=
    Equiv.ext fun i => by
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq]
      exact Subtype.ext rfl
  rw [hσ, Equiv.Perm.sign_symm] at h
  exact h

/-- Two simplices with ordered vertices give the same oriented simplex exactly when an even
permutation of the vertices carries one to the other. -/
theorem ofSimplex_eq_iff (s t : Affine.Simplex ℝ P n) :
    ofSimplex t = ofSimplex s ↔
      ∃ σ : Equiv.Perm (Fin (n + 1)), Equiv.Perm.sign σ = 1 ∧ t = s.reindex σ := by
  constructor
  · intro h
    have hv : Set.range t.points = Set.range s.points := congrArg vertices h
    let σ : Equiv.Perm (Fin (n + 1)) := (Equiv.ofInjective t.points t.independent.injective).trans
      ((Equiv.setCongr hv).trans (Equiv.ofInjective s.points s.independent.injective).symm)
    have ht : t = s.reindex σ.symm := by
      refine Affine.Simplex.ext fun i => ?_
      exact (Equiv.apply_ofInjective_symm s.independent.injective
        ⟨t.points i, hv ▸ Set.mem_range_self i⟩).symm
    refine ⟨σ.symm, ?_, ht⟩
    rw [ht] at h
    exact (ofSimplex_reindex_eq_iff s σ.symm).1 h
  · rintro ⟨σ, hσ, rfl⟩
    exact (ofSimplex_reindex_eq_iff s σ).2 hσ

/-- The orientation of the oriented simplex of a simplex with ordered vertices `p₀, …, pₙ` is
that of the basis `p₁ - p₀, …, pₙ - p₀` of its tangent space. -/
theorem orientation_ofSimplex (s : Affine.Simplex ℝ P n)
    (b : Basis (Fin n) ℝ (vectorSpan ℝ (Set.range s.points)))
    (hb : ∀ i : Fin n, (b i : V) = s.points i.succ -ᵥ s.points 0) :
    (ofSimplex s).orientation = b.orientation := by
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => Subtype.ext ?_)
  rw [coe_edgeBasis, hb]
  rfl

end Ordered

section Corner

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- The simplex with ordered vertices `0, b 0, …, b (n - 1)`, for a basis `b` of a real vector
space: in the plane with its standard basis, the triangle `0, e₁, e₂`. -/
noncomputable def corner (b : Basis (Fin n) ℝ V) : Affine.Simplex ℝ V n :=
  ⟨Fin.cases 0 b, b.affineIndependent_of_sub_eq _ fun i => by simp⟩

/-- The tangent space of the corner simplex of a basis is the whole space. -/
theorem vectorSpan_corner (b : Basis (Fin n) ℝ V) :
    vectorSpan ℝ (Set.range (corner b).points) = ⊤ := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  exact (corner b).independent.vectorSpan_eq_top_of_card_eq_finrank_add_one
    (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b, Fintype.card_fin])

/-- The simplex `0, b 0, …, b (n - 1)` of a basis `b`, its vertices in this order, has the
orientation of `b`: the triangle `0, e₁, e₂` has the standard orientation of the plane. -/
theorem orientation_corner (b : Basis (Fin n) ℝ V) :
    Orientation.map (Fin n) (LinearEquiv.ofTop _ (vectorSpan_corner b))
        (ofSimplex (corner b)).orientation = b.orientation := by
  change Orientation.map (Fin n) (LinearEquiv.ofTop _ (vectorSpan_corner b))
    ((ofSimplex (corner b)).edgeBasis _).orientation = _
  rw [← Basis.orientation_map]
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
  rw [Basis.map_apply, LinearEquiv.ofTop_apply, coe_edgeBasis]
  change (corner b).points i.succ -ᵥ (corner b).points 0 = b i
  simp [corner]

/-- The triangle `0, e₂, e₁` in the plane, the triangle `0, e₁, e₂` with its last two vertices
exchanged, has the orientation opposite to the standard one. -/
theorem orientation_corner_swap :
    Orientation.map (Fin 2) (LinearEquiv.ofTop _ (vectorSpan_corner (Pi.basisFun ℝ (Fin 2))))
        ((ofSimplex (corner (Pi.basisFun ℝ (Fin 2)))).withOrdering
          ((Equiv.swap 1 2).trans (Equiv.ofInjective _
            (corner (Pi.basisFun ℝ (Fin 2))).independent.injective))).orientation =
      -(Pi.basisFun ℝ (Fin 2)).orientation := by
  rw [orientation_withOrdering_swap _ _ (by decide), Orientation.map_neg]
  exact congrArg Neg.neg (orientation_corner (Pi.basisFun ℝ (Fin 2)))

end Corner

section Line

/-- The tangent space of a segment of the real line is the whole line. -/
theorem vectorSpan_pair {a b : ℝ} (hab : a ≠ b) : vectorSpan ℝ (Set.range ![a, b]) = ⊤ :=
  (affineIndependent_of_ne ℝ hab).vectorSpan_eq_top_of_card_eq_finrank_add_one (by simp)

/-- On the real line the segment with the vertices ordered `a`, `b` has the standard orientation,
that of the basis vector `1`, exactly when `a < b`; for `b < a` it has the other one. -/
theorem orientation_pair_eq_iff {a b : ℝ} (hab : a ≠ b) :
    Orientation.map (Fin 1) (LinearEquiv.ofTop _ (vectorSpan_pair hab))
        (ofSimplex (⟨![a, b], affineIndependent_of_ne ℝ hab⟩ : Affine.Simplex ℝ ℝ 1)).orientation =
      (Basis.singleton (Fin 1) ℝ).orientation ↔ a < b := by
  change Orientation.map (Fin 1) (LinearEquiv.ofTop _ (vectorSpan_pair hab))
    ((ofSimplex (⟨![a, b], affineIndependent_of_ne ℝ hab⟩ : Affine.Simplex ℝ ℝ 1)).edgeBasis
      _).orientation = _ ↔ _
  rw [← Basis.orientation_map, eq_comm, Basis.orientation_eq_iff_det_pos,
    Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply, Basis.singleton_repr,
    Basis.map_apply, LinearEquiv.ofTop_apply, coe_edgeBasis]
  change 0 < (![a, b] : Fin 2 → ℝ) (Fin.succ default) -ᵥ (![a, b] : Fin 2 → ℝ) 0 ↔ a < b
  simp

end Line

section Octahedron

/-- The triangle in `ℝ³` with the vectors `B 0`, `B 1`, `B 2` of a basis as its vertices, in this
order. -/
noncomputable def basisTriangle (B : Basis (Fin 3) ℝ (Fin 3 → ℝ)) :
    Affine.Simplex ℝ (Fin 3 → ℝ) 2 :=
  ⟨B, B.linearIndependent.affineIndependent⟩

/-- The determinant of `w`, `a u + c v`, `b u + d v` is `a d - b c` times that of `w`, `u`,
`v`. -/
theorem det_smul_add_smul (w u v : Fin 3 → ℝ) (a b c d : ℝ) :
    Matrix.det (Matrix.of ![w, a • u + c • v, b • u + d • v]) =
      (a * d - b * c) * Matrix.det (Matrix.of ![w, u, v]) := by
  simp [Matrix.det_fin_three]
  ring

/-- For a triangle `p₀, p₁, p₂` in `ℝ³` and a basis `b` of its tangent plane, the determinant of
a vector `w` followed by `b 0`, `b 1` is the determinant of `b` with respect to the edge vectors
`p₁ - p₀`, `p₂ - p₀` times the determinant of `w`, `p₁ - p₀`, `p₂ - p₀`. -/
theorem det_eq_det_edgeBasis_mul (s : Affine.Simplex ℝ (Fin 3 → ℝ) 2)
    (b : Basis (Fin 2) ℝ (vectorSpan ℝ (Set.range s.points))) (w : Fin 3 → ℝ) :
    Matrix.det (Matrix.of ![w, (b 0 : Fin 3 → ℝ), (b 1 : Fin 3 → ℝ)]) =
      ((ofSimplex s).edgeBasis (Equiv.ofInjective s.points s.independent.injective)).det b *
        Matrix.det (Matrix.of ![w, s.points 1 - s.points 0, s.points 2 - s.points 0]) := by
  set E := (ofSimplex s).edgeBasis (Equiv.ofInjective s.points s.independent.injective) with hE
  have hE0 : (E 0 : Fin 3 → ℝ) = s.points 1 - s.points 0 := by
    rw [hE, coe_edgeBasis]
    rfl
  have hE1 : (E 1 : Fin 3 → ℝ) = s.points 2 - s.points 0 := by
    rw [hE, coe_edgeBasis]
    rfl
  have hb : ∀ j, (b j : Fin 3 → ℝ) =
      E.repr (b j) 0 • (s.points 1 - s.points 0) + E.repr (b j) 1 • (s.points 2 - s.points 0) :=
    fun j => by
      conv_lhs => rw [← E.sum_repr (b j)]
      rw [Fin.sum_univ_two]
      simp [hE0, hE1]
  rw [hb 0, hb 1, det_smul_add_smul, Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply]

/-- A basis `b 0, b 1` of the tangent plane of a triangle `p₀, p₁, p₂` in `ℝ³`, its vertices in
this order, is positively oriented exactly when the determinant of a vector `w` followed by
`b 0`, `b 1` has the sign of the determinant of `w`, `p₁ - p₀`, `p₂ - p₀`. -/
theorem orientation_ofSimplex_eq_iff_det_mul_pos (s : Affine.Simplex ℝ (Fin 3 → ℝ) 2)
    (b : Basis (Fin 2) ℝ (vectorSpan ℝ (Set.range s.points))) (w : Fin 3 → ℝ)
    (hw : Matrix.det (Matrix.of ![w, s.points 1 - s.points 0, s.points 2 - s.points 0]) ≠ 0) :
    (ofSimplex s).orientation = b.orientation ↔
      0 < Matrix.det (Matrix.of ![w, (b 0 : Fin 3 → ℝ), (b 1 : Fin 3 → ℝ)]) *
        Matrix.det (Matrix.of ![w, s.points 1 - s.points 0, s.points 2 - s.points 0]) := by
  rw [det_eq_det_edgeBasis_mul, mul_assoc]
  change ((ofSimplex s).edgeBasis (Equiv.ofInjective s.points s.independent.injective)).orientation
    = b.orientation ↔ _
  rw [Basis.orientation_eq_iff_det_pos]
  exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hw)).symm

/-- The face `e₁, e₂, e₃` of the octahedron with the vertices `±e₁, ±e₂, ±e₃` in `ℝ³`, its
vertices in increasing order for the height function `h (±eᵢ) = ±(i + 1)`. -/
noncomputable abbrev octahedronFace : Affine.Simplex ℝ (Fin 3 → ℝ) 2 :=
  basisTriangle (Pi.basisFun ℝ (Fin 3))

/-- The face `-e₁, e₂, e₃` of the octahedron with the vertices `±e₁, ±e₂, ±e₃` in `ℝ³`, its
vertices in increasing order for the height function `h (±eᵢ) = ±(i + 1)`. -/
noncomputable abbrev octahedronFaceNeg : Affine.Simplex ℝ (Fin 3 → ℝ) 2 :=
  basisTriangle ((Pi.basisFun ℝ (Fin 3)).unitsSMul ![-1, 1, 1])

/-- Example. The octahedron with the vertices `±e₁, ±e₂, ±e₃`, ordered by the height function
`h (±eᵢ) = ±(i + 1)`: its face `e₁, e₂, e₃`, the vertices in increasing order, gets the
orientation of the boundary of the octahedron. A basis `b 0, b 1` of its tangent plane is
positively oriented exactly when the outward normal `(1, 1, 1)` followed by `b 0`, `b 1` is a
positively oriented basis of space. -/
theorem orientation_octahedronFace_eq_iff
    (b : Basis (Fin 2) ℝ (vectorSpan ℝ (Set.range octahedronFace.points))) :
    (ofSimplex octahedronFace).orientation = b.orientation ↔
      0 < Matrix.det (Matrix.of ![![1, 1, 1], (b 0 : Fin 3 → ℝ), (b 1 : Fin 3 → ℝ)]) := by
  have hd : Matrix.det (Matrix.of ![![1, 1, 1],
      octahedronFace.points 1 - octahedronFace.points 0,
      octahedronFace.points 2 - octahedronFace.points 0]) = 3 := by
    simp [basisTriangle, Matrix.det_fin_three]
    norm_num
  rw [orientation_ofSimplex_eq_iff_det_mul_pos _ b ![1, 1, 1] (by rw [hd]; norm_num), hd]
  constructor <;> intro h <;> linarith

/-- Example. In the octahedron with the vertices `±e₁, ±e₂, ±e₃`, ordered by the height function
`h (±eᵢ) = ±(i + 1)`, the face `-e₁, e₂, e₃`, the vertices in increasing order, gets the
orientation opposite to that of the boundary of the octahedron. A basis `b 0, b 1` of its tangent
plane is positively oriented exactly when the outward normal `(-1, 1, 1)` followed by `b 0`,
`b 1` is a negatively oriented basis of space. So the orientations that an order of the vertices
gives the faces do not fit together to an orientation of the sphere. -/
theorem orientation_octahedronFaceNeg_eq_iff
    (b : Basis (Fin 2) ℝ (vectorSpan ℝ (Set.range octahedronFaceNeg.points))) :
    (ofSimplex octahedronFaceNeg).orientation = b.orientation ↔
      Matrix.det (Matrix.of ![![-1, 1, 1], (b 0 : Fin 3 → ℝ), (b 1 : Fin 3 → ℝ)]) < 0 := by
  have hd : Matrix.det (Matrix.of ![![-1, 1, 1],
      octahedronFaceNeg.points 1 - octahedronFaceNeg.points 0,
      octahedronFaceNeg.points 2 - octahedronFaceNeg.points 0]) = -3 := by
    simp [basisTriangle, Matrix.det_fin_three, Basis.unitsSMul_apply]
    norm_num
  rw [orientation_ofSimplex_eq_iff_det_mul_pos _ b ![-1, 1, 1] (by rw [hd]; norm_num), hd]
  constructor <;> intro h <;> linarith

end Octahedron

section Face

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The oriented simplex of a face `s` of a simplicial complex whose vertices are linearly
ordered: the face with the class of the ordering of its vertices in increasing order, for the
order of the vertices of the complex restricted to the face. -/
noncomputable def orientedFace (K : Geometry.SimplicialComplex ℝ E) [LinearOrder K.vertices]
    {s : Finset E} (hs : s ∈ K.faces) : OrientedSimplex E (s.card - 1) :=
  letI : LinearOrder s := LinearOrder.lift'
    (fun x : s => (⟨x, K.mem_vertices.2 (K.down_closed hs (Finset.singleton_subset_iff.2 x.2)
      (Finset.singleton_nonempty _))⟩ : K.vertices))
    fun x y hxy => Subtype.ext (congrArg (fun v : K.vertices => (v : E)) hxy)
  ⟨⟨(s : Set E), K.indep hs⟩, ⟦(monoEquivOfFin s (by rw [Fintype.card_coe]; exact
    (Nat.sub_add_cancel (Finset.card_pos.2 (K.nonempty_of_mem_faces hs))).symm)).toEquiv⟧⟩

/-- Link. The orientation that `Geometry.SimplicialComplex.faceOrientation` gives a face of a
complex with ordered vertices is the orientation of the oriented simplex of the face. -/
theorem faceOrientation_eq_orientation_orientedFace (K : Geometry.SimplicialComplex ℝ E)
    [LinearOrder K.vertices] {s : Finset E} (hs : s ∈ K.faces) :
    K.faceOrientation hs = (orientedFace K hs).orientation := by
  unfold Geometry.SimplicialComplex.faceOrientation
  simp only []
  unfold Geometry.SimplicialComplex.orderedSimplexOrientation
  rw [← Basis.orientation_map]
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => Subtype.ext ?_)
  rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  refine Eq.trans ?_ (coe_edgeBasis (orientedFace K hs) _ i).symm
  simp [Geometry.SimplicialComplex.orderedSimplexBasis]
  rfl

/-- A face of a complex with ordered vertices receives the orientation induced by the listing of
its vertices in increasing order, for the order of the vertices of the complex restricted to the
face. -/
theorem orientation_orientedFace_eq (K : Geometry.SimplicialComplex ℝ E)
    [LinearOrder K.vertices] {s : Finset E} (hs : s ∈ K.faces)
    (e : Fin (s.card - 1 + 1) ≃ (s : Set E))
    (he : ∀ i j, i < j →
      (⟨e i, K.mem_vertices.2 (K.down_closed hs (Finset.singleton_subset_iff.2 (e i).2)
        (Finset.singleton_nonempty _))⟩ : K.vertices) <
      ⟨e j, K.mem_vertices.2 (K.down_closed hs (Finset.singleton_subset_iff.2 (e j).2)
        (Finset.singleton_nonempty _))⟩) :
    (orientedFace K hs).orientation =
      (ofOrdering (K.indep hs) e).orientation := by
  let _ : LinearOrder s := LinearOrder.lift'
    (fun x : s => (⟨x, K.mem_vertices.2 (K.down_closed hs (Finset.singleton_subset_iff.2 x.2)
      (Finset.singleton_nonempty _))⟩ : K.vertices))
    fun x y hxy => Subtype.ext (congrArg (fun v : K.vertices => (v : E)) hxy)
  have hc : Fintype.card s = s.card - 1 + 1 := by
    rw [Fintype.card_coe]
    exact (Nat.sub_add_cancel (Finset.card_pos.2 (K.nonempty_of_mem_faces hs))).symm
  have hc' : (Finset.univ : Finset s).card = s.card - 1 + 1 := Finset.card_univ.trans hc
  have h1 := Finset.orderEmbOfFin_unique hc' (f := fun i => (e i : s))
    (fun x => Finset.mem_univ _) fun i j hij => he i j hij
  have h2 := Finset.orderEmbOfFin_unique hc' (f := monoEquivOfFin s hc)
    (fun x => Finset.mem_univ _) (OrderIso.strictMono _)
  have h3 : e = (monoEquivOfFin s hc).toEquiv :=
    Equiv.ext fun i => congrFun (h1.trans h2.symm) i
  rw [h3]
  rfl

end Face

end Affine.OrientedSimplex
