/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.SimplicialComplex.Ordered
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tensor products of state spaces over the triangles of small surfaces

This file collects what is needed to compute with tensor products of vector spaces indexed by
the ordered triangles of a complex.  It does not depend on the definition of the state space of
a surface.

* `PiTensorProduct.finrank_eq_finprod`: the dimension of a finite tensor product of vector
  spaces is the product of the dimensions.
* `ModuleCat.finrank_ite_dual`: a space and its dual have the same dimension.
* `PreAbstractSimplicialComplex.simplexTriangle`: the one ordered triangle of the full triangle
  on three vertices; `PreAbstractSimplicialComplex.boundaryTriangle`: the four ordered triangles
  of the boundary of the tetrahedron, of which those opposite to the vertices `0` and `2` are
  the positive ones for the standard orientation
  (`PreAbstractSimplicialComplex.boundaryTriangle_mem_iff`); a graph has no ordered triangle.
* `PreAbstractSimplicialComplex.edgeLabelling`: the labelling of the ordered edges given by a
  function of the two end points.
* `StateSum.zmodThreeStar`: the labels `ZMod 3` with the involution `a ↦ -a`, and
  `StateSum.dimSpace`: state spaces whose dimensions spell their three labels.
* `StateSum.not_countable_dual_finsupp`: the dual of the space of finitely supported rational
  sequences is not countable.
* `PiTensorProduct.congr_reindex_congr_tprod`: the value on a pure tensor of a tensor product of
  isomorphisms followed by a reordering of the factors.
* `PreAbstractSimplicialComplex.vertexRotation`: the rotation of the tetrahedron about a vertex,
  with its action `PreAbstractSimplicialComplex.boundaryRotation` on the triangles of the
  boundary, the permutations `PreAbstractSimplicialComplex.boundaryRotationPerm` of their
  vertices and the rotated labels `PreAbstractSimplicialComplex.rotatedLabels` of the edges.
* `StateSum.lineEquiv`: the coordinate on a line or on its dual.
-/

open scoped TensorProduct

namespace PiTensorProduct

/-- The dimension of the tensor product of finitely many vector spaces is the product of their
dimensions. -/
theorem finrank_eq_finprod {ι : Type*} [Finite ι] {k : Type*} [Field k] {X : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] :
    Module.finrank k (⨂[k] i, X i) = ∏ᶠ i, Module.finrank k (X i) := by
  have := Fintype.ofFinite ι
  have b : ∀ i, Module.Basis (Module.Free.ChooseBasisIndex k (X i)) k (X i) :=
    fun i => Module.Free.chooseBasis k (X i)
  rw [Module.finrank_eq_nat_card_basis (Basis.piTensorProduct b), Nat.card_pi,
    finprod_eq_prod_of_fintype]
  exact Finset.prod_congr rfl fun i _ => (Module.finrank_eq_nat_card_basis (b i)).symm

/-- The value on a pure tensor of a tensor product of linear isomorphisms followed by a
reordering of the factors and a second tensor product of linear isomorphisms. -/
theorem congr_reindex_congr_tprod {ι ι₂ : Type*} {R : Type*} [CommSemiring R] {s t : ι → Type*}
    {r : ι₂ → Type*} [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)] [∀ i, AddCommMonoid (t i)]
    [∀ i, Module R (t i)] [∀ j, AddCommMonoid (r j)] [∀ j, Module R (r j)]
    (g : ∀ i, s i ≃ₗ[R] t i) (F : ι ≃ ι₂) (h : ∀ j, t (F.symm j) ≃ₗ[R] r j) (v : ∀ i, s i) :
    (((congr g).trans (reindex R t F)).trans (congr h)) (tprod R v) =
      tprod R fun j => h j (g (F.symm j) (v (F.symm j))) := by
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, congr_tprod, reindex_tprod, congr_tprod]

end PiTensorProduct

namespace ModuleCat

universe u

/-- Two identifications of spaces along equalities compose to the identification along the
composed equality. -/
theorem eqToIso_toLinearEquiv_trans_apply {k : Type u} [Ring k] {X Y Z : ModuleCat.{u} k}
    (h₁ : X = Y) (h₂ : Y = Z) (x : X) :
    (CategoryTheory.eqToIso h₂).toLinearEquiv ((CategoryTheory.eqToIso h₁).toLinearEquiv x) =
      (CategoryTheory.eqToIso (h₁.trans h₂)).toLinearEquiv x := by
  subst h₁ h₂
  rfl

/-- A vector space and its dual space have the same dimension, so that the dimension of a space
that is replaced by its dual under a condition does not depend on the condition. -/
theorem finrank_ite_dual {k : Type u} [Field k] (c : Prop) [Decidable c] (A : ModuleCat.{u} k) :
    Module.finrank k ((if c then A else ModuleCat.of k (Module.Dual k A) : ModuleCat.{u} k)) =
      Module.finrank k A := by
  by_cases h : c
  · rw [if_pos h]
  · rw [if_neg h]
    exact Subspace.dual_finrank_eq

end ModuleCat

namespace PreAbstractSimplicialComplex

/-- The labelling of the ordered edges of a complex that gives the edge with the end points
`x < y` the label `lab x y`. -/
def edgeLabelling {V I : Type*} [LinearOrder V] (K : PreAbstractSimplicialComplex V)
    (lab : V → V → I) : K.OrdEdge → I :=
  fun e => lab e.1.1 e.1.2

/-- A complex whose faces have at most two vertices has no ordered triangle. -/
instance isEmpty_ordTriangle_skeleton_one {V : Type*} [LinearOrder V] :
    IsEmpty (skeleton V 1).OrdTriangle := by
  refine ⟨fun t => ?_⟩
  obtain ⟨⟨a, b, c⟩, hab, hbc, -, hcard⟩ := t
  have h1 : a ≠ b := ne_of_lt hab
  have h2 : a ≠ c := ne_of_lt (hab.trans hbc)
  have h3 : b ≠ c := ne_of_lt hbc
  have h : ({a, b, c} : Finset V).card = 3 := by simp [h1, h2, h3]
  change ({a, b, c} : Finset V).card ≤ 1 + 1 at hcard
  omega

/-- The ordered triangle `(0, 1, 2)` of the full triangle on three vertices. -/
def simplexTriangle : (skeleton (Fin 3) 2).OrdTriangle :=
  ⟨(0, 1, 2), by decide, by decide, Finset.insert_nonempty _ _, Finset.card_le_three⟩

/-- The full triangle on three vertices has exactly one ordered triangle. -/
theorem eq_simplexTriangle (t : (skeleton (Fin 3) 2).OrdTriangle) : t = simplexTriangle := by
  obtain ⟨⟨a, b, c⟩, hab, hbc, -⟩ := t
  have key : ∀ a b c : Fin 3, a < b → b < c → (a, b, c) = (0, 1, 2) := by decide
  exact Subtype.ext (key a b c hab hbc)

/-- The complex `skeleton (Fin 3) 2` has exactly one ordered triangle. -/
instance uniqueOrdTriangleSimplex : Unique (skeleton (Fin 3) 2).OrdTriangle :=
  ⟨⟨simplexTriangle⟩, eq_simplexTriangle⟩

/-- The ordered triangle of the boundary of the tetrahedron opposite to the vertex `m`: the
other three vertices in increasing order. -/
def boundaryTriangle (m : Fin 4) : (skeleton (Fin 4) 2).OrdTriangle :=
  ⟨(m.succAbove 0, m.succAbove 1, m.succAbove 2), Fin.strictMono_succAbove m (by decide),
    Fin.strictMono_succAbove m (by decide), Finset.insert_nonempty _ _, Finset.card_le_three⟩

/-- Every ordered triangle of the boundary of the tetrahedron is opposite to exactly one
vertex. -/
theorem bijective_boundaryTriangle : Function.Bijective boundaryTriangle := by
  constructor
  · intro m m' h
    have key : ∀ m m' : Fin 4, (m.succAbove 0, m.succAbove 1, m.succAbove 2) =
        ((m'.succAbove 0, m'.succAbove 1, m'.succAbove 2) : Fin 4 × Fin 4 × Fin 4) → m = m' := by
      decide
    exact key m m' (congrArg Subtype.val h)
  · rintro ⟨⟨a, b, c⟩, hab, hbc, -⟩
    have key : ∀ a b c : Fin 4, a < b → b < c →
        ∃ m : Fin 4, (m.succAbove 0, m.succAbove 1, m.succAbove 2) = (a, b, c) := by
      decide
    obtain ⟨m, hm⟩ := key a b c hab hbc
    exact ⟨m, Subtype.ext hm⟩

/-- The complex `skeleton (Fin 4) 2` has finitely many ordered triangles. -/
instance finite_ordTriangle_boundary : Finite (skeleton (Fin 4) 2).OrdTriangle :=
  Finite.of_surjective _ bijective_boundaryTriangle.2

/-- A product over the ordered triangles of the boundary of the tetrahedron is the product of
the four factors of the triangles opposite to the vertices. -/
theorem finprod_ordTriangle_boundary {M : Type*} [CommMonoid M]
    (f : (skeleton (Fin 4) 2).OrdTriangle → M) :
    ∏ᶠ t, f t = f (boundaryTriangle 0) * f (boundaryTriangle 1) * f (boundaryTriangle 2) *
      f (boundaryTriangle 3) := by
  rw [← finprod_eq_of_bijective boundaryTriangle bijective_boundaryTriangle fun _ => rfl,
    finprod_eq_prod_of_fintype, Fin.prod_univ_four]

/-- The triangle of the boundary of the tetrahedron `+(0123)` opposite to the vertex `m` is
positively ordered, for the standard orientation of the boundary, exactly when `m` is even: the
boundary is `(123) - (023) + (013) - (012)`. -/
theorem boundaryTriangle_mem_iff (m : Fin 4) :
    ![(boundaryTriangle m).1.1, (boundaryTriangle m).1.2.1, (boundaryTriangle m).1.2.2] ∈
      simplexBoundaryOrientation 3 ↔ Even (m : ℕ) := by
  have h : ![(boundaryTriangle m).1.1, (boundaryTriangle m).1.2.1, (boundaryTriangle m).1.2.2] =
      m.succAbove := by
    funext i
    fin_cases i <;> rfl
  rw [h, succAbove_mem_simplexBoundaryOrientation]

/-- The vertex of the tetrahedron opposite to a triangle of its boundary. -/
noncomputable def oppositeVertex : (skeleton (Fin 4) 2).OrdTriangle ≃ Fin 4 :=
  (Equiv.ofBijective boundaryTriangle bijective_boundaryTriangle).symm

/-- The vertex opposite to the triangle `boundaryTriangle m` is `m`. -/
theorem oppositeVertex_boundaryTriangle (m : Fin 4) : oppositeVertex (boundaryTriangle m) = m :=
  Equiv.ofBijective_symm_apply_apply _ _ m

/-- The rotation `0 ↦ 1 ↦ 2 ↦ 0` of the vertices of the tetrahedron about the vertex `3`. -/
def vertexRotation : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 0, 3]
  invFun := ![2, 0, 1, 3]
  left_inv := by decide
  right_inv := by decide

/-- The action of the rotation on the triangles of the boundary of the tetrahedron: the triangle
opposite to a vertex goes to the triangle opposite to the image of the vertex. -/
noncomputable def boundaryRotation :
    (skeleton (Fin 4) 2).OrdTriangle ≃ (skeleton (Fin 4) 2).OrdTriangle :=
  oppositeVertex.trans (vertexRotation.trans oppositeVertex.symm)

/-- The map `boundaryRotation` takes `boundaryTriangle m` to `boundaryTriangle (vertexRotation m)`.
-/
theorem boundaryRotation_boundaryTriangle (m : Fin 4) :
    boundaryRotation (boundaryTriangle m) = boundaryTriangle (vertexRotation m) := by
  rw [boundaryRotation, Equiv.trans_apply, Equiv.trans_apply, oppositeVertex_boundaryTriangle]
  rfl

/-- The permutations of the rotation on the triangles of the boundary of the tetrahedron: it
maps `(123) → (023)` and `(023) → (013)` exchanging the first two vertices, `(013) → (123)` in
the order of the vertices, and it rotates `(012)`. -/
noncomputable def boundaryRotationPerm (t : (skeleton (Fin 4) 2).OrdTriangle) :
    Equiv.Perm (Fin 3) :=
  ![Equiv.swap 0 1, Equiv.swap 0 1, 1, finRotate 3] (oppositeVertex t)

/-- The labels of the edges of the rotated tetrahedron: an edge has the label of the edge that
the rotation takes to it, and the dual label if the rotation reverses that edge. -/
def rotatedLabels {I : Type*} [Star I] (e : Fin 4 → Fin 4 → I) (x y : Fin 4) : I :=
  if vertexRotation.symm x < vertexRotation.symm y then
    e (vertexRotation.symm x) (vertexRotation.symm y)
  else star (e (vertexRotation.symm y) (vertexRotation.symm x))

end PreAbstractSimplicialComplex

namespace StateSum

universe u

/-- The coordinate of the state space of an oriented triangle whose state space for the
orientation `+(012)` is the line `k`: the identity of `k` if the triangle is positive, and the
value at `1` of a linear form on `k` if it is negative, when the state space is the dual of the
line. -/
noncomputable def lineEquiv {k : Type u} [Field k] (pos : Prop) [Decidable pos] :
    ((if pos then ModuleCat.of k k else ModuleCat.of k (Module.Dual k (ModuleCat.of k k)) :
      ModuleCat.{u} k) : Type u) ≃ₗ[k] k :=
  if h : pos then (CategoryTheory.eqToIso (if_pos h)).toLinearEquiv
  else (CategoryTheory.eqToIso (if_neg h)).toLinearEquiv.trans
    (LinearMap.ringLmapEquivSelf k k k)

/-- If `pos` holds, `lineEquiv pos` is the linear equivalence given by the equality `if_pos h` of
its source with `k`. -/
theorem lineEquiv_of_pos {k : Type u} [Field k] {pos : Prop} [Decidable pos] (h : pos) :
    (lineEquiv pos : _ ≃ₗ[k] k) = (CategoryTheory.eqToIso (if_pos h)).toLinearEquiv :=
  dif_pos h

/-- If `pos` fails, `lineEquiv pos` is the linear equivalence given by the equality `if_neg h` of
its source with the dual of `k`, followed by `LinearMap.ringLmapEquivSelf k k k`. -/
theorem lineEquiv_of_neg {k : Type u} [Field k] {pos : Prop} [Decidable pos] (h : ¬ pos) :
    (lineEquiv pos : _ ≃ₗ[k] k) = (CategoryTheory.eqToIso (if_neg h)).toLinearEquiv.trans
      (LinearMap.ringLmapEquivSelf k k k) :=
  dif_neg h

/-- The labels `ZMod 3` with the involution `a ↦ -a`, which exchanges `1` and `2`. -/
@[reducible] def zmodThreeStar : InvolutiveStar (ZMod 3) where
  star := Neg.neg
  star_involutive := neg_neg

/-- Test spaces over `ℚ` whose dimensions spell their labels: `H(a, b, c)` has the dimension
`100 a + 10 b + c`, for labels `a, b, c ∈ {0, 1, 2}`. -/
def dimSpace : ZMod 3 → ZMod 3 → ZMod 3 → ModuleCat.{0} ℚ :=
  fun a b c => ModuleCat.of ℚ (Fin (100 * a.val + 10 * b.val + c.val) → ℚ)

/-- The test space `dimSpace a b c` has the dimension `100 a + 10 b + c`. -/
theorem finrank_dimSpace (a b c : ZMod 3) :
    Module.finrank ℚ (dimSpace a b c) = 100 * a.val + 10 * b.val + c.val :=
  Module.finrank_fin_fun ℚ

/-- The dual of the space of finitely supported sequences over `ℚ` is not countable: the linear
forms `v ↦ ∑ n ∈ s, v n`, for the sets `s` of natural numbers, are pairwise distinct. -/
theorem not_countable_dual_finsupp : ¬ Countable (Module.Dual ℚ (ℕ →₀ ℚ)) := by
  classical
  intro h
  obtain ⟨g, hg⟩ := exists_injective_nat (Module.Dual ℚ (ℕ →₀ ℚ))
  refine Function.cantor_injective (fun s : Set ℕ =>
    g (Finsupp.linearCombination ℚ fun n => if n ∈ s then (1 : ℚ) else 0)) ?_
  intro s t hst
  ext n
  have h2 := LinearMap.congr_fun (hg hst) (Finsupp.single n 1)
  simp only [Finsupp.linearCombination_single, one_smul] at h2
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all

end StateSum
