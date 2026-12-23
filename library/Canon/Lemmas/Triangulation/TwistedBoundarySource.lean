/-
The twisted boundary matrices for tensor representations over a field of fractions, and for
representations of the loop group with the product in path order.
-/
import Canon.Lemmas.Triangulation.TwistedFace
import Canon.Lemmas.Triangulation.HollowTriangleRank
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Twisted boundary matrices with coefficients in a field of rational functions

A representation `α : π → GL(k, R)` and a homomorphism `ψ : π → G` to a commutative group give
the tensor representation `g ↦ ψ g • α g` over the group algebra `R[G]`, and, when that is a
domain, over its field of fractions.

* `TriangulationB.tensorFractionRep α ψ`: this representation over the field of fractions.
* `TriangulationB.exists_map_eq_twistedBoundary_tensor`: its twisted boundary matrices come from
  matrices over `R[G]`, with the blocks `ψ g • α g` at the twisted faces.
* `TriangulationB.pathOrderRep`: a map on loop classes that turns concatenation in path order
  into the product, read as a representation of Mathlib's fundamental group.
* `TriangulationB.mulVec_twistedBoundary_tensor`: the boundary of a simplex with a coefficient
  vector, face by face.
* `TriangulationB.exists_det_twistedBoundary_hollowTriangle_laurent`: the circle with a shear
  times the generator of `ℤ[t, t⁻¹]`, over the field of rational functions.
-/

open AbstractSimplicialComplex

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}

/-- The chain with the coefficient vector `u` on the simplex `q` and `0` on the others has the
boundary `ρ g u` on the face opposite the least vertex of `q`, for the loop class `g` of the
first edge of `q`, and `(-1) ^ m u` on the face opposite the vertex number `m ≥ 1`. -/
theorem mulVec_twistedBoundary_tensor {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ} (q : T.Simplex (n + 1)) (u : Fin k → F)
    (i : Fin k) :
    (T.twistedBoundary ρ γ n).mulVec (fun c => if c.1 = q then u c.2 else 0) (q.face 0, i) =
        Matrix.mulVec (ρ (T.edgeLoop γ (q.vertex 0) (q.vertex 1)) : Matrix (Fin k) (Fin k) F)
          u i ∧
      ∀ m : Fin (n + 1),
        (T.twistedBoundary ρ γ n).mulVec (fun c => if c.1 = q then u c.2 else 0)
          (q.face m.succ, i) = (-1) ^ ((m : ℕ) + 1) * u i := by
  have key : ∀ p : T.Simplex n,
      (T.twistedBoundary ρ γ n).mulVec (fun c => if c.1 = q then u c.2 else 0) (p, i) =
        ∑ j, T.twistedBoundary ρ γ n (p, i) (q, j) * u j := by
    intro p
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · simp
    · intro s _ hs
      simp [hs]
    · exact fun h => absurd (Finset.mem_univ q) h
  refine ⟨?_, fun m => ?_⟩
  · rw [key]
    simp only [T.twistedBoundary_face_zero ρ γ q]
    rfl
  · rw [key]
    simp only [T.twistedBoundary_face_succ ρ γ q m, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]

section Tensor

variable {π R G : Type*} [Group π] [CommRing R] [CommGroup G] {k : ℕ}

/-- The matrices `ψ g • α g` over the group algebra `R[G]`. -/
noncomputable def tensorMatrix (α : π →* Matrix.GeneralLinearGroup (Fin k) R) (ψ : π →* G) :
    π →* Matrix (Fin k) (Fin k) (MonoidAlgebra R G) where
  toFun g := Matrix.of fun i j => MonoidAlgebra.single (ψ g) ((α g : Matrix (Fin k) (Fin k) R) i j)
  map_one' := by
    ext i j : 1
    rw [map_one, map_one, Matrix.of_apply, Units.val_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · rfl
    · exact MonoidAlgebra.single_zero 1
  map_mul' g h := by
    ext i j : 1
    simp only [map_mul, Units.val_mul, Matrix.of_apply, Matrix.mul_apply,
      MonoidAlgebra.single_mul_single]
    exact map_sum (MonoidAlgebra.singleAddHom (ψ g * ψ h)) _ _

/-- The tensor representation `g ↦ ψ g • α g`, pushed to `K` along the algebra map of `R[G]`. -/
noncomputable def tensorFractionRep (K : Type*) [CommRing K] [Algebra (MonoidAlgebra R G) K]
    (α : π →* Matrix.GeneralLinearGroup (Fin k) R) (ψ : π →* G) :
    π →* Matrix.GeneralLinearGroup (Fin k) K :=
  (Matrix.GeneralLinearGroup.map (algebraMap (MonoidAlgebra R G) K)).comp
    (tensorMatrix α ψ).toHomUnits

/-- The entries of the tensor representation. -/
theorem tensorFractionRep_apply (K : Type*) [CommRing K] [Algebra (MonoidAlgebra R G) K]
    (α : π →* Matrix.GeneralLinearGroup (Fin k) R) (ψ : π →* G) (g : π) (i j : Fin k) :
    (tensorFractionRep K α ψ g : Matrix (Fin k) (Fin k) K) i j =
      algebraMap (MonoidAlgebra R G) K
        (MonoidAlgebra.single (ψ g) ((α g : Matrix (Fin k) (Fin k) R) i j)) :=
  rfl

end Tensor

/-- For a tensor representation over a field of fractions `K` of a group algebra `R[G]` the
twisted boundary matrix is the image of a matrix over `R[G]`, whose block at the face of a
simplex opposite its least vertex is `ψ g • α g` for the loop class `g` of the first edge. -/
theorem exists_map_eq_twistedBoundary_tensor {R G K : Type*} [CommRing R] [CommGroup G]
    [Field K] [Algebra (MonoidAlgebra R G) K] [IsFractionRing (MonoidAlgebra R G) K] {k : ℕ}
    (α : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) R)
    (ψ : FundamentalGroup X x₀ →* G) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    ∃ B : Matrix (T.Simplex n × Fin k) (T.Simplex (n + 1) × Fin k) (MonoidAlgebra R G),
      T.twistedBoundary (tensorFractionRep K α ψ) γ n =
          B.map (algebraMap (MonoidAlgebra R G) K) ∧
        ∀ (q : T.Simplex (n + 1)) (i j : Fin k),
          B (q.face 0, i) (q, j) =
            MonoidAlgebra.single (ψ (T.edgeLoop γ (q.vertex 0) (q.vertex 1)))
              ((α (T.edgeLoop γ (q.vertex 0) (q.vertex 1)) : Matrix (Fin k) (Fin k) R) i j) := by
  have hmem : ∀ p q, T.twistedBoundary (tensorFractionRep K α ψ) γ n p q ∈
      (algebraMap (MonoidAlgebra R G) K).range := by
    intro p q
    unfold twistedBoundary
    refine Subring.sum_mem _ fun v _ => ?_
    split_ifs
    · exact Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _)
        ⟨_, (tensorFractionRep_apply K α ψ _ p.2 q.2).symm⟩
    · exact Subring.zero_mem _
  choose B hB using fun p q => RingHom.mem_range.1 (hmem p q)
  refine ⟨Matrix.of B, ?_, fun q i j => ?_⟩
  · ext p q
    exact (hB p q).symm
  · apply IsFractionRing.injective (MonoidAlgebra R G) K
    rw [Matrix.of_apply, hB, T.twistedBoundary_face_zero, tensorFractionRep_apply]

/-- A map on loop classes that turns concatenation in path order into the product, as a
representation of Mathlib's fundamental group: a loop class acts by the value at its inverse. -/
noncomputable def pathOrderRep {H : Type*} [Group H] (α : Path.Homotopic.Quotient x₀ x₀ → H)
    (hα : ∀ p q, α (p.trans q) = α p * α q) : FundamentalGroup X x₀ →* H :=
  MonoidHom.mk' (fun g => α (FundamentalGroup.toPath g⁻¹)) fun g h => by
    rw [mul_inv_rev]
    exact hα _ _

/-- For a map `α` on loop classes that turns concatenation in path order into the product, the
block at the face of a simplex opposite its least vertex `a` is the value of `α` at the loop
that runs out along `γ` to the second vertex `b`, along the edge to `a`, and back along `γ`. -/
theorem twistedBoundary_pathOrderRep {F : Type*} [Field F] {k : ℕ}
    (α : Path.Homotopic.Quotient x₀ x₀ → Matrix.GeneralLinearGroup (Fin k) F)
    (hα : ∀ p q, α (p.trans q) = α p * α q) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ}
    (q : T.Simplex (n + 1)) (h : {q.vertex 1, q.vertex 0} ∈ T.complex.faces) (i j : Fin k) :
    T.twistedBoundary (pathOrderRep α hα) γ n (q.face 0, i) (q, j) =
      (α (((γ (T.vertex (q.vertex 1))).trans (Path.Homotopic.Quotient.mk (T.edgePath h))).trans
        (γ (T.vertex (q.vertex 0))).symm) : Matrix (Fin k) (Fin k) F) i j := by
  have h' : {q.vertex 0, q.vertex 1} ∈ T.complex.faces := by rwa [Finset.pair_comm]
  rw [T.twistedBoundary_face_zero]
  have hg : (T.edgeLoop γ (q.vertex 0) (q.vertex 1))⁻¹ =
      FundamentalGroup.fromPath (((γ (T.vertex (q.vertex 1))).trans
        (Path.Homotopic.Quotient.mk (T.edgePath h))).trans
        (γ (T.vertex (q.vertex 0))).symm) :=
    (T.edgeLoop_inv γ h').trans (T.edgeLoop_of_mem γ h)
  exact congrArg (fun g => (α g : Matrix (Fin k) (Fin k) F) i j) hg

/-- The circle with coefficients in the field of fractions of `ℤ[t, t⁻¹]`, its generator acting
by `t` times the shear `!![1, 1; 0, 1]`: the determinant of the boundary matrix from edges to
vertices is `(t - 1) ^ 2`, which is not `0`. -/
theorem exists_det_twistedBoundary_hollowTriangle_laurent :
    let t := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
      (LaurentPolynomial.T 1)
    ∃ U : Matrix.GeneralLinearGroup (Fin 2) (FractionRing (LaurentPolynomial ℤ)),
      (U : Matrix (Fin 2) (Fin 2) (FractionRing (LaurentPolynomial ℤ))) = !![t, t; 0, t] ∧
      ((hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleZPowersRep U)
        hollowTriangleSection 0).submatrix
          (hollowTriangleOrderOf 2 0).symm (hollowTriangleOrderOf 2 1).symm).det = (t - 1) ^ 2 ∧
      (t - 1) ^ 2 ≠ 0 := by
  intro t
  have ht0 : t ≠ 0 :=
    ((LaurentPolynomial.isUnit_T 1).map
      (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)))).ne_zero
  have ht1 : t ≠ 1 := by
    rw [← map_one (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)))]
    intro h
    have h1 := IsFractionRing.injective (LaurentPolynomial ℤ)
      (FractionRing (LaurentPolynomial ℤ)) h
    have h2 := congrArg LaurentPolynomial.degree h1
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h2
    simp at h2
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![t, t; 0, t] ?_, rfl, ?_,
    pow_ne_zero 2 (sub_ne_zero.2 ht1)⟩
  · simp [Matrix.det_fin_two, ht0]
  · rw [submatrix_twistedBoundary_hollowTriangle_zpowers, Matrix.det_submatrix_equiv_self,
      Matrix.det_fromBlocks_neg_one_circle]
    change (!![t, t; 0, t] - 1 : Matrix (Fin 2) (Fin 2) _).det = _
    simp [Matrix.det_fin_two, sq]

end TriangulationB
