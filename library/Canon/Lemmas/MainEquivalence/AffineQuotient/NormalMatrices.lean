import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.InvSubmonoid

/-!
# Matrices normal to a group

Let `P` be a projection of matrices to the Lie algebra of a group `G`. The pairs of a point of `G`
and a matrix `y` with `P y = 0`, where the product with `1 + y` is étale, are the points of an
affine scheme.

## Main definitions

* `MainEquivalence.GroupNeighbourhood.productMatrix P y`: the derivative of the product with
  `1 + y`.
* `MainEquivalence.GroupNeighbourhood.IsNormal P y`: the matrices `y`.
* `MainEquivalence.GroupNeighbourhood.IsUniversal P α Y`: the functions on the affine scheme.

## Main results

* `MainEquivalence.GroupNeighbourhood.exists_isUniversal`: the affine scheme exists.
-/

noncomputable section

universe u

open scoped Kronecker Matrix

namespace MainEquivalence.GroupNeighbourhood

variable {k : Type u} [Field k] {n : ℕ}

section Normal

variable {T : Type*} [CommRing T] [Algebra k T]

/-- The derivative of the product with `1 + y`, where the image of `P` is tangent to a group. -/
def productMatrix (P : Matrix (Fin n × Fin n) (Fin n × Fin n) k) (y : Matrix (Fin n) (Fin n) T) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) T :=
  1 + (1 ⊗ₖ y) * P.map (algebraMap k T)

/-- The function that is invertible where the product with `1 + y` is étale. -/
def productDet (P : Matrix (Fin n × Fin n) (Fin n × Fin n) k) (y : Matrix (Fin n) (Fin n) T) : T :=
  (1 + y).det * (productMatrix P y).det

/-- The matrices `y` that `P` takes to zero, where the product with `1 + y` is étale. -/
def IsNormal (P : Matrix (Fin n × Fin n) (Fin n × Fin n) k) (y : Matrix (Fin n) (Fin n) T) : Prop :=
  P.map (algebraMap k T) *ᵥ y.vec = 0 ∧ IsUnit (productDet P y)

variable {T' : Type*} [CommRing T'] [Algebra k T'] (f : T →ₐ[k] T')
  (P : Matrix (Fin n × Fin n) (Fin n × Fin n) k) (y : Matrix (Fin n) (Fin n) T)

/-- Base change of a matrix with entries in the field. -/
theorem map_map_algebraMap : (P.map (algebraMap k T)).map f = P.map (algebraMap k T') :=
  Matrix.ext fun _ _ => f.commutes _

/-- The derivative of the product commutes with maps of algebras. -/
theorem map_productMatrix : (productMatrix P y).map f = productMatrix P (y.map f) := by
  rw [productMatrix, Matrix.map_add _ (map_add f), Matrix.map_mul, map_map_algebraMap]
  congr 2
  · simp
  · ext p q
    simp [Matrix.one_apply, apply_ite f]

/-- The function `productDet` commutes with maps of algebras. -/
theorem map_productDet : f (productDet P y) = productDet P (y.map f) := by
  rw [productDet, map_mul, AlgHom.map_det, AlgHom.map_det, AlgHom.mapMatrix_apply,
    AlgHom.mapMatrix_apply, map_productMatrix, Matrix.map_add _ (map_add f),
    Matrix.map_one _ (map_zero f) (map_one f), productDet]

/-- The value of `P` at a matrix commutes with maps of algebras. -/
theorem map_mulVec_vec : f ∘ (P.map (algebraMap k T) *ᵥ y.vec) =
    P.map (algebraMap k T') *ᵥ (y.map f).vec := by
  funext p
  refine (RingHom.map_mulVec f.toRingHom _ _ p).trans ?_
  exact congrArg (fun M => (M *ᵥ _) p) (map_map_algebraMap f P)

variable {P y}

/-- Images of normal matrices are normal. -/
theorem IsNormal.map (h : IsNormal P y) : IsNormal P (y.map f) := by
  refine ⟨?_, map_productDet f P y ▸ h.2.map f⟩
  rw [← map_mulVec_vec, h.1]
  exact funext fun _ => map_zero f

end Normal

variable {H R T : Type u} [CommRing H] [Algebra k H] [CommRing R] [Algebra k R] [CommRing T]
  [Algebra k T] {P : Matrix (Fin n × Fin n) (Fin n × Fin n) k}

/-- The algebra `R` with `α` and `Y` represents pairs of a point of a group and a normal matrix. -/
def IsUniversal (P : Matrix (Fin n × Fin n) (Fin n × Fin n) k) (α : H →ₐ[k] R)
    (Y : Matrix (Fin n) (Fin n) R) : Prop :=
  IsNormal P Y ∧ ∀ (T : Type u) [CommRing T] [Algebra k T] (a : H →ₐ[k] T)
    (y : Matrix (Fin n) (Fin n) T), IsNormal P y → ∃! x : R →ₐ[k] T, x.comp α = a ∧ Y.map x = y

variable {α : H →ₐ[k] R} {Y : Matrix (Fin n) (Fin n) R}

/-- Maps from `R` are determined by the point and the normal matrix. -/
theorem IsUniversal.algHom_ext (hR : IsUniversal P α Y) {x x' : R →ₐ[k] T}
    (h : x.comp α = x'.comp α) (h' : Y.map x = Y.map x') : x = x' :=
  (hR.2 T (x'.comp α) (Y.map x') (hR.1.map x')).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

variable (H) in
/-- The scheme of pairs of a point and a normal matrix. -/
theorem exists_isUniversal [Algebra.FiniteType k H]
    (P : Matrix (Fin n × Fin n) (Fin n × Fin n) k) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (α : H →ₐ[k] R)
      (Y : Matrix (Fin n) (Fin n) R), Algebra.FiniteType k R ∧ IsUniversal P α Y := by
  let S := MvPolynomial (Fin n × Fin n) H
  let X : Matrix (Fin n) (Fin n) S := Matrix.mvPolynomialX (Fin n) (Fin n) H
  let I : Ideal S := Ideal.span (Set.range (P.map (algebraMap k S) *ᵥ X.vec))
  let q : S →ₐ[k] S ⧸ I := Ideal.Quotient.mkₐ k I
  let d : S ⧸ I := productDet P (X.map q)
  let R := Localization.Away d
  let j : S ⧸ I →ₐ[k] R := IsScalarTower.toAlgHom k (S ⧸ I) R
  have hXq : P.map (algebraMap k (S ⧸ I)) *ᵥ (X.map q).vec = 0 := by
    rw [← map_mulVec_vec]
    exact funext fun p => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨p, rfl⟩)
  refine ⟨R, inferInstance, inferInstance, (j.comp q).comp (IsScalarTower.toAlgHom k H S),
    (X.map q).map j, ?_, ⟨?_, map_productDet j P (X.map q) ▸
      IsLocalization.Away.algebraMap_isUnit d⟩, fun T _ _ a y hy => ?_⟩
  · have h₁ : Algebra.FiniteType k S := .trans (S := H) inferInstance inferInstance
    have h₂ : Algebra.FiniteType k (S ⧸ I) := .of_surjective q (Ideal.Quotient.mkₐ_surjective k I)
    have h₃ : Algebra.FiniteType (S ⧸ I) R := IsLocalization.finiteType_of_monoid_fg (.powers d) R
    exact .trans h₂ h₃
  · rw [← map_mulVec_vec, hXq]
    exact funext fun _ => map_zero j
  · let x₀ : S →ₐ[k] T := MvPolynomial.aevalTower a fun p => y p.1 p.2
    have hx₀ : X.map x₀ = y := Matrix.ext fun i j => MvPolynomial.aevalTower_X _ _ (i, j)
    have hI : ∀ s ∈ I, x₀ s = 0 := by
      have h : I ≤ RingHom.ker x₀ := Ideal.span_le.2 (by
        rintro _ ⟨p, rfl⟩
        have h := congrFun (map_mulVec_vec x₀ P X) p
        rw [hx₀, hy.1] at h
        exact h)
      exact fun s hs => h hs
    let x₁ : S ⧸ I →ₐ[k] T := Ideal.Quotient.liftₐ I x₀ hI
    have hx₁ : (X.map q).map x₁ = y := hx₀
    have hd : ∀ s : Submonoid.powers d, IsUnit (x₁ s) := by
      rintro ⟨_, m, rfl⟩
      rw [map_pow, map_productDet, hx₁]
      exact hy.2.pow m
    let x : R →ₐ[k] T := IsLocalization.liftAlgHom hd
    have hx : x.comp j = x₁ := by
      ext s
      exact IsLocalization.lift_eq _ _
    refine ⟨x, ⟨?_, ?_⟩, fun x' hx' => ?_⟩
    · rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hx]
      exact AlgHom.ext fun h => MvPolynomial.aevalTower_C _ _ h
    · refine Eq.trans ?_ hx₁
      rw [← hx]
      rfl
    · refine IsLocalization.algHom_ext (.powers d) ?_
      refine Eq.trans ?_ hx.symm
      refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext' ?_ fun p => ?_)
      · refine AlgHom.ext fun h => ?_
        exact (DFunLike.congr_fun hx'.1 h).trans (MvPolynomial.aevalTower_C _ _ h).symm
      · exact (congrFun₂ hx'.2 p.1 p.2).trans (congrFun₂ hx₀ p.1 p.2).symm

end MainEquivalence.GroupNeighbourhood

end
