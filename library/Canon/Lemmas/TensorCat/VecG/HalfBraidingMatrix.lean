/-
The matrix of a half-braiding at a one-dimensional graded vector space.
-/
import Canon.Lemmas.TensorCat.VecG.CenterLift

/-!
# The matrix of a half-braiding at a line

Let `G` be a commutative group and `X` an object of the Drinfeld centre of the `G`-graded
vector spaces with trivial associativity constraint, in the matrix model.  The half-braiding
of `X` at the one-dimensional object of degree `u` is a square matrix `halfMat X u` on the
basis of `X`.

## Main definitions

* `TensorCat.VecG.halfMat X u`: the matrix of the half-braiding of `X` at the line of
  degree `u`.

## Main results

* `TensorCat.VecG.mat_mul_halfMat`: a morphism of the centre intertwines these matrices.
* `TensorCat.VecG.halfMat_tensorObj`: the matrix of a tensor product is the Kronecker product.
* `TensorCat.VecG.halfMat_unit`: the matrix of the unit object is the identity.
* `TensorCat.VecG.halfMat_liftObj`: for an object with relabelled degrees and the half-braiding
  of a pairing, the matrix is diagonal, with the values of the pairing.
* `TensorCat.VecG.halfMat_eq_zero`: the matrix preserves degrees.
-/

universe u v₁ v₂

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology DrinfeldCenter

variable {k : Type u} [CommRing k] {G : Type v₂} [CommGroup G]

/-- The matrix of a composite through a tensor product, as a double sum. -/
theorem mat_comp_tensor_apply {H : Type v₁} [Group H] {ω : mulCocycles₃ H kˣ} {W Z : VecG k ω}
    (A B : VecG k ω) (f : W ⟶ A ⊗ B) (g : A ⊗ B ⟶ Z) (w : W.ι) (z : Z.ι) :
    mat (f ≫ g) w z = ∑ a : A.ι, ∑ b : B.ι, mat f w (a, b) * mat g (a, b) z := by
  rw [mat_comp_apply]
  exact Fintype.sum_prod_type _

/-- The matrix of a composite through a triple tensor product, as a triple sum. -/
theorem mat_comp_tensor₃_apply {H : Type v₁} [Group H] {ω : mulCocycles₃ H kˣ}
    {W Z : VecG k ω} (A B C : VecG k ω) (f : W ⟶ (A ⊗ B) ⊗ C) (g : (A ⊗ B) ⊗ C ⟶ Z) (w : W.ι)
    (z : Z.ι) :
    mat (f ≫ g) w z =
      ∑ a : A.ι, ∑ b : B.ι, ∑ c : C.ι, mat f w ((a, b), c) * mat g ((a, b), c) z := by
  rw [mat_comp_apply]
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_prod_type _)

/-- The matrix of the half-braiding of an object of the centre at the one-dimensional object
of degree `u`. -/
noncomputable def halfMat (X : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) (u : G) :
    Matrix ((forget _).obj X).ι ((forget _).obj X).ι k :=
  Matrix.of fun x x' =>
    mat (halfBraiding X (single k (1 : mulCocycles₃ G kˣ) u)).hom (x, PUnit.unit) (PUnit.unit, x')

/-- A morphism of the centre intertwines the matrices of the half-braidings. -/
theorem mat_mul_halfMat {X Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))} (f : X ⟶ Y)
    (u : G) : mat ((forget _).map f) * halfMat Y u = halfMat X u * mat ((forget _).map f) := by
  refine Matrix.ext fun x y' => ?_
  have h : mat ((forget _).map f ▷ single k (1 : mulCocycles₃ G kˣ) u ≫
        (halfBraiding Y (single k (1 : mulCocycles₃ G kˣ) u)).hom) (x, PUnit.unit)
        (PUnit.unit, y') =
      mat ((halfBraiding X (single k (1 : mulCocycles₃ G kˣ) u)).hom ≫
        single k (1 : mulCocycles₃ G kˣ) u ◁ (forget _).map f) (x, PUnit.unit)
        (PUnit.unit, y') := by
    rw [halfBraiding_comm]
  rw [mat_comp_tensor_apply, mat_comp_tensor_apply] at h
  simp only [Fintype.sum_unique] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    (h.trans (Finset.sum_congr rfl fun j _ => ?_))
  · rw [mat_whiskerRight, if_pos rfl]
    rfl
  · rw [mat_whiskerLeft, if_pos rfl]
    rfl

/-- The matrix of the composite that defines the half-braiding of a tensor product, for a
trivial associativity constraint: a sum over the basis of the object moved across. -/
theorem mat_tensorHalfBraiding {X Y U : VecG k (1 : mulCocycles₃ G kˣ)} (bY : Y ⊗ U ⟶ U ⊗ Y)
    (bX : X ⊗ U ⟶ U ⊗ X) (x : X.ι) (y : Y.ι) (a b : U.ι) (x' : X.ι) (y' : Y.ι) :
    mat ((α_ X Y U).hom ≫ X ◁ bY ≫ (α_ X U Y).inv ≫ bX ▷ Y ≫ (α_ U X Y).hom) ((x, y), a)
        (b, (x', y')) =
      ∑ c : U.ι, mat bY (y, a) (c, y') * mat bX (x, c) (b, x') := by
  rw [mat_associator_hom_comp, ← Category.assoc, ← Category.assoc, mat_comp_associator_hom,
    mat_comp_tensor₃_apply X U Y]
  simp only [one_cocycle_apply, Units.val_one, one_mul, mul_one]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single y']
    · rw [mat_comp_associator_inv, mat_whiskerLeft, if_pos rfl, mat_whiskerRight, if_pos rfl]
      simp [one_cocycle_apply]
    · intro y'' _ hy
      rw [mat_whiskerRight, if_neg hy, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro a' _ ha
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun y'' _ => ?_
    rw [mat_comp_associator_inv, mat_whiskerLeft, if_neg (Ne.symm ha), zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The matrix of the half-braiding of a tensor product in the centre is the Kronecker product
of the matrices of the factors. -/
theorem halfMat_tensorObj (X Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) (u : G)
    (p q : ((forget _).obj X).ι × ((forget _).obj Y).ι) :
    halfMat (X ⊗ Y) u p q = halfMat X u p.1 q.1 * halfMat Y u p.2 q.2 := by
  refine (mat_tensorHalfBraiding (halfBraiding Y (single k (1 : mulCocycles₃ G kˣ) u)).hom
    (halfBraiding X (single k (1 : mulCocycles₃ G kˣ) u)).hom p.1 p.2 PUnit.unit PUnit.unit
    q.1 q.2).trans ?_
  rw [Fintype.sum_unique, mul_comm]
  rfl

/-- The matrix of the half-braiding of the unit of the centre is the identity. -/
theorem halfMat_unit (u : G) (x x' : PUnit) :
    halfMat (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))) u x x' = 1 := by
  change mat (halfBraiding (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))))
    (single k (1 : mulCocycles₃ G kˣ) u)).hom (x, PUnit.unit) (PUnit.unit, x') = 1
  rw [halfBraiding_unit]
  change mat ((λ_ (single k (1 : mulCocycles₃ G kˣ) u)).hom ≫
    (ρ_ (single k (1 : mulCocycles₃ G kˣ) u)).inv) (x, PUnit.unit) (PUnit.unit, x') = 1
  rw [mat_leftUnitor_hom_comp, mat_rightUnitor_inv, if_pos rfl]
  simp [one_cocycle_apply]

/-- The matrix of the half-braiding of an object of the centre preserves degrees. -/
theorem halfMat_eq_zero (X : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) (u : G)
    {x x' : ((forget _).obj X).ι} (h : ((forget _).obj X).deg x ≠ ((forget _).obj X).deg x') :
    halfMat X u x x' = 0 := by
  refine mat_eq_zero (halfBraiding X (single k (1 : mulCocycles₃ G kˣ) u)).hom
    (i := (x, PUnit.unit)) (j := (PUnit.unit, x')) ?_
  intro h'
  apply h
  have h'' : ((forget _).obj X).deg x * u = u * ((forget _).obj X).deg x' := h'
  rw [mul_comm] at h''
  exact mul_left_cancel h''

variable {H : Type v₁} [Group H] {ωH : mulCocycles₃ H kˣ}
  (φ : CocycleHom ωH (1 : mulCocycles₃ G kˣ)) (σ : H →* G →* kˣ)

/-- The matrix of the half-braiding of an object with relabelled degrees is diagonal, with
the values of the pairing. -/
theorem halfMat_liftObj (A : VecG k ωH) (u : G) (i j : A.ι) :
    halfMat (liftObj φ σ A) u i j = if i = j then (σ (A.deg i) u : k) else 0 := by
  change (if (Equiv.prodComm A.ι PUnit) (i, PUnit.unit) = (PUnit.unit, j) then
    (σ (A.deg i) u : k) else 0) = _
  by_cases h : i = j
  · rw [if_pos h, if_pos (by rw [h]; rfl)]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (congrArg Prod.snd h')

end VecG

end TensorCat
