/-
The grading of the functions on a space with a scaling, and homogeneous linear maps.
-/
import Canon.Algebra.Homology.MatrixFactorization.Graded.Degree
import Canon.Lemmas.SharedLemmasB.GradedFactorizations.FreeModules
import Canon.MatrixFactorization.Equivariant.Category

/-!
# Degrees on a space without a copy of the Borel subgroup

Let `S` be a space with an action of `G × T_sc`, that is, without a copy of the Borel subgroup. The
second scaling grades its functions. A linear map of free modules over them is homogeneous exactly
when its matrices are equivariant.

## Main definitions

* `grading`: the functions of a given degree.
* `weightRep`: the representation on the space with a basis of given degrees.

## Main results

* `isHomogeneous_iff`: an element is homogeneous exactly when its coordinates are equivariant.
* `map_isHomogeneous_iff`: a linear map is homogeneous exactly when its matrices are equivariant.
-/

namespace SharedLemmasB.GradedFactorizations

open MatrixFactorization

noncomputable section

variable {I J : Type*}

/-- The diagonal operator with given entries. -/
def diagonal (a : I → ℂ) : (I →₀ ℂ) →ₗ[ℂ] I →₀ ℂ :=
  Finsupp.linearCombination ℂ fun i => Finsupp.single i (a i)

/-- A diagonal operator multiplies the basis vectors by its entries. -/
@[simp] theorem diagonal_single (a : I → ℂ) (i : I) (t : ℂ) :
    diagonal a (Finsupp.single i t) = Finsupp.single i (t * a i) := by
  rw [diagonal, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- A diagonal operator multiplies the coordinates by its entries. -/
@[simp] theorem diagonal_apply (a : I → ℂ) (v : I →₀ ℂ) (i : I) : diagonal a v i = a i * v i := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, mul_add]
  | single j t =>
    rw [diagonal_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]

variable {n : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The scaling by `t` in the second factor of `T_sc`. -/
def scaling (G : Type) [Group G] (n : ℕ) (t : ℂˣ) : EquivGroup G n 0 :=
  (1, 1, (1, t))

/-- The functions of degree `d`: the scaling by `t` multiplies them by `t ^ d`. -/
def grading (S : BorelSpace G R₀ n 0) (d : ℤ) : Submodule ℂ S.ring where
  carrier := {a | ∀ t z, (a : S.Point → ℂ) (scaling G n t • z) = (t : ℂ) ^ d * (a : S.Point → ℂ) z}
  zero_mem' t z := (mul_zero _).symm
  add_mem' {a b} ha hb t z := by
    change (a : S.Point → ℂ) _ + (b : S.Point → ℂ) _ =
      _ * ((a : S.Point → ℂ) _ + (b : S.Point → ℂ) _)
    rw [ha, hb, mul_add]
  smul_mem' c a ha t z := by
    change c * _ = _ * (c * _)
    rw [ha, mul_left_comm]

variable {S : BorelSpace G R₀ n 0} {X Y : Type*} [AddCommGroup X] [Module S.ring X]
  [AddCommGroup Y] [Module S.ring Y] {b : Module.Basis I S.ring X} {c : Module.Basis J S.ring Y}
  {deg : I → ℤ} {deg' : J → ℤ}

/-- The representation in which the basis vector `i` has the degree `deg i`. -/
def weightRep (G : Type) [Group G] (n : ℕ) (deg : I → ℤ) :
    Representation ℂ (EquivGroup G n 0) (I →₀ ℂ) where
  toFun h := diagonal fun i => (h.2.2.2 : ℂ) ^ (-deg i)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_zpow]

/-- The representation, on coordinates. -/
theorem weightRep_apply (h : EquivGroup G n 0) (v : I →₀ ℂ) (i : I) :
    weightRep G n deg h v i = (h.2.2.2 : ℂ) ^ (-deg i) * v i :=
  diagonal_apply _ _ _

/-- The representation, on basis vectors. -/
theorem weightRep_single (h : EquivGroup G n 0) (i : I) (a : ℂ) :
    weightRep G n deg h (Finsupp.single i a) =
      (h.2.2.2 : ℂ) ^ (-deg i) • Finsupp.single i a := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
  exact diagonal_single _ _ _

/-- The scaling of a basis vector. -/
theorem weightRep_scaling (t : ℂˣ) (i : I) (a : ℂ) :
    weightRep G n deg (scaling G n t) (Finsupp.single i a) =
      (t : ℂ) ^ (-deg i) • Finsupp.single i a :=
  weightRep_single _ _ _

/-- An element is homogeneous exactly when its coordinates are equivariant. -/
theorem isHomogeneous_iff (m : ℤ) (x : X) : b.IsHomogeneous (grading S) deg m x ↔
    ∀ t z, coords b (scaling G n t • z) x =
      (t : ℂ) ^ m • weightRep G n deg (scaling G n t) (coords b z x) := by
  have key : ∀ (t : ℂˣ) z i, ((t : ℂ) ^ m • weightRep G n deg (scaling G n t) (coords b z x)) i =
      (t : ℂ) ^ (m - deg i) * (b.repr x i : S.Point → ℂ) z := fun t z i => by
    rw [Finsupp.smul_apply, weightRep_apply, smul_eq_mul, sub_eq_add_neg,
      zpow_add₀ (Units.ne_zero t), mul_assoc]
    rfl
  refine ⟨fun h t z => Finsupp.ext fun i => ?_, fun h i t z => ?_⟩
  · rw [key]
    exact h i t z
  · rw [← key, ← h]
    rfl

/-- A linear map is homogeneous exactly when its matrices are equivariant. -/
theorem map_isHomogeneous_iff (k : ℤ) (φ : X →ₗ[S.ring] Y) :
    φ.IsHomogeneous (grading S) b deg c deg' k ↔
      ∀ t z v, matrixAt b c φ (scaling G n t • z) (weightRep G n deg (scaling G n t) v) =
        (t : ℂ) ^ k • weightRep G n deg' (scaling G n t) (matrixAt b c φ z v) := by
  refine ⟨fun h t z v => ?_, fun h m x hx => ?_⟩
  · have hb : ∀ i, b.IsHomogeneous (grading S) deg (deg i) (b i) := fun i => by
      refine (isHomogeneous_iff _ _).2 fun t z => ?_
      rw [coords_basis, coords_basis, weightRep_scaling, smul_smul, ← zpow_add₀ (Units.ne_zero t),
        add_neg_cancel, zpow_zero, one_smul]
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero, smul_zero]
    | add v w hv hw => simp only [map_add, smul_add, hv, hw]
    | single i a =>
      have := (isHomogeneous_iff _ _).1 (h _ _ (hb i)) t z
      rw [weightRep_scaling, map_smul, matrixAt_single, matrixAt_single, this, map_smul, smul_smul,
        smul_smul, smul_smul]
      congr 1
      rw [zpow_add₀ (Units.ne_zero t), zpow_neg]
      field_simp
  · refine (isHomogeneous_iff _ _).2 fun t z => ?_
    rw [← matrixAt_coords b c, (isHomogeneous_iff _ _).1 hx, map_smul, h, matrixAt_coords,
      smul_smul, zpow_add₀ (Units.ne_zero t)]

end

end SharedLemmasB.GradedFactorizations
