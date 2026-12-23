import Canon.RingTheory.Hochschild.Graded

/-!
# The standard complex of Hochschild homology

The faces of the standard complex of an algebra with coefficients in a bimodule, on tensors of
elements, and the proof that the boundary has square zero.
-/

universe u v

open TensorProduct

namespace Algebra.GradedHochschildHomology

section Chains

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M]

/-- Induction on the chains of degree `p + 1`: they are sums of tensors `x ⊗ a`. -/
theorem chains_induction {p : ℕ} {motive : chains R A M (p + 1) → Prop}
    (zero : motive 0) (tmul : ∀ x a, motive (tmul R A M p x a))
    (add : ∀ z w, motive z → motive w → motive (z + w)) (z : chains R A M (p + 1)) :
    motive z :=
  TensorProduct.induction_on (M := chains R A M p) (N := A) z zero tmul add

/-- Two additive maps on the chains of degree `p + 1` that agree on the tensors `x ⊗ a` are
equal. -/
theorem chains_hom_ext {p : ℕ} {N : Type*} [AddCommMonoid N] {f g : chains R A M (p + 1) →+ N}
    (h : ∀ x a, f (tmul R A M p x a) = g (tmul R A M p x a)) : f = g := by
  ext z
  induction z using chains_induction with
  | zero => simp
  | tmul x a => exact h x a
  | add z w hz hw => simp [hz, hw]

end Chains

section Left

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [IsScalarTower R A M]

/-- The left action on the chains of degree zero is the action on the bimodule. -/
theorem leftAction_zero_apply (b : A) (m : M) : leftAction R A M 0 b m = b • m :=
  rfl

/-- The left action on a tensor acts on its first factor. -/
theorem leftAction_succ_tmul (p : ℕ) (b : A) (x : chains R A M p) (a : A) :
    leftAction R A M (p + 1) b (tmul R A M p x a) = tmul R A M p (leftAction R A M p b x) a :=
  rfl

/-- The left action of a product is the composite of the left actions. -/
theorem leftAction_mul (p : ℕ) (a b : A) (x : chains R A M p) :
    leftAction R A M p (a * b) x = leftAction R A M p a (leftAction R A M p b x) := by
  induction p with
  | zero => exact mul_smul (α := A) (β := M) a b x
  | succ p ih =>
    induction x using chains_induction with
    | zero => simp
    | tmul x c => simp only [leftAction_succ_tmul, ih]
    | add z w hz hw => simp only [map_add, hz, hw]

/-- The left action of the unit is the identity. -/
theorem leftAction_one (p : ℕ) (x : chains R A M p) : leftAction R A M p 1 x = x := by
  induction p with
  | zero => exact one_smul (M := A) (α := M) x
  | succ p ih =>
    induction x using chains_induction with
    | zero => simp
    | tmul x c => simp only [leftAction_succ_tmul, ih]
    | add z w hz hw => simp only [map_add, hz, hw]

/-- The left action of a scalar of `R` is the scalar multiplication. -/
theorem leftAction_algebraMap (p : ℕ) (r : R) (x : chains R A M p) :
    leftAction R A M p (algebraMap R A r) x = r • x := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, leftAction_one]

/-- The last face of a tensor `x ⊗ b` is `b • x`. -/
theorem lastFace_tmul (p : ℕ) (x : chains R A M p) (b : A) :
    lastFace R A M p (tmul R A M p x b) = leftAction R A M p b x :=
  rfl

end Left

section Right

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The product of the two factors of a chain of degree one is the right action on the
bimodule. -/
theorem rightMul_zero_tmul (m : M) (a : A) :
    rightMul R A M 0 (tmul R A M 0 m a) = MulOpposite.op a • m :=
  rfl

/-- The product of the last two factors of a tensor. -/
theorem rightMul_succ_tmul (p : ℕ) (x : chains R A M p) (a b : A) :
    rightMul R A M (p + 1) (tmul R A M (p + 1) (tmul R A M p x a) b) = tmul R A M p x (a * b) :=
  rfl

/-- In degree one the faces other than the last reduce to the right action. -/
theorem innerBoundary_zero_tmul (m : M) (a : A) :
    innerBoundary R A M 0 (tmul R A M 0 m a) = MulOpposite.op a • m :=
  rfl

/-- The faces other than the last of a tensor `y ⊗ b`: those of `y`, and the product of the
last factor of `y` with `b`. -/
theorem innerBoundary_succ_tmul (p : ℕ) (y : chains R A M (p + 1)) (b : A) :
    innerBoundary R A M (p + 1) (tmul R A M (p + 1) y b) =
      tmul R A M p (innerBoundary R A M p y) b +
        (-1 : R) ^ (p + 1) • rightMul R A M (p + 1) (tmul R A M (p + 1) y b) :=
  rfl

/-- Multiplying the last factor by `a` and then by `c` multiplies it by `a * c`. -/
theorem rightMul_rightMul (p : ℕ) (x : chains R A M p) (a c : A) :
    rightMul R A M p (tmul R A M p (rightMul R A M p (tmul R A M p x a)) c) =
      rightMul R A M p (tmul R A M p x (a * c)) := by
  cases p with
  | zero =>
    revert x
    intro (m : M)
    show MulOpposite.op c • MulOpposite.op a • m = MulOpposite.op (a * c) • m
    rw [MulOpposite.op_mul, mul_smul]
  | succ p =>
    induction x using chains_induction with
    | zero => simp
    | tmul x b => simp only [rightMul_succ_tmul, mul_assoc]
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

/-- Multiplying the last factor by the unit changes nothing. -/
theorem rightMul_tmul_one (p : ℕ) (y : chains R A M (p + 1)) :
    rightMul R A M (p + 1) (tmul R A M (p + 1) y 1) = y := by
  induction y using chains_induction with
  | zero => simp
  | tmul x a => rw [rightMul_succ_tmul, mul_one]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

/-- The faces other than the last commute with the multiplication of the last factor. -/
theorem innerBoundary_rightMul (p : ℕ) (y : chains R A M (p + 1)) (c : A) :
    innerBoundary R A M p (rightMul R A M (p + 1) (tmul R A M (p + 1) y c)) =
      rightMul R A M p (tmul R A M p (innerBoundary R A M p y) c) := by
  cases p with
  | zero =>
    induction y using chains_induction with
    | zero => simp
    | tmul m a =>
      rw [rightMul_succ_tmul]
      exact (rightMul_rightMul 0 m a c).symm
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | succ p =>
    induction y using chains_induction with
    | zero => simp
    | tmul y a =>
      rw [rightMul_succ_tmul, innerBoundary_succ_tmul, innerBoundary_succ_tmul, map_add,
        LinearMap.add_apply, map_add, map_smul, LinearMap.smul_apply, map_smul,
        rightMul_succ_tmul, rightMul_rightMul]
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

/-- The alternating sum of the faces other than the last has square zero. -/
theorem innerBoundary_innerBoundary (p : ℕ) (z : chains R A M (p + 2)) :
    innerBoundary R A M p (innerBoundary R A M (p + 1) z) = 0 := by
  induction p with
  | zero =>
    induction z using chains_induction with
    | zero => simp
    | tmul y b =>
      rw [innerBoundary_succ_tmul, map_add, map_smul, innerBoundary_rightMul]
      change rightMul R A M 0 (tmul R A M 0 (innerBoundary R A M 0 y) b) + _ = 0
      simp
    | add z w hz hw => simp only [map_add, hz, hw, add_zero]
  | succ p ih =>
    induction z using chains_induction with
    | zero => simp
    | tmul y b =>
      rw [innerBoundary_succ_tmul, map_add, map_smul, innerBoundary_rightMul,
        innerBoundary_succ_tmul, ih, map_zero, LinearMap.zero_apply, zero_add, ← add_smul,
        pow_succ (-1 : R) (p + 1)]
      simp
    | add z w hz hw => simp only [map_add, hz, hw, add_zero]

end Right

section Bimodule

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The boundary of a tensor `x ⊗ b`: the faces other than the last, and the last face
`b • x` with the sign `(-1)ᵖ⁺¹`. -/
theorem boundary_tmul (p : ℕ) (x : chains R A M p) (b : A) :
    boundary R A M p (tmul R A M p x b) =
      innerBoundary R A M p (tmul R A M p x b) + (-1 : R) ^ (p + 1) • leftAction R A M p b x :=
  rfl

/-- The boundary of a chain `m ⊗ a` of degree one is the commutator `m a - a m`. -/
theorem boundary_zero_tmul (m : M) (a : A) :
    boundary R A M 0 (tmul R A M 0 m a) = MulOpposite.op a • m - a • m := by
  show MulOpposite.op a • m + (-1 : R) ^ 1 • a • m = _
  rw [pow_one, neg_one_smul, sub_eq_add_neg]

/-- The boundary of a chain `m ⊗ a ⊗ b` of degree two is `m a ⊗ b - m ⊗ a b + b m ⊗ a`. -/
theorem boundary_one_tmul (m : M) (a b : A) :
    boundary R A M 1 (tmul R A M 1 (tmul R A M 0 m a) b) =
      tmul R A M 0 (MulOpposite.op a • m) b - tmul R A M 0 m (a * b) +
        tmul R A M 0 (b • m) a := by
  show tmul R A M 0 (MulOpposite.op a • m) b + (-1 : R) ^ 1 • tmul R A M 0 m (a * b) +
    (-1 : R) ^ 2 • tmul R A M 0 (b • m) a = _
  rw [pow_one, neg_one_smul, neg_one_sq, one_smul, sub_eq_add_neg]

/-- The boundary of a tensor `y ⊗ 1`: the faces of `y` other than the last, tensored
with `1`. -/
theorem boundary_tmul_one (p : ℕ) (y : chains R A M (p + 1)) :
    boundary R A M (p + 1) (tmul R A M (p + 1) y 1) =
      tmul R A M p (innerBoundary R A M p y) 1 := by
  rw [boundary_tmul, innerBoundary_succ_tmul, rightMul_tmul_one, leftAction_one, add_assoc,
    ← add_smul, pow_succ (-1 : R) (p + 1)]
  simp

variable [SMulCommClass A Aᵐᵒᵖ M]

/-- The left action commutes with the multiplication of the last two factors. -/
theorem rightMul_leftAction (p : ℕ) (c : A) (y : chains R A M (p + 1)) :
    rightMul R A M p (leftAction R A M (p + 1) c y) =
      leftAction R A M p c (rightMul R A M p y) := by
  induction y using chains_induction with
  | zero => simp
  | tmul x a =>
    cases p with
    | zero =>
      revert x
      intro (m : M)
      exact (smul_comm c (MulOpposite.op a) m).symm
    | succ p =>
      induction x using chains_induction with
      | zero => simp
      | tmul x b => rfl
      | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The left action commutes with the faces other than the last. -/
theorem innerBoundary_leftAction (p : ℕ) (c : A) (y : chains R A M (p + 1)) :
    innerBoundary R A M p (leftAction R A M (p + 1) c y) =
      leftAction R A M p c (innerBoundary R A M p y) := by
  induction p with
  | zero => exact rightMul_leftAction 0 c y
  | succ p ih =>
    induction y using chains_induction with
    | zero => simp
    | tmul y b =>
      rw [leftAction_succ_tmul, innerBoundary_succ_tmul, innerBoundary_succ_tmul, ih, map_add,
        map_smul, leftAction_succ_tmul, ← leftAction_succ_tmul (p + 1) c y b,
        rightMul_leftAction]
    | add z w hz hw => simp only [map_add, hz, hw]

/-- The boundary of the standard complex has square zero. -/
theorem boundary_boundary (p : ℕ) (z : chains R A M (p + 2)) :
    boundary R A M p (boundary R A M (p + 1) z) = 0 := by
  induction z using chains_induction with
  | zero => simp
  | tmul y c =>
    induction y using chains_induction with
    | zero => simp
    | tmul x a =>
      have h1 : boundary R A M p (innerBoundary R A M (p + 1)
          (tmul R A M (p + 1) (tmul R A M p x a) c)) =
          (-1 : R) ^ (p + 1) • leftAction R A M p c (innerBoundary R A M p (tmul R A M p x a)) +
            leftAction R A M p (a * c) x := by
        show innerBoundary R A M p (innerBoundary R A M (p + 1) _) +
          (-1 : R) ^ (p + 1) • lastFace R A M p (innerBoundary R A M (p + 1) _) = _
        rw [innerBoundary_innerBoundary, zero_add, innerBoundary_succ_tmul, map_add, map_smul,
          lastFace_tmul, rightMul_succ_tmul, lastFace_tmul, smul_add, smul_smul, ← pow_add]
        have : (-1 : R) ^ (p + 1 + (p + 1)) = 1 := by
          rw [← two_mul, pow_mul]
          simp
        rw [this, one_smul]
      have h2 : boundary R A M p (leftAction R A M (p + 1) c (tmul R A M p x a)) =
          leftAction R A M p c (innerBoundary R A M p (tmul R A M p x a)) +
            (-1 : R) ^ (p + 1) • leftAction R A M p (a * c) x := by
        show innerBoundary R A M p (leftAction R A M (p + 1) c _) +
          (-1 : R) ^ (p + 1) • lastFace R A M p (leftAction R A M (p + 1) c _) = _
        rw [innerBoundary_leftAction, leftAction_succ_tmul, lastFace_tmul, leftAction_mul]
      rw [boundary_tmul, map_add, map_smul, h1, h2, smul_add, smul_smul, ← pow_add]
      have e1 : (-1 : R) ^ (p + 1 + 1) = -(-1 : R) ^ (p + 1) := by
        rw [pow_succ (-1 : R) (p + 1)]
        simp
      have e2 : (-1 : R) ^ (p + 1 + 1 + (p + 1)) = -1 := by
        rw [pow_add, e1, neg_mul, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [e1, e2, neg_smul, neg_smul, one_smul]
      abel
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw, add_zero]
  | add z w hz hw => simp only [map_add, hz, hw, add_zero]

end Bimodule

section Degree

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] {σA σM : Type*} [SetLike σA A] [SetLike σM M] [AddSubgroupClass σM M]
  {𝒜 : ℤ → σA} {ℳ : ℤ → σM}

/-- The chains of degree zero and internal degree `q` are the elements of `ℳ q`. -/
theorem mem_degree_zero {q : ℤ} {m : M} : m ∈ degree R 𝒜 ℳ 0 q ↔ m ∈ ℳ q :=
  Iff.rfl

/-- The tensor of a chain of internal degree `i` and an element of degree `j` has internal
degree `i + j`. -/
theorem tmul_mem_degree {p : ℕ} {i j : ℤ} {x : chains R A M p} {a : A}
    (hx : x ∈ degree R 𝒜 ℳ p i) (ha : a ∈ 𝒜 j) :
    tmul R A M p x a ∈ degree R 𝒜 ℳ (p + 1) (i + j) :=
  AddSubgroup.subset_closure ⟨i, j, rfl, x, hx, a, ha, rfl⟩

/-- The tensor of a chain of internal degree `i` and an element of degree `j` has internal
degree `q` when `i + j = q`. -/
theorem tmul_mem_degree_of_eq {p : ℕ} {i j q : ℤ} (h : i + j = q) {x : chains R A M p} {a : A}
    (hx : x ∈ degree R 𝒜 ℳ p i) (ha : a ∈ 𝒜 j) :
    tmul R A M p x a ∈ degree R 𝒜 ℳ (p + 1) q :=
  h ▸ tmul_mem_degree hx ha

/-- An additive map sends the chains of degree `p + 1` and internal degree `q` into a subgroup
as soon as it sends there the tensors `x ⊗ a` of homogeneous elements with degrees adding up to
`q`. -/
theorem map_mem_of_mem_degree {p : ℕ} {q : ℤ} {N : Type*} [AddCommGroup N]
    (f : chains R A M (p + 1) →+ N) (S : AddSubgroup N)
    (h : ∀ i j : ℤ, i + j = q → ∀ x ∈ degree R 𝒜 ℳ p i, ∀ a ∈ 𝒜 j, f (tmul R A M p x a) ∈ S)
    {z : chains R A M (p + 1)} (hz : z ∈ degree R 𝒜 ℳ (p + 1) q) : f z ∈ S := by
  have hle : degree R 𝒜 ℳ (p + 1) q ≤ S.comap f := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, j, hij, x, hx, a, ha, rfl⟩
    exact h i j hij x hx a ha
  exact hle hz

/-- A subgroup is stable under the signs `(-1)ⁿ`. -/
theorem neg_one_pow_smul_mem {N : Type*} [AddCommGroup N] [Module R N] (S : AddSubgroup N)
    (n : ℕ) {z : N} (hz : z ∈ S) : (-1 : R) ^ n • z ∈ S := by
  rcases neg_one_pow_eq_or R n with h | h
  · rw [h, one_smul]
    exact hz
  · rw [h, neg_smul, one_smul]
    exact S.neg_mem hz

end Degree

section GradedFaces

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  {σA σM : Type*} [SetLike σA A] [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]
  {𝒜 : ℤ → σA} {ℳ : ℤ → σM}

omit [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [AddSubgroupClass σA A] in
/-- The left action of an element of degree `i` raises the internal degree by `i`. -/
theorem leftAction_mem_degree [SetLike.GradedSMul 𝒜 ℳ] (p : ℕ) {i j : ℤ} {a : A}
    (ha : a ∈ 𝒜 i) {x : chains R A M p} (hx : x ∈ degree R 𝒜 ℳ p j) :
    leftAction R A M p a x ∈ degree R 𝒜 ℳ p (i + j) := by
  induction p generalizing j with
  | zero =>
    revert x
    intro (m : M) (hm : m ∈ ℳ j)
    have h : a • m ∈ ℳ (i + j) := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) ha hm
    exact h
  | succ p ih =>
    refine map_mem_of_mem_degree (leftAction R A M (p + 1) a).toAddMonoidHom _ ?_ hx
    intro k l hkl y hy b hb
    have h := tmul_mem_degree (ih hy) hb
    rw [add_assoc, hkl] at h
    exact h

omit [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [AddSubgroupClass σA A] in
/-- The last face keeps the internal degree. -/
theorem lastFace_mem_degree [SetLike.GradedSMul 𝒜 ℳ] (p : ℕ) {q : ℤ}
    {y : chains R A M (p + 1)} (hy : y ∈ degree R 𝒜 ℳ (p + 1) q) :
    lastFace R A M p y ∈ degree R 𝒜 ℳ p q := by
  refine map_mem_of_mem_degree (lastFace R A M p).toAddMonoidHom _ ?_ hy
  intro i j hij x hx b hb
  have h := leftAction_mem_degree p hb hx
  rw [add_comm, hij] at h
  exact h

omit [Module A M] [IsScalarTower R A M] in
/-- The product of the last two factors keeps the internal degree. -/
theorem rightMul_mem_degree [SetLike.GradedMul 𝒜] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    (p : ℕ) {q : ℤ} {y : chains R A M (p + 1)} (hy : y ∈ degree R 𝒜 ℳ (p + 1) q) :
    rightMul R A M p y ∈ degree R 𝒜 ℳ p q := by
  cases p with
  | zero =>
    refine map_mem_of_mem_degree (rightMul R A M 0).toAddMonoidHom _ ?_ hy
    intro i j hij (m : M) (hm : m ∈ ℳ i) a ha
    have ha' : MulOpposite.op a ∈ opGrading 𝒜 j := ha
    have h : MulOpposite.op a • m ∈ ℳ (j + i) :=
      SetLike.GradedSMul.smul_mem (A := opGrading 𝒜) (B := ℳ) ha' hm
    rw [add_comm, hij] at h
    exact h
  | succ p =>
    refine map_mem_of_mem_degree (rightMul R A M (p + 1)).toAddMonoidHom _ ?_ hy
    intro i j hij y' hy' b hb
    refine map_mem_of_mem_degree
      ((rightMul R A M (p + 1)).toAddMonoidHom.comp
        ((tmul R A M (p + 1)).flip b).toAddMonoidHom) _ ?_ hy'
    intro k l hkl x hx a ha
    have h := tmul_mem_degree hx (SetLike.GradedMul.mul_mem ha hb)
    rw [← add_assoc, hkl, hij] at h
    exact h

omit [Module A M] [IsScalarTower R A M] in
/-- The faces other than the last keep the internal degree. -/
theorem innerBoundary_mem_degree [SetLike.GradedMul 𝒜] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    (p : ℕ) {q : ℤ} {y : chains R A M (p + 1)} (hy : y ∈ degree R 𝒜 ℳ (p + 1) q) :
    innerBoundary R A M p y ∈ degree R 𝒜 ℳ p q := by
  induction p generalizing q with
  | zero => exact rightMul_mem_degree 0 hy
  | succ p ih =>
    refine map_mem_of_mem_degree (innerBoundary R A M (p + 1)).toAddMonoidHom _ ?_ hy
    intro i j hij y' hy' b hb
    have h1 := tmul_mem_degree (ih hy') hb
    have h2 := rightMul_mem_degree (p + 1) (tmul_mem_degree hy' hb)
    rw [hij] at h1 h2
    have h3 : (-1 : R) ^ (p + 1) • rightMul R A M (p + 1) (tmul R A M (p + 1) y' b) ∈
        degree R 𝒜 ℳ (p + 1) q := neg_one_pow_smul_mem _ _ h2
    exact (degree R 𝒜 ℳ (p + 1) q).add_mem h1 h3

/-- The boundary keeps the internal degree. -/
theorem boundary_mem_degree [SetLike.GradedMul 𝒜] [SetLike.GradedSMul 𝒜 ℳ]
    [SetLike.GradedSMul (opGrading 𝒜) ℳ] (p : ℕ) {q : ℤ} {y : chains R A M (p + 1)}
    (hy : y ∈ degree R 𝒜 ℳ (p + 1) q) : boundary R A M p y ∈ degree R 𝒜 ℳ p q :=
  (degree R 𝒜 ℳ p q).add_mem (innerBoundary_mem_degree p hy)
    (neg_one_pow_smul_mem _ _ (lastFace_mem_degree p hy))

/-- Every boundary is a cycle. -/
theorem boundaries_le_cycles [SetLike.GradedMul 𝒜] [SetLike.GradedSMul 𝒜 ℳ]
    [SetLike.GradedSMul (opGrading 𝒜) ℳ] [SMulCommClass A Aᵐᵒᵖ M] (p : ℕ) (q : ℤ) :
    boundaries R 𝒜 ℳ p q ≤ cycles R 𝒜 ℳ p q := by
  rintro _ ⟨y, hy, rfl⟩
  cases p with
  | zero => exact boundary_mem_degree 0 hy
  | succ p => exact ⟨boundary_mem_degree (p + 1) hy, boundary_boundary p y⟩

omit [AddSubgroupClass σA A] in
/-- The boundaries of degree zero and internal degree `q` are the sums of the commutators
`m a - a m` of homogeneous elements whose degrees add up to `q`. -/
theorem boundaries_zero (q : ℤ) :
    boundaries R 𝒜 ℳ 0 q = AddSubgroup.closure
      {z : M | ∃ i j : ℤ, i + j = q ∧ ∃ m ∈ ℳ i, ∃ a ∈ 𝒜 j,
        MulOpposite.op a • m - a • m = z} := by
  refine (AddMonoidHom.map_closure _ _).trans (congrArg AddSubgroup.closure ?_)
  ext z
  constructor
  · rintro ⟨_, ⟨i, j, hij, m, hm, a, ha, rfl⟩, rfl⟩
    exact ⟨i, j, hij, m, hm, a, ha, (boundary_zero_tmul (R := R) (M := M) m a).symm⟩
  · rintro ⟨i, j, hij, m, hm, a, ha, rfl⟩
    exact ⟨_, ⟨i, j, hij, m, hm, a, ha, rfl⟩, boundary_zero_tmul (R := R) (M := M) m a⟩

end GradedFaces

section Homology

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
  [Module.Flat R A] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ] [SMulCommClass A Aᵐᵒᵖ M]
  [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
  [Fact (∀ i, Odd i → (∀ r ∈ 𝓡 i, r = 0) ∧ ∀ a ∈ 𝒜 i, a = 0)]

/-- Every class of Hochschild homology is the class of a cycle. -/
theorem mk_surjective (p : ℕ) (q : ℤ) : Function.Surjective (mk 𝓡 𝒜 ℳ p q) :=
  QuotientAddGroup.mk'_surjective _

/-- The class of a cycle is zero exactly when the cycle is a boundary. -/
theorem mk_eq_zero_iff {p : ℕ} {q : ℤ} (c : cycles R 𝒜 ℳ p q) :
    mk 𝓡 𝒜 ℳ p q c = 0 ↔ (c : chains R A M p) ∈ boundaries R 𝒜 ℳ p q :=
  (QuotientAddGroup.eq_zero_iff c).trans AddSubgroup.mem_addSubgroupOf

end Homology

section Self

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsScalarTower R Rᵐᵒᵖ M] {σR σM : Type*} [SetLike σR R] [SetLike σM M] [AddSubgroupClass σM M]
  {𝓡 : ℤ → σR} {ℳ : ℤ → σM}

omit [Module Rᵐᵒᵖ M] [IsScalarTower R Rᵐᵒᵖ M] in
/-- Over the ground ring itself a chain `y` of positive degree is its last face tensored
with `1`. -/
theorem tmul_lastFace_one (p : ℕ) (y : chains R R M (p + 1)) :
    tmul R R M p (lastFace R R M p y) 1 = y := by
  induction y using chains_induction with
  | zero => simp
  | tmul x r =>
    have h : leftAction R R M p r x = r • x := leftAction_algebraMap p r x
    rw [lastFace_tmul, h, map_smul, LinearMap.smul_apply, ← map_smul, smul_eq_mul, mul_one]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

/-- The Hochschild homology of the ground ring vanishes in positive degrees: every cycle is a
boundary. -/
theorem cycles_succ_le_boundaries_self [SetLike.GradedOne 𝓡] (p : ℕ) (q : ℤ) :
    cycles R 𝓡 ℳ (p + 1) q ≤ boundaries R 𝓡 ℳ (p + 1) q := by
  rintro y ⟨hy, hker⟩
  have hker' : innerBoundary R R M p y + (-1 : R) ^ (p + 1) • lastFace R R M p y = 0 := hker
  have hsq : (-1 : R) ^ (p + 1) * (-1 : R) ^ (p + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have hdeg : tmul R R M (p + 1) y 1 ∈ degree R 𝓡 ℳ (p + 2) q := by
    have h := tmul_mem_degree (𝒜 := 𝓡) (ℳ := ℳ) hy (SetLike.GradedOne.one_mem (A := 𝓡))
    rw [add_zero] at h
    exact h
  refine ⟨-((-1 : R) ^ (p + 1) • tmul R R M (p + 1) y 1),
    (degree R 𝓡 ℳ (p + 2) q).neg_mem (neg_one_pow_smul_mem _ _ hdeg), ?_⟩
  show boundary R R M (p + 1) (-((-1 : R) ^ (p + 1) • tmul R R M (p + 1) y 1)) = y
  rw [map_neg, map_smul, boundary_tmul_one, eq_neg_of_add_eq_zero_left hker', map_neg,
    LinearMap.neg_apply, map_smul, LinearMap.smul_apply, tmul_lastFace_one, smul_neg, neg_neg,
    smul_smul, hsq, one_smul]

end Self

end Algebra.GradedHochschildHomology
