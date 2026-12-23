/-
Tests for the supercommutator and the supercentre.
-/
import Canon.LieSuper.SuperCenter
import Canon.Lemmas.LieSuper.Gl11
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Tests for the supercommutator and the supercentre

The value of the supercommutator on homogeneous elements and its three identities; the
supercentral homogeneous elements; the supercentre is a graded subspace closed under the product;
the brackets of `gl(1|1)`, the `2 × 2` matrices with one even
and one odd basis vector, whose supercentre is the scalar matrices; and the Clifford algebra of
the line with the form `-x²`, the complex numbers with `i` odd, where `i` is central and not
supercentral; and the Clifford algebra of the line with the zero form, the exterior algebra on one
odd generator `ε`, where `ε` is odd, not zero and supercentral.
-/

namespace LieSuper

namespace SuperCenterSanity

section General

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- The components of a homogeneous element. -/
theorem proj_of_mem {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) (k : ZMod 2) :
    GradedAlgebra.proj 𝒜 k x = if k = i then x else 0 := by
  rw [GradedAlgebra.proj_apply]
  split_ifs with h
  · subst h
    exact DirectSum.decompose_of_mem_same 𝒜 hx
  · exact DirectSum.decompose_of_mem_ne 𝒜 hx (Ne.symm h)

/-- The supercommutator of homogeneous elements `x` of degree `i` and `y` of degree `j` is
`x y - (-1)^(i j) y x`. -/
theorem superCommutator_of_mem {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    superCommutator 𝒜 x y = x * y - (-1 : R) ^ (i.val * j.val) • (y * x) := by
  simp only [superCommutator, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply', proj_of_mem 𝒜 hx,
    proj_of_mem 𝒜 hy]
  simp [Finset.sum_ite_eq']

/-- The supercommutator of two even elements is their commutator. -/
theorem superCommutator_even {x y : A} (hx : x ∈ 𝒜 0) (hy : y ∈ 𝒜 0) :
    superCommutator 𝒜 x y = x * y - y * x := by
  rw [superCommutator_of_mem 𝒜 hx hy]
  simp

/-- The supercommutator of two odd elements is their anticommutator. -/
theorem superCommutator_odd {x y : A} (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    superCommutator 𝒜 x y = x * y + y * x := by
  rw [superCommutator_of_mem 𝒜 hx hy]
  simp [ZMod.val_one]

/-- The supercommutator adds degrees. -/
theorem superCommutator_mem {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    superCommutator 𝒜 x y ∈ 𝒜 (i + j) :=
  superBracket_mem (fun _ _ _ _ hx hy => SetLike.mul_mem_graded hx hy)
    (fun _ _ _ _ hx hy => superCommutator_of_mem 𝒜 hx hy) hx hy

/-- The supercommutator is super-antisymmetric: `[x, y] = -(-1)^(i j) [y, x]`. -/
theorem superCommutator_skew {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    superCommutator 𝒜 x y = -((-1 : R) ^ (i.val * j.val) • superCommutator 𝒜 y x) :=
  superBracket_skew (fun _ _ _ _ hx hy => superCommutator_of_mem 𝒜 hx hy) hx hy

/-- The supercommutator satisfies the super Jacobi identity. -/
theorem superCommutator_jacobi {i j k : ZMod 2} {x y z : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j)
    (hz : z ∈ 𝒜 k) :
    (-1 : R) ^ (k.val * i.val) • superCommutator 𝒜 x (superCommutator 𝒜 y z) +
        (-1 : R) ^ (j.val * k.val) • superCommutator 𝒜 z (superCommutator 𝒜 x y) +
      (-1 : R) ^ (i.val * j.val) • superCommutator 𝒜 y (superCommutator 𝒜 z x) = 0 :=
  superBracket_jacobi (fun _ _ _ _ hx hy => SetLike.mul_mem_graded hx hy)
    (fun _ _ _ _ hx hy => superCommutator_of_mem 𝒜 hx hy) hx hy hz

/-- A homogeneous element `z` of degree `i` is supercentral exactly when
`z y = (-1)^(i j) y z` for every homogeneous `y` of degree `j`. -/
theorem mem_superCenter_iff_of_mem {i : ZMod 2} {z : A} (hz : z ∈ 𝒜 i) :
    z ∈ superCenter 𝒜 ↔
      ∀ (j : ZMod 2) (y : A), y ∈ 𝒜 j → z * y = (-1 : R) ^ (i.val * j.val) • (y * z) := by
  constructor
  · intro h j y hy
    have h0 : superCommutator 𝒜 z y = 0 := by
      rw [superCenter, LinearMap.mem_ker] at h
      rw [h]
      rfl
    rw [superCommutator_of_mem 𝒜 hz hy] at h0
    exact sub_eq_zero.1 h0
  · intro h
    rw [superCenter, LinearMap.mem_ker]
    refine LinearMap.ext fun u => ?_
    simp only [superCommutator, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply', proj_of_mem 𝒜 hz,
      LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hk
    · subst hk
      have hp : GradedAlgebra.proj 𝒜 j u ∈ 𝒜 j := by
        rw [GradedAlgebra.proj_apply]
        exact SetLike.coe_mem _
      rw [h j _ hp, sub_self]
    · simp

/-- The unit is supercentral. -/
theorem one_mem_superCenter : (1 : A) ∈ superCenter 𝒜 :=
  (mem_superCenter_iff_of_mem 𝒜 (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0)).2 fun j y _ => by
    simp

/-- An even element that commutes with every element is supercentral. -/
theorem mem_superCenter_of_even_of_central {z : A} (hz : z ∈ 𝒜 0) (h : ∀ y, z * y = y * z) :
    z ∈ superCenter 𝒜 :=
  (mem_superCenter_iff_of_mem 𝒜 hz).2 fun j y _ => by simp [h y]

/-- An element is the sum of its even and its odd component. -/
theorem proj_zero_add_proj_one (z : A) :
    GradedAlgebra.proj 𝒜 0 z + GradedAlgebra.proj 𝒜 1 z = z := by
  classical
  have h := DirectSum.sum_support_decompose 𝒜 z
  have h2 : ∑ i : ZMod 2, GradedAlgebra.proj 𝒜 i z = z := by
    conv_rhs => rw [← h]
    simp only [GradedAlgebra.proj_apply]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simpa using hi
  exact (Fin.sum_univ_two fun i : ZMod 2 => GradedAlgebra.proj 𝒜 i z).symm.trans h2

/-- The supercentre is a graded subspace: the homogeneous components of a supercentral element
are supercentral. -/
theorem proj_mem_superCenter {z : A} (hz : z ∈ superCenter 𝒜) (k : ZMod 2) :
    GradedAlgebra.proj 𝒜 k z ∈ superCenter 𝒜 := by
  have hp : ∀ i, GradedAlgebra.proj 𝒜 i z ∈ 𝒜 i := fun i => by
    rw [GradedAlgebra.proj_apply]
    exact SetLike.coe_mem _
  refine (mem_superCenter_iff_of_mem 𝒜 (hp k)).2 fun j y hy => ?_
  have h0 : superCommutator 𝒜 z y = 0 := by
    rw [superCenter, LinearMap.mem_ker] at hz
    rw [hz]
    rfl
  rw [← proj_zero_add_proj_one 𝒜 z, map_add, LinearMap.add_apply] at h0
  have m0 := superCommutator_mem 𝒜 (hp 0) hy
  have m1 := superCommutator_mem 𝒜 (hp 1) hy
  have key : ∀ i, superCommutator 𝒜 (GradedAlgebra.proj 𝒜 i z) y = 0 := by
    have e0 : GradedAlgebra.proj 𝒜 (0 + j) (superCommutator 𝒜 (GradedAlgebra.proj 𝒜 0 z) y +
        superCommutator 𝒜 (GradedAlgebra.proj 𝒜 1 z) y) = 0 := by rw [h0, map_zero]
    have e1 : GradedAlgebra.proj 𝒜 (1 + j) (superCommutator 𝒜 (GradedAlgebra.proj 𝒜 0 z) y +
        superCommutator 𝒜 (GradedAlgebra.proj 𝒜 1 z) y) = 0 := by rw [h0, map_zero]
    have hne : (1 : ZMod 2) + j ≠ 0 + j := by
      intro h
      exact one_ne_zero (add_right_cancel h)
    rw [map_add, proj_of_mem 𝒜 m0, proj_of_mem 𝒜 m1, if_pos rfl, if_neg hne.symm, add_zero] at e0
    rw [map_add, proj_of_mem 𝒜 m0, proj_of_mem 𝒜 m1, if_pos rfl, if_neg hne, zero_add] at e1
    intro i
    fin_cases i
    · exact e0
    · exact e1
  have hk := key k
  rw [superCommutator_of_mem 𝒜 (hp k) hy] at hk
  exact sub_eq_zero.1 hk

/-- The supercentre is closed under the product: it is a subalgebra. -/
theorem mul_mem_superCenter {z w : A} (hz : z ∈ superCenter 𝒜) (hw : w ∈ superCenter 𝒜) :
    z * w ∈ superCenter 𝒜 := by
  have hp : ∀ (i : ZMod 2) (x : A), GradedAlgebra.proj 𝒜 i x ∈ 𝒜 i := fun i x => by
    rw [GradedAlgebra.proj_apply]
    exact SetLike.coe_mem _
  have hom : ∀ i k : ZMod 2,
      GradedAlgebra.proj 𝒜 i z * GradedAlgebra.proj 𝒜 k w ∈ superCenter 𝒜 := by
    intro i k
    refine (mem_superCenter_iff_of_mem 𝒜 (SetLike.mul_mem_graded (hp i z) (hp k w))).2
      fun j y hy => ?_
    have hzi := (mem_superCenter_iff_of_mem 𝒜 (hp i z)).1 (proj_mem_superCenter 𝒜 hz i) j y hy
    have hwk := (mem_superCenter_iff_of_mem 𝒜 (hp k w)).1 (proj_mem_superCenter 𝒜 hw k) j y hy
    rw [mul_assoc, hwk, mul_smul_comm, ← mul_assoc, hzi, smul_mul_assoc, smul_smul, mul_assoc]
    congr 1
    have hpar : ((i + k).val * j.val) % 2 = (k.val * j.val + i.val * j.val) % 2 := by
      rw [ZMod.val_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← add_mul, add_comm]
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, ← hpar, ← neg_one_pow_eq_pow_mod_two]
  rw [← proj_zero_add_proj_one 𝒜 z, ← proj_zero_add_proj_one 𝒜 w, add_mul, mul_add, mul_add]
  exact add_mem (add_mem (hom 0 0) (hom 0 1)) (add_mem (hom 1 0) (hom 1 1))

end General

/-! ### The superalgebra of `gl(1|1)` -/

section Gl11

open Matrix LieSuperalgebraB.Witness

/-- The even matrix `G` of `gl(1|1)`: the projection onto the odd basis vector. -/
def G : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, 1]

/-- The odd matrix `Q₊` of `gl(1|1)`. -/
def Qp : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

/-- The odd matrix `Q₋` of `gl(1|1)`. -/
def Qm : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- `G` is even. -/
theorem G_mem : G ∈ parityPart (R := ℚ) deg11 0 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (by decide) h

/-- `Q₊` is odd. -/
theorem Qp_mem : Qp ∈ parityPart (R := ℚ) deg11 1 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (by decide) h

/-- `Q₋` is odd. -/
theorem Qm_mem : Qm ∈ parityPart (R := ℚ) deg11 1 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (by decide) h

/-- In `gl(1|1)`, `[Q₊, Q₋] = H`, the identity matrix: an anticommutator. -/
theorem superCommutator_Qp_Qm : superCommutator (parityPart (R := ℚ) deg11) Qp Qm = 1 := by
  rw [superCommutator_odd _ Qp_mem Qm_mem]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Qp, Qm]

/-- In `gl(1|1)`, `[G, Q₊] = Q₊`. -/
theorem superCommutator_G_Qp : superCommutator (parityPart (R := ℚ) deg11) G Qp = Qp := by
  rw [superCommutator_of_mem _ G_mem Qp_mem]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [G, Qp]

/-- In `gl(1|1)`, `[G, Q₋] = -Q₋`. -/
theorem superCommutator_G_Qm : superCommutator (parityPart (R := ℚ) deg11) G Qm = -Qm := by
  rw [superCommutator_of_mem _ G_mem Qm_mem]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [G, Qm]

/-- In `gl(1|1)`, `[Q₊, Q₊] = 0`: the square of `Q₊` vanishes. -/
theorem superCommutator_Qp_Qp : superCommutator (parityPart (R := ℚ) deg11) Qp Qp = 0 := by
  rw [superCommutator_odd _ Qp_mem Qp_mem]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Qp]

/-- The even matrix `G` is not supercentral in `gl(1|1)`. -/
theorem G_notMem_superCenter : G ∉ superCenter (parityPart (R := ℚ) deg11) := by
  intro h
  rw [superCenter, LinearMap.mem_ker] at h
  have h1 := superCommutator_G_Qp
  rw [h] at h1
  have h2 := congrFun (congrFun h1 1) 0
  simp [Qp] at h2

/-- The supercentre of the superalgebra of `2 × 2` matrices with one even and one odd basis
vector is the scalar matrices. -/
theorem superCenter_eq_span_one :
    superCenter (parityPart (R := ℚ) deg11) = Submodule.span ℚ {1} := by
  refine le_antisymm (fun z hz => ?_)
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (one_mem_superCenter _)))
  rw [superCenter, LinearMap.mem_ker] at hz
  have h0 : !![z 0 0, 0; 0, z 1 1] ∈ parityPart (R := ℚ) deg11 0 := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (by decide) h
  have h1 : !![0, z 0 1; z 1 0, 0] ∈ parityPart (R := ℚ) deg11 1 := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (by decide) h
  have hsum : z = !![z 0 0, 0; 0, z 1 1] + !![0, z 0 1; z 1 0, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hG : superCommutator (parityPart (R := ℚ) deg11) z G = 0 := by rw [hz]; rfl
  have hQ : superCommutator (parityPart (R := ℚ) deg11) z Qp = 0 := by rw [hz]; rfl
  rw [hsum, map_add, LinearMap.add_apply, superCommutator_even _ h0 G_mem,
    superCommutator_of_mem _ h1 G_mem] at hG
  rw [hsum, map_add, LinearMap.add_apply, superCommutator_of_mem _ h0 Qp_mem,
    superCommutator_odd _ h1 Qp_mem] at hQ
  have e01 := congrFun (congrFun hG 0) 1
  have e10 := congrFun (congrFun hG 1) 0
  have e11 := congrFun (congrFun hQ 1) 0
  simp [G] at e01 e10
  simp [Qp, e01, e10] at e11
  refine Submodule.mem_span_singleton.2 ⟨z 0 0, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [e01, e10]
  linarith

/-- Example. The `2 × 2` matrices are a superalgebra in which the diagonal matrices are even and
the antidiagonal matrices are odd, the endomorphisms of the super vector space of dimension
`1 | 1`. In it `[Q₊, Q₋] = 1` and `[G, Q₊] = Q₊`, and the supercentre is the scalar matrices. -/
theorem exists_gradedAlgebra_matrix :
    ∃ (𝒜 : ZMod 2 → Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (_ : GradedAlgebra 𝒜),
      (∀ x, x ∈ 𝒜 0 ↔ x 0 1 = 0 ∧ x 1 0 = 0) ∧ (∀ x, x ∈ 𝒜 1 ↔ x 0 0 = 0 ∧ x 1 1 = 0) ∧
      superCommutator 𝒜 Qp Qm = 1 ∧ superCommutator 𝒜 G Qp = Qp ∧
      superCenter 𝒜 = Submodule.span ℚ {1} := by
  refine ⟨parityPart (R := ℚ) deg11, inferInstance, fun x => ⟨fun hx => apply_eq_zero_of_mem_even hx,
    ?_⟩, fun x => ⟨fun hx => apply_eq_zero_of_mem_odd hx, ?_⟩, superCommutator_Qp_Qm,
    superCommutator_G_Qp, superCenter_eq_span_one⟩
  · rintro ⟨h1, h2⟩ a b hab
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    fin_cases a <;> fin_cases b <;> simp_all [deg11]
  · rintro ⟨h1, h2⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp_all [deg11]

end Gl11

/-! ### The complex numbers as a Clifford algebra -/

section Clifford

open CliffordAlgebra

/-- In the Clifford algebra of the real line with the form `-x²`, the complex numbers with `i`
odd, the element `i` commutes with every element, but it is not supercentral:
`[i, i] = 2 i² = -2`. -/
theorem ι_notMem_superCenter :
    ι CliffordAlgebraComplex.Q 1 ∉ superCenter (evenOdd CliffordAlgebraComplex.Q) := by
  intro h
  have h1 := (mem_superCenter_iff_of_mem _ (ι_mem_evenOdd_one CliffordAlgebraComplex.Q 1)).1 h 1
    _ (ι_mem_evenOdd_one CliffordAlgebraComplex.Q 1)
  have h2 := congrArg CliffordAlgebraComplex.toComplex h1
  simp [ZMod.val_one] at h2
  norm_num at h2

/-- In that algebra `i` commutes with every element. -/
theorem ι_mul_comm (y : CliffordAlgebra CliffordAlgebraComplex.Q) :
    ι CliffordAlgebraComplex.Q 1 * y = y * ι CliffordAlgebraComplex.Q 1 :=
  mul_comm _ _

end Clifford

/-! ### The exterior algebra on one generator -/

section Exterior

open CliffordAlgebra

/-- In the Clifford algebra of the line with the zero form, the product of two generators
vanishes. -/
theorem ι_zero_mul_ι_zero (v w : ℚ) :
    ι (0 : QuadraticForm ℚ ℚ) v * ι (0 : QuadraticForm ℚ ℚ) w = 0 := by
  have h : ∀ u : ℚ, ι (0 : QuadraticForm ℚ ℚ) u = u • ι (0 : QuadraticForm ℚ ℚ) 1 := fun u => by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h v, h w, smul_mul_smul_comm, ι_sq_scalar]
  simp

/-- In the Clifford algebra of the line with the zero form, the exterior algebra on one odd
generator `ε` with `ε² = 0`, the odd element `ε` is supercentral: a supercentre need not be
even. -/
theorem ι_mem_superCenter_zero :
    ι (0 : QuadraticForm ℚ ℚ) 1 ∈ superCenter (evenOdd (0 : QuadraticForm ℚ ℚ)) := by
  refine (mem_superCenter_iff_of_mem _ (ι_mem_evenOdd_one (0 : QuadraticForm ℚ ℚ) 1)).2
    fun j y hy => ?_
  fin_cases j
  · have key : ι (0 : QuadraticForm ℚ ℚ) 1 * y = y * ι (0 : QuadraticForm ℚ ℚ) 1 := by
      induction y, hy using even_induction with
      | algebraMap r => exact (Algebra.commutes r _).symm
      | add x y hx hy ihx ihy => rw [mul_add, add_mul, ihx, ihy]
      | ι_mul_ι_mul m₁ m₂ x hx ih => rw [ι_zero_mul_ι_zero, zero_mul, mul_zero, zero_mul]
    show ι (0 : QuadraticForm ℚ ℚ) 1 * y =
      (-1 : ℚ) ^ (ZMod.val (1 : ZMod 2) * ZMod.val (0 : ZMod 2)) • (y * ι (0 : QuadraticForm ℚ ℚ) 1)
    rw [ZMod.val_zero, Nat.mul_zero, pow_zero, one_smul]
    exact key
  · have key : ι (0 : QuadraticForm ℚ ℚ) 1 * y = 0 ∧ y * ι (0 : QuadraticForm ℚ ℚ) 1 = 0 := by
      induction y, hy using odd_induction with
      | ι v => exact ⟨ι_zero_mul_ι_zero 1 v, ι_zero_mul_ι_zero v 1⟩
      | add x y hx hy ihx ihy => exact ⟨by rw [mul_add, ihx.1, ihy.1, add_zero],
          by rw [add_mul, ihx.2, ihy.2, add_zero]⟩
      | ι_mul_ι_mul m₁ m₂ x hx ih => exact ⟨by rw [ι_zero_mul_ι_zero, zero_mul, mul_zero],
          by rw [ι_zero_mul_ι_zero, zero_mul, zero_mul]⟩
    rw [key.1, key.2, smul_zero]

/-- That element `ε` is odd and it is not zero. -/
theorem ι_zero_mem_odd_and_ne_zero :
    ι (0 : QuadraticForm ℚ ℚ) 1 ∈ evenOdd (0 : QuadraticForm ℚ ℚ) 1 ∧
      ι (0 : QuadraticForm ℚ ℚ) 1 ≠ 0 := by
  refine ⟨ι_mem_evenOdd_one _ _, fun h => ?_⟩
  have h1 : ExteriorAlgebra.ι ℚ (1 : ℚ) = ExteriorAlgebra.ι ℚ (0 : ℚ) := by
    rw [map_zero]
    exact h
  exact one_ne_zero ((ExteriorAlgebra.ι_inj ℚ _ _).1 h1)

end Exterior

end SuperCenterSanity

end LieSuper
