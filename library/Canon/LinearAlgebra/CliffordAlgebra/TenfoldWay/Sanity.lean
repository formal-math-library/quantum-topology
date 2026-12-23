import Canon.Algebra.Superalgebra.SuperAlgebra.Sanity
import Canon.Lemmas.Superalgebra.CliffordDivision
import Canon.LinearAlgebra.CliffordAlgebra.TenfoldWay
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.RingTheory.Flat.Basic

/-!
# Tests for the superalgebras `D(s)` and `A_n(s) = Cliff_{+n} ⊗ D(s)`

The tests of `Canon.LinearAlgebra.CliffordAlgebra.TenfoldWay` for the graded tensor product of
superalgebras and its grading.

* The projections `tensorGradingProj` of a graded tensor product: the value on pure tensors, the
  agreement with the projections of the graded algebra structure, idempotence, orthogonality,
  completeness, image.
* Real superalgebras: the laws of the structure, an example and a family that is not a grading.
* The super division algebras `D(s)`: the quaternions in even degree for `s = 4`, the Clifford
  superalgebra of the representative of `s` among `-3, …, 3` otherwise. Each of the eight is a
  super division algebra: every nonzero even or odd element is invertible. `D(-1)` is `ℂ` with
  `i` odd. The Clifford superalgebras on four or more generators are not super division algebras.
* The superalgebras `A_n(s)`: the generators `e_a ⊗ 1` are odd, square to `+1` and anticommute;
  for `s ≠ 4` the superalgebra is the Clifford superalgebra of the orthogonal sum; for `s = 4` it
  contains the quaternions in even degree, commuting with the generators; `A_0(0) = ℝ`.
* The complex super division algebras `D(0) = ℂ` and `D(1) = Cliff^ℂ_{-1}`
  (`TenfoldWayComplexSanity`): the even part is `ℂ`, the odd part is zero for `s = 0` and the line
  of an odd element of square `-1` for `s = 1`, every nonzero even or odd element is invertible,
  and `D(1)` without its grading has zero divisors.
-/

namespace TenfoldWaySanity

open CliffordAlgebra TenfoldWay
open scoped TensorProduct Quaternion

section TensorGradingProj

variable {R ι A B : Type*} [CommRing ι] [DecidableEq ι] [Module ι (Additive ℤˣ)]
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- A product `a ⊗ b` of homogeneous elements of degrees `j` and `k` has degree `j + k`. -/
theorem tmul_mem_tensorGrading {j k : ι} {a : A} {b : B} (ha : a ∈ 𝒜 j) (hb : b ∈ ℬ k) :
    a ᵍ⊗ₜ[R] b ∈ tensorGrading 𝒜 ℬ (j + k) :=
  Submodule.mem_iSup_of_mem j
    ⟨⟨a, ha⟩ ⊗ₜ ⟨b, by rwa [add_sub_cancel_left]⟩, rfl⟩

variable [Fintype ι]

/-- The value on a pure tensor: the sum of the `a_j ⊗ b_{i - j}` over the degrees `j`. -/
theorem tensorGradingProj_tmul (i : ι) (a : A) (b : B) :
    tensorGradingProj 𝒜 ℬ i (a ᵍ⊗ₜ[R] b) =
      ∑ j, GradedAlgebra.proj 𝒜 j a ᵍ⊗ₜ[R] GradedAlgebra.proj ℬ (i - j) b := by
  simp [tensorGradingProj]

/-- `tensorGradingProj 𝒜 ℬ i` is the projection onto the part of degree `i` of the graded algebra
structure on the graded tensor product. -/
theorem tensorGradingProj_eq_proj (i : ι) :
    tensorGradingProj 𝒜 ℬ i = GradedAlgebra.proj (tensorGrading 𝒜 ℬ) i := by
  refine LinearMap.ext fun x => ?_
  rw [GradedAlgebra.proj_apply]
  show _ = (((∑ k, DirectSum.lof R ι (fun i => tensorGrading 𝒜 ℬ i) k ∘ₗ
        LinearMap.codRestrict _ (tensorGradingProj 𝒜 ℬ k) _) x) i : 𝒜 ᵍ⊗[R] ℬ)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
  rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_eq_single i (fun k _ hk => by rw [DirectSum.of_eq_of_ne _ _ _ hk.symm]; rfl)
      (fun h => absurd (Finset.mem_univ i) h), DirectSum.of_eq_same]
  rfl

/-- For `ℤ/2`-gradings: the even part of `a ⊗ b` is `a₀ ⊗ b₀ + a₁ ⊗ b₁` and the odd part is
`a₀ ⊗ b₁ + a₁ ⊗ b₀`. -/
theorem tensorGradingProj_tmul_zmod_two {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (a : A) (b : B) :
    tensorGradingProj 𝒜 ℬ 0 (a ᵍ⊗ₜ[R] b) =
        GradedAlgebra.proj 𝒜 0 a ᵍ⊗ₜ[R] GradedAlgebra.proj ℬ 0 b +
          GradedAlgebra.proj 𝒜 1 a ᵍ⊗ₜ[R] GradedAlgebra.proj ℬ 1 b ∧
      tensorGradingProj 𝒜 ℬ 1 (a ᵍ⊗ₜ[R] b) =
        GradedAlgebra.proj 𝒜 0 a ᵍ⊗ₜ[R] GradedAlgebra.proj ℬ 1 b +
          GradedAlgebra.proj 𝒜 1 a ᵍ⊗ₜ[R] GradedAlgebra.proj ℬ 0 b := by
  constructor
  · rw [tensorGradingProj_tmul]
    exact Fin.sum_univ_two _
  · rw [tensorGradingProj_tmul]
    exact Fin.sum_univ_two _

/-- The projection of degree `i` takes values in the part of degree `i`. -/
theorem tensorGradingProj_mem (i : ι) (x : 𝒜 ᵍ⊗[R] ℬ) :
    tensorGradingProj 𝒜 ℬ i x ∈ tensorGrading 𝒜 ℬ i := by
  rw [tensorGradingProj_eq_proj, GradedAlgebra.proj_apply]
  exact SetLike.coe_mem _

/-- On the part of degree `k` the projection of degree `i` is the identity if `i = k` and zero
otherwise. -/
theorem tensorGradingProj_of_mem (i : ι) {k : ι} {x : 𝒜 ᵍ⊗[R] ℬ}
    (hx : x ∈ tensorGrading 𝒜 ℬ k) :
    tensorGradingProj 𝒜 ℬ i x = if i = k then x else 0 := by
  rw [tensorGradingProj_eq_proj, GradedAlgebra.proj_apply]
  split_ifs with h
  · subst h
    exact DirectSum.decompose_of_mem_same _ hx
  · exact DirectSum.decompose_of_mem_ne _ hx (Ne.symm h)

/-- A product `a ⊗ b` of homogeneous elements of degrees `j` and `k` is kept by the projection of
degree `j + k` and killed by the others. -/
theorem tensorGradingProj_tmul_of_mem (i : ι) {j k : ι} {a : A} {b : B} (ha : a ∈ 𝒜 j)
    (hb : b ∈ ℬ k) :
    tensorGradingProj 𝒜 ℬ i (a ᵍ⊗ₜ[R] b) = if i = j + k then a ᵍ⊗ₜ[R] b else 0 :=
  tensorGradingProj_of_mem 𝒜 ℬ i (tmul_mem_tensorGrading 𝒜 ℬ ha hb)

/-- The projections are idempotent and mutually orthogonal. -/
theorem tensorGradingProj_tensorGradingProj (i k : ι) (x : 𝒜 ᵍ⊗[R] ℬ) :
    tensorGradingProj 𝒜 ℬ i (tensorGradingProj 𝒜 ℬ k x) =
      if i = k then tensorGradingProj 𝒜 ℬ k x else 0 :=
  tensorGradingProj_of_mem 𝒜 ℬ i (tensorGradingProj_mem 𝒜 ℬ k x)

/-- Every element is the sum of its homogeneous components. -/
theorem sum_tensorGradingProj (x : 𝒜 ᵍ⊗[R] ℬ) : ∑ i, tensorGradingProj 𝒜 ℬ i x = x := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose (tensorGrading 𝒜 ℬ) x]
  simp only [tensorGradingProj_eq_proj, GradedAlgebra.proj_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
  rw [DFinsupp.notMem_support_iff.1 hi]
  rfl

/-- The image of the projection of degree `i` is the part of degree `i`. -/
theorem range_tensorGradingProj (i : ι) :
    LinearMap.range (tensorGradingProj 𝒜 ℬ i) = tensorGrading 𝒜 ℬ i :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact tensorGradingProj_mem 𝒜 ℬ i x)
    fun x hx => ⟨x, by rw [tensorGradingProj_of_mem 𝒜 ℬ i hx, if_pos rfl]⟩

end TensorGradingProj

/-- An element of a graded algebra with finitely many degrees is the sum of its homogeneous
components. -/
theorem sum_proj {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [Fintype ι] [CommSemiring R]
    [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (a : A) :
    ∑ i, GradedAlgebra.proj 𝒜 i a = a := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
  simp only [GradedAlgebra.proj_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
  rw [DFinsupp.notMem_support_iff.1 hi]
  rfl

section CliffordProd

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₁]
  [Module R M₂] (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂)

/-- Mathlib's isomorphism from the Clifford algebra of an orthogonal sum takes a product of `k`
vectors into the part of degree `k` of the graded tensor product. -/
theorem map_prodEquiv_pow_le (k : ℕ) :
    (LinearMap.range (ι (Q₁.prod Q₂)) ^ k).map (prodEquiv Q₁ Q₂).toAlgHom.toLinearMap ≤
      tensorGrading (evenOdd Q₁) (evenOdd Q₂) (k : ZMod 2) := by
  induction k with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, Submodule.map_span, Set.image_singleton,
      Submodule.span_singleton_le_iff_mem, Nat.cast_zero]
    show (prodEquiv Q₁ Q₂) 1 ∈ _
    rw [map_one]
    exact SetLike.GradedOne.one_mem
  | succ k ih =>
    rw [pow_succ, Submodule.map_mul, Nat.cast_succ]
    refine Submodule.mul_le.2 fun x hx y hy => SetLike.GradedMul.mul_mem (ih hx) ?_
    obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := hy
    show (prodEquiv Q₁ Q₂) (ι _ m) ∈ _
    rw [prodEquiv_apply, show m = (m.1, m.2) from rfl, ofProd_ι_mk]
    refine add_mem ?_ ?_
    · simpa using tmul_mem_tensorGrading (evenOdd Q₁) (evenOdd Q₂) (ι_mem_evenOdd_one Q₁ m.1)
        (SetLike.GradedOne.one_mem : (1 : CliffordAlgebra Q₂) ∈ evenOdd Q₂ 0)
    · simpa using tmul_mem_tensorGrading (evenOdd Q₁) (evenOdd Q₂)
        (SetLike.GradedOne.one_mem : (1 : CliffordAlgebra Q₁) ∈ evenOdd Q₁ 0)
        (ι_mem_evenOdd_one Q₂ m.2)

/-- Mathlib's isomorphism from the Clifford algebra of an orthogonal sum takes the even part to
the part of degree `0` of the graded tensor product and the odd part to the part of degree `1`. -/
theorem map_prodEquiv_evenOdd (i : ZMod 2) :
    (evenOdd (Q₁.prod Q₂) i).map (prodEquiv Q₁ Q₂).toAlgHom.toLinearMap =
      tensorGrading (evenOdd Q₁) (evenOdd Q₂) i := by
  have hle : ∀ i, (evenOdd (Q₁.prod Q₂) i).map (prodEquiv Q₁ Q₂).toAlgHom.toLinearMap ≤
      tensorGrading (evenOdd Q₁) (evenOdd Q₂) i := by
    intro i
    rw [evenOdd, Submodule.map_iSup]
    refine iSup_le fun j => ?_
    have h := map_prodEquiv_pow_le Q₁ Q₂ (j : ℕ)
    rwa [j.2] at h
  refine le_antisymm (hle i) fun x hx => ?_
  set y := (prodEquiv Q₁ Q₂).symm x with hy
  have hmem : ∀ k, prodEquiv Q₁ Q₂ (GradedAlgebra.proj (evenOdd (Q₁.prod Q₂)) k y) ∈
      tensorGrading (evenOdd Q₁) (evenOdd Q₂) k := fun k =>
    hle k ⟨_, by rw [GradedAlgebra.proj_apply]; exact SetLike.coe_mem _, rfl⟩
  have hxy : x = ∑ k, prodEquiv Q₁ Q₂ (GradedAlgebra.proj (evenOdd (Q₁.prod Q₂)) k y) := by
    rw [← map_sum, sum_proj, hy, AlgEquiv.apply_symm_apply]
  have h := congrArg (tensorGradingProj (evenOdd Q₁) (evenOdd Q₂) i) hxy
  rw [tensorGradingProj_of_mem _ _ i hx, if_pos rfl, map_sum, Finset.sum_eq_single i
    (fun k _ hk => by rw [tensorGradingProj_of_mem _ _ i (hmem k), if_neg hk.symm])
    (fun h => absurd (Finset.mem_univ i) h),
    tensorGradingProj_of_mem _ _ i (hmem i), if_pos rfl] at h
  rw [h]
  exact ⟨_, by rw [GradedAlgebra.proj_apply]; exact SetLike.coe_mem _, rfl⟩

end CliffordProd

section SymmetryType

/-- The symmetry types are the eight real types and the two complex types. -/
def symmetryTypeEquiv : SymmetryType ≃ ZMod 8 ⊕ ZMod 2 where
  toFun
    | .real s => .inl s
    | .complex s => .inr s
  invFun
    | .inl s => .real s
    | .inr s => .complex s
  left_inv := by rintro (s | s) <;> rfl
  right_inv := by rintro (s | s) <;> rfl

/-- There are ten symmetry types. -/
theorem card_symmetryType : Nat.card SymmetryType = 10 := by
  rw [Nat.card_congr symmetryTypeEquiv, Nat.card_eq_fintype_card]
  rfl

/-- A real type is not a complex type, and distinct residues give distinct types. -/
theorem real_ne_complex (s : ZMod 8) (t : ZMod 2) :
    SymmetryType.real s ≠ SymmetryType.complex t ∧ SymmetryType.real 0 ≠ SymmetryType.real 4 ∧
      SymmetryType.complex 0 ≠ SymmetryType.complex 1 := by
  refine ⟨nofun, by decide, by decide⟩

end SymmetryType

section DivisionAlgebra

/-- The Clifford algebra of a zero-dimensional space consists of the scalars. -/
theorem algebraMap_surjective_of_subsingleton {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Subsingleton M] (Q : QuadraticForm R M) :
    Function.Surjective (algebraMap R (CliffordAlgebra Q)) := by
  rw [Algebra.surjective_algebraMap_iff, ← adjoin_range_ι (Q := Q), eq_bot_iff]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨m, rfl⟩
  rw [Subsingleton.elim m 0, map_zero]
  exact zero_mem _

/-- The complex `D(0)` is `ℂ`: the scalars fill the algebra. -/
theorem complexDivisionAlgebra_zero :
    Function.Bijective (algebraMap ℂ (ComplexDivisionAlgebra 0).carrier) := by
  have : IsEmpty (Fin (0 : ZMod 2).val) := inferInstanceAs (IsEmpty (Fin 0))
  exact ⟨(algebraMap ℂ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ
    fun _ : Fin (0 : ZMod 2).val => (-1 : ℂ)))).injective,
    algebraMap_surjective_of_subsingleton _⟩

/-- Each generator of the complex `D(s)` squares to `-1`. -/
theorem complexDivisionAlgebra_generator_sq (s : ZMod 2) (i : Fin s.val) :
    (ι _ (Pi.single i 1) : (ComplexDivisionAlgebra s).carrier) * ι _ (Pi.single i 1) = -1 := by
  rw [ι_sq_scalar]
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_neg, map_one]

/-- The form of `Cliff_r` takes the sign of `r` as its value on each basis vector. -/
theorem signedForm_single (r : ℤ) (a : Fin r.natAbs) : signedForm r (Pi.single a 1) = r.sign := by
  rw [signedForm, QuadraticMap.weightedSumSquares_apply,
    Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
  simp

/-- `D(4)` is the algebra of quaternions, purely even. -/
theorem nonempty_algEquiv_quaternion :
    Nonempty (ℍ[ℝ] ≃ₐ[ℝ] (divisionAlgebra 4).carrier) ∧
      (divisionAlgebra 4).grading 0 = ⊤ ∧ (divisionAlgebra 4).grading 1 = ⊥ := by
  have key : ∀ D : SuperAlgebra ℝ,
      D = { carrier := ℍ[ℝ], grading := pureEvenGrading ℝ ℍ[ℝ] } →
        Nonempty (ℍ[ℝ] ≃ₐ[ℝ] D.carrier) ∧ D.grading 0 = ⊤ ∧ D.grading 1 = ⊥ := by
    rintro D rfl
    exact ⟨⟨AlgEquiv.refl⟩, pureEvenGrading_zero ℝ ℍ[ℝ], pureEvenGrading_one ℝ ℍ[ℝ]⟩
  exact key _ (if_pos rfl)

/-- For `s ≠ 4`, `D(s)` is the Clifford superalgebra `Cliff_r` of the representative `r` of `s`
among `-3, …, 3`, with its even and odd parts. -/
theorem exists_algEquiv_signedCliff {s : ZMod 8} (hs : s ≠ 4) :
    ∃ φ : CliffordAlgebra (signedForm (realRep s)) ≃ₐ[ℝ] (divisionAlgebra s).carrier,
      ∀ i, (evenOdd (signedForm (realRep s)) i).map φ.toAlgHom.toLinearMap =
        (divisionAlgebra s).grading i := by
  have key : ∀ D : SuperAlgebra ℝ,
      D = { carrier := CliffordAlgebra (signedForm (realRep s)), grading := evenOdd _ } →
        ∃ φ : CliffordAlgebra (signedForm (realRep s)) ≃ₐ[ℝ] D.carrier,
          ∀ i, (evenOdd (signedForm (realRep s)) i).map φ.toAlgHom.toLinearMap = D.grading i := by
    rintro D rfl
    exact ⟨AlgEquiv.refl, fun i => Submodule.map_id _⟩
  exact key _ (if_neg hs)

/-- `D(1) = Cliff_{+1}` has an odd element of square `+1`, and `D(-1) = Cliff_{-1}` an odd
element of square `-1`. -/
theorem exists_odd_sq :
    (∃ x ∈ (divisionAlgebra 1).grading 1, x * x = 1) ∧
      ∃ x ∈ (divisionAlgebra 7).grading 1, x * x = -1 := by
  have key : ∀ (r : ℤ) (a : Fin r.natAbs) (D : SuperAlgebra ℝ),
      D = { carrier := CliffordAlgebra (signedForm r), grading := evenOdd _ } →
        ∃ x ∈ D.grading 1, x * x = algebraMap ℝ D.carrier r.sign := by
    rintro r a D rfl
    exact ⟨ι _ (Pi.single a 1), ι_mem_evenOdd_one _ _, by rw [ι_sq_scalar, signedForm_single]⟩
  constructor
  · obtain ⟨x, hx, h⟩ := key (realRep 1) ⟨0, by decide⟩ (divisionAlgebra 1) (if_neg (by decide))
    exact ⟨x, hx, by rw [h, show realRep 1 = 1 from by decide]; simp⟩
  · obtain ⟨x, hx, h⟩ := key (realRep 7) ⟨0, by decide⟩ (divisionAlgebra 7) (if_neg (by decide))
    exact ⟨x, hx, by rw [h, show realRep 7 = -1 from by decide]; simp⟩

/-- Each of the eight real `D(s)` is a super division algebra: every nonzero even or odd element
is invertible. -/
theorem isUnit_of_mem_grading_divisionAlgebra (s : ZMod 8) (i : ZMod 2)
    {x : (divisionAlgebra s).carrier} (hx : x ∈ (divisionAlgebra s).grading i) (hx0 : x ≠ 0) :
    IsUnit x := by
  have key₄ : ∀ D : SuperAlgebra ℝ,
      D = { carrier := ℍ[ℝ], grading := pureEvenGrading ℝ ℍ[ℝ] } →
        ∀ x : D.carrier, x ≠ 0 → IsUnit x := by
    rintro D rfl x hx0
    exact isUnit_iff_ne_zero.2 hx0
  have key : ∀ r : ℤ, r.natAbs ≤ 3 → ∀ D : SuperAlgebra ℝ,
      D = { carrier := CliffordAlgebra (signedForm r), grading := evenOdd _ } →
        ∀ (i : ZMod 2) (x : D.carrier), x ∈ D.grading i → x ≠ 0 → IsUnit x := by
    rintro r hr D rfl i x hx hx0
    refine isUnit_of_mem_evenOdd_weightedSumSquares hr (fun h => ?_) i hx hx0
    rcases lt_trichotomy r 0 with h' | rfl | h'
    · rw [Int.sign_eq_neg_one_of_neg h']
      norm_num
    · exact absurd rfl h
    · rw [Int.sign_eq_one_of_pos h']
      norm_num
  have hr : ∀ t : ZMod 8, t ≠ 4 → (realRep t).natAbs ≤ 3 := by decide
  by_cases hs : s = 4
  · exact key₄ _ (if_pos hs) x hx0
  · exact key (realRep s) (hr s hs) _ (if_neg hs) i x hx hx0

/-- `D(-1) = Cliff_{-1}` is `ℂ` with its parity grading: an isomorphism of real algebras onto
`ℂ` carries an odd element to `i`. -/
theorem exists_algEquiv_complex_divisionAlgebra :
    ∃ (φ : (divisionAlgebra (-1)).carrier ≃ₐ[ℝ] ℂ) (x : (divisionAlgebra (-1)).carrier),
      x ∈ (divisionAlgebra (-1)).grading 1 ∧ φ x = Complex.I := by
  have key : ∀ D : SuperAlgebra ℝ,
      D = { carrier := CliffordAlgebra (signedForm (realRep (-1))), grading := evenOdd _ } →
        ∃ (φ : D.carrier ≃ₐ[ℝ] ℂ) (x : D.carrier), x ∈ D.grading 1 ∧ φ x = Complex.I := by
    rintro D rfl
    obtain ⟨φ, hφ⟩ := exists_algEquiv_complex (n := (realRep (-1)).natAbs)
      (ε := ((realRep (-1)).sign : ℝ)) (by decide)
      (by rw [show realRep (-1) = -1 by decide, Int.sign_eq_neg_one_of_neg (by norm_num)]
          norm_num)
    exact ⟨φ, ι _ (Pi.single ⟨0, by decide⟩ 1), ι_mem_evenOdd_one _ _, hφ _⟩
  exact key _ (if_neg (by decide))

/-- The table of `D(s)` stops at three generators: for `|r| ≥ 4` the Clifford superalgebra
`Cliff_r` has a nonzero even element that is not invertible, so it is not a super division
algebra. -/
theorem exists_not_isUnit_signedCliff {r : ℤ} (hr : 4 ≤ r.natAbs) :
    ∃ x ∈ evenOdd (signedForm r) 0, x ≠ 0 ∧ ¬ IsUnit x := by
  refine exists_not_isUnit_of_four_le hr ?_
  rcases lt_trichotomy r 0 with h' | rfl | h'
  · rw [Int.sign_eq_neg_one_of_neg h']
    norm_num
  · exact absurd hr (by decide)
  · rw [Int.sign_eq_one_of_pos h']
    norm_num

end DivisionAlgebra

section Euclidean

/-- The generator `e_a ⊗ 1` of `A_n(s)`, where `e_a` is the `a`-th generator of `Cliff_{+n}`. -/
noncomputable def gen (n : ℕ) (s : ZMod 8) (a : Fin (n : ℤ).natAbs) :
    (euclideanSuperAlgebra n s).carrier :=
  (ι (signedForm n) (Pi.single a 1) ᵍ⊗ₜ[ℝ] (1 : (divisionAlgebra s).carrier) :
    evenOdd (signedForm n) ᵍ⊗[ℝ] (divisionAlgebra s).grading)

/-- The form of `Cliff_{+n}` takes the value `+1` on each basis vector. -/
theorem signedForm_natCast_single (n : ℕ) (a : Fin (n : ℤ).natAbs) :
    signedForm n (Pi.single a 1) = 1 := by
  have hn : 0 < (n : ℤ) := by
    have := a.pos
    rw [Int.natAbs_natCast] at this
    exact_mod_cast this
  rw [signedForm_single, Int.sign_eq_one_of_pos hn, Int.cast_one]

/-- Each generator `e_a ⊗ 1` of `A_n(s)` squares to `+1`. -/
theorem gen_mul_self (n : ℕ) (s : ZMod 8) (a : Fin (n : ℤ).natAbs) :
    gen n s a * gen n s a = 1 := by
  have h := map_mul (GradedTensorProduct.includeLeft (evenOdd (signedForm n))
    (divisionAlgebra s).grading) (ι _ (Pi.single a 1)) (ι _ (Pi.single a 1))
  rw [ι_sq_scalar, signedForm_natCast_single, map_one, map_one] at h
  exact h.symm

/-- Distinct generators `e_a ⊗ 1`, `e_b ⊗ 1` of `A_n(s)` anticommute. -/
theorem gen_mul_gen_of_ne (n : ℕ) (s : ZMod 8) {a b : Fin (n : ℤ).natAbs} (hab : a ≠ b) :
    gen n s a * gen n s b = -(gen n s b * gen n s a) := by
  have hp : QuadraticMap.polar (signedForm n) (Pi.single a 1) (Pi.single b 1) = 0 := by
    simp only [QuadraticMap.polar, signedForm, QuadraticMap.weightedSumSquares_apply,
      Pi.add_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_ne i a with rfl | hia
    · rw [Pi.single_eq_of_ne hab]
      ring
    · rw [Pi.single_eq_of_ne hia]
      ring
  have h := congrArg (GradedTensorProduct.includeLeft (evenOdd (signedForm n))
    (divisionAlgebra s).grading) (ι_mul_ι_add_swap (Q := signedForm n) (Pi.single a 1)
      (Pi.single b 1))
  rw [hp, map_zero, map_zero, map_add, map_mul, map_mul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Each generator `e_a ⊗ 1` of `A_n(s)` is odd. -/
theorem gen_mem_grading_one (n : ℕ) (s : ZMod 8) (a : Fin (n : ℤ).natAbs) :
    gen n s a ∈ (euclideanSuperAlgebra n s).grading 1 := by
  have h := tmul_mem_tensorGrading (evenOdd (signedForm n)) (divisionAlgebra s).grading
    (ι_mem_evenOdd_one _ (Pi.single a 1))
    (SetLike.GradedOne.one_mem : (1 : (divisionAlgebra s).carrier) ∈ _)
  rw [add_zero] at h
  exact h

/-- `A_n(s)` is not the zero algebra. -/
theorem nontrivial_carrier (n : ℕ) (s : ZMod 8) :
    Nontrivial (euclideanSuperAlgebra n s).carrier := by
  have : Nontrivial (divisionAlgebra s).carrier := by
    rw [divisionAlgebra]
    split_ifs
    · exact inferInstanceAs (Nontrivial ℍ[ℝ])
    · exact inferInstanceAs (Nontrivial (CliffordAlgebra (signedForm (realRep s))))
  have : Nontrivial (CliffordAlgebra (signedForm n) ⊗[ℝ] (divisionAlgebra s).carrier) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left ℝ _ _
      (algebraMap ℝ (divisionAlgebra s).carrier).injective
  exact (GradedTensorProduct.of ℝ (evenOdd (signedForm n))
    (divisionAlgebra s).grading).injective.nontrivial

/-- An odd generator `e_a ⊗ 1` of `A_n(s)` is not even. -/
theorem gen_notMem_grading_zero (n : ℕ) (s : ZMod 8) (a : Fin (n : ℤ).natAbs) :
    gen n s a ∉ (euclideanSuperAlgebra n s).grading 0 := by
  intro h
  have := nontrivial_carrier n s
  have h₁ := (tensorGradingProj_of_mem _ _ 1 (gen_mem_grading_one n s a)).trans (if_pos rfl)
  have h₀ := (tensorGradingProj_of_mem (evenOdd (signedForm n)) (divisionAlgebra s).grading 1
    h).trans (if_neg (by decide))
  have h₃ : gen n s a = (0 : (euclideanSuperAlgebra n s).carrier) := h₁.symm.trans h₀
  have h₂ := gen_mul_self n s a
  rw [h₃, mul_zero] at h₂
  exact zero_ne_one h₂

/-- The homogeneous components of `1 + e_a ⊗ 1` are `1` and `e_a ⊗ 1`. -/
theorem tensorGradingProj_one_add_gen (n : ℕ) (s : ZMod 8) (a : Fin (n : ℤ).natAbs) :
    tensorGradingProj (evenOdd (signedForm n)) (divisionAlgebra s).grading 0
        ((1 : (euclideanSuperAlgebra n s).carrier) + gen n s a) =
          (1 : (euclideanSuperAlgebra n s).carrier) ∧
      tensorGradingProj (evenOdd (signedForm n)) (divisionAlgebra s).grading 1
        ((1 : (euclideanSuperAlgebra n s).carrier) + gen n s a) = gen n s a := by
  have h1 : (1 : evenOdd (signedForm n) ᵍ⊗[ℝ] (divisionAlgebra s).grading) ∈
      tensorGrading (evenOdd (signedForm n)) (divisionAlgebra s).grading 0 :=
    SetLike.GradedOne.one_mem
  have hg := gen_mem_grading_one n s a
  have u₀ := (tensorGradingProj_of_mem _ _ 0 h1).trans (if_pos rfl)
  have u₁ := (tensorGradingProj_of_mem _ _ 1 h1).trans (if_neg (by decide))
  have e₀ := (tensorGradingProj_of_mem (evenOdd (signedForm n)) (divisionAlgebra s).grading 0
    hg).trans (if_neg (by decide))
  have e₁ := (tensorGradingProj_of_mem (evenOdd (signedForm n)) (divisionAlgebra s).grading 1
    hg).trans (if_pos rfl)
  exact ⟨(map_add _ _ _).trans ((congrArg₂ (· + ·) u₀ e₀).trans (add_zero _)),
    (map_add _ _ _).trans ((congrArg₂ (· + ·) u₁ e₁).trans (zero_add _))⟩

/-- The representatives of the classes modulo `8`: `0, 1, 2, 3, 4, -3, -2, -1`. -/
theorem realRep_values :
    realRep 0 = 0 ∧ realRep 1 = 1 ∧ realRep 2 = 2 ∧ realRep 3 = 3 ∧ realRep 4 = 4 ∧
      realRep 5 = -3 ∧ realRep 6 = -2 ∧ realRep 7 = -1 := by
  decide

/-- The graded tensor product of `Cliff_{+n}` with a Clifford superalgebra is the Clifford
superalgebra of the orthogonal sum. -/
theorem exists_algEquiv_prod_of_eq (n : ℕ) (r : ℤ) (D : SuperAlgebra ℝ)
    (hD : D = { carrier := CliffordAlgebra (signedForm r), grading := evenOdd _ }) :
    ∃ φ : CliffordAlgebra ((signedForm n).prod (signedForm r)) ≃ₐ[ℝ]
        (evenOdd (signedForm n) ᵍ⊗[ℝ] D.grading),
      (∀ v, φ (ι _ (v, 0)) = (ι (signedForm n) v ᵍ⊗ₜ[ℝ] (1 : D.carrier) :
        evenOdd (signedForm n) ᵍ⊗[ℝ] D.grading)) ∧
      ∀ i, (evenOdd _ i).map φ.toAlgHom.toLinearMap =
        tensorGrading (evenOdd (signedForm n)) D.grading i := by
  subst hD
  refine ⟨prodEquiv _ _, fun v => ?_, map_prodEquiv_evenOdd _ _⟩
  have h0 : ((1 : CliffordAlgebra (signedForm n)) ᵍ⊗ₜ[ℝ] (0 : CliffordAlgebra (signedForm r)) :
      evenOdd (signedForm n) ᵍ⊗[ℝ] evenOdd (signedForm r)) = 0 := by
    rw [GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero]
  rw [prodEquiv_apply, ofProd_ι_mk, map_zero, h0, add_zero]

/-- For `s ≠ 4` the superalgebra `A_n(s)` is the Clifford superalgebra on `n` generators of
square `+1` and `|r|` generators of square the sign of `r`, where `r` is the representative of `s`
among `-3, …, 3`: an isomorphism of algebras that takes the `a`-th generator to `e_a ⊗ 1`, the even
part onto the even part and the odd part onto the odd part. -/
theorem exists_algEquiv_clifford_gen (n : ℕ) {s : ZMod 8} (hs : s ≠ 4) :
    ∃ φ : CliffordAlgebra ((signedForm n).prod (signedForm (realRep s))) ≃ₐ[ℝ]
        (euclideanSuperAlgebra n s).carrier,
      (∀ a, φ (ι _ (Pi.single a 1, 0)) = gen n s a) ∧
      ∀ i, (evenOdd _ i).map φ.toAlgHom.toLinearMap = (euclideanSuperAlgebra n s).grading i := by
  obtain ⟨φ, h₁, h₂⟩ := exists_algEquiv_prod_of_eq n (realRep s) (divisionAlgebra s) (if_neg hs)
  exact ⟨φ, fun a => h₁ _, h₂⟩

/-- For `s ≠ 4` the superalgebra `A_n(s)` is isomorphic to the Clifford superalgebra on `n`
generators of square `+1` and `|r|` generators of square the sign of `r`, where `r` is the
representative of `s` among `-3, …, 3`, by an isomorphism of algebras that matches the even parts
and the odd parts. -/
theorem exists_algEquiv_clifford (n : ℕ) {s : ZMod 8} (hs : s ≠ 4) :
    ∃ φ : CliffordAlgebra ((signedForm n).prod (signedForm (realRep s))) ≃ₐ[ℝ]
        (euclideanSuperAlgebra n s).carrier,
      ∀ i, (evenOdd _ i).map φ.toAlgHom.toLinearMap = (euclideanSuperAlgebra n s).grading i := by
  obtain ⟨φ, -, h⟩ := exists_algEquiv_clifford_gen n hs
  exact ⟨φ, h⟩

/-- The graded tensor product of `Cliff_{+n}` with the purely even quaternions contains the
quaternions in even degree, commuting with the vectors of `Cliff_{+n}`. -/
theorem exists_quaternion_algHom_of_eq (n : ℕ) (D : SuperAlgebra ℝ)
    (hD : D = { carrier := ℍ[ℝ], grading := pureEvenGrading ℝ ℍ[ℝ] }) :
    ∃ ψ : ℍ[ℝ] →ₐ[ℝ] (evenOdd (signedForm n) ᵍ⊗[ℝ] D.grading),
      (∀ q, ψ q ∈ tensorGrading (evenOdd (signedForm n)) D.grading 0) ∧
      ∀ q v, Commute (ψ q) (ι (signedForm n) v ᵍ⊗ₜ[ℝ] (1 : D.carrier) :
        evenOdd (signedForm n) ᵍ⊗[ℝ] D.grading) := by
  subst hD
  have hq : ∀ q : ℍ[ℝ], q ∈ pureEvenGrading ℝ ℍ[ℝ] 0 := fun q => by simp [pureEvenGrading]
  refine ⟨GradedTensorProduct.includeRight _ _, fun q => ?_, fun q v => ?_⟩
  · have h := tmul_mem_tensorGrading (evenOdd (signedForm n)) (pureEvenGrading ℝ ℍ[ℝ])
      (SetLike.GradedOne.one_mem : (1 : CliffordAlgebra (signedForm n)) ∈ _) (hq q)
    rw [add_zero] at h
    exact h
  · have h₁ := GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (𝒜 := evenOdd (signedForm n))
      (ℬ := pureEvenGrading ℝ ℍ[ℝ]) (R := ℝ) (1 : CliffordAlgebra (signedForm n)) ⟨q, hq q⟩
      (⟨ι (signedForm n) v, ι_mem_evenOdd_one _ v⟩ : evenOdd (signedForm n) 1) (1 : ℍ[ℝ])
    have h₂ := GradedTensorProduct.tmul_one_mul_one_tmul (𝒜 := evenOdd (signedForm n))
      (ℬ := pureEvenGrading ℝ ℍ[ℝ]) (R := ℝ) (ι (signedForm n) v) q
    rw [one_mul, mul_one] at h₁
    exact h₁.trans h₂.symm

/-- `A_n(4)` contains the quaternions in even degree, and they commute with the generators
`e_a ⊗ 1`: `D(4) = ℍ` is purely even, so no sign enters. -/
theorem exists_quaternion_algHom (n : ℕ) :
    ∃ ψ : ℍ[ℝ] →ₐ[ℝ] (euclideanSuperAlgebra n 4).carrier, Function.Injective ψ ∧
      (∀ q, ψ q ∈ (euclideanSuperAlgebra n 4).grading 0) ∧ ∀ q a, Commute (ψ q) (gen n 4 a) := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_quaternion_algHom_of_eq n (divisionAlgebra 4) (if_pos rfl)
  have : Nontrivial (evenOdd (signedForm n) ᵍ⊗[ℝ] (divisionAlgebra 4).grading) :=
    nontrivial_carrier n 4
  exact ⟨ψ, ψ.toRingHom.injective, h₁, fun q a => h₂ q _⟩

/-- `A_0(0) = ℝ`: the scalars fill the algebra. -/
theorem algebraMap_bijective_zero_zero :
    Function.Bijective (algebraMap ℝ (euclideanSuperAlgebra 0 0).carrier) := by
  have := nontrivial_carrier 0 0
  refine ⟨(algebraMap ℝ _).injective, fun x => ?_⟩
  obtain ⟨φ, -⟩ := exists_algEquiv_clifford 0 (s := 0) (by decide)
  have e₁ : IsEmpty (Fin ((0 : ℕ) : ℤ).natAbs) := inferInstanceAs (IsEmpty (Fin 0))
  have e₂ : IsEmpty (Fin (realRep 0).natAbs) := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨r, hr⟩ := algebraMap_surjective_of_subsingleton _ (φ.symm x)
  exact ⟨r, by rw [← φ.commutes r, hr, AlgEquiv.apply_symm_apply]⟩

/-- `A_0(0) = ℝ` is purely even. -/
theorem grading_one_zero_zero : (euclideanSuperAlgebra 0 0).grading 1 = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨r, rfl⟩ := algebraMap_bijective_zero_zero.2 x
  have h0 : algebraMap ℝ (evenOdd (signedForm (0 : ℕ)) ᵍ⊗[ℝ] (divisionAlgebra 0).grading) r ∈
      tensorGrading (evenOdd (signedForm (0 : ℕ))) (divisionAlgebra 0).grading 0 :=
    SetLike.algebraMap_mem_graded _ r
  have h₁ := (tensorGradingProj_of_mem (evenOdd (signedForm (0 : ℕ))) (divisionAlgebra 0).grading
    1 hx).trans (if_pos rfl)
  have h₀ := (tensorGradingProj_of_mem _ _ 1 h0).trans (if_neg (by decide))
  exact h₁.symm.trans h₀

end Euclidean

end TenfoldWaySanity

namespace TenfoldWayComplexSanity

open CliffordAlgebra TenfoldWay

section RankOne

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (Q : QuadraticForm ℂ M) {u : M}

/-- If every vector is a multiple of `u`, the even part of the Clifford algebra consists of the
scalars. -/
theorem exists_algebraMap_of_mem_evenOdd_zero (hu : ∀ v : M, ∃ c : ℂ, v = c • u)
    {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) : ∃ c : ℂ, x = algebraMap ℂ _ c := by
  induction x, hx using even_induction with
  | algebraMap r => exact ⟨r, rfl⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, rfl⟩ := ihx
    obtain ⟨b, rfl⟩ := ihy
    exact ⟨a + b, (map_add _ _ _).symm⟩
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    obtain ⟨c, rfl⟩ := ih
    obtain ⟨a, rfl⟩ := hu m₁
    obtain ⟨b, rfl⟩ := hu m₂
    refine ⟨a * b * Q u * c, ?_⟩
    rw [map_smul, map_smul, smul_mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul,
      ← map_mul]

/-- If every vector is a multiple of `u`, the odd part of the Clifford algebra consists of the
multiples of the generator `ι u`. -/
theorem exists_smul_ι_of_mem_evenOdd_one (hu : ∀ v : M, ∃ c : ℂ, v = c • u)
    {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 1) : ∃ c : ℂ, x = c • ι Q u := by
  induction x, hx using odd_induction with
  | ι v =>
    obtain ⟨c, rfl⟩ := hu v
    exact ⟨c, map_smul _ _ _⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, rfl⟩ := ihx
    obtain ⟨b, rfl⟩ := ihy
    exact ⟨a + b, (add_smul _ _ _).symm⟩
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    obtain ⟨c, rfl⟩ := ih
    obtain ⟨a, rfl⟩ := hu m₁
    obtain ⟨b, rfl⟩ := hu m₂
    refine ⟨a * b * Q u * c, ?_⟩
    rw [map_smul, map_smul, smul_mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul,
      ← Algebra.smul_def, smul_smul]

/-- If every vector is a multiple of `u` and `Q u ≠ 0` unless the generator `ι u` vanishes, then
every nonzero even or odd element of the Clifford algebra is invertible. -/
theorem isUnit_of_mem_evenOdd (hu : ∀ v : M, ∃ c : ℂ, v = c • u) (hQ : ι Q u = 0 ∨ Q u ≠ 0)
    (i : ZMod 2) {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q i) (h0 : x ≠ 0) : IsUnit x := by
  fin_cases i
  · obtain ⟨c, rfl⟩ := exists_algebraMap_of_mem_evenOdd_zero Q hu hx
    have hc : c ≠ 0 := fun h => h0 (by rw [h, map_zero])
    exact (isUnit_iff_ne_zero.2 hc).map (algebraMap ℂ (CliffordAlgebra Q))
  · obtain ⟨c, rfl⟩ := exists_smul_ι_of_mem_evenOdd_one Q hu hx
    have hc : c ≠ 0 := fun h => h0 (by rw [h, zero_smul])
    rcases hQ with hQ | hQ
    · exact absurd (by rw [hQ, smul_zero]) h0
    · have h1 : c • ι Q u * ((c * Q u)⁻¹ • ι Q u) = 1 := by
        rw [smul_mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul,
          mul_right_comm, mul_inv_cancel₀ (mul_ne_zero hc hQ), map_one]
      have h2 : (c * Q u)⁻¹ • ι Q u * (c • ι Q u) = 1 := by
        rw [smul_mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul,
          mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc hQ), map_one]
      exact ⟨⟨_, _, h1, h2⟩, rfl⟩

end RankOne

/-- The quadratic form `-∑ xᵢ²` on `ℂ^s` of the complex `D(s)`. -/
abbrev form (s : ZMod 2) : QuadraticForm ℂ (Fin s.val → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ fun _ : Fin s.val => (-1 : ℂ)

/-- The vector with all coordinates `1`; for `s = 1` the basis vector of `ℂ`. -/
abbrev gen (s : ZMod 2) : Fin s.val → ℂ := fun _ => 1

/-- Every vector of `ℂ^s`, `s ≤ 1`, is a multiple of `gen s`. -/
theorem exists_smul_gen (s : ZMod 2) (v : Fin s.val → ℂ) : ∃ c : ℂ, v = c • gen s := by
  fin_cases s
  · exact ⟨0, funext fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  · refine ⟨v ⟨0, Nat.one_pos⟩, funext fun i => ?_⟩
    have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    rw [hi]
    exact (mul_one _).symm

/-- The form of `D(1)` takes the value `-1` on the basis vector. -/
theorem form_one_gen : form 1 (gen 1) = -1 := by
  rw [QuadraticMap.weightedSumSquares_apply]
  exact (Finset.sum_eq_single (⟨0, Nat.one_pos⟩ : Fin (1 : ZMod 2).val)
    (fun i _ hi => absurd (Fin.ext (Nat.lt_one_iff.1 i.isLt)) hi)
    (fun h => absurd (Finset.mem_univ _) h)).trans (by simp)

/-- The generator of the Clifford algebra of `D(s)` vanishes for `s = 0`, and the form does not
vanish on `gen 1`. -/
theorem ι_gen_eq_zero_or (s : ZMod 2) : ι (form s) (gen s) = 0 ∨ form s (gen s) ≠ 0 := by
  fin_cases s
  · refine Or.inl ?_
    have h : gen 0 = 0 := funext fun i => absurd i.isLt (Nat.not_lt_zero _)
    show ι (form 0) (gen 0) = 0
    rw [h, map_zero]
  · refine Or.inr ?_
    show form 1 (gen 1) ≠ 0
    rw [form_one_gen]
    exact neg_ne_zero.2 one_ne_zero

/-- The map of algebras from the Clifford algebra of `D(1)` to `ℂ` that sends the generator to a
square root `a` of `-1`. -/
noncomputable def evalAt (a : ℂ) (ha : a * a = -1) : CliffordAlgebra (form 1) →ₐ[ℂ] ℂ :=
  CliffordAlgebra.lift (form 1)
    ⟨(LinearMap.proj (⟨0, Nat.one_pos⟩ : Fin (1 : ZMod 2).val)).smulRight a, fun v => by
      obtain ⟨c, rfl⟩ := exists_smul_gen 1 v
      rw [QuadraticMap.map_smul, form_one_gen]
      simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
        mul_one, Algebra.algebraMap_self, RingHom.id_apply]
      linear_combination (c * c) * ha⟩

/-- The map `evalAt a` sends the generator to `a`. -/
theorem evalAt_ι_gen (a : ℂ) (ha : a * a = -1) : evalAt a ha (ι (form 1) (gen 1)) = a := by
  rw [evalAt, CliffordAlgebra.lift_ι_apply]
  simp

/-- The complex `D(0)` is purely even: its odd part is zero. -/
theorem grading_one_zero : (ComplexDivisionAlgebra 0).grading 1 = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨c, rfl⟩ := exists_smul_ι_of_mem_evenOdd_one (form 0) (exists_smul_gen 0) hx
  have h : gen 0 = 0 := funext fun i => absurd i.isLt (Nat.not_lt_zero _)
  rw [h, map_zero, smul_zero]
  exact Submodule.zero_mem _

/-- The even part of the complex `D(s)` is `ℂ`. -/
theorem exists_algebraMap_of_mem_grading_zero (s : ZMod 2)
    {x : (ComplexDivisionAlgebra s).carrier} (hx : x ∈ (ComplexDivisionAlgebra s).grading 0) :
    ∃ c : ℂ, x = algebraMap ℂ (ComplexDivisionAlgebra s).carrier c :=
  exists_algebraMap_of_mem_evenOdd_zero (form s) (exists_smul_gen s) hx

/-- The generator of the Clifford algebra of `D(1)` squares to `-1`. -/
theorem ι_gen_mul_self :
    (ι (form 1) (gen 1) * ι (form 1) (gen 1) : CliffordAlgebra (form 1)) = -1 := by
  rw [ι_sq_scalar, form_one_gen, map_neg, map_one]

/-- The odd part of the complex `D(1) = Cliff^ℂ_{-1}` is the line spanned by an odd element of
square `-1`. -/
theorem exists_mem_grading_one_sq :
    ∃ e ∈ (ComplexDivisionAlgebra 1).grading 1, e * e = -1 ∧
      ∀ x ∈ (ComplexDivisionAlgebra 1).grading 1, ∃ c : ℂ, x = c • e :=
  ⟨ι (form 1) (gen 1), ι_mem_evenOdd_one _ _, ι_gen_mul_self, fun _ hx =>
    exists_smul_ι_of_mem_evenOdd_one (form 1) (exists_smul_gen 1) hx⟩

/-- The complex `D(s)` is a super division algebra: its nonzero even and odd elements are
invertible. -/
theorem isUnit_of_mem_grading (s i : ZMod 2) {x : (ComplexDivisionAlgebra s).carrier}
    (hx : x ∈ (ComplexDivisionAlgebra s).grading i) (h0 : x ≠ 0) : IsUnit x :=
  isUnit_of_mem_evenOdd (form s) (exists_smul_gen s) (ι_gen_eq_zero_or s) i hx h0

/-- The Clifford algebra of `D(1)` has zero divisors `1 ± i e`. -/
theorem exists_mul_eq_zero_cliffordAlgebra :
    ∃ x y : CliffordAlgebra (form 1), x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI' : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
  refine ⟨1 + Complex.I • ι (form 1) (gen 1), 1 - Complex.I • ι (form 1) (gen 1), fun h => ?_,
    fun h => ?_, ?_⟩
  · have h1 := congrArg (evalAt (-Complex.I) hI') h
    rw [map_add, map_one, map_smul, evalAt_ι_gen, map_zero, smul_eq_mul, mul_neg, hI] at h1
    norm_num at h1
  · have h1 := congrArg (evalAt Complex.I hI) h
    rw [map_sub, map_one, map_smul, evalAt_ι_gen, map_zero, smul_eq_mul, hI] at h1
    norm_num at h1
  · rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_smul_comm,
      ι_gen_mul_self, hI]
    simp

/-- Without its grading the complex `D(1)` is not a division algebra: it has zero divisors. -/
theorem exists_mul_eq_zero :
    ∃ x y : (ComplexDivisionAlgebra 1).carrier, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  exists_mul_eq_zero_cliffordAlgebra

end TenfoldWayComplexSanity
