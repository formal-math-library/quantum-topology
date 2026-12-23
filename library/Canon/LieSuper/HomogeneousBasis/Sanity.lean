/-
Tests for homogeneous bases of Lie superalgebras.
-/
import Canon.LieSuper.HomogeneousBasis
import Canon.LieSuper.Basic.Sanity
import Canon.Lemmas.LieSuper.SmallBases
import Canon.Lemmas.LieSuper.BasisChange
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tests for homogeneous bases of Lie superalgebras

* Examples: the standard bases of the rotation algebra (all vectors even), of the odd plane (all
  odd) and of the super line (one even, one odd); the matrix units of `gl(1|1)`, two even and two
  odd; the standard basis of `osp(1|2)`, three even vectors and two odd ones.
* Every vector of a homogeneous basis is even or odd. Over a ring with `0 ≠ 1` the degree of a
  vector is the degree of the part in which it lies, so the degrees are determined by the basis.
* The coordinates of a vector of degree `d` vanish at the basis vectors of the other degree, and
  this characterises the part of degree `d`: it is spanned by the basis vectors of degree `d`.
* In a Lie algebra all degrees are `0`; in the odd plane all degrees are `1`.
* The vectors of degree `d` of a homogeneous basis form a basis of the part of degree `d`, so
  their number is the rank of this part, the same for all homogeneous bases: `2` and `2` for
  `gl(1|1)`, `3` and `2` for `osp(1|2)`.
* A vector that is neither even nor odd, such as `(1, 1)` in the super line, belongs to no
  homogeneous basis.
* A Lie superalgebra of finite dimension over a field has a finite homogeneous basis.
-/

namespace LieSuperalgebraB.HomogeneousBasisSanity

open LieSuperalgebraB.Witness LieSuperalgebraB.Sanity Matrix

section Examples

/-- Example. The matrix units of `gl(1|1)`: the diagonal ones are even and the two others are
odd. -/
noncomputable def gl11Basis : gl11.HomogeneousBasis (Fin 2 × Fin 2) where
  basis := stdBasis ℚ (Fin 2) (Fin 2)
  degree x := if x.1 = x.2 then 0 else 1
  mem_part x := by
    obtain ⟨i, j⟩ := x
    rw [stdBasis_eq_single]
    fin_cases i <;> fin_cases j <;> simp [mem_gl11_part_zero, mem_gl11_part_one]

/-- The vectors of the homogeneous basis of `gl(1|1)`. -/
theorem gl11Basis_basis : gl11Basis.basis = stdBasis ℚ (Fin 2) (Fin 2) :=
  rfl

/-- The degrees of the homogeneous basis of `gl(1|1)`. -/
theorem gl11Basis_degree (x : Fin 2 × Fin 2) :
    gl11Basis.degree x = if x.1 = x.2 then 0 else 1 :=
  rfl

/-- Example. The standard basis of `osp(1|2)`: the first three vectors are even and the last two
are odd. -/
noncomputable def osp12Basis : osp12.HomogeneousBasis (Fin 5) where
  basis := Pi.basisFun ℚ (Fin 5)
  degree := ![0, 0, 0, 1, 1]
  mem_part i := by
    fin_cases i <;> simp [mem_osp12_part_zero, mem_osp12_part_one]

/-- The vectors of the homogeneous basis of `osp(1|2)`. -/
theorem osp12Basis_basis : osp12Basis.basis = Pi.basisFun ℚ (Fin 5) :=
  rfl

/-- The degrees of the homogeneous basis of `osp(1|2)`. -/
theorem osp12Basis_degree : osp12Basis.degree = ![0, 0, 0, 1, 1] :=
  rfl

end Examples

section Laws

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L] {ι : Type*}
  {g : LieSuperalgebraB R L}

/-- Property. Every vector of a homogeneous basis is even or odd. -/
theorem basis_mem_part_zero_or_one (b : g.HomogeneousBasis ι) (i : ι) :
    b.basis i ∈ g.part 0 ∨ b.basis i ∈ g.part 1 := by
  have h := b.mem_part i
  rcases zmod_two_cases (b.degree i) with h0 | h1
  · rw [h0] at h
    exact Or.inl h
  · rw [h1] at h
    exact Or.inr h

/-- Property. Over a ring with `0 ≠ 1`, the degree of a vector of a homogeneous basis is the
degree of the part in which the vector lies: a vector of the basis is not zero, and the even and
the odd part meet in zero. -/
theorem degree_eq_of_mem [Nontrivial R] (b : g.HomogeneousBasis ι) {i : ι} {d : ZMod 2}
    (h : b.basis i ∈ g.part d) : b.degree i = d := by
  by_contra hne
  have hdis : Disjoint (g.part (b.degree i)) (g.part d) := by
    rcases zmod_two_cases (b.degree i) with h0 | h1 <;> rcases zmod_two_cases d with rfl | rfl
    · exact absurd h0 hne
    · rw [h0]
      exact g.isCompl.disjoint
    · rw [h1]
      exact g.isCompl.disjoint.symm
    · exact absurd h1 hne
  exact b.basis.ne_zero i (Submodule.disjoint_def.mp hdis _ (b.mem_part i) h)

/-- Property. Over a ring with `0 ≠ 1` the degrees are determined by the basis: two homogeneous
bases with the same vectors have the same degrees. -/
theorem degree_eq_of_basis_eq [Nontrivial R] (b b' : g.HomogeneousBasis ι)
    (h : b.basis = b'.basis) : b.degree = b'.degree := by
  funext i
  refine degree_eq_of_mem b ?_
  rw [h]
  exact b'.mem_part i

/-- Property. The coordinates of a vector of degree `d` in a homogeneous basis vanish at the
basis vectors of the other degree. -/
theorem repr_eq_zero_of_degree_ne [Fintype ι] (b : g.HomogeneousBasis ι) {d : ZMod 2} {x : L}
    (hx : x ∈ g.part d) {i : ι} (hi : b.degree i ≠ d) : b.basis.repr x i = 0 :=
  repr_eq_zero_of_mem_part b.mem_part hx hi

/-- Property. The part of degree `d` is spanned by the vectors of degree `d` of a homogeneous
basis: a vector has degree `d` exactly when its coordinates at the basis vectors of the other
degree vanish. -/
theorem mem_part_iff [Fintype ι] (b : g.HomogeneousBasis ι) (x : L) (d : ZMod 2) :
    x ∈ g.part d ↔ ∀ i, b.degree i ≠ d → b.basis.repr x i = 0 := by
  classical
  refine ⟨fun hx i hi => repr_eq_zero_of_degree_ne b hx hi, fun h => ?_⟩
  rw [← b.basis.sum_repr x]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : b.degree i = d
  · rw [← hi]
    exact Submodule.smul_mem _ _ (b.mem_part i)
  · rw [h i hi, zero_smul]
    exact Submodule.zero_mem _

end Laws

section Values

/-- Value. The homogeneous basis of `gl(1|1)` of the matrix units has two even and two odd
vectors: the superdimension of `gl(1|1)` is `2|2`. -/
theorem card_degree_gl11Basis :
    (Finset.univ.filter fun x => gl11Basis.degree x = 0).card = 2 ∧
      (Finset.univ.filter fun x => gl11Basis.degree x = 1).card = 2 := by
  simp only [gl11Basis_degree]
  decide

/-- Value. The homogeneous basis of `osp(1|2)` has three even and two odd vectors. -/
theorem card_degree_osp12Basis :
    (Finset.univ.filter fun i => osp12Basis.degree i = 0).card = 3 ∧
      (Finset.univ.filter fun i => osp12Basis.degree i = 1).card = 2 := by
  rw [osp12Basis_degree]
  decide

/-- Value. In a homogeneous basis of the rotation algebra, a Lie algebra, every vector has degree
`0`. -/
theorem degree_rotation {ι : Type*} (b : rotation.HomogeneousBasis ι) (i : ι) :
    b.degree i = 0 :=
  degree_eq_of_mem b (mem_evenPart_zero _)

/-- Value. In a homogeneous basis of the odd plane every vector has degree `1`. -/
theorem degree_oddPlane {ι : Type*} (b : oddPlane.HomogeneousBasis ι) (i : ι) :
    b.degree i = 1 :=
  degree_eq_of_mem b (mem_oddPlane_part_one _)

/-- Non-example. The vector `(1, 1)` of the super line is neither even nor odd, so it is not a
vector of any homogeneous basis: the basis `(1, 1), (0, 1)` of `ℚ × ℚ` is not homogeneous. -/
theorem basis_ne_one_one_superLine {ι : Type*} (b : superLine.HomogeneousBasis ι) (i : ι) :
    b.basis i ≠ (1, 1) := by
  intro h
  rcases basis_mem_part_zero_or_one b i with h0 | h1
  · rw [h, mem_superLine_part_zero] at h0
    exact one_ne_zero h0
  · rw [h, mem_superLine_part_one] at h1
    exact one_ne_zero h1

end Values

section Dimension

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L] {ι : Type*}
  {g : LieSuperalgebraB R L}

/-- The vectors of degree `d` of a homogeneous basis form a basis of the part of degree `d`. -/
noncomputable def partBasis [Fintype ι] (b : g.HomogeneousBasis ι) (d : ZMod 2) :
    Module.Basis {i // b.degree i = d} R (g.part d) :=
  Module.Basis.mk (v := fun i : {i // b.degree i = d} =>
      (⟨b.basis i, by have h := b.mem_part i; rwa [i.2] at h⟩ : g.part d))
    (by
      have h := b.basis.linearIndependent.comp (fun i : {i // b.degree i = d} => (i : ι))
        Subtype.val_injective
      exact LinearIndependent.of_comp (g.part d).subtype h)
    (by
      classical
      rintro ⟨x, hx⟩ -
      have hsum : ∑ j : {i // b.degree i = d}, b.basis.repr x j • b.basis j = x := by
        rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter
          (f := fun i => b.basis.repr x i • b.basis i), Finset.sum_filter_of_ne,
          b.basis.sum_repr]
        intro i _ hne
        by_contra hi
        exact hne (by rw [repr_eq_zero_of_degree_ne b hx hi, zero_smul])
      have e : (⟨x, hx⟩ : g.part d) = ∑ j : {i // b.degree i = d}, b.basis.repr x j •
          (⟨b.basis j, by have h := b.mem_part j; rwa [j.2] at h⟩ : g.part d) :=
        Subtype.ext (by simp [hsum])
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- Property. The number of the vectors of degree `d` in a homogeneous basis is the rank of the
part of degree `d`: a homogeneous basis has as many even and odd vectors as the superdimension
says, whatever the basis. -/
theorem finrank_part [Nontrivial R] [Fintype ι] (b : g.HomogeneousBasis ι) (d : ZMod 2) :
    Module.finrank R (g.part d) = Fintype.card {i // b.degree i = d} :=
  Module.finrank_eq_card_basis (partBasis b d)

/-- Property. Two finite homogeneous bases of a Lie superalgebra have the same number of vectors
of each degree. -/
theorem card_degree_eq [Nontrivial R] {ι' : Type*} [Fintype ι] [Fintype ι']
    (b : g.HomogeneousBasis ι) (b' : g.HomogeneousBasis ι') (d : ZMod 2) :
    Fintype.card {i // b.degree i = d} = Fintype.card {i // b'.degree i = d} := by
  rw [← finrank_part b d, ← finrank_part b' d]

/-- Value. The even part of `gl(1|1)` has dimension `2` and so has its odd part. -/
theorem finrank_part_gl11 :
    Module.finrank ℚ (gl11.part 0) = 2 ∧ Module.finrank ℚ (gl11.part 1) = 2 := by
  rw [finrank_part gl11Basis, finrank_part gl11Basis]
  simp only [gl11Basis_degree]
  decide

/-- Value. The even part of `osp(1|2)` has dimension `3` and its odd part has dimension `2`. -/
theorem finrank_part_osp12 :
    Module.finrank ℚ (osp12.part 0) = 3 ∧ Module.finrank ℚ (osp12.part 1) = 2 := by
  rw [finrank_part osp12Basis, finrank_part osp12Basis, osp12Basis_degree]
  decide

end Dimension

section Existence

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]

/-- Property. A Lie superalgebra of finite dimension over a field has a finite homogeneous basis:
a basis of the even part together with a basis of the odd part. -/
theorem exists_homogeneousBasis [FiniteDimensional K L] (g : LieSuperalgebraB K L) :
    ∃ d : ℕ, Nonempty (g.HomogeneousBasis (Fin d)) := by
  classical
  have hint : DirectSum.IsInternal g.part :=
    (DirectSum.isInternal_submodule_iff_isCompl g.part (i := 0) (j := 1) (by decide)
      (Set.ext fun x => ⟨fun _ => zmod_two_cases x, fun _ => Set.mem_univ x⟩)).mpr g.isCompl
  let v : ∀ i : ZMod 2, Module.Basis (Fin (Module.finrank K (g.part i))) K (g.part i) :=
    fun i => Module.finBasis K (g.part i)
  let e := Fintype.equivFin (Σ i : ZMod 2, Fin (Module.finrank K (g.part i)))
  refine ⟨_, ⟨⟨(hint.collectedBasis v).reindex e, fun j => (e.symm j).1, fun j => ?_⟩⟩⟩
  rw [Module.Basis.reindex_apply]
  exact hint.collectedBasis_mem v _

end Existence

end LieSuperalgebraB.HomogeneousBasisSanity
