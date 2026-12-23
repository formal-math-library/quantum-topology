import Canon.Lemmas.QuantumMatrix.OqM
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.DirectSum.Internal

/-!
# The grading of the quantum matrix algebra by degree

The relations of `O_q(M_n)` are homogeneous of degree two in the generators, so the algebra is
graded by the natural numbers with the generators `x i j` in degree one.

## Main definitions and results

* `QuantumGroup.OqM.gens R q n`: the span of the generators.
* `QuantumGroup.OqM.degree R q n m`: the part of degree `m`, the `m`-th power of the span of the
  generators.
* `QuantumGroup.OqM.instGradedAlgebra`: these submodules make `O_q(M_n)` a graded algebra.
* `QuantumGroup.OqM.degree_eq_span_mono`: the part of degree `m` is spanned by the monomials
  `OqM.mono I J` of the words `I`, `J` of length `m`.
* `QuantumGroup.OqM.det_mem_degree`: the quantum determinant has degree `n`.
-/

universe u

open scoped DirectSum

namespace QuantumGroup

namespace OqM

variable (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ)

/-- The span of the generators of `O_q(M_n)`. -/
def gens : Submodule R (OqM R q n) :=
  Submodule.span R (Set.range fun p : Fin n × Fin n => x p.1 p.2)

/-- The part of degree `m` of `O_q(M_n)`: the `m`-th power of the span of the generators. -/
def degree : ℕ → Submodule R (OqM R q n) := fun m => gens R q n ^ m

instance instGradedMonoid : SetLike.GradedMonoid (degree R q n) :=
  Submodule.nat_power_gradedMonoid (gens R q n)

variable {R q n}

theorem x_mem_gens (i j : Fin n) : (x i j : OqM R q n) ∈ gens R q n :=
  Submodule.subset_span ⟨(i, j), rfl⟩

theorem mem_degree_one {a : OqM R q n} (h : a ∈ gens R q n) : a ∈ degree R q n 1 := by
  simpa only [degree, pow_one] using h

theorem x_mem_degree (i j : Fin n) : (x i j : OqM R q n) ∈ degree R q n 1 :=
  mem_degree_one (x_mem_gens i j)

theorem one_mem_degree : (1 : OqM R q n) ∈ degree R q n 0 :=
  SetLike.GradedOne.one_mem

theorem mul_mem_degree {a b : OqM R q n} {k l : ℕ} (ha : a ∈ degree R q n k)
    (hb : b ∈ degree R q n l) : a * b ∈ degree R q n (k + l) :=
  SetLike.GradedMul.mul_mem ha hb

theorem mul_mem_degree_succ {a b : OqM R q n} {m : ℕ} (ha : a ∈ degree R q n 1)
    (hb : b ∈ degree R q n m) : a * b ∈ degree R q n (m + 1) :=
  add_comm 1 m ▸ mul_mem_degree ha hb

/-- The monomial of two words of length `m` has degree `m`. -/
theorem mono_mem_degree : ∀ {m : ℕ} (I J : Fin m → Fin n),
    (mono I J : OqM R q n) ∈ degree R q n m
  | 0, I, J => by
    rw [mono_zero]
    exact one_mem_degree
  | m + 1, I, J => by
    rw [mono_succ]
    exact mul_mem_degree_succ (x_mem_degree _ _) (mono_mem_degree _ _)

/-- The quantum determinant has degree `n`. -/
theorem det_mem_degree : det R q n ∈ degree R q n n := by
  unfold det qdet
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
  exact mono_mem_degree (fun i => σ i) id

/-- The part of degree `m` is spanned by the monomials of the words of length `m`. -/
theorem degree_eq_span_mono (m : ℕ) :
    degree R q n m = Submodule.span R
      (Set.range fun p : (Fin m → Fin n) × (Fin m → Fin n) => (mono p.1 p.2 : OqM R q n)) := by
  apply le_antisymm
  · induction m with
    | zero =>
      intro a ha
      have h1 : a ∈ (1 : Submodule R (OqM R q n)) := by simpa [degree] using ha
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 h1
      rw [Algebra.algebraMap_eq_smul_one]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Fin.elim0, Fin.elim0), ?_⟩)
      simp
    | succ m ih =>
      have h : degree R q n (m + 1) = gens R q n * degree R q n m := by
        simp only [degree, pow_succ']
      rw [h]
      refine (mul_le_mul' le_rfl ih).trans ?_
      rw [gens, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨⟨I, J⟩, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨(Fin.cons p.1 I, Fin.cons p.2 J), ?_⟩
      simp [mono_cons]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact mono_mem_degree p.1 p.2

/-! ### The decomposition into homogeneous parts -/

/-- The generator `x i j` placed in degree one of the direct sum of the parts. -/
def gradedX (i j : Fin n) : ⨁ m, degree R q n m :=
  DirectSum.of (fun m => degree R q n m) 1 ⟨x i j, x_mem_degree i j⟩

theorem of_one_mul_of_one {a b : OqM R q n} (ha : a ∈ degree R q n 1)
    (hb : b ∈ degree R q n 1) :
    (DirectSum.of (fun m => degree R q n m) 1 ⟨a, ha⟩ *
        DirectSum.of (fun m => degree R q n m) 1 ⟨b, hb⟩ : ⨁ m, degree R q n m) =
      DirectSum.lof R ℕ (fun m => degree R q n m) 2 ⟨a * b, mul_mem_degree ha hb⟩ := by
  rw [DirectSum.of_mul_of, DirectSum.lof_eq_of]
  rfl

theorem isQMatrix_gradedX : IsQMatrix q (gradedX : Fin n → Fin n → ⨁ m, degree R q n m) := by
  have hX := isQMatrix_x (R := R) (q := q) (n := n)
  refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
    fun i j k l hij hkl => ?_⟩
  · simp only [gradedX, of_one_mul_of_one, ← map_smul]
    congr 1
    exact Subtype.ext (hX.row i hkl)
  · simp only [gradedX, of_one_mul_of_one, ← map_smul]
    congr 1
    exact Subtype.ext (hX.col hij k)
  · simp only [gradedX, of_one_mul_of_one]
    congr 1
    exact Subtype.ext (hX.anti hij hkl)
  · simp only [gradedX, of_one_mul_of_one, ← map_smul, ← map_add]
    congr 1
    exact Subtype.ext (hX.diag hij hkl)

/-- The decomposition of `O_q(M_n)` into its homogeneous parts, as an algebra homomorphism. -/
def decomposeAux : OqM R q n →ₐ[R] ⨁ m, degree R q n m :=
  lift gradedX isQMatrix_gradedX

theorem decomposeAux_x (i j : Fin n) :
    decomposeAux (x i j : OqM R q n) = gradedX i j :=
  lift_x _ _ i j

theorem decomposeAux_of_mem_gens {a : OqM R q n} (ha : a ∈ gens R q n) :
    decomposeAux a = DirectSum.lof R ℕ (fun m => degree R q n m) 1 ⟨a, mem_degree_one ha⟩ := by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    exact decomposeAux_x p.1 p.2
  | zero =>
    rw [map_zero]
    exact (map_zero _).symm
  | add a b ha hb iha ihb =>
    rw [map_add, iha, ihb, ← map_add]
    rfl
  | smul r a ha iha =>
    rw [map_smul, iha, ← map_smul]
    rfl

instance instGradedAlgebra : GradedAlgebra (degree R q n) :=
  GradedAlgebra.ofAlgHom _ decomposeAux
    (by
      apply hom_ext
      intro i j
      rw [AlgHom.comp_apply, decomposeAux_x, gradedX, DirectSum.coeAlgHom_of]
      rfl)
    fun i y => by
      obtain ⟨y, hy⟩ := y
      dsimp only [Subtype.coe_mk]
      induction hy using Submodule.pow_induction_on_left' with
      | algebraMap r =>
        rw [AlgHom.commutes, DirectSum.algebraMap_apply]
        rfl
      | add a b i ha hb iha ihb =>
        rw [map_add, iha, ihb, ← map_add]
        rfl
      | mem_mul m hm i a ha ih =>
        rw [map_mul, ih, decomposeAux_of_mem_gens hm, DirectSum.lof_eq_of, DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)

end OqM

end QuantumGroup
