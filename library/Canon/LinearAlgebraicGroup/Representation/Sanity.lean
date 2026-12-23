import Canon.LinearAlgebraicGroup.Representation
import Canon.LinearAlgebraicGroup.LieAlgebra.Sanity
import Canon.Lemmas.LinearAlgebraicGroup.Connected
import Canon.Lemmas.LinearAlgebraicGroup.Diagonal
import Canon.Lemmas.LinearAlgebraicGroup.Differential
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for rational representations and their differentials

The standard representation of a group of matrices on column vectors is rational, and its
differential is the action of the matrices of the Lie algebra; for the whole group `GL n ℂ` this
is its only differential, so that neither the zero family nor twice the matrix action is one.
The trivial representation is rational with differential zero.  Two differentials of one
representation agree at every element of the Lie algebra that has a one-parameter group in the
group; so a representation of a group all of whose Lie algebra is of this kind has one
differential at most, as for the proper closed subgroups `SL n ℂ` and the torus of diagonal
matrices, and the differential of the standard representation of `SL n ℂ` is the action of the
matrices of trace zero and nothing else.  The restriction of a rational representation to a
subgroup is rational.  The action of
the invertible complex numbers on `ℂ` through complex conjugation is a representation that is
not rational, since regular functions are complex differentiable.  The exponential character
`!![1, a; 0, 1] ↦ exp a` of the group of these matrices is not rational either, since a regular
function is a polynomial in `a` along this group.

The determinant character is rational with differential the trace, and its inverse is rational
with differential minus the trace.  Tensor products of rational representations of finite
dimension are rational, and their differentials follow the Leibniz rule; so a matrix `A` acts on
the tensor square of the standard representation by `A ⊗ 1 + 1 ⊗ A`.  For a representation on
a space with a finite basis, rationality means that the entries of its matrices in this basis
are regular functions.

For a Zariski closed subgroup every matrix of the Lie algebra has its one-parameter group in the
subgroup, so the condition on a differential is never empty; a rational representation of finite
dimension then has exactly one differential, and it is a homomorphism of complex Lie algebras:
additive, compatible with complex scalars and with the commutator.  The differential of the
adjoint representation `g ↦ (X ↦ g X g⁻¹)` is the adjoint action `A ↦ (X ↦ A X - X A)`, and every
differential is compatible with it.  The group of the real `1 × 1` matrices is not Zariski
closed, and its standard representation has two differentials.  A character of `GL 1 ℂ` that is
not continuous has no differential at all.
-/

namespace LinearAlgebraicGroup

namespace RepresentationSanity

open scoped Matrix.Norms.L2Operator

attribute [local instance] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The standard representation -/

/-- The standard representation of a subgroup `G` of `GL n ℂ` on the space `n → ℂ` of column
vectors: a matrix of `G` acts by multiplication. -/
def stdRep (G : Subgroup (GL n ℂ)) : Representation ℂ G (n → ℂ) where
  toFun g := Matrix.toLin' ((g : GL n ℂ) : Matrix n n ℂ)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]

/-- The matrix entries are regular functions. -/
theorem entry_mem_regularFunctions (i j : n) :
    (fun g : GL n ℂ => (g : Matrix n n ℂ) i j) ∈ regularFunctions n ℂ :=
  Algebra.subset_adjoin (Set.mem_union_left _ ⟨(i, j), rfl⟩)

/-- The standard representation is rational: its matrix coefficients are linear combinations of
the matrix entries. -/
theorem isRational_stdRep (G : Subgroup (GL n ℂ)) : IsRational G (stdRep G) := by
  intro v φ
  refine ⟨∑ i, ∑ j, ((v j * φ (fun k => if i = k then 1 else 0)) •
    (fun g : GL n ℂ => (g : Matrix n n ℂ) i j)), ?_, fun g => ?_⟩
  · exact sum_mem fun i _ => sum_mem fun j _ =>
      Subalgebra.smul_mem _ (entry_mem_regularFunctions i j) _
  · rw [LinearMap.pi_apply_eq_sum_univ φ]
    simp only [stdRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The derivative at `0` of the one-parameter group of a matrix, seen through a linear form
on the matrices. -/
theorem hasDerivAt_exp_smul_apply (A : Matrix n n ℂ) (L : Matrix n n ℂ →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • A))) (L A) 0 := by
  have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
  exact (((LinearMap.toContinuousLinearMap L).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
    (0 : ℝ) hexp

/-- The differential of the standard representation is the action of the matrices of the Lie
algebra on column vectors. -/
theorem isDifferential_stdRep (G : Subgroup (GL n ℂ)) :
    IsDifferential G (stdRep G) fun A => Matrix.toLin' (A : Matrix n n ℂ) := by
  intro A γ hγ v φ
  have h := hasDerivAt_exp_smul_apply (A : Matrix n n ℂ)
    (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ (Matrix.toLin' : Matrix n n ℂ ≃ₗ[ℂ] _).toLinearMap)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [stdRep, hγ t]

/-! ### The trivial representation -/

/-- The trivial representation is rational: its matrix coefficients are constant. -/
theorem isRational_trivialRep (G : Subgroup (GL n ℂ)) (V : Type*) [AddCommGroup V]
    [Module ℂ V] : IsRational G (Representation.trivial ℂ G V) := fun v φ =>
  ⟨algebraMap ℂ (GL n ℂ → ℂ) (φ v), Subalgebra.algebraMap_mem _ _, fun g => by simp⟩

/-- The differential of the trivial representation is zero. -/
theorem isDifferential_trivialRep (G : Subgroup (GL n ℂ)) (V : Type*) [AddCommGroup V]
    [Module ℂ V] : IsDifferential G (Representation.trivial ℂ G V) fun _ => 0 :=
  fun A γ _ v φ => by simpa using hasDerivAt_const (0 : ℝ) (φ v)

/-! ### Uniqueness of the differential -/

/-- Two differentials of one representation agree at every element of the Lie algebra whose
one-parameter group lies in the group. -/
theorem isDifferential_apply_unique {G : Subgroup (GL n ℂ)} {V : Type*} [AddCommGroup V]
    [Module ℂ V] {R : Representation ℂ G V} {r r' : lieAlgebra G → Module.End ℂ V}
    (h : IsDifferential G R r) (h' : IsDifferential G R r') (A : lieAlgebra G) (γ : ℝ → G)
    (hγ : ∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (A : Matrix n n ℂ))) :
    r A = r' A := by
  refine LinearMap.ext fun v => ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero]
  exact (h A γ hγ v φ).unique (h' A γ hγ v φ)

/-- Every matrix has a one-parameter group in `GL n ℂ`. -/
theorem exists_oneParameter_top (A : Matrix n n ℂ) :
    ∃ γ : ℝ → (⊤ : Subgroup (GL n ℂ)),
      ∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • A) :=
  ⟨fun t => ⟨(Matrix.isUnit_exp (t • A)).unit, Subgroup.mem_top _⟩, fun _ => rfl⟩

/-- Every matrix lies in the Lie algebra of `GL n ℂ`. -/
theorem mem_lieAlgebra_top (A : Matrix n n ℂ) : A ∈ lieAlgebra (⊤ : Subgroup (GL n ℂ)) :=
  LieSubalgebra.subset_lieSpan fun t =>
    ⟨(Matrix.isUnit_exp (t • A)).unit, Subgroup.mem_top _, rfl⟩

/-- A representation of the whole group `GL n ℂ` has at most one differential. -/
theorem isDifferential_top_unique (G : Subgroup (GL n ℂ)) (hG : G = ⊤) {V : Type*}
    [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V}
    {r r' : lieAlgebra G → Module.End ℂ V} (h : IsDifferential G R r)
    (h' : IsDifferential G R r') : r = r' := by
  subst hG
  funext A
  obtain ⟨γ, hγ⟩ := exists_oneParameter_top (A : Matrix n n ℂ)
  exact isDifferential_apply_unique h h' A γ hγ

/-- The differential of the standard representation of `GL n ℂ` is the action of matrices on
column vectors, and nothing else. -/
theorem isDifferential_stdRep_top_iff (G : Subgroup (GL n ℂ)) (hG : G = ⊤)
    (r : lieAlgebra G → Module.End ℂ (n → ℂ)) :
    IsDifferential G (stdRep G) r ↔
      r = fun A : lieAlgebra G => Matrix.toLin' (A : Matrix n n ℂ) :=
  ⟨fun h => isDifferential_top_unique G hG h (isDifferential_stdRep G),
    fun h => h ▸ isDifferential_stdRep G⟩

/-- A representation has at most one differential when every matrix of the Lie algebra of the
group has its one-parameter group in the group, as for a Zariski closed subgroup. -/
theorem isDifferential_unique_of_forall_exists_exp {G : Subgroup (GL n ℂ)}
    (hG : ∀ A ∈ lieAlgebra G, ∀ t : ℝ,
      ∃ g ∈ G, ((g : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • A))
    {V : Type*} [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V}
    {r r' : lieAlgebra G → Module.End ℂ V} (h : IsDifferential G R r)
    (h' : IsDifferential G R r') : r = r' := by
  funext A
  choose g hg hexp using hG (A : Matrix n n ℂ) A.2
  exact isDifferential_apply_unique h h' A (fun t => ⟨g t, hg t⟩) hexp

/-- A representation of the special linear group `SL n ℂ`, a proper Zariski closed subgroup of
`GL n ℂ`, has at most one differential: every matrix of trace zero has its one-parameter group
in `SL n ℂ`. -/
theorem isDifferential_specialLinearSubgroup_unique {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : Representation ℂ (specialLinearSubgroup n) V}
    {r r' : lieAlgebra (specialLinearSubgroup n) → Module.End ℂ V}
    (h : IsDifferential (specialLinearSubgroup n) R r)
    (h' : IsDifferential (specialLinearSubgroup n) R r') : r = r' :=
  isDifferential_unique_of_forall_exists_exp (fun A hA t =>
    exists_mem_specialLinearSubgroup_exp A ((mem_lieAlgebra_specialLinearSubgroup_iff A).mp hA) t)
    h h'

/-- A representation of the torus of diagonal matrices has at most one differential: every
diagonal matrix has its one-parameter group in the torus. -/
theorem isDifferential_diagonalSubgroup_unique {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : Representation ℂ (diagonalSubgroup n) V}
    {r r' : lieAlgebra (diagonalSubgroup n) → Module.End ℂ V}
    (h : IsDifferential (diagonalSubgroup n) R r)
    (h' : IsDifferential (diagonalSubgroup n) R r') : r = r' :=
  isDifferential_unique_of_forall_exists_exp (fun A hA t =>
    exists_mem_diagonalSubgroup_exp A ((mem_lieAlgebra_diagonalSubgroup_iff A).mp hA) t) h h'

/-- The differential of the standard representation of `SL n ℂ` is the action of the matrices of
trace zero on column vectors, and nothing else. -/
theorem isDifferential_stdRep_specialLinearSubgroup_iff
    (r : lieAlgebra (specialLinearSubgroup n) → Module.End ℂ (n → ℂ)) :
    IsDifferential (specialLinearSubgroup n) (stdRep (specialLinearSubgroup n)) r ↔
      r = fun A : lieAlgebra (specialLinearSubgroup n) => Matrix.toLin' (A : Matrix n n ℂ) :=
  ⟨fun h => isDifferential_specialLinearSubgroup_unique h (isDifferential_stdRep _),
    fun h => h ▸ isDifferential_stdRep _⟩

/-- The zero family is not the differential of the standard representation of `GL n ℂ`. -/
theorem not_isDifferential_stdRep_zero [Nonempty n] (G : Subgroup (GL n ℂ)) (hG : G = ⊤) :
    ¬ IsDifferential G (stdRep G) fun _ => 0 := by
  intro h
  have h1 := (isDifferential_stdRep_top_iff G hG _).1 h
  subst hG
  have h2 := congrFun h1 ⟨1, mem_lieAlgebra_top 1⟩
  have h3 := congrArg (fun f : Module.End ℂ (n → ℂ) => f (fun _ => 1) (Classical.arbitrary n)) h2
  simp at h3

/-- Twice the action of matrices is not the differential of the standard representation of
`GL n ℂ`. -/
theorem not_isDifferential_stdRep_two_smul [Nonempty n] (G : Subgroup (GL n ℂ)) (hG : G = ⊤) :
    ¬ IsDifferential G (stdRep G) fun A => (2 : ℂ) • Matrix.toLin' (A : Matrix n n ℂ) := by
  intro h
  have h1 := (isDifferential_stdRep_top_iff G hG _).1 h
  subst hG
  have h2 := congrFun h1 ⟨1, mem_lieAlgebra_top 1⟩
  have h3 := congrArg (fun f : Module.End ℂ (n → ℂ) => f (fun _ => 1) (Classical.arbitrary n)) h2
  simp at h3

/-! ### Restriction to a subgroup -/

/-- The restriction of a rational representation to a subgroup is rational. -/
theorem isRational_comp_inclusion {G G' : Subgroup (GL n ℂ)} (h : G' ≤ G) {V : Type*}
    [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V} (hR : IsRational G R) :
    IsRational G' (R.comp (Subgroup.inclusion h)) := fun v φ => by
  obtain ⟨f, hf, hfg⟩ := hR v φ
  exact ⟨f, hf, fun g => hfg (Subgroup.inclusion h g)⟩

/-! ### A representation that is not rational -/

/-- Complex conjugation is not complex differentiable at `1`. -/
theorem not_differentiableAt_conj : ¬ DifferentiableAt ℂ (starRingEnd ℂ : ℂ → ℂ) 1 := by
  intro h
  have h1 := (h.hasFDerivAt.restrictScalars ℝ).unique
    (Complex.conjCLE.hasFDerivAt (x := (1 : ℂ)))
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h1
  have e2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h1
  have e3 : fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 1 Complex.I =
      Complex.I * fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 1 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I] at e1 e2
  rw [e3, e1, mul_one] at e2
  have := congrArg Complex.im e2
  norm_num at this

/-- The representation of `GL (Fin 1) ℂ` on `ℂ` in which a matrix acts by multiplication with
the complex conjugate of its entry. -/
def conjRep : Representation ℂ (⊤ : Subgroup (GL (Fin 1) ℂ)) ℂ where
  toFun g := starRingEnd ℂ (((g : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by
    ext
    simp [Matrix.mul_apply, mul_comm]

/-- A regular function on `GL (Fin 1) ℂ` is complex differentiable at `1`, as a function of the
entry of the matrix. -/
theorem exists_differentiableAt_of_mem_regularFunctions {f : GL (Fin 1) ℂ → ℂ}
    (hf : f ∈ regularFunctions (Fin 1) ℂ) :
    ∃ F : ℂ → ℂ, DifferentiableAt ℂ F 1 ∧
      ∀ u : ℂˣ, f (Units.map (Matrix.scalar (Fin 1)).toMonoidHom u) = F u := by
  refine Algebra.adjoin_induction (p := fun f _ => ∃ F : ℂ → ℂ, DifferentiableAt ℂ F 1 ∧
      ∀ u : ℂˣ, f (Units.map (Matrix.scalar (Fin 1)).toMonoidHom u) = F u) ?_ ?_ ?_ ?_ hf
  · rintro x (⟨⟨i, j⟩, rfl⟩ | rfl)
    · exact ⟨id, differentiableAt_id, fun u => by
        simp [Matrix.scalar_apply, Subsingleton.elim i j]⟩
    · exact ⟨fun z => z⁻¹, differentiableAt_inv one_ne_zero, fun u => by simp⟩
  · intro r
    exact ⟨fun _ => r, differentiableAt_const _, fun u => rfl⟩
  · rintro x y _ _ ⟨F, hF, hFu⟩ ⟨F', hF', hFu'⟩
    exact ⟨F + F', hF.add hF', fun u => by rw [Pi.add_apply, Pi.add_apply, hFu, hFu']⟩
  · rintro x y _ _ ⟨F, hF, hFu⟩ ⟨F', hF', hFu'⟩
    exact ⟨F * F', hF.mul hF', fun u => by rw [Pi.mul_apply, Pi.mul_apply, hFu, hFu']⟩

/-- The action of `GL (Fin 1) ℂ` on `ℂ` through the complex conjugate of the entry is a
representation that is not rational: complex conjugation is not a regular function. -/
theorem not_isRational_conjRep : ¬ IsRational (⊤ : Subgroup (GL (Fin 1) ℂ)) conjRep := by
  intro h
  obtain ⟨f, hf, hfg⟩ := h 1 LinearMap.id
  obtain ⟨F, hF, hFu⟩ := exists_differentiableAt_of_mem_regularFunctions hf
  have hconj : ∀ u : ℂˣ, F u = starRingEnd ℂ (u : ℂ) := fun u => by
    rw [← hFu u, ← hfg ⟨Units.map (Matrix.scalar (Fin 1)).toMonoidHom u, Subgroup.mem_top _⟩]
    simp [conjRep]
  refine not_differentiableAt_conj (hF.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz
  exact (hconj (Units.mk0 z hz)).symm

/-! ### The exponential character of a unipotent group -/

open Matrix.GeneralLinearGroup in
/-- The group of the matrices `!![1, a; 0, 1]` for complex numbers `a`: a copy of the additive
group of the complex numbers among the invertible matrices of size two. -/
def unitriangular : Subgroup (GL (Fin 2) ℂ) :=
  (upperRightHom (R := ℂ)).toMonoidHom.range

theorem unitriangular_apply (g : unitriangular) :
    ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 ∧
      ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 ∧
      ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  obtain ⟨a, ha⟩ := g.2
  rw [← ha]
  simp [Matrix.GeneralLinearGroup.upperRightHom]

/-- The exponential character `!![1, a; 0, 1] ↦ exp a` of the group of the matrices
`!![1, a; 0, 1]`, as a representation on `ℂ`. -/
noncomputable def expRep : Representation ℂ unitriangular ℂ where
  toFun g := Complex.exp (((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by
    obtain ⟨-, h11, -⟩ := unitriangular_apply h
    obtain ⟨g00, -, -⟩ := unitriangular_apply g
    ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, g00, h11, add_comm, Complex.exp_add, mul_comm]

/-- A regular function on the invertible matrices of size two is a polynomial in `a` along the
matrices `!![1, a; 0, 1]`. -/
theorem exists_polynomial_of_mem_regularFunctions {f : GL (Fin 2) ℂ → ℂ}
    (hf : f ∈ regularFunctions (Fin 2) ℂ) :
    ∃ p : Polynomial ℂ, ∀ a : ℂ, f (Matrix.GeneralLinearGroup.upperRightHom a) = p.eval a := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨⟨i, j⟩, rfl⟩ | rfl
    · fin_cases i <;> fin_cases j
      · exact ⟨1, fun a => by simp⟩
      · exact ⟨Polynomial.X, fun a => by simp⟩
      · exact ⟨0, fun a => by simp⟩
      · exact ⟨1, fun a => by simp⟩
    · exact ⟨1, fun a => by simp [Matrix.det_fin_two]⟩
  | algebraMap c => exact ⟨Polynomial.C c, fun a => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, fun a => by rw [Pi.add_apply, hp, hq, Polynomial.eval_add]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p * q, fun a => by rw [Pi.mul_apply, hp, hq, Polynomial.eval_mul]⟩

/-- The exponential character of the group of the matrices `!![1, a; 0, 1]` is not rational:
the exponential function is not a polynomial. -/
theorem not_isRational_expRep : ¬ IsRational unitriangular expRep := by
  intro h
  obtain ⟨f, hf, hfg⟩ := h 1 LinearMap.id
  obtain ⟨p, hp⟩ := exists_polynomial_of_mem_regularFunctions hf
  have hexp : ∀ a : ℂ, p.eval a = Complex.exp a := fun a => by
    rw [← hp a]
    have := hfg ⟨Matrix.GeneralLinearGroup.upperRightHom a, Multiplicative.ofAdd a, rfl⟩
    rw [← this]
    simp [expRep]
  have hunit : p * p.comp (-Polynomial.X) = 1 := Polynomial.funext fun a => by
    rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hexp,
      hexp, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Polynomial.eval_one]
  have hdeg : p.degree = 0 := Polynomial.degree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ hunit)
  rw [Polynomial.eq_C_of_degree_eq_zero hdeg] at hexp
  have h0 := hexp 0
  have h1 := hexp 1
  rw [Polynomial.eval_C] at h0 h1
  have h2 : Complex.exp 1 = 1 := by rw [← h1, h0, Complex.exp_zero]
  have h3 : Real.exp 1 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_exp]
    simpa using h2
  exact one_ne_zero (Real.exp_eq_one_iff 1 |>.mp h3)

/-! ### The determinant character -/

/-- The determinant character of a subgroup `G` of `GL n ℂ`: a matrix acts on `ℂ` by
multiplication with its determinant. -/
def detRep (G : Subgroup (GL n ℂ)) : Representation ℂ G ℂ where
  toFun g := Matrix.det ((g : GL n ℂ) : Matrix n n ℂ) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by
    ext
    simp [mul_comm]

/-- The determinant is a regular function. -/
theorem det_mem_regularFunctions :
    (fun g : GL n ℂ => (g : Matrix n n ℂ).det) ∈ regularFunctions n ℂ := by
  have h : (fun g : GL n ℂ => (g : Matrix n n ℂ).det) =
      ∑ σ : Equiv.Perm n, algebraMap ℂ (GL n ℂ → ℂ) ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i, fun g : GL n ℂ => (g : Matrix n n ℂ) (σ i) i := by
    funext g
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [h]
  exact sum_mem fun σ _ => mul_mem (Subalgebra.algebraMap_mem _ _)
    (prod_mem fun i _ => entry_mem_regularFunctions (σ i) i)

/-- The determinant character is rational: the determinant is a polynomial in the entries. -/
theorem isRational_detRep (G : Subgroup (GL n ℂ)) : IsRational G (detRep G) := by
  intro v φ
  refine ⟨φ v • fun g : GL n ℂ => (g : Matrix n n ℂ).det,
    Subalgebra.smul_mem _ det_mem_regularFunctions _, fun g => ?_⟩
  have h : detRep G g v = Matrix.det ((g : GL n ℂ) : Matrix n n ℂ) • v := rfl
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- In the derivative of the determinant at the identity matrix only the identity permutation
contributes, and it gives the trace. -/
theorem sum_perm_erase_ite (B : Matrix n n ℂ) :
    ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, if σ j = j then (1 : ℂ) else 0) • B (σ i) i =
      Matrix.trace B := by
  rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
  · simp [Matrix.trace]
  · intro σ _ hσ
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
      by_contra h
      exact hσ (Equiv.ext fun x => not_not.1 (not_exists.1 h x))
    have hj : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_cases hki : k = i
      · subst hki
        exact ⟨σ k, hk, fun h => hk (σ.injective h)⟩
      · exact ⟨k, hki, hk⟩
    obtain ⟨j, hji, hj⟩ := hj
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) (if_neg hj),
      zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The determinant of the one-parameter group of a matrix has derivative the trace of the
matrix at `0`. -/
theorem hasDerivAt_det_exp_smul (A : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A)).det) (Matrix.trace A) 0 := by
  have hentry : ∀ i j : n, HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A)) i j) (A i j) 0 :=
    fun i j => hasDerivAt_exp_smul_apply A (Matrix.entryLinearMap ℂ ℂ i j)
  have hprod : ∀ σ : Equiv.Perm n,
      HasDerivAt (fun t : ℝ => ∏ i, (NormedSpace.exp (t • A)) (σ i) i)
        (∑ i, (∏ j ∈ Finset.univ.erase i, if σ j = j then (1 : ℂ) else 0) • A (σ i) i) 0 := by
    intro σ
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i (t : ℝ) => (NormedSpace.exp (t • A)) (σ i) i) (f' := fun i => A (σ i) i)
      (x := (0 : ℝ)) fun i _ => hentry (σ i) i
    simpa [Matrix.one_apply] using h
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (σ : Equiv.Perm n) _ =>
    (hprod σ).const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
  rw [sum_perm_erase_ite] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [Matrix.det_apply']

/-- The differential of the determinant character is the trace. -/
theorem isDifferential_detRep (G : Subgroup (GL n ℂ)) :
    IsDifferential G (detRep G) fun A => Matrix.trace (A : Matrix n n ℂ) • LinearMap.id := by
  intro A γ hγ v φ
  have hval : φ ((Matrix.trace (A : Matrix n n ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) v) =
      Matrix.trace (A : Matrix n n ℂ) * φ v := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul]
  have hfun : (fun t : ℝ => φ (detRep G (γ t) v)) =
      fun t : ℝ => (NormedSpace.exp (t • (A : Matrix n n ℂ))).det * φ v := by
    funext t
    have h1 : detRep G (γ t) v = Matrix.det (((γ t : G) : GL n ℂ) : Matrix n n ℂ) • v := rfl
    rw [h1, map_smul, smul_eq_mul, hγ t]
  change HasDerivAt (fun t : ℝ => φ (detRep G (γ t) v))
    (φ ((Matrix.trace (A : Matrix n n ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) v)) 0
  rw [hval, hfun]
  exact (hasDerivAt_det_exp_smul (A : Matrix n n ℂ)).mul_const (φ v)

/-- Twice the trace is not the differential of the determinant character of `GL n ℂ`. -/
theorem not_isDifferential_detRep_two_smul [Nonempty n] (G : Subgroup (GL n ℂ)) (hG : G = ⊤) :
    ¬ IsDifferential G (detRep G)
      fun A => ((2 : ℂ) * Matrix.trace (A : Matrix n n ℂ)) • LinearMap.id := by
  intro h
  have h1 := isDifferential_top_unique G hG h (isDifferential_detRep G)
  subst hG
  have h2 := congrFun h1 ⟨1, mem_lieAlgebra_top 1⟩
  have h3 := congrArg (fun f : Module.End ℂ ℂ => f 1) h2
  simp [Matrix.trace_one] at h3

/-- The inverse of the determinant character of a subgroup `G` of `GL n ℂ`: a matrix acts on
`ℂ` by multiplication with the inverse of its determinant. -/
noncomputable def detInvRep (G : Subgroup (GL n ℂ)) : Representation ℂ G ℂ where
  toFun g := (Matrix.det ((g : GL n ℂ) : Matrix n n ℂ))⁻¹ • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by
    ext
    simp [mul_comm]

/-- The inverse of the determinant is a regular function. -/
theorem det_inv_mem_regularFunctions :
    (fun g : GL n ℂ => ((g : Matrix n n ℂ).det)⁻¹) ∈ regularFunctions n ℂ := by
  unfold regularFunctions
  exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _))

/-- The inverse of the determinant character is rational: the inverse of the determinant is a
regular function. -/
theorem isRational_detInvRep (G : Subgroup (GL n ℂ)) : IsRational G (detInvRep G) := by
  intro v φ
  refine ⟨φ v • fun g : GL n ℂ => ((g : Matrix n n ℂ).det)⁻¹,
    Subalgebra.smul_mem _ det_inv_mem_regularFunctions _, fun g => ?_⟩
  have h : detInvRep G g v = (Matrix.det ((g : GL n ℂ) : Matrix n n ℂ))⁻¹ • v := rfl
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The differential of the inverse of the determinant character is minus the trace. -/
theorem isDifferential_detInvRep (G : Subgroup (GL n ℂ)) :
    IsDifferential G (detInvRep G)
      fun A => (-Matrix.trace (A : Matrix n n ℂ)) • LinearMap.id := by
  intro A γ hγ v φ
  have hval : φ (((-Matrix.trace (A : Matrix n n ℂ)) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) v) =
      -Matrix.trace (A : Matrix n n ℂ) * φ v := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul]
  have hfun : (fun t : ℝ => φ (detInvRep G (γ t) v)) =
      fun t : ℝ => ((NormedSpace.exp (t • (A : Matrix n n ℂ))).det)⁻¹ * φ v := by
    funext t
    have h1 : detInvRep G (γ t) v =
        (Matrix.det (((γ t : G) : GL n ℂ) : Matrix n n ℂ))⁻¹ • v := rfl
    rw [h1, map_smul, smul_eq_mul, hγ t]
  change HasDerivAt (fun t : ℝ => φ (detInvRep G (γ t) v))
    (φ (((-Matrix.trace (A : Matrix n n ℂ)) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) v)) 0
  rw [hval, hfun]
  have h := (hasDerivAt_det_exp_smul (A : Matrix n n ℂ)).inv (by simp)
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.det_one, one_pow, div_one] at h
  exact h.mul_const (φ v)

/-! ### Tensor products -/

open scoped TensorProduct in
/-- A linear form on a tensor product, evaluated on a pure tensor, in coordinates. -/
theorem dual_tmul_eq_sum_coord {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Module.Basis ι ℂ V)
    (c : Module.Basis κ ℂ W) (ψ : Module.Dual ℂ (V ⊗[ℂ] W)) (x : V) (y : W) :
    ψ (x ⊗ₜ[ℂ] y) = ∑ i, ∑ j, b.repr x i * c.repr y j * ψ (b i ⊗ₜ[ℂ] c j) := by
  conv_lhs => rw [← b.sum_repr x, ← c.sum_repr y]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
    map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]

open scoped TensorProduct in
/-- The tensor product of two rational representations of finite dimension is rational. -/
theorem isRational_tprod_of_isRational (G : Subgroup (GL n ℂ)) {V W : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W]
    {R : Representation ℂ G V} {S : Representation ℂ G W} (hR : IsRational G R)
    (hS : IsRational G S) : IsRational G (R.tprod S) := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  let c := Module.Free.chooseBasis ℂ W
  intro z ψ
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _, fun g => by simp⟩
  | add z z' hz hz' =>
    obtain ⟨f, hf, hfz⟩ := hz
    obtain ⟨f', hf', hfz'⟩ := hz'
    exact ⟨f + f', add_mem hf hf', fun g => by
      rw [map_add, map_add, hfz g, hfz' g, Pi.add_apply]⟩
  | tmul v w =>
    choose fR hfR hfR' using fun i => hR v (b.coord i)
    choose fS hfS hfS' using fun j => hS w (c.coord j)
    refine ⟨∑ i, ∑ j, ψ (b i ⊗ₜ[ℂ] c j) • (fR i * fS j), ?_, fun g => ?_⟩
    · exact Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ =>
        Subalgebra.smul_mem _ (mul_mem (hfR i) (hfS j)) _
    · rw [Representation.tprod_apply, TensorProduct.map_tmul, dual_tmul_eq_sum_coord b c]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 := hfR' i g
      have h2 := hfS' j g
      simp only [Module.Basis.coord_apply] at h1 h2
      rw [h1, h2]
      ring

open scoped TensorProduct in
/-- The differential of a tensor product of two representations of finite dimension is given by
the Leibniz rule: `A` acts by `r A ⊗ 1 + 1 ⊗ s A`. -/
theorem isDifferential_tprod_leibniz (G : Subgroup (GL n ℂ)) {V W : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W]
    {R : Representation ℂ G V} {S : Representation ℂ G W} {r : lieAlgebra G → Module.End ℂ V}
    {s : lieAlgebra G → Module.End ℂ W} (hR : IsDifferential G R r)
    (hS : IsDifferential G S s) :
    IsDifferential G (R.tprod S)
      (fun A => Module.End.rTensorAlgHom ℂ V W (r A) + Module.End.lTensorAlgHom ℂ W V (s A)) := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  let c := Module.Free.chooseBasis ℂ W
  intro A γ hγ z ψ
  have hγ0 : γ 0 = 1 := by
    apply Subtype.ext
    apply Units.ext
    rw [hγ 0]
    simp
  induction z using TensorProduct.induction_on with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | add z z' hz hz' =>
    have h := hz.add hz'
    simp only [map_add]
    exact h
  | tmul v w =>
    have key : (fun t : ℝ => ψ (R.tprod S (γ t) (v ⊗ₜ[ℂ] w))) = fun t : ℝ =>
        ∑ i, ∑ j, b.coord i (R (γ t) v) * c.coord j (S (γ t) w) * ψ (b i ⊗ₜ[ℂ] c j) := by
      funext t
      rw [Representation.tprod_apply, TensorProduct.map_tmul, dual_tmul_eq_sum_coord b c]
      rfl
    rw [key]
    have hval : ψ ((Module.End.rTensorAlgHom ℂ V W (r A) + Module.End.lTensorAlgHom ℂ W V (s A))
        (v ⊗ₜ[ℂ] w)) = ∑ i, ∑ j, (b.coord i (r A v) * c.coord j (S (γ 0) w) +
          b.coord i (R (γ 0) v) * c.coord j (s A w)) * ψ (b i ⊗ₜ[ℂ] c j) := by
      change ψ ((r A).rTensor W (v ⊗ₜ[ℂ] w) + (s A).lTensor V (v ⊗ₜ[ℂ] w)) = _
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, dual_tmul_eq_sum_coord b c,
        dual_tmul_eq_sum_coord b c, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hγ0, map_one, map_one]
      simp only [Module.End.one_apply, Module.Basis.coord_apply]
      ring
    rw [hval]
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hR A γ hγ v (b.coord i)).mul (hS A γ hγ w (c.coord j))).mul_const _

open scoped TensorProduct in
/-- The tensor square of the standard representation is rational, and its differential lets a
matrix `A` of the Lie algebra act by `A ⊗ 1 + 1 ⊗ A`. -/
theorem isDifferential_stdRep_tprod_stdRep (G : Subgroup (GL n ℂ)) :
    IsRational G ((stdRep G).tprod (stdRep G)) ∧
      IsDifferential G ((stdRep G).tprod (stdRep G)) fun A =>
        Module.End.rTensorAlgHom ℂ (n → ℂ) (n → ℂ) (Matrix.toLin' (A : Matrix n n ℂ)) +
          Module.End.lTensorAlgHom ℂ (n → ℂ) (n → ℂ) (Matrix.toLin' (A : Matrix n n ℂ)) :=
  ⟨isRational_tprod_of_isRational G (isRational_stdRep G) (isRational_stdRep G),
    isDifferential_tprod_leibniz G (isDifferential_stdRep G) (isDifferential_stdRep G)⟩

/-! ### Rationality in a basis -/

/-- For a representation on a space with a finite basis, rationality means that the entries of
the matrices of the representation in this basis are regular functions. -/
theorem isRational_iff_coord {ι : Type*} [Fintype ι] (G : Subgroup (GL n ℂ)) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (b : Module.Basis ι ℂ V) (R : Representation ℂ G V) :
    IsRational G R ↔
      ∀ i j : ι, ∃ f ∈ regularFunctions n ℂ, ∀ g : G, b.coord i (R g (b j)) = f g := by
  constructor
  · intro h i j
    exact h (b j) (b.coord i)
  · intro h v φ
    choose f hf hfg using h
    refine ⟨∑ i, ∑ j, (φ (b i) * b.repr v j) • f i j,
      sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (hf i j) _, fun g => ?_⟩
    have h1 : ∀ w : V, φ w = ∑ i, b.coord i w * φ (b i) := fun w =>
      calc φ w = φ (∑ i, b.repr w i • b i) := by rw [b.sum_repr]
        _ = ∑ i, b.coord i w * φ (b i) := by
          simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    have h2 : ∀ i, b.coord i (R g v) = ∑ j, b.repr v j * b.coord i (R g (b j)) := fun i =>
      calc b.coord i (R g v) = b.coord i (R g (∑ j, b.repr v j • b j)) := by rw [b.sum_repr]
        _ = ∑ j, b.repr v j * b.coord i (R g (b j)) := by
          simp only [map_sum, map_smul, smul_eq_mul]
    rw [h1 (R g v)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hfg, h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Zariski closed subgroups: the differential is a homomorphism of Lie algebras -/

section Closed

open scoped Topology

/-- The subgroup `G` of `GL n ℂ` is closed in the Zariski topology: it is the set of common zeros
in `GL n ℂ` of a set of regular functions. -/
def IsZariskiClosed (G : Subgroup (GL n ℂ)) : Prop :=
  IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))

/-- The whole group `GL n ℂ`, the group `SL n ℂ` and the torus of diagonal matrices are Zariski
closed subgroups. -/
theorem isZariskiClosed_top_specialLinear_diagonal :
    IsZariskiClosed (⊤ : Subgroup (GL n ℂ)) ∧ IsZariskiClosed (specialLinearSubgroup n) ∧
      IsZariskiClosed (diagonalSubgroup n) :=
  ⟨isClosed_zariski_top, isClosed_zariski_setOf_det_eq_one,
    isClosed_zariskiTopology_setOf_isDiag⟩

/-- For a Zariski closed subgroup the condition is never empty: a family `r` is the differential
of `R` exactly when every element `A` of the Lie algebra has a one-parameter group
`γ t = exp (t A)` in the group along which every matrix coefficient of `R` has derivative the
coefficient of `r A` at `0`. -/
theorem isDifferential_iff_of_isClosed_zariski {G : Subgroup (GL n ℂ)}
    (hG : IsZariskiClosed G) {V : Type*} [AddCommGroup V]
    [Module ℂ V] (R : Representation ℂ G V) (r : lieAlgebra G → Module.End ℂ V) :
    IsDifferential G R r ↔ ∀ A : lieAlgebra G, ∃ γ : ℝ → G,
      (∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (A : Matrix n n ℂ))) ∧
        ∀ (v : V) (φ : Module.Dual ℂ V),
          HasDerivAt (fun t : ℝ => φ (R (γ t) v)) (φ (r A v)) 0 := by
  constructor
  · intro h A
    obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski hG A
    exact ⟨γ, hγ, h A γ hγ⟩
  · intro h A γ' hγ' v φ
    obtain ⟨γ, hγ, hd⟩ := h A
    have e : γ' = γ := funext fun t => Subtype.ext (Units.ext ((hγ' t).trans (hγ t).symm))
    rw [e]
    exact hd v φ

/-- A representation of a Zariski closed subgroup of `GL n ℂ` has at most one differential. -/
theorem isDifferential_unique_of_isClosed_zariski {G : Subgroup (GL n ℂ)}
    (hG : IsZariskiClosed G) {V : Type*} [AddCommGroup V]
    [Module ℂ V] {R : Representation ℂ G V} {r r' : lieAlgebra G → Module.End ℂ V}
    (h : IsDifferential G R r) (h' : IsDifferential G R r') : r = r' :=
  h.eq_of_isClosed_zariski hG h'

/-- A rational representation of any subgroup of `GL n ℂ` on a space of finite dimension has a
differential, the restriction of a complex linear map from all matrices to the endomorphisms. -/
theorem exists_linearMap_isDifferential_of_isRational {G : Subgroup (GL n ℂ)} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {R : Representation ℂ G V}
    (hR : IsRational G R) :
    ∃ ρ : Matrix n n ℂ →ₗ[ℂ] Module.End ℂ V, IsDifferential G R fun A => ρ (A : Matrix n n ℂ) :=
  hR.exists_linearMap_isDifferential

/-- A rational representation of a Zariski closed subgroup of `GL n ℂ` on a space of finite
dimension has exactly one differential. -/
theorem existsUnique_isDifferential_of_isRational {G : Subgroup (GL n ℂ)}
    (hG : IsZariskiClosed G) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] {R : Representation ℂ G V} (hR : IsRational G R) :
    ∃! r : lieAlgebra G → Module.End ℂ V, IsDifferential G R r := by
  obtain ⟨ρ, hρ⟩ := hR.exists_linearMap_isDifferential
  exact ⟨_, hρ, fun r hr => hr.eq_of_isClosed_zariski hG hρ⟩

/-- The differential of a rational representation of a Zariski closed subgroup on a space of
finite dimension is additive. -/
theorem isDifferential_map_add {G : Subgroup (GL n ℂ)}
    (hG : IsZariskiClosed G) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] {R : Representation ℂ G V}
    {r : lieAlgebra G → Module.End ℂ V} (hR : IsRational G R) (h : IsDifferential G R r)
    (A B : lieAlgebra G) : r (A + B) = r A + r B :=
  h.map_add_of_isClosed_zariski hG hR A B

/-- The differential of a rational representation of a Zariski closed subgroup on a space of
finite dimension commutes with multiplication by complex numbers. -/
theorem isDifferential_map_smul {G : Subgroup (GL n ℂ)}
    (hG : IsZariskiClosed G) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] {R : Representation ℂ G V}
    {r : lieAlgebra G → Module.End ℂ V} (hR : IsRational G R) (h : IsDifferential G R r)
    (c : ℂ) (A : lieAlgebra G) : r (c • A) = c • r A :=
  h.map_smul_of_isClosed_zariski hG hR c A

/-- The differential of a rational representation of a Zariski closed subgroup on a space of
finite dimension preserves brackets: the commutator of two matrices of the Lie algebra goes to
the commutator of their images. -/
theorem isDifferential_map_lie {G : Subgroup (GL n ℂ)}
    (hG : IsZariskiClosed G) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] {R : Representation ℂ G V}
    {r : lieAlgebra G → Module.End ℂ V} (hR : IsRational G R) (h : IsDifferential G R r)
    (A B : lieAlgebra G) : r ⁅A, B⁆ = r A * r B - r B * r A :=
  h.map_lie_of_isClosed_zariski hG hR A B

/-- The differential of a rational representation of a Zariski closed subgroup on a space of
finite dimension is a homomorphism of complex Lie algebras into the endomorphisms with the
commutator bracket, and it is the only differential. -/
theorem exists_lieHom_eq_of_isDifferential {G : Subgroup (GL n ℂ)}
    (hG : IsZariskiClosed G) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] {R : Representation ℂ G V}
    {r : lieAlgebra G → Module.End ℂ V} (hR : IsRational G R) (h : IsDifferential G R r) :
    ∃ ρ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V, r = ρ := by
  obtain ⟨ρ, hρ⟩ := hR.exists_lieHom_isDifferential hG
  exact ⟨ρ, h.eq_of_isClosed_zariski hG hρ⟩

/-- For the whole group `GL n ℂ`, for `SL n ℂ` and for the torus of diagonal matrices, a rational
representation of finite dimension has exactly one differential. -/
theorem existsUnique_isDifferential_top_specialLinear_diagonal {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] :
    (∀ R : Representation ℂ (⊤ : Subgroup (GL n ℂ)) V, IsRational ⊤ R →
      ∃! r : lieAlgebra (⊤ : Subgroup (GL n ℂ)) → Module.End ℂ V, IsDifferential ⊤ R r) ∧
    (∀ R : Representation ℂ (specialLinearSubgroup n) V, IsRational (specialLinearSubgroup n) R →
      ∃! r : lieAlgebra (specialLinearSubgroup n) → Module.End ℂ V,
        IsDifferential (specialLinearSubgroup n) R r) ∧
    ∀ R : Representation ℂ (diagonalSubgroup n) V, IsRational (diagonalSubgroup n) R →
      ∃! r : lieAlgebra (diagonalSubgroup n) → Module.End ℂ V,
        IsDifferential (diagonalSubgroup n) R r :=
  ⟨fun _ hR => existsUnique_isDifferential_of_isRational
      isZariskiClosed_top_specialLinear_diagonal.1 hR,
    fun _ hR => existsUnique_isDifferential_of_isRational
      isZariskiClosed_top_specialLinear_diagonal.2.1 hR,
    fun _ hR => existsUnique_isDifferential_of_isRational
      isZariskiClosed_top_specialLinear_diagonal.2.2 hR⟩

end Closed

/-! ### The adjoint representation -/

/-- The adjoint representation of a subgroup `G` of `GL n ℂ` on the space of all matrices: an
element `g` acts by `X ↦ g X g⁻¹`. -/
def adjRep (G : Subgroup (GL n ℂ)) : Representation ℂ G (Matrix n n ℂ) where
  toFun g := LinearMap.mulLeft ℂ ((g : GL n ℂ) : Matrix n n ℂ) ∘ₗ
    LinearMap.mulRight ℂ (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ)
  map_one' := by
    ext X
    simp
  map_mul' g h := by
    refine LinearMap.ext fun X => ?_
    simp [mul_assoc]

/-- The differential of the adjoint representation is the adjoint action of the Lie algebra: a
matrix `A` acts by the commutator `X ↦ A X - X A`. -/
theorem isDifferential_adjRep (G : Subgroup (GL n ℂ)) :
    IsDifferential G (adjRep G) fun A =>
      LinearMap.mulLeft ℂ (A : Matrix n n ℂ) - LinearMap.mulRight ℂ (A : Matrix n n ℂ) := by
  intro A γ hγ X φ
  have h := ((LinearMap.toContinuousLinearMap φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (hasDerivAt_exp_mul_mul_exp_neg (A : Matrix n n ℂ) X)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change φ (((γ t : GL n ℂ) : Matrix n n ℂ) * (X * (((γ t : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ))) =
    φ (NormedSpace.exp (t • (A : Matrix n n ℂ)) * X * NormedSpace.exp (t • (-(A : Matrix n n ℂ))))
  rw [(oneParameter_inv (A : Matrix n n ℂ) γ hγ t).2, hγ t, mul_assoc]

/-- A differential is compatible with the adjoint representation: for `g` in `G` and a matrix `B`
of the Lie algebra with one-parameter group in `G`, the value at `g B g⁻¹` is
`R g ∘ r B ∘ R g⁻¹`. -/
theorem isDifferential_apply_adjRep {G : Subgroup (GL n ℂ)} {V : Type*} [AddCommGroup V]
    [Module ℂ V] {R : Representation ℂ G V} {r : lieAlgebra G → Module.End ℂ V}
    (h : IsDifferential G R r) (g : G) (B C : lieAlgebra G)
    (hC : (C : Matrix n n ℂ) = adjRep G g (B : Matrix n n ℂ)) (γ : ℝ → G)
    (hγ : ∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (B : Matrix n n ℂ))) :
    r C = R g * r B * R g⁻¹ :=
  h.apply_conj g B C (hC.trans (mul_assoc _ _ _).symm) γ hγ

/-! ### A subgroup that is not Zariski closed -/

/-- The group of the invertible `1 × 1` complex matrices whose entry is real. -/
def realSubgroup : Subgroup (GL (Fin 1) ℂ) where
  carrier := {g | ((g : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0}
  mul_mem' := fun {a b} ha hb => by
    have ha' : ((a : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 := ha
    have hb' : ((b : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 := hb
    change (((a * b : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, Complex.mul_im, ha', hb']
    ring
  one_mem' := by
    change ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0
    simp
  inv_mem' := fun {a} ha => by
    have ha' : ((a : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 := ha
    have h1 : ((a⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 *
        (a : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := by
      have h : ((a⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) *
          (a : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h' := congrFun (congrFun h 0) 0
      rwa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h'
    change (((a⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0
    rw [eq_inv_of_mul_eq_one_left h1, Complex.inv_im, ha']
    simp

/-- A matrix whose one-parameter group lies in the group of real matrices has real entry. -/
theorem im_eq_zero_of_oneParameter_realSubgroup (X : Matrix (Fin 1) (Fin 1) ℂ)
    (h : ∀ t : ℝ, ∃ g ∈ realSubgroup,
      (g : Matrix (Fin 1) (Fin 1) ℂ) = NormedSpace.exp (t • X)) : (X 0 0).im = 0 := by
  let L : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℝ] ℂ :=
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ (Complex.imCLM : ℂ →ₗ[ℝ] ℝ) ∘ₗ
      (Matrix.entryLinearMap ℝ ℂ 0 0 : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℝ] ℂ)
  have h0 : L X = 0 := by
    refine linearMap_apply_eq_zero_of_exp_const L X 0 fun t => ?_
    obtain ⟨g, hg, hgt⟩ := h t
    have hg' : ((g : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 := hg
    change (((NormedSpace.exp (t • X) : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im : ℂ) = 0
    rw [← hgt, hg', Complex.ofReal_zero]
  exact Complex.ofReal_eq_zero.mp h0

/-- The matrix `i` lies in the Lie algebra of the group of real matrices, the complex span of the
matrix `1`. -/
theorem I_smul_one_mem_lieAlgebra_realSubgroup :
    Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ lieAlgebra realSubgroup := by
  refine (lieAlgebra realSubgroup).smul_mem Complex.I (mem_lieAlgebra_of_forall_exp_mem _ _ ?_)
  intro t
  refine ⟨(Matrix.isUnit_exp (t • (1 : Matrix (Fin 1) (Fin 1) ℂ))).unit, ?_, rfl⟩
  change ((NormedSpace.exp (t • (1 : Matrix (Fin 1) (Fin 1) ℂ)) :
    Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0
  rw [exp_apply_fin_one]
  simp [Complex.exp_ofReal_im]

/-- Outside the Zariski closed subgroups a differential need not be unique: the group of the
real `1 × 1` matrices has Lie algebra all complex `1 × 1` matrices, only the real ones have a
one-parameter group in it, and besides the action of matrices, the action of the real part of
the entry is a differential of the standard representation. -/
theorem exists_isDifferential_ne_realSubgroup :
    ∃ r r' : lieAlgebra realSubgroup → Module.End ℂ (Fin 1 → ℂ),
      IsDifferential realSubgroup (stdRep realSubgroup) r ∧
        IsDifferential realSubgroup (stdRep realSubgroup) r' ∧ r ≠ r' := by
  refine ⟨fun A => Matrix.toLin' (A : Matrix (Fin 1) (Fin 1) ℂ),
    fun A => Matrix.toLin' ((((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re : ℂ) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ)), isDifferential_stdRep _, ?_, ?_⟩
  · intro A γ hγ v φ
    have him := im_eq_zero_of_oneParameter_realSubgroup (A : Matrix (Fin 1) (Fin 1) ℂ)
      fun t => ⟨γ t, (γ t).2, hγ t⟩
    have e : (((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        (A : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      fin_cases i
      fin_cases j
      apply Complex.ext <;> simp [him]
    change HasDerivAt (fun t : ℝ => φ (stdRep realSubgroup (γ t) v))
      (φ (Matrix.toLin' ((((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re : ℂ) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) v)) 0
    rw [e]
    exact isDifferential_stdRep _ A γ hγ v φ
  · intro h
    have h1 := congrFun h ⟨_, I_smul_one_mem_lieAlgebra_realSubgroup⟩
    have h2 := congrArg (fun f : Module.End ℂ (Fin 1 → ℂ) => f (fun _ => 1) 0) h1
    simp at h2

/-- The group of the real `1 × 1` matrices is not Zariski closed in `GL 1 ℂ`: its standard
representation has two differentials. -/
theorem not_isZariskiClosed_realSubgroup : ¬ IsZariskiClosed realSubgroup := by
  intro hcl
  obtain ⟨r, r', h, h', hne⟩ := exists_isDifferential_ne_realSubgroup
  exact hne (isDifferential_unique_of_isClosed_zariski hcl h h')

/-! ### A representation without differential -/

/-- A representation which is not differentiable along the one-parameter groups has no
differential: the character `g ↦ exp (f (log ‖g‖))` of `GL 1 ℂ`, for a linear form `f` over `ℚ`
on `ℝ` with rational values and `f 1 = 1`. -/
theorem exists_forall_not_isDifferential :
    ∃ R : Representation ℂ (⊤ : Subgroup (GL (Fin 1) ℂ)) ℂ,
      ∀ r : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) → Module.End ℂ ℂ,
        ¬ IsDifferential ⊤ R r := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  let F : ℝ →+ ℝ := (algebraMap ℚ ℝ : ℚ →+ ℝ).comp f.toAddMonoidHom
  have hF1 : F 1 = 1 := by
    have h1 : f 1 = 1 := by simpa using LinearMap.congr_fun hf 1
    simp [F, h1]
  have hne : ∀ g : (⊤ : Subgroup (GL (Fin 1) ℂ)),
      ((g : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ≠ 0 := fun g hg =>
    Matrix.GeneralLinearGroup.det_ne_zero (g : GL (Fin 1) ℂ) (by rw [Matrix.det_fin_one]; exact hg)
  let χ : (⊤ : Subgroup (GL (Fin 1) ℂ)) → ℂ := fun g =>
    Complex.exp (F (Real.log ‖((g : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖) : ℂ)
  let R : Representation ℂ (⊤ : Subgroup (GL (Fin 1) ℂ)) ℂ :=
    { toFun := fun g => χ g • LinearMap.id
      map_one' := by simp [χ, Module.End.one_eq_id]
      map_mul' := fun g h => by
        ext
        simp [χ, Matrix.mul_apply, Real.log_mul (norm_ne_zero_iff.2 (hne g))
          (norm_ne_zero_iff.2 (hne h)), Complex.exp_add, mul_comm] }
  refine ⟨R, fun r hr => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_oneParameter_top (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hχ : ∀ t : ℝ, R (γ t) 1 = Complex.exp (F t : ℂ) := by
    intro t
    have hnorm : ‖((γ t : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = Real.exp t := by
      rw [hγ t, exp_apply_fin_one]
      simp [Complex.norm_exp]
    simp [R, χ, hnorm]
  have hd := hr ⟨1, mem_lieAlgebra_top 1⟩ γ hγ 1 LinearMap.id
  have hc : ContinuousAt F 0 := by
    have h0 := Real.continuousAt_log (x := ‖Complex.exp (F 0 : ℂ)‖) (by simp)
    have h1 : ContinuousAt (fun t : ℝ => Real.log ‖Complex.exp (F t : ℂ)‖) 0 := by
      refine ContinuousAt.comp (g := Real.log) h0 ?_
      simpa only [LinearMap.id_apply, hχ] using hd.continuousAt.norm
    simpa [Complex.norm_exp] using h1
  have hFc : Continuous F := continuous_of_continuousAt_zero F hc
  obtain ⟨s, hs, hs0, hs1⟩ := exists_irrational_btwn (zero_lt_one (α := ℝ))
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hFc.continuousOn
    (show s ∈ Set.Icc (F 0) (F 1) by rw [map_zero, hF1]; exact ⟨hs0.le, hs1.le⟩)
  exact hs ⟨f t, ht⟩

end RepresentationSanity

end LinearAlgebraicGroup
