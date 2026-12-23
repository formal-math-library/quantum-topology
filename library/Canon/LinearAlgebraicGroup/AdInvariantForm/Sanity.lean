/-
Tests of Ad-invariant bilinear forms on the Lie algebra of a complex linear algebraic group.
-/
import Canon.LinearAlgebraicGroup.AdInvariantForm
import Mathlib.RepresentationTheory.Basic
import Canon.LinearAlgebraicGroup.Basic.Sanity
import Canon.LinearAlgebraicGroup.LieAlgebra.Sanity
import Canon.Lemmas.LinearAlgebraicGroup.OneParameter
import Canon.Lemmas.LinearAlgebraicGroup.Differential
import Canon.Algebra.Lie.AdInvariantForm
import Canon.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of `LinearAlgebraicGroup.IsAdInvariant`

* The adjoint representation: the conjugations `x ↦ g x g⁻¹` of the definition make up a
  representation `Ad` of `G` on its Lie algebra, and a form is Ad-invariant exactly when every
  `Ad g` preserves it; each `Ad g` respects the bracket; `Ad g x` is the derivative at `t = 0` of
  the conjugate `g exp (t x) g⁻¹` of the one-parameter group of `x`; an explicit conjugate in
  `GL 2 ℂ`, which tells `g x g⁻¹` from `g⁻¹ x g`.
* The source's kind: `GL n ℂ` is reductive, with Lie algebra all matrices, and a form `B₀` on the
  matrices is Ad-invariant exactly when `B₀ (g x g⁻¹) (g y g⁻¹) = B₀ x y` for all invertible `g`
  and all `x`, `y`.  The trace form `tr (x y)` and the form `tr x · tr y` are Ad-invariant, on the
  Lie algebra of every reductive group.  On the Lie algebra of `GL 2 ℂ` the form `x₀₀ y₀₀` and the
  alternating form `(x y - y x)₀₀` are not; on the matrices of trace zero, the Lie algebra of the
  reductive group `SL 2 ℂ`, the form `x₀₀ y₀₀` is not either.
* The diagonal torus is reductive and acts trivially on its Lie algebra, so that every bilinear
  form on it is Ad-invariant, among them forms that are not symmetric.
* Properties: the Ad-invariant forms are closed under sums and scalar multiples; invariance says
  that `B (Ad g x) y = B x (Ad g⁻¹ y)`.  For an Ad-invariant form `B`, neither
  `B (Ad g x) y = B x y` nor `B (Ad g x) (Ad g⁻¹ y) = B x y` need hold, and a form with
  `B x x = 0` for all `x` need not be Ad-invariant.
* Link with ad-invariance: an Ad-invariant form is ad-invariant for the Lie algebra, that is,
  `B ⁅z, x⁆ y + B x ⁅z, y⁆ = 0`; the converse fails for the reductive group of the diagonal and
  antidiagonal matrices of `GL 2 ℂ`, where the form `x₀₀ y₀₀` is ad-invariant and not
  Ad-invariant.
-/

namespace LinearAlgebraicGroup.AdInvariantSanity

open LinearMap (BilinForm)
open Matrix
open scoped Matrix.Norms.L2Operator

attribute [local instance] LieRing.ofAssociativeRing

section Adjoint

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

/-- The adjoint representation `Ad` of a subgroup `G` of `GL n ℂ` on its Lie algebra: the element
`g` of `G` sends the matrix `x` to the conjugate `g x g⁻¹`.  The conjugations are linear, and
`Ad (g h) = Ad g ∘ Ad h`. -/
def adjoint : Representation ℂ G (lieAlgebra G) where
  toFun g :=
    { toFun := fun x => ⟨((g : GL n ℂ) : Matrix n n ℂ) * (x : Matrix n n ℂ) *
          (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ), conj_mem_lieAlgebra_of_mem G g.2 x.2⟩
      map_add' := fun x y => Subtype.ext
        ((congrArg (· * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ))
          (mul_add ((g : GL n ℂ) : Matrix n n ℂ) (x : Matrix n n ℂ) (y : Matrix n n ℂ))).trans
            (add_mul _ _ _))
      map_smul' := fun c x => Subtype.ext
        ((congrArg (· * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ))
          (Matrix.mul_smul ((g : GL n ℂ) : Matrix n n ℂ) c (x : Matrix n n ℂ))).trans
            (Matrix.smul_mul c _ _)) }
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    simp only [OneMemClass.coe_one, Units.val_one, inv_one, one_mul, mul_one, LinearMap.coe_mk,
      AddHom.coe_mk, Module.End.one_apply])
  map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (by
    simp only [Subgroup.coe_mul, Units.val_mul, _root_.mul_inv_rev, LinearMap.coe_mk,
      AddHom.coe_mk, Module.End.mul_apply, mul_assoc])

/-- A bilinear form on the Lie algebra of a reductive group `G` is Ad-invariant exactly when it is
preserved by the adjoint representation of `G`: `B (Ad g x) (Ad g y) = B x y`. -/
theorem isAdInvariant_iff_adjoint (hG : IsReductive G) (B : BilinForm ℂ (lieAlgebra G)) :
    IsAdInvariant G hG B ↔ ∀ (g : G) (x y : lieAlgebra G),
      B (adjoint G g x) (adjoint G g y) = B x y :=
  ⟨fun h g x y => h g g.2 x y, fun h g hg x y => h ⟨g, hg⟩ x y⟩

/-- The adjoint representation is conjugation: the matrix of `Ad g x` is `g x g⁻¹`. -/
theorem coe_adjoint_apply (g : G) (x : lieAlgebra G) :
    ((adjoint G g x : lieAlgebra G) : Matrix n n ℂ) =
      ((g : GL n ℂ) : Matrix n n ℂ) * (x : Matrix n n ℂ) *
        (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) :=
  rfl

/-- Each `Ad g` respects the bracket of the Lie algebra: `Ad g ⁅x, y⁆ = ⁅Ad g x, Ad g y⁆`. -/
theorem adjoint_lie (g : G) (x y : lieAlgebra G) :
    adjoint G g ⁅x, y⁆ = ⁅adjoint G g x, adjoint G g y⁆ := by
  apply Subtype.ext
  change ((g : GL n ℂ) : Matrix n n ℂ) * ((x : Matrix n n ℂ) * y - y * x) *
      (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) =
    ((g : GL n ℂ) : Matrix n n ℂ) * x * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) *
        (((g : GL n ℂ) : Matrix n n ℂ) * y * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ)) -
      ((g : GL n ℂ) : Matrix n n ℂ) * y * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) *
        (((g : GL n ℂ) : Matrix n n ℂ) * x * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ))
  have key : ∀ u v a b : Matrix n n ℂ, v * u = 1 → u * a * v * (u * b * v) = u * (a * b) * v :=
    fun u v a b h => by
      calc u * a * v * (u * b * v) = u * a * (v * u) * b * v := by simp only [mul_assoc]
        _ = u * (a * b) * v := by rw [h, mul_one, mul_assoc u a b]
  have h := fun a b : Matrix n n ℂ => key ((g : GL n ℂ) : Matrix n n ℂ)
    (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) a b (Units.inv_mul _)
  rw [h, h, mul_sub, sub_mul]

/-- The inverse of `Ad g` is `Ad g⁻¹`. -/
theorem adjoint_inv_apply (g : G) (x : lieAlgebra G) : adjoint G g⁻¹ (adjoint G g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- `Ad g` fixes the matrices of the Lie algebra that commute with `g`. -/
theorem adjoint_apply_of_commute (g : G) (x : lieAlgebra G)
    (h : Commute ((g : GL n ℂ) : Matrix n n ℂ) (x : Matrix n n ℂ)) : adjoint G g x = x := by
  apply Subtype.ext
  rw [coe_adjoint_apply, h.eq, Units.mul_inv_cancel_right]

/-- `Ad g x` is the derivative at `t = 0` of the curve `g exp (t x) g⁻¹`, the conjugate by `g` of
the one-parameter group of `x`: `Ad g` is the differential of the inner automorphism of `g`. -/
theorem hasDerivAt_conj_exp (g : G) (x : lieAlgebra G) :
    HasDerivAt (fun t : ℝ => ((g : GL n ℂ) : Matrix n n ℂ) *
        NormedSpace.exp (t • (x : Matrix n n ℂ)) * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ))
      ((adjoint G g x : lieAlgebra G) : Matrix n n ℂ) 0 := by
  have h : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (x : Matrix n n ℂ)))
      (x : Matrix n n ℂ) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (x : Matrix n n ℂ) (0 : ℝ)
  exact (h.const_mul ((g : GL n ℂ) : Matrix n n ℂ)).mul_const _

end Adjoint

section TraceForms

/-- The trace form `(x, y) ↦ tr (x y)` on the square complex matrices. -/
def traceForm (n : Type*) [Fintype n] : BilinForm ℂ (Matrix n n ℂ) :=
  (LinearMap.mul ℂ (Matrix n n ℂ)).compr₂ (traceLinearMap n ℂ ℂ)

theorem traceForm_apply {n : Type*} [Fintype n] (x y : Matrix n n ℂ) : traceForm n x y = Matrix.trace (x * y) :=
  rfl

/-- The form `(x, y) ↦ tr x · tr y` on the square complex matrices. -/
def traceMulTraceForm (n : Type*) [Fintype n] : BilinForm ℂ (Matrix n n ℂ) :=
  (LinearMap.mul ℂ ℂ).compl₁₂ (traceLinearMap n ℂ ℂ) (traceLinearMap n ℂ ℂ)

theorem traceMulTraceForm_apply {n : Type*} [Fintype n] (x y : Matrix n n ℂ) :
    traceMulTraceForm n x y = Matrix.trace x * Matrix.trace y :=
  rfl

end TraceForms

section Forms

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

/-- The restriction to the Lie algebra of `G` of a bilinear form on the space of all matrices. -/
def restrict (B₀ : BilinForm ℂ (Matrix n n ℂ)) : BilinForm ℂ (lieAlgebra G) :=
  LinearMap.compl₁₂ B₀ (lieAlgebra G).incl.toLinearMap (lieAlgebra G).incl.toLinearMap

theorem restrict_apply (B₀ : BilinForm ℂ (Matrix n n ℂ)) (x y : lieAlgebra G) :
    restrict G B₀ x y = B₀ (x : Matrix n n ℂ) (y : Matrix n n ℂ) :=
  rfl

/-- The restriction to the Lie algebra of a reductive group `G` of a form `B₀` on all matrices is
Ad-invariant exactly when `B₀ (g x g⁻¹) (g y g⁻¹) = B₀ x y` for all `g` in `G` and all matrices
`x`, `y` of the Lie algebra of `G`. -/
theorem isAdInvariant_restrict_iff (hG : IsReductive G) (B₀ : BilinForm ℂ (Matrix n n ℂ)) :
    IsAdInvariant G hG (restrict G B₀) ↔ ∀ g ∈ G, ∀ x ∈ lieAlgebra G, ∀ y ∈ lieAlgebra G,
      B₀ ((g : Matrix n n ℂ) * x * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ))
        ((g : Matrix n n ℂ) * y * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) = B₀ x y :=
  ⟨fun h g hg x hx y hy => h g hg ⟨x, hx⟩ ⟨y, hy⟩, fun h g hg x y => h g hg x x.2 y y.2⟩

/-- The source's notion for the reductive group `GL n ℂ`, whose Lie algebra consists of all
matrices: the restriction of `B₀` is Ad-invariant exactly when
`B₀ (g x g⁻¹) (g y g⁻¹) = B₀ x y` for every invertible matrix `g` and all matrices `x`, `y`. -/
theorem isAdInvariant_top_restrict_iff (B₀ : BilinForm ℂ (Matrix n n ℂ)) :
    IsAdInvariant (⊤ : Subgroup (GL n ℂ)) BasicSanity.isReductive_top (restrict ⊤ B₀) ↔
      ∀ (g : GL n ℂ) (x y : Matrix n n ℂ),
        B₀ ((g : Matrix n n ℂ) * x * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ))
          ((g : Matrix n n ℂ) * y * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) = B₀ x y := by
  rw [isAdInvariant_restrict_iff]
  exact ⟨fun h g x y => h g (Subgroup.mem_top g) x (mem_lieAlgebra_of_eq_top rfl x) y
    (mem_lieAlgebra_of_eq_top rfl y), fun h g _ x _ y _ => h g x y⟩

/-- Every bilinear form on the Lie algebra of `GL n ℂ` is the restriction of a form on all
matrices, so that the preceding test covers all of them. -/
theorem exists_restrict_top_eq (B : BilinForm ℂ (lieAlgebra (⊤ : Subgroup (GL n ℂ)))) :
    ∃ B₀ : BilinForm ℂ (Matrix n n ℂ), restrict ⊤ B₀ = B := by
  let e : Matrix n n ℂ →ₗ[ℂ] lieAlgebra (⊤ : Subgroup (GL n ℂ)) :=
    { toFun := fun x => ⟨x, mem_lieAlgebra_of_eq_top rfl x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨LinearMap.compl₁₂ B e e, rfl⟩

/-- The trace form `tr (x y)` is Ad-invariant on the Lie algebra of every reductive subgroup of
`GL n ℂ`. -/
theorem isAdInvariant_restrict_traceForm (hG : IsReductive G) :
    IsAdInvariant G hG (restrict G (traceForm n)) := by
  rw [isAdInvariant_restrict_iff]
  intro g _ x _ y _
  rw [traceForm_apply, traceForm_apply]
  calc Matrix.trace ((g : Matrix n n ℂ) * x * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) *
        ((g : Matrix n n ℂ) * y * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)))
      = Matrix.trace ((g : Matrix n n ℂ) * (x * y) * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) := by
        simp only [mul_assoc, Units.inv_mul_cancel_left]
    _ = Matrix.trace (((g⁻¹ : GL n ℂ) : Matrix n n ℂ) * ((g : Matrix n n ℂ) * (x * y))) :=
        Matrix.trace_mul_comm _ _
    _ = Matrix.trace (x * y) := by rw [Units.inv_mul_cancel_left]

/-- The form `tr x · tr y` is Ad-invariant on the Lie algebra of every reductive subgroup of
`GL n ℂ`. -/
theorem isAdInvariant_restrict_traceMulTraceForm (hG : IsReductive G) :
    IsAdInvariant G hG (restrict G (traceMulTraceForm n)) := by
  have h : ∀ (g : GL n ℂ) (x : Matrix n n ℂ),
      Matrix.trace ((g : Matrix n n ℂ) * x * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) = Matrix.trace x :=
    fun g x => by rw [Matrix.trace_mul_comm, Units.inv_mul_cancel_left]
  rw [isAdInvariant_restrict_iff]
  intro g _ x _ y _
  rw [traceMulTraceForm_apply, traceMulTraceForm_apply, h, h]

/-- An example of the source's kind: the trace form on the Lie algebra of the reductive group
`GL n ℂ` is Ad-invariant. -/
theorem isAdInvariant_top_traceForm :
    IsAdInvariant (⊤ : Subgroup (GL n ℂ)) BasicSanity.isReductive_top
      (restrict ⊤ (traceForm n)) :=
  isAdInvariant_restrict_traceForm ⊤ BasicSanity.isReductive_top

/-- The zero form is Ad-invariant. -/
theorem isAdInvariant_zero (hG : IsReductive G) : IsAdInvariant G hG 0 := fun _ _ _ _ => rfl

/-- The sum of two Ad-invariant forms is Ad-invariant. -/
theorem isAdInvariant_add {hG : IsReductive G} {B B' : BilinForm ℂ (lieAlgebra G)}
    (h : IsAdInvariant G hG B) (h' : IsAdInvariant G hG B') :
    IsAdInvariant G hG (B + B') := fun g hg x y => by
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    h g hg x y, h' g hg x y]

/-- A scalar multiple of an Ad-invariant form is Ad-invariant. -/
theorem isAdInvariant_smul {hG : IsReductive G} {B : BilinForm ℂ (lieAlgebra G)}
    (h : IsAdInvariant G hG B) (c : ℂ) : IsAdInvariant G hG (c • B) := fun g hg x y => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    h g hg x y]

/-- Ad-invariance says that `Ad g⁻¹` is adjoint to `Ad g`: `B (Ad g x) y = B x (Ad g⁻¹ y)`. -/
theorem isAdInvariant_iff_apply_inv (hG : IsReductive G) (B : BilinForm ℂ (lieAlgebra G)) :
    IsAdInvariant G hG B ↔ ∀ (g : G) (x y : lieAlgebra G),
      B (adjoint G g x) y = B x (adjoint G g⁻¹ y) := by
  have hinv : ∀ (g : G) (y : lieAlgebra G), adjoint G g (adjoint G g⁻¹ y) = y := fun g y => by
    have h := adjoint_inv_apply G g⁻¹ y
    rwa [inv_inv] at h
  rw [isAdInvariant_iff_adjoint]
  constructor
  · intro h g x y
    rw [← h g x (adjoint G g⁻¹ y), hinv]
  · intro h g x y
    rw [h g x (adjoint G g y), adjoint_inv_apply]

end Forms

section GLTwo

/-- The invertible matrix exchanging the two basis vectors. -/
def swapUnit : GL (Fin 2) ℂ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The invertible upper triangular matrix with ones on the diagonal and `1` above it. -/
def shearUnit : GL (Fin 2) ℂ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- An explicit value of the adjoint representation of `GL 2 ℂ`: for `g = [[1, 1], [0, 1]]` and
the matrix unit `x = E₁₀`, `Ad g x = g x g⁻¹ = [[1, -1], [1, -1]]`.  It is not `x`, and it is not
`g⁻¹ x g = [[-1, -1], [1, 1]]`. -/
theorem coe_adjoint_shearUnit :
    ((adjoint (⊤ : Subgroup (GL (Fin 2) ℂ)) ⟨shearUnit, Subgroup.mem_top _⟩
      ⟨!![0, 0; 1, 0], mem_lieAlgebra_of_eq_top rfl _⟩ : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ))) :
        Matrix (Fin 2) (Fin 2) ℂ) = !![1, -1; 1, -1] := by
  rw [coe_adjoint_apply]
  change (!![1, 1; 0, 1] * !![0, 0; 1, 0] * !![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = _
  simp

/-- The form `(x, y) ↦ x₀₀ y₀₀` on `M₂(ℂ)`. -/
def entryForm : BilinForm ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  (LinearMap.mul ℂ ℂ).compl₁₂ (entryLinearMap ℂ ℂ 0 0) (entryLinearMap ℂ ℂ 0 0)

theorem entryForm_apply (x y : Matrix (Fin 2) (Fin 2) ℂ) : entryForm x y = x 0 0 * y 0 0 :=
  rfl

/-- The form `x₀₀ y₀₀` on the Lie algebra of `GL 2 ℂ` is not Ad-invariant: conjugation by the
matrix exchanging the two basis vectors takes the matrix unit `E₀₀` to `E₁₁`. -/
theorem not_isAdInvariant_top_entryForm :
    ¬ IsAdInvariant (⊤ : Subgroup (GL (Fin 2) ℂ)) BasicSanity.isReductive_top
      (restrict ⊤ entryForm) := by
  rw [isAdInvariant_top_restrict_iff]
  intro h
  have h1 : entryForm (!![0, 1; 1, 0] * !![1, 0; 0, 0] * !![0, 1; 1, 0])
      (!![0, 1; 1, 0] * !![1, 0; 0, 0] * !![0, 1; 1, 0]) =
        entryForm !![1, 0; 0, 0] !![1, 0; 0, 0] := h swapUnit !![1, 0; 0, 0] !![1, 0; 0, 0]
  simp [entryForm_apply] at h1

/-- The alternating form `(x, y) ↦ (x y - y x)₀₀` on `M₂(ℂ)`. -/
def lieEntryForm : BilinForm ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  (LinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ)).compr₂ (entryLinearMap ℂ ℂ 0 0) -
    ((LinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ)).compr₂ (entryLinearMap ℂ ℂ 0 0)).flip

theorem lieEntryForm_apply (x y : Matrix (Fin 2) (Fin 2) ℂ) :
    lieEntryForm x y = (x * y - y * x) 0 0 :=
  rfl

/-- The form `(x y - y x)₀₀` vanishes on the diagonal: `B (x, x) = 0`, so that
`B (Ad g x, Ad g x) = B (x, x)` for all `g` and `x`. -/
theorem lieEntryForm_self (x : Matrix (Fin 2) (Fin 2) ℂ) : lieEntryForm x x = 0 := by
  rw [lieEntryForm_apply, sub_self]
  rfl

/-- The alternating form `(x y - y x)₀₀` on the Lie algebra of `GL 2 ℂ` is not Ad-invariant,
although its quadratic form `x ↦ B (x, x)` is zero: Ad-invariance of a bilinear form asks for
more than the invariance of its quadratic form.  Conjugation by the matrix exchanging the two
basis vectors exchanges `E₀₁` and `E₁₀`, whose commutator is `E₀₀ - E₁₁`. -/
theorem not_isAdInvariant_top_lieEntryForm :
    ¬ IsAdInvariant (⊤ : Subgroup (GL (Fin 2) ℂ)) BasicSanity.isReductive_top
      (restrict ⊤ lieEntryForm) := by
  rw [isAdInvariant_top_restrict_iff]
  intro h
  have h1 : lieEntryForm (!![0, 1; 1, 0] * !![0, 1; 0, 0] * !![0, 1; 1, 0])
      (!![0, 1; 1, 0] * !![0, 0; 1, 0] * !![0, 1; 1, 0]) =
        lieEntryForm !![0, 1; 0, 0] !![0, 0; 1, 0] := h swapUnit !![0, 1; 0, 0] !![0, 0; 1, 0]
  simp [lieEntryForm_apply] at h1
  norm_num at h1

/-- The special linear group `SL n ℂ`, the matrices of determinant one, is a reductive group. -/
theorem isReductive_specialLinearSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    IsReductive (specialLinearSubgroup n) := by
  have h : specialLinearSubgroup n = (Matrix.GeneralLinearGroup.det : GL n ℂ →* ℂˣ).ker :=
    Subgroup.ext fun g => by
      rw [MonoidHom.mem_ker, Units.ext_iff]
      rfl
  rw [h]
  exact BasicSanity.isReductive_ker_det

/-- The special linear group `SL 2 ℂ`, whose Lie algebra consists of the matrices of trace zero:
the trace form on it is Ad-invariant, and the form `x₀₀ y₀₀` is not, since
`g = [[1, 1], [0, 1]]`, of determinant one, takes the matrix `E₁₀` of trace zero to
`[[1, -1], [1, -1]]`. -/
theorem isAdInvariant_specialLinearSubgroup_traceForm_and_not_entryForm :
    IsAdInvariant (specialLinearSubgroup (Fin 2)) (isReductive_specialLinearSubgroup (Fin 2))
        (restrict (specialLinearSubgroup (Fin 2)) (traceForm (Fin 2))) ∧
      ¬ IsAdInvariant (specialLinearSubgroup (Fin 2)) (isReductive_specialLinearSubgroup (Fin 2))
        (restrict (specialLinearSubgroup (Fin 2)) entryForm) := by
  refine ⟨isAdInvariant_restrict_traceForm _ _, ?_⟩
  rw [isAdInvariant_restrict_iff]
  intro h
  have hg : shearUnit ∈ specialLinearSubgroup (Fin 2) := by
    change (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    simp [Matrix.det_fin_two]
  have hE : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (specialLinearSubgroup (Fin 2)) :=
    (mem_lieAlgebra_specialLinearSubgroup_iff _).2 (by simp [Matrix.trace_fin_two])
  have h1 : entryForm (!![1, 1; 0, 1] * !![0, 0; 1, 0] * !![1, -1; 0, 1])
      (!![1, 1; 0, 1] * !![0, 0; 1, 0] * !![1, -1; 0, 1]) =
        entryForm !![0, 0; 1, 0] !![0, 0; 1, 0] := h shearUnit hg _ hE _ hE
  simp [entryForm_apply] at h1

/-- Ad-invariance moves both arguments: for an Ad-invariant form `B`, the identity
`B (Ad g x) y = B x y` can fail.  On the Lie algebra of the reductive group `GL 2 ℂ`, for the trace
form, the matrix `g` exchanging the two basis vectors and `x = y = E₀₀`, the left side is
`tr (E₁₁ E₀₀) = 0` and the right side is `tr (E₀₀ E₀₀) = 1`. -/
theorem exists_isAdInvariant_apply_conj_left_ne :
    ∃ (G : Subgroup (GL (Fin 2) ℂ)) (hG : IsReductive G) (B : BilinForm ℂ (lieAlgebra G)),
      IsAdInvariant G hG B ∧ ∃ (g : GL (Fin 2) ℂ) (hg : g ∈ G) (x y : lieAlgebra G),
        B ⟨(g : Matrix (Fin 2) (Fin 2) ℂ) * (x : Matrix (Fin 2) (Fin 2) ℂ) *
            ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ),
          conj_mem_lieAlgebra_of_mem G hg x.2⟩ y ≠ B x y := by
  refine ⟨⊤, BasicSanity.isReductive_top, restrict ⊤ (traceForm (Fin 2)),
    isAdInvariant_restrict_traceForm ⊤ _, swapUnit, Subgroup.mem_top _,
    ⟨!![1, 0; 0, 0], mem_lieAlgebra_of_eq_top rfl _⟩,
    ⟨!![1, 0; 0, 0], mem_lieAlgebra_of_eq_top rfl _⟩, ?_⟩
  change Matrix.trace (!![0, 1; 1, 0] * !![1, 0; 0, 0] * !![0, 1; 1, 0] * !![1, 0; 0, 0] :
      Matrix (Fin 2) (Fin 2) ℂ) ≠ Matrix.trace (!![1, 0; 0, 0] * !![1, 0; 0, 0] :
      Matrix (Fin 2) (Fin 2) ℂ)
  simp [Matrix.trace_fin_two]

/-- Ad-invariance moves both arguments by the same element: for an Ad-invariant form `B`, the
identity `B (Ad g x) (Ad g⁻¹ y) = B x y` can fail.  On the Lie algebra of the reductive group
`GL 2 ℂ`, for the trace form, `g = [[1, 1], [0, 1]]` and `x = y = E₁₀`, the left side is `-4` and
the right side is `tr (E₁₀ E₁₀) = 0`. -/
theorem exists_isAdInvariant_apply_conj_inv_ne :
    ∃ (G : Subgroup (GL (Fin 2) ℂ)) (hG : IsReductive G) (B : BilinForm ℂ (lieAlgebra G)),
      IsAdInvariant G hG B ∧ ∃ (g : GL (Fin 2) ℂ) (hg : g ∈ G) (x y : lieAlgebra G),
        B ⟨(g : Matrix (Fin 2) (Fin 2) ℂ) * (x : Matrix (Fin 2) (Fin 2) ℂ) *
            ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ),
          conj_mem_lieAlgebra_of_mem G hg x.2⟩
          ⟨((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (y : Matrix (Fin 2) (Fin 2) ℂ) *
            (((g⁻¹)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ),
          conj_mem_lieAlgebra_of_mem G (inv_mem hg) y.2⟩ ≠ B x y := by
  refine ⟨⊤, BasicSanity.isReductive_top, restrict ⊤ (traceForm (Fin 2)),
    isAdInvariant_restrict_traceForm ⊤ _, shearUnit, Subgroup.mem_top _,
    ⟨!![0, 0; 1, 0], mem_lieAlgebra_of_eq_top rfl _⟩,
    ⟨!![0, 0; 1, 0], mem_lieAlgebra_of_eq_top rfl _⟩, ?_⟩
  rw [restrict_apply, restrict_apply, traceForm_apply, traceForm_apply]
  change Matrix.trace ((shearUnit : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0] *
      ((shearUnit⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (((shearUnit⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0] *
        (((shearUnit⁻¹)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))) ≠
    Matrix.trace (!![0, 0; 1, 0] * !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
  rw [inv_inv]
  change Matrix.trace (!![1, 1; 0, 1] * !![0, 0; 1, 0] * !![1, -1; 0, 1] *
      (!![1, -1; 0, 1] * !![0, 0; 1, 0] * !![1, 1; 0, 1]) : Matrix (Fin 2) (Fin 2) ℂ) ≠
    Matrix.trace (!![0, 0; 1, 0] * !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
  simp [Matrix.trace_fin_two]

/-- Ad-invariance of a bilinear form is more than the invariance of `x ↦ B (x, x)`: some
reductive group has a bilinear form `B` on its Lie algebra with `B (x, x) = 0` for all `x` that is
not Ad-invariant, the form `(x y - y x)₀₀` on the Lie algebra of `GL 2 ℂ`. -/
theorem exists_apply_self_eq_zero_and_not_isAdInvariant :
    ∃ (G : Subgroup (GL (Fin 2) ℂ)) (hG : IsReductive G) (B : BilinForm ℂ (lieAlgebra G)),
      (∀ x, B x x = 0) ∧ ¬ IsAdInvariant G hG B :=
  ⟨⊤, BasicSanity.isReductive_top, restrict ⊤ lieEntryForm, fun _ => lieEntryForm_self _,
    not_isAdInvariant_top_lieEntryForm⟩

end GLTwo

section Torus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal torus of `GL n ℂ` is a reductive group. -/
theorem isReductive_diagonalSubgroup : IsReductive (diagonalSubgroup n) := by
  have h : diagonalSubgroup n = BasicSanity.diagonalTorus n :=
    Subgroup.ext fun g => ⟨fun hg i j hij => hg hij, fun hg i j hij => hg i j hij⟩
  rw [h]
  exact BasicSanity.isReductive_diagonalTorus

/-- The diagonal torus acts trivially on its Lie algebra, the diagonal matrices. -/
theorem adjoint_diagonalSubgroup_apply (g : diagonalSubgroup n)
    (x : lieAlgebra (diagonalSubgroup n)) : adjoint (diagonalSubgroup n) g x = x := by
  refine adjoint_apply_of_commute _ g x ?_
  have hg : ((g : GL n ℂ) : Matrix n n ℂ).IsDiag := g.2
  have hx : (x : Matrix n n ℂ).IsDiag := (mem_lieAlgebra_diagonalSubgroup_iff _).1 x.2
  change ((g : GL n ℂ) : Matrix n n ℂ) * (x : Matrix n n ℂ) =
    (x : Matrix n n ℂ) * ((g : GL n ℂ) : Matrix n n ℂ)
  rw [← hg.diagonal_diag, ← hx.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- Every bilinear form on the Lie algebra of the diagonal torus is Ad-invariant. -/
theorem isAdInvariant_diagonalSubgroup (B : BilinForm ℂ (lieAlgebra (diagonalSubgroup n))) :
    IsAdInvariant (diagonalSubgroup n) isReductive_diagonalSubgroup B :=
  (isAdInvariant_iff_adjoint _ _ B).2 fun g x y => by
    rw [adjoint_diagonalSubgroup_apply, adjoint_diagonalSubgroup_apply]

/-- The form `(x, y) ↦ x₀₀ y₁₁` on `M₂(ℂ)`. -/
def offDiagForm : BilinForm ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  (LinearMap.mul ℂ ℂ).compl₁₂ (entryLinearMap ℂ ℂ 0 0) (entryLinearMap ℂ ℂ 1 1)

theorem offDiagForm_apply (x y : Matrix (Fin 2) (Fin 2) ℂ) : offDiagForm x y = x 0 0 * y 1 1 :=
  rfl

/-- An Ad-invariant form need not be symmetric: on the Lie algebra of the diagonal torus of
`GL 2 ℂ` the form `x₀₀ y₁₁` is Ad-invariant, and it is not symmetric. -/
theorem isAdInvariant_offDiagForm_and_not_isSymm :
    IsAdInvariant (diagonalSubgroup (Fin 2)) isReductive_diagonalSubgroup
        (restrict (diagonalSubgroup (Fin 2)) offDiagForm) ∧
      ¬ (restrict (diagonalSubgroup (Fin 2)) offDiagForm).IsSymm := by
  refine ⟨isAdInvariant_diagonalSubgroup _, fun h => ?_⟩
  have h0 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ lieAlgebra (diagonalSubgroup (Fin 2)) :=
    (mem_lieAlgebra_diagonalSubgroup_iff _).2 fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have h1 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ lieAlgebra (diagonalSubgroup (Fin 2)) :=
    (mem_lieAlgebra_diagonalSubgroup_iff _).2 fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have h2 := h.eq ⟨_, h0⟩ ⟨_, h1⟩
  simp [restrict_apply, offDiagForm_apply] at h2

/-- Symmetry is no part of Ad-invariance: some reductive group has an Ad-invariant bilinear form
on its Lie algebra that is not symmetric. -/
theorem exists_isAdInvariant_not_isSymm :
    ∃ (G : Subgroup (GL (Fin 2) ℂ)) (hG : IsReductive G) (B : BilinForm ℂ (lieAlgebra G)),
      IsAdInvariant G hG B ∧ ¬ B.IsSymm :=
  ⟨_, _, _, isAdInvariant_offDiagForm_and_not_isSymm⟩

end Torus

section LieAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

/-- An Ad-invariant form is skew for the bracket with a matrix `z` of the Lie algebra whose
one-parameter group lies in `G`: differentiate `B (Ad (exp (s z)) x) y = B x (Ad (exp (-s z)) y)`
at `s = 0`. -/
theorem apply_lie_add_apply_lie_of_exp_mem {hG : IsReductive G} {B : BilinForm ℂ (lieAlgebra G)}
    (h : IsAdInvariant G hG B) (z : lieAlgebra G)
    (hz : ∀ t : ℝ, NormedSpace.exp (t • (z : Matrix n n ℂ)) ∈ matrices G) (x y : lieAlgebra G) :
    B ⁅z, x⁆ y + B x ⁅z, y⁆ = 0 := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (lieAlgebra G).incl.toLinearMap
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hP' : ∀ u : lieAlgebra G, P (u : Matrix n n ℂ) = u := fun u => LinearMap.congr_fun hP u
  let φ : Matrix n n ℂ →ₗ[ℝ] ℂ := ((B.flip y).comp P).restrictScalars ℝ
  let ψ : Matrix n n ℂ →ₗ[ℝ] ℂ := ((B x).comp P).restrictScalars ℝ
  have key : ∀ s : ℝ,
      φ (NormedSpace.exp (s • (z : Matrix n n ℂ)) * (x : Matrix n n ℂ) *
        NormedSpace.exp (s • (-(z : Matrix n n ℂ)))) =
      ψ (NormedSpace.exp (s • (-(z : Matrix n n ℂ))) * (y : Matrix n n ℂ) *
        NormedSpace.exp (s • (-(-(z : Matrix n n ℂ))))) := by
    intro s
    obtain ⟨g, hg, hgs⟩ := hz s
    have hgs' : (g : Matrix n n ℂ) = NormedSpace.exp (s • (z : Matrix n n ℂ)) := hgs
    have hinv : ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) =
        NormedSpace.exp (s • (-(z : Matrix n n ℂ))) := by
      rw [Matrix.coe_units_inv, hgs', smul_neg, Matrix.exp_neg]
    have h1 := (isAdInvariant_iff_apply_inv G hG B).1 h ⟨g, hg⟩ x y
    have e1 : ((adjoint G ⟨g, hg⟩ x : lieAlgebra G) : Matrix n n ℂ) =
        NormedSpace.exp (s • (z : Matrix n n ℂ)) * (x : Matrix n n ℂ) *
          NormedSpace.exp (s • (-(z : Matrix n n ℂ))) := by
      rw [coe_adjoint_apply]
      change (g : Matrix n n ℂ) * (x : Matrix n n ℂ) * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) = _
      rw [hgs', hinv]
    have e2 : ((adjoint G (⟨g, hg⟩ : G)⁻¹ y : lieAlgebra G) : Matrix n n ℂ) =
        NormedSpace.exp (s • (-(z : Matrix n n ℂ))) * (y : Matrix n n ℂ) *
          NormedSpace.exp (s • (-(-(z : Matrix n n ℂ)))) := by
      rw [coe_adjoint_apply]
      change ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) * (y : Matrix n n ℂ) *
        (((g⁻¹ : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) = _
      rw [inv_inv, hinv, hgs', neg_neg]
    change B (P _) y = B x (P _)
    rw [← e1, ← e2, hP', hP']
    exact h1
  have d1 : HasDerivAt (fun s : ℝ => φ (NormedSpace.exp (s • (z : Matrix n n ℂ)) *
      (x : Matrix n n ℂ) * NormedSpace.exp (s • (-(z : Matrix n n ℂ)))))
      (φ ((z : Matrix n n ℂ) * x - x * z)) 0 :=
    (LinearMap.toContinuousLinearMap φ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_mul_mul_exp_neg (z : Matrix n n ℂ) (x : Matrix n n ℂ))
  have d2 : HasDerivAt (fun s : ℝ => ψ (NormedSpace.exp (s • (-(z : Matrix n n ℂ))) *
      (y : Matrix n n ℂ) * NormedSpace.exp (s • (-(-(z : Matrix n n ℂ))))))
      (ψ (-(z : Matrix n n ℂ) * y - y * -(z : Matrix n n ℂ))) 0 :=
    (LinearMap.toContinuousLinearMap ψ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_mul_mul_exp_neg (-(z : Matrix n n ℂ)) (y : Matrix n n ℂ))
  rw [← funext key] at d2
  have h3 := d1.unique d2
  have e3 : (z : Matrix n n ℂ) * x - x * z = ((⁅z, x⁆ : lieAlgebra G) : Matrix n n ℂ) := rfl
  have e4 : -(z : Matrix n n ℂ) * y - y * -(z : Matrix n n ℂ) =
      ((-⁅z, y⁆ : lieAlgebra G) : Matrix n n ℂ) := by
    change _ = -((z : Matrix n n ℂ) * y - y * z)
    rw [neg_mul, mul_neg]
    abel
  rw [e3, e4] at h3
  have h4 : B ⁅z, x⁆ y = B x (-⁅z, y⁆) := by
    have := h3
    change B (P _) y = B x (P _) at this
    rwa [hP', hP'] at this
  rw [h4, map_neg, neg_add_cancel]

/-- **Link with ad-invariance.** An Ad-invariant bilinear form on the Lie algebra of a reductive
subgroup `G` of `GL n ℂ` is ad-invariant for that Lie algebra: `B ⁅z, x⁆ y + B x ⁅z, y⁆ = 0`. -/
theorem isAdInvariant_lieAlgebra_of_isAdInvariant {hG : IsReductive G}
    {B : BilinForm ℂ (lieAlgebra G)} (h : IsAdInvariant G hG B) :
    LinearMap.BilinForm.IsAdInvariant B := by
  intro x y z
  obtain ⟨z, hz⟩ := z
  refine LieSubalgebra.lieSpan_induction ℂ
    (p := fun z (hz : z ∈ LieSubalgebra.lieSpan ℂ (Matrix n n ℂ)
        (Gauge.lieAlgebra (matrices G))) => ∀ x y : lieAlgebra G,
      B ⁅(⟨z, hz⟩ : lieAlgebra G), x⁆ y + B x ⁅(⟨z, hz⟩ : lieAlgebra G), y⁆ = 0)
    ?_ ?_ ?_ ?_ ?_ hz x y
  · intro z hz x y
    exact apply_lie_add_apply_lie_of_exp_mem G h ⟨z, LieSubalgebra.subset_lieSpan hz⟩ hz x y
  · intro x y
    have e : (⟨0, LieSubalgebra.zero_mem _⟩ : lieAlgebra G) = 0 := rfl
    rw [e, zero_lie, zero_lie, map_zero, map_zero, LinearMap.zero_apply, add_zero]
  · intro z w hz hw pz pw x y
    have e : (⟨z + w, LieSubalgebra.add_mem _ hz hw⟩ : lieAlgebra G) = ⟨z, hz⟩ + ⟨w, hw⟩ := rfl
    rw [e, add_lie, add_lie, map_add, map_add, LinearMap.add_apply]
    linear_combination pz x y + pw x y
  · intro a z hz pz x y
    have e : (⟨a • z, LieSubalgebra.smul_mem _ a hz⟩ : lieAlgebra G) = a • ⟨z, hz⟩ := rfl
    rw [e, smul_lie, smul_lie, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linear_combination a * pz x y
  · intro z w hz hw pz pw x y
    have e : (⟨⁅z, w⁆, LieSubalgebra.lie_mem _ hz hw⟩ : lieAlgebra G) =
        ⁅(⟨z, hz⟩ : lieAlgebra G), (⟨w, hw⟩ : lieAlgebra G)⁆ := rfl
    rw [e, lie_lie, lie_lie, map_sub, map_sub, LinearMap.sub_apply]
    linear_combination pz ⁅(⟨w, hw⟩ : lieAlgebra G), x⁆ y - pw x ⁅(⟨z, hz⟩ : lieAlgebra G), y⁆ -
      pw ⁅(⟨z, hz⟩ : lieAlgebra G), x⁆ y + pz x ⁅(⟨w, hw⟩ : lieAlgebra G), y⁆

/-- Link with invariant forms: an Ad-invariant form on the Lie algebra of a reductive subgroup
of `GL n ℂ` is invariant under the bracket. -/
theorem lieInvariant_of_isAdInvariant {hG : IsReductive G}
    {B : BilinForm ℂ (lieAlgebra G)} (h : IsAdInvariant G hG B) :
    B.lieInvariant (lieAlgebra G) :=
  fun x y z =>
    eq_neg_of_add_eq_zero_left (isAdInvariant_lieAlgebra_of_isAdInvariant G h y z x)

/-- The trace form on the Lie algebra of a reductive subgroup of `GL n ℂ` is symmetric and
invariant. -/
theorem isSymm_and_lieInvariant_restrict_traceForm (hG : IsReductive G) :
    (restrict G (traceForm n)).IsSymm ∧ (restrict G (traceForm n)).lieInvariant (lieAlgebra G) :=
  ⟨⟨fun x y => Matrix.trace_mul_comm (x : Matrix n n ℂ) (y : Matrix n n ℂ)⟩,
    lieInvariant_of_isAdInvariant G (isAdInvariant_restrict_traceForm G hG)⟩

end LieAlgebra

section Monomial

/-- The group of the invertible `2 × 2` complex matrices that are diagonal or antidiagonal. -/
def monomialSubgroup : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) ∨
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0)}
  mul_mem' := by
    rintro a b (⟨ha1, ha2⟩ | ⟨ha1, ha2⟩) (⟨hb1, hb2⟩ | ⟨hb1, hb2⟩)
    · exact Or.inl ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hb1],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, ha2, hb2]⟩
    · exact Or.inr ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hb1],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, ha2, hb2]⟩
    · exact Or.inr ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hb2],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, ha2, hb1]⟩
    · exact Or.inl ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hb2],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, ha2, hb1]⟩
  one_mem' := Or.inl ⟨by simp, by simp⟩
  inv_mem' := by
    rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨?_, ?_⟩ <;>
        simp [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, h1, h2]
    · refine Or.inr ⟨?_, ?_⟩ <;>
        simp [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, h1, h2]

/-- The square of a diagonal or antidiagonal `2 × 2` matrix is diagonal. -/
theorem isDiag_mul_self_of_mem_monomialSubgroup {g : GL (Fin 2) ℂ} (hg : g ∈ monomialSubgroup) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)).IsDiag := by
  intro i j hij
  rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2] at hij ⊢

/-- The Lie algebra of the group of diagonal and antidiagonal matrices consists of the diagonal
matrices: it is the Lie algebra of the diagonal torus. -/
theorem mem_lieAlgebra_monomialSubgroup_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ lieAlgebra monomialSubgroup ↔ X.IsDiag := by
  constructor
  · intro hX
    have hle : lieAlgebra monomialSubgroup ≤ diagonalMatrices (Fin 2) := by
      rw [lieAlgebra_le_iff]
      intro Y hY i j hij
      refine linearMap_apply_eq_zero_of_exp_const (Matrix.entryLinearMap ℝ ℂ i j) Y 0 fun t => ?_
      obtain ⟨g, hg, hgt⟩ := hY (t / 2)
      have e : NormedSpace.exp (t • Y) =
          (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) := by
        have e2 : t • Y = (2 : ℕ) • ((t / 2) • Y) := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          congr 1
          push_cast
          ring
        rw [hgt, ← sq, ← Matrix.exp_nsmul, ← e2]
      rw [e]
      exact isDiag_mul_self_of_mem_monomialSubgroup hg hij
    exact hle hX
  · intro hX
    have hle : diagonalSubgroup (Fin 2) ≤ monomialSubgroup := fun g hg =>
      Or.inl ⟨hg (by decide), hg (by decide)⟩
    exact lieAlgebra_mono hle ((mem_lieAlgebra_diagonalSubgroup_iff X).2 hX)

/-- The group of the diagonal and antidiagonal matrices of `GL 2 ℂ` is reductive: it is the zero
set of the four products of a diagonal entry with an antidiagonal entry, and its only unipotent
element is the unit matrix, since a unipotent matrix has trace `2` and determinant `1`. -/
theorem isReductive_monomialSubgroup : IsReductive monomialSubgroup := by
  refine BasicSanity.isReductive_of_unipotent_eq_one _ ?_ ?_
  · have h : (monomialSubgroup : Set (GL (Fin 2) ℂ)) =
        {g | ∀ f ∈ {f : GL (Fin 2) ℂ → ℂ | ∃ i j : Fin 2, f = fun g : GL (Fin 2) ℂ =>
          (g : Matrix (Fin 2) (Fin 2) ℂ) i i * (g : Matrix (Fin 2) (Fin 2) ℂ) j (1 - j)},
            f g = 0} := by
      ext g
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) f ⟨i, j, rfl⟩
        · fin_cases j
          · exact mul_eq_zero_of_right _ h1
          · exact mul_eq_zero_of_right _ h2
        · fin_cases i
          · exact mul_eq_zero_of_left h1 _
          · exact mul_eq_zero_of_left h2 _
      · intro hg
        have h00 := hg _ ⟨0, 0, rfl⟩
        have h01 := hg _ ⟨0, 1, rfl⟩
        have h10 := hg _ ⟨1, 0, rfl⟩
        have h11 := hg _ ⟨1, 1, rfl⟩
        simp only [mul_eq_zero] at h00 h01 h10 h11
        by_cases ha : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0
        · by_cases hd : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0
          · exact Or.inr ⟨ha, hd⟩
          · exact Or.inl ⟨h10.resolve_left hd, h11.resolve_left hd⟩
        · exact Or.inl ⟨h00.resolve_left ha, h01.resolve_left ha⟩
    rw [h]
    refine BasicSanity.isClosedIn_setOf_forall_eq_zero (Fin 2) ℂ _ ?_
    rintro f ⟨i, j, rfl⟩
    exact mul_mem (BasicSanity.entry_mem_regularFunctions (Fin 2) ℂ i i)
      (BasicSanity.entry_mem_regularFunctions (Fin 2) ℂ j (1 - j))
  · intro u hu hn
    have htr : ((u : Matrix (Fin 2) (Fin 2) ℂ) - 1).trace = 0 :=
      (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
    have hdet : ((u : Matrix (Fin 2) (Fin 2) ℂ) - 1).det = 0 := by
      obtain ⟨k, hk⟩ := hn
      have h := congrArg Matrix.det hk
      rw [Matrix.det_pow, Matrix.det_zero] at h
      exact (show IsNilpotent ((u : Matrix (Fin 2) (Fin 2) ℂ) - 1).det from ⟨k, h⟩).eq_zero
    rw [Matrix.trace_fin_two] at htr
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
      sub_zero] at htr hdet
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, mul_zero, sub_zero, mul_eq_zero] at hdet
      have ha : (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
        rcases hdet with h | h
        · linear_combination h
        · linear_combination htr - h
      have hd : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by linear_combination htr - ha
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hd, h1, h2]
    · rw [h1, h2] at htr
      norm_num at htr

/-- **Ad-invariance asks for more than ad-invariance.** On the Lie algebra of the reductive group
of the diagonal and antidiagonal matrices of `GL 2 ℂ`, the diagonal matrices, every bilinear form
is ad-invariant, since the bracket vanishes; but the form `x₀₀ y₀₀` is not Ad-invariant, since the
antidiagonal matrix exchanging the two basis vectors exchanges `E₀₀` and `E₁₁`. -/
theorem isAdInvariant_lieAlgebra_and_not_isAdInvariant_monomialSubgroup :
    LinearMap.BilinForm.IsAdInvariant (restrict monomialSubgroup entryForm) ∧
      ¬ IsAdInvariant monomialSubgroup isReductive_monomialSubgroup
        (restrict monomialSubgroup entryForm) := by
  constructor
  · intro x y z
    have h0 : ∀ u v : lieAlgebra monomialSubgroup, ⁅u, v⁆ = 0 := fun u v => by
      have hu : (u : Matrix (Fin 2) (Fin 2) ℂ).IsDiag := (mem_lieAlgebra_monomialSubgroup_iff _).1 u.2
      have hv : (v : Matrix (Fin 2) (Fin 2) ℂ).IsDiag := (mem_lieAlgebra_monomialSubgroup_iff _).1 v.2
      apply Subtype.ext
      change (u : Matrix (Fin 2) (Fin 2) ℂ) * v - v * u = 0
      rw [← hu.diagonal_diag, ← hv.diagonal_diag, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal, sub_eq_zero]
      congr 1
      funext i
      exact mul_comm _ _
    rw [h0, h0, map_zero, map_zero, LinearMap.zero_apply, add_zero]
  · rw [isAdInvariant_restrict_iff]
    intro h
    have hE : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ lieAlgebra monomialSubgroup :=
      (mem_lieAlgebra_monomialSubgroup_iff _).2 fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have h1 : entryForm (!![0, 1; 1, 0] * !![1, 0; 0, 0] * !![0, 1; 1, 0])
        (!![0, 1; 1, 0] * !![1, 0; 0, 0] * !![0, 1; 1, 0]) =
          entryForm !![1, 0; 0, 0] !![1, 0; 0, 0] :=
      h swapUnit (Or.inr ⟨rfl, rfl⟩) _ hE _ hE
    simp [entryForm_apply] at h1

/-- The condition on the group is not the condition on the Lie algebra: some reductive group has
a bilinear form on its Lie algebra that is ad-invariant, `B ⁅z, x⁆ y + B x ⁅z, y⁆ = 0`, and not
Ad-invariant. -/
theorem exists_isAdInvariant_lieAlgebra_and_not_isAdInvariant :
    ∃ (G : Subgroup (GL (Fin 2) ℂ)) (hG : IsReductive G) (B : BilinForm ℂ (lieAlgebra G)),
      LinearMap.BilinForm.IsAdInvariant B ∧ ¬ IsAdInvariant G hG B :=
  ⟨monomialSubgroup, isReductive_monomialSubgroup, restrict monomialSubgroup entryForm,
    isAdInvariant_lieAlgebra_and_not_isAdInvariant_monomialSubgroup⟩

end Monomial

end LinearAlgebraicGroup.AdInvariantSanity
