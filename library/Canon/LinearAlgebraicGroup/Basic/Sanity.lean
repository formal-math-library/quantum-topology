import Canon.LinearAlgebraicGroup.Basic
import Canon.AlgebraicGeometry.Group.Representation.Sanity
import Canon.Lemmas.AlgebraicSet.Basic
import Canon.Lemmas.AlgebraicSet.MatrixGroup
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.NoncommRing

/-!
# Tests for regular functions, the Zariski topology and reductive groups of matrices

## Regular functions

* The matrix entries, the constants, the determinant, its inverse and the entries of the inverse
  matrix are regular functions on `GL n K`.
* Translations and inversion carry regular functions to regular functions.
* The regular functions on `GL n K` are exactly the quotients of a polynomial in the matrix
  entries by a power of the determinant.
* The algebra of regular functions on `GL n K` is the coordinate ring `K[x_ij, 1/det]`: the
  localization of the polynomial ring in the matrix entries at the determinant is isomorphic to
  it, a polynomial going to the function it defines.  Over a finite field this fails: a nonzero
  polynomial in the entries vanishes at every invertible matrix.
* On `GL 1 K`, the nonzero elements `z` of the field, the regular functions are exactly the
  Laurent polynomials `z ↦ p(z) / z ^ k`.
* Complex conjugation of the entry is not a regular function on `GL 1 ℂ`, and the indicator
  function of the unit matrix is not a regular function on `GL 1 K` for an infinite field `K`.

## The Zariski topology

Closedness and connectedness for a topology given explicitly are written `IsClosedIn t Z` and
`IsConnectedIn t s`.

* A set is closed exactly when it is the set of common zeros of a set of regular functions; so
  the matrices of determinant one, the diagonal matrices and the points are closed.
* A set is closed exactly when it is the zero set in `GL n K` of finitely many polynomials in the
  matrix entries.
* A map of `GL n K` to itself that pulls regular functions back to regular functions is
  continuous; so translations and inversion are continuous.
* Over `ℂ` the regular functions are continuous, and the usual topology of `GL n ℂ` is finer than
  the Zariski topology.
* On `GL 1 K`, for an infinite field `K`, the Zariski topology is the cofinite topology: the
  closed sets are the whole group and its finite subsets.  No point is open, the group is not the
  union of two proper closed subsets, and the powers of `2` do not form a closed subset of
  `GL 1 ℂ`.

## Reductive groups

* The whole group `GL n ℂ`, the matrices of determinant one, the diagonal torus and the trivial
  subgroup are reductive; so is every closed subgroup that contains the elementary matrices, and
  every closed subgroup whose only unipotent element is the unit matrix.
* A reductive group is closed, and its conjugates are reductive.
* Every closed subgroup of `GL 1 ℂ` is reductive; the group `{1, -1}` is reductive and not
  connected.
* The upper triangular unipotent matrices form a nontrivial closed connected subgroup of
  unipotent matrices in the reductive group `GL 2 ℂ`; it is not normal.
* The group of the upper triangular unipotent matrices of `GL 2 ℂ` is not reductive; neither is
  the group of all invertible upper triangular matrices of `GL 2 ℂ`, in which the former is
  normal; neither is the subgroup of the powers of `2` in `GL 1 ℂ`, which is not closed.
* A closed group of unipotent matrices is connected, so the connectedness in the definition can be
  omitted.
* The group of matrices of an affine algebraic group over `ℂ`, in a faithful representation, is
  reductive exactly when the group is, as a functor of points and by its Hopf algebra of functions.
-/

namespace LinearAlgebraicGroup.BasicSanity

open Matrix Polynomial

open scoped Topology

section RegularFunctions

variable (n : Type*) [Fintype n] [DecidableEq n] (K : Type*) [Field K] [Infinite K]

/-- Every matrix entry is a regular function on `GL n K`. -/
theorem entry_mem_regularFunctions (i j : n) :
    (fun g : GL n K => (g : Matrix n n K) i j) ∈ regularFunctions n K :=
  Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)

/-- Every constant function is a regular function on `GL n K`. -/
theorem const_mem_regularFunctions (c : K) : (fun _ : GL n K => c) ∈ regularFunctions n K :=
  (regularFunctions n K).algebraMap_mem c

/-- The inverse of the determinant is a regular function on `GL n K`. -/
theorem det_inv_mem_regularFunctions :
    (fun g : GL n K => ((g : Matrix n n K).det)⁻¹) ∈ regularFunctions n K :=
  Algebra.subset_adjoin (Or.inr rfl)

/-- The determinant of a matrix whose entries are regular functions is a regular function. -/
theorem det_of_mem_regularFunctions (a : n → n → GL n K → K)
    (ha : ∀ i j, a i j ∈ regularFunctions n K) :
    (fun g : GL n K => (Matrix.of fun i j => a i j g).det) ∈ regularFunctions n K := by
  have h : (fun g : GL n K => (Matrix.of fun i j => a i j g).det) =
      ∑ σ : Equiv.Perm n, (fun _ : GL n K => ((Equiv.Perm.sign σ : ℤ) : K)) *
        ∏ i, a (σ i) i := by
    funext g
    rw [Matrix.det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    rfl
  rw [h]
  exact sum_mem fun σ _ => mul_mem (const_mem_regularFunctions n K _)
    (prod_mem fun i _ => ha (σ i) i)

/-- The determinant is a regular function on `GL n K`. -/
theorem det_mem_regularFunctions :
    (fun g : GL n K => (g : Matrix n n K).det) ∈ regularFunctions n K :=
  det_of_mem_regularFunctions n K (fun i j g => (g : Matrix n n K) i j)
    (entry_mem_regularFunctions n K)

/-- Every entry of the inverse matrix is a regular function on `GL n K`: the inverse is the
adjugate, whose entries are polynomials in the entries, divided by the determinant. -/
theorem inv_entry_mem_regularFunctions (i j : n) :
    (fun g : GL n K => ((g⁻¹ : GL n K) : Matrix n n K) i j) ∈ regularFunctions n K := by
  have h : (fun g : GL n K => ((g⁻¹ : GL n K) : Matrix n n K) i j) =
      (fun g : GL n K => ((g : Matrix n n K).det)⁻¹) *
        fun g : GL n K => (Matrix.of fun a b =>
          if a = j then (Pi.single i 1 : n → K) b else (g : Matrix n n K) a b).det := by
    funext g
    rw [Pi.mul_apply, Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply,
      Ring.inverse_eq_inv', Matrix.adjugate_apply, smul_eq_mul]
    congr 2
    ext a b
    by_cases hab : a = j
    · subst hab
      simp
    · simp [hab]
  rw [h]
  refine mul_mem (det_inv_mem_regularFunctions n K) (det_of_mem_regularFunctions n K _ ?_)
  intro a b
  by_cases hab : a = j
  · simpa [hab] using const_mem_regularFunctions n K ((Pi.single i 1 : n → K) b)
  · simpa [hab] using entry_mem_regularFunctions n K a b

/-- Right translations preserve regular functions: if `f` is a regular function on `GL n K`,
then so is `g ↦ f (g * h)`. -/
theorem comp_mul_right_mem_regularFunctions (h : GL n K) (f : GL n K → K)
    (hf : f ∈ regularFunctions n K) : (fun g : GL n K => f (g * h)) ∈ regularFunctions n K := by
  refine AlgebraicSet.comp_mem_of_mem_adjoin (regularFunctions n K) (fun g : GL n K => g * h)
    ?_ hf
  rintro f (⟨p, rfl⟩ | rfl)
  · have e : ((fun g : GL n K => (g : Matrix n n K) p.1 p.2) ∘ fun g : GL n K => g * h) =
        ∑ k, (fun g : GL n K => (g : Matrix n n K) p.1 k) *
          fun _ => (h : Matrix n n K) k p.2 := by
      funext g
      rw [Function.comp_apply, Units.val_mul, Matrix.mul_apply, Finset.sum_apply]
      rfl
    rw [e]
    exact sum_mem fun k _ => mul_mem (entry_mem_regularFunctions n K p.1 k)
      (const_mem_regularFunctions n K _)
  · have e : ((fun g : GL n K => ((g : Matrix n n K).det)⁻¹) ∘ fun g : GL n K => g * h) =
        (fun g : GL n K => ((g : Matrix n n K).det)⁻¹) *
          fun _ => ((h : Matrix n n K).det)⁻¹ := by
      funext g
      rw [Function.comp_apply, Units.val_mul, Matrix.det_mul, mul_inv]
      rfl
    rw [e]
    exact mul_mem (det_inv_mem_regularFunctions n K) (const_mem_regularFunctions n K _)

/-- Left translations preserve regular functions: if `f` is a regular function on `GL n K`,
then so is `g ↦ f (h * g)`. -/
theorem comp_mul_left_mem_regularFunctions (h : GL n K) (f : GL n K → K)
    (hf : f ∈ regularFunctions n K) : (fun g : GL n K => f (h * g)) ∈ regularFunctions n K := by
  refine AlgebraicSet.comp_mem_of_mem_adjoin (regularFunctions n K) (fun g : GL n K => h * g)
    ?_ hf
  rintro f (⟨p, rfl⟩ | rfl)
  · have e : ((fun g : GL n K => (g : Matrix n n K) p.1 p.2) ∘ fun g : GL n K => h * g) =
        ∑ k, (fun _ => (h : Matrix n n K) p.1 k) *
          fun g : GL n K => (g : Matrix n n K) k p.2 := by
      funext g
      rw [Function.comp_apply, Units.val_mul, Matrix.mul_apply, Finset.sum_apply]
      rfl
    rw [e]
    exact sum_mem fun k _ => mul_mem (const_mem_regularFunctions n K _)
      (entry_mem_regularFunctions n K k p.2)
  · have e : ((fun g : GL n K => ((g : Matrix n n K).det)⁻¹) ∘ fun g : GL n K => h * g) =
        (fun _ => ((h : Matrix n n K).det)⁻¹) *
          fun g : GL n K => ((g : Matrix n n K).det)⁻¹ := by
      funext g
      rw [Function.comp_apply, Units.val_mul, Matrix.det_mul, mul_inv]
      rfl
    rw [e]
    exact mul_mem (const_mem_regularFunctions n K _) (det_inv_mem_regularFunctions n K)

/-- Inversion preserves regular functions: if `f` is a regular function on `GL n K`, then so is
`g ↦ f g⁻¹`. -/
theorem comp_inv_mem_regularFunctions (f : GL n K → K) (hf : f ∈ regularFunctions n K) :
    (fun g : GL n K => f g⁻¹) ∈ regularFunctions n K := by
  refine AlgebraicSet.comp_mem_of_mem_adjoin (regularFunctions n K) (fun g : GL n K => g⁻¹)
    ?_ hf
  rintro f (⟨p, rfl⟩ | rfl)
  · exact inv_entry_mem_regularFunctions n K p.1 p.2
  · have e : ((fun g : GL n K => ((g : Matrix n n K).det)⁻¹) ∘ fun g : GL n K => g⁻¹) =
        fun g : GL n K => (g : Matrix n n K).det := by
      funext g
      rw [Function.comp_apply, Matrix.coe_units_inv, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv', inv_inv]
    rw [e]
    exact det_mem_regularFunctions n K

/-- A polynomial in the matrix entries is a regular function on `GL n K`. -/
theorem eval_mem_regularFunctions (p : MvPolynomial (n × n) K) :
    (fun g : GL n K => MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p) ∈
      regularFunctions n K := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact const_mem_regularFunctions n K a
  | add p₁ p₂ h₁ h₂ =>
    have e : (fun g : GL n K =>
        MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) (p₁ + p₂)) =
        (fun g : GL n K => MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p₁) +
          fun g : GL n K => MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p₂ := by
      funext g
      rw [map_add]
      rfl
    rw [e]
    exact add_mem h₁ h₂
  | mul_X p₁ q h₁ =>
    have e : (fun g : GL n K =>
        MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2)
          (p₁ * MvPolynomial.X q)) =
        (fun g : GL n K => MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p₁) *
          fun g : GL n K => (g : Matrix n n K) q.1 q.2 := by
      funext g
      rw [map_mul, MvPolynomial.eval_X]
      rfl
    rw [e]
    exact mul_mem h₁ (entry_mem_regularFunctions n K q.1 q.2)

/-- The regular functions on `GL n K` are exactly the quotients of a polynomial in the matrix
entries by a power of the determinant. -/
theorem mem_regularFunctions_iff (f : GL n K → K) :
    f ∈ regularFunctions n K ↔ ∃ (p : MvPolynomial (n × n) K) (k : ℕ), ∀ g : GL n K,
      f g = MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p /
        (g : Matrix n n K).det ^ k := by
  have hdet : ∀ g : GL n K, (g : Matrix n n K).det ≠ 0 := fun g =>
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  constructor
  · intro hf
    have hD : ∀ g : GL n K, MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2)
        (Matrix.det (Matrix.of fun i j : n => (MvPolynomial.X (i, j) : MvPolynomial (n × n) K))) =
        (g : Matrix n n K).det := by
      intro g
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp
    refine Algebra.adjoin_induction (p := fun f _ => ∃ (p : MvPolynomial (n × n) K) (k : ℕ),
      ∀ g : GL n K, f g = MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p /
        (g : Matrix n n K).det ^ k) ?_ ?_ ?_ ?_ hf
    · rintro f (⟨q, rfl⟩ | rfl)
      · exact ⟨MvPolynomial.X q, 0, fun g => by simp⟩
      · exact ⟨1, 1, fun g => by simp⟩
    · intro c
      exact ⟨MvPolynomial.C c, 0, fun g => by simp⟩
    · rintro f₁ f₂ _ _ ⟨p₁, k₁, h₁⟩ ⟨p₂, k₂, h₂⟩
      refine ⟨p₁ * Matrix.det (Matrix.of fun i j : n =>
          (MvPolynomial.X (i, j) : MvPolynomial (n × n) K)) ^ k₂ +
        p₂ * Matrix.det (Matrix.of fun i j : n =>
          (MvPolynomial.X (i, j) : MvPolynomial (n × n) K)) ^ k₁, k₁ + k₂, fun g => ?_⟩
      have hz := hdet g
      rw [Pi.add_apply, h₁, h₂, map_add, map_mul, map_mul, map_pow, map_pow, hD]
      field_simp
      ring
    · rintro f₁ f₂ _ _ ⟨p₁, k₁, h₁⟩ ⟨p₂, k₂, h₂⟩
      refine ⟨p₁ * p₂, k₁ + k₂, fun g => ?_⟩
      have hz := hdet g
      rw [Pi.mul_apply, h₁, h₂, map_mul]
      field_simp
      ring
  · rintro ⟨p, k, h⟩
    have hf : f = (fun g : GL n K =>
        MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p) *
        (fun g : GL n K => ((g : Matrix n n K).det)⁻¹) ^ k := by
      funext g
      rw [h g, Pi.mul_apply, Pi.pow_apply, inv_pow, div_eq_mul_inv]
    rw [hf]
    exact mul_mem (eval_mem_regularFunctions n K p) (pow_mem (det_inv_mem_regularFunctions n K) k)

/-- The value at a matrix `g`, as a homomorphism of algebras from the regular functions. -/
def evalAt (g : GL n K) : regularFunctions n K →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ : GL n K => K) g).comp (regularFunctions n K).val

/-- The homomorphism of algebras from the polynomials in the matrix entries to the regular
functions that sends the variable `x_ij` to the entry function `g ↦ g i j`. -/
noncomputable def polynomialToRegular : MvPolynomial (n × n) K →ₐ[K] regularFunctions n K :=
  MvPolynomial.aeval fun q : n × n =>
    ⟨fun g : GL n K => (g : Matrix n n K) q.1 q.2, entry_mem_regularFunctions n K q.1 q.2⟩

theorem polynomialToRegular_apply (p : MvPolynomial (n × n) K) (g : GL n K) :
    (polynomialToRegular n K p : GL n K → K) g =
      MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p := by
  have h : (evalAt n K g).comp (polynomialToRegular n K) =
      MvPolynomial.aeval (fun q : n × n => (g : Matrix n n K) q.1 q.2) := by
    apply MvPolynomial.algHom_ext
    intro q
    simp [polynomialToRegular, evalAt]
  have := congrArg (fun φ : MvPolynomial (n × n) K →ₐ[K] K => φ p) h
  simpa [evalAt, MvPolynomial.aeval_eq_eval] using this

/-- Over an infinite field the polynomial in the matrix entries is determined by the regular
function it defines on `GL n K`. -/
theorem polynomialToRegular_injective :
    Function.Injective (polynomialToRegular n K) := by
  intro p q h
  refine MvPolynomial.eq_of_eval_eq_on_gl fun g => ?_
  rw [← polynomialToRegular_apply, ← polynomialToRegular_apply, h]

/-- Over an infinite field the algebra of regular functions on `GL n K` is the coordinate ring
`K[x_ij, 1/det]`: the localization of the polynomial ring in the matrix entries at the
determinant is isomorphic to it, by an isomorphism of algebras that sends a polynomial `p` to
the function `g ↦ p(g)`. -/
theorem exists_algEquiv_localization_away :
    ∃ e : Localization.Away (Matrix.det (Matrix.mvPolynomialX n n K)) ≃ₐ[K] regularFunctions n K,
      ∀ (p : MvPolynomial (n × n) K) (g : GL n K),
        (e (algebraMap (MvPolynomial (n × n) K) _ p) : GL n K → K) g =
          MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p := by
  let _ : Algebra (MvPolynomial (n × n) K) (regularFunctions n K) :=
    (polynomialToRegular n K).toRingHom.toAlgebra
  have halg : ∀ p : MvPolynomial (n × n) K,
      algebraMap (MvPolynomial (n × n) K) (regularFunctions n K) p = polynomialToRegular n K p :=
    fun _ => rfl
  have : IsScalarTower K (MvPolynomial (n × n) K) (regularFunctions n K) :=
    IsScalarTower.of_algebraMap_eq fun c => ((polynomialToRegular n K).commutes c).symm
  have hdet : ∀ g : GL n K, (g : Matrix n n K).det ≠ 0 := fun g =>
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  have hD : ∀ g : GL n K, MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2)
      (Matrix.det (Matrix.mvPolynomialX n n K)) = (g : Matrix n n K).det := by
    intro g
    rw [Matrix.eval_det_mvPolynomialX]
    rfl
  have : IsLocalization.Away (Matrix.det (Matrix.mvPolynomialX n n K))
      (regularFunctions n K) := by
    refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [map_pow]
      refine IsUnit.pow k (IsUnit.of_mul_eq_one
        ⟨fun g : GL n K => ((g : Matrix n n K).det)⁻¹, det_inv_mem_regularFunctions n K⟩ ?_)
      apply Subtype.ext
      funext g
      change (polynomialToRegular n K _ : GL n K → K) g * ((g : Matrix n n K).det)⁻¹ = 1
      rw [polynomialToRegular_apply, hD, mul_inv_cancel₀ (hdet g)]
    · intro z
      obtain ⟨p, k, hp⟩ := (mem_regularFunctions_iff n K z.1).mp z.2
      refine ⟨(p, ⟨_, k, rfl⟩), ?_⟩
      apply Subtype.ext
      funext g
      change (z : GL n K → K) g * (polynomialToRegular n K _ : GL n K → K) g =
        (polynomialToRegular n K p : GL n K → K) g
      rw [polynomialToRegular_apply, polynomialToRegular_apply, map_pow, hD, hp g,
        div_mul_cancel₀ _ (pow_ne_zero k (hdet g))]
    · intro p q h
      exact ⟨1, by rw [polynomialToRegular_injective n K h]⟩
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers (Matrix.det (Matrix.mvPolynomialX n n K)))
    (Localization.Away (Matrix.det (Matrix.mvPolynomialX n n K)))
    (regularFunctions n K)).restrictScalars K, fun p g => ?_⟩
  rw [AlgEquiv.restrictScalars_apply, AlgEquiv.commutes, halg]
  exact polynomialToRegular_apply n K p g

/-- Over a finite field the functions on the points do not determine the polynomial: a nonzero
polynomial in the matrix entries vanishes at every invertible matrix.  So the algebra generated
by the entry functions and the inverse of the determinant is the coordinate ring only over an
infinite field. -/
theorem exists_ne_zero_forall_eval_eq_zero_of_finite (F : Type*) [Field F] [Finite F]
    [Nonempty n] :
    ∃ p : MvPolynomial (n × n) F, p ≠ 0 ∧ ∀ g : GL n F,
      MvPolynomial.eval (fun q : n × n => (g : Matrix n n F) q.1 q.2) p = 0 := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨i⟩ := ‹Nonempty n›
  refine ⟨MvPolynomial.X (i, i) ^ Fintype.card F - MvPolynomial.X (i, i), fun h => ?_,
    fun g => ?_⟩
  · have h1 := congrArg (MvPolynomial.coeff (Finsupp.single (i, i) 1)) h
    have hcard : Fintype.card F ≠ 1 := (Fintype.one_lt_card).ne'
    have hne : Finsupp.single (i, i) (Fintype.card F) ≠ Finsupp.single (i, i) 1 := by
      intro h2
      have := congrArg (fun f => f (i, i)) h2
      simp only [Finsupp.single_eq_same] at this
      exact hcard this
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X,
      MvPolynomial.coeff_zero, if_neg hne, if_pos rfl, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  · rw [map_sub, map_pow, MvPolynomial.eval_X, FiniteField.pow_card, sub_self]

/-- The invertible `1 × 1` matrix with entry `z`, as a homomorphism of groups from the nonzero
elements of the field. -/
def scalarUnit : Kˣ →* GL (Fin 1) K :=
  Units.map (Matrix.scalar (Fin 1)).toMonoidHom

variable {K}

omit [Infinite K] in
theorem scalarUnit_apply (z : Kˣ) :
    (scalarUnit K z : Matrix (Fin 1) (Fin 1) K) 0 0 = z := by
  simp [scalarUnit]

variable (K)

/-- The regular functions on `GL 1 K`, the nonzero elements `z` of the field, are the Laurent
polynomials: the functions `z ↦ p(z) / z ^ k` for a polynomial `p` and a natural number
`k`. -/
theorem mem_regularFunctions_fin_one_iff (f : GL (Fin 1) K → K) :
    f ∈ regularFunctions (Fin 1) K ↔ ∃ (p : K[X]) (k : ℕ), ∀ g : GL (Fin 1) K,
      f g = p.eval ((g : Matrix (Fin 1) (Fin 1) K) 0 0) /
        (g : Matrix (Fin 1) (Fin 1) K) 0 0 ^ k := by
  constructor
  · intro hf
    refine Algebra.adjoin_induction (p := fun f _ => ∃ (p : K[X]) (k : ℕ), ∀ g : GL (Fin 1) K,
      f g = p.eval ((g : Matrix (Fin 1) (Fin 1) K) 0 0) /
        (g : Matrix (Fin 1) (Fin 1) K) 0 0 ^ k) ?_ ?_ ?_ ?_ hf
    · rintro f (⟨q, rfl⟩ | rfl)
      · refine ⟨X, 0, fun g => ?_⟩
        have hq : q = (0, 0) := Subsingleton.elim _ _
        subst hq
        simp
      · refine ⟨1, 1, fun g => ?_⟩
        simp
    · intro c
      exact ⟨C c, 0, fun g => by simp⟩
    · rintro f₁ f₂ _ _ ⟨p₁, k₁, h₁⟩ ⟨p₂, k₂, h₂⟩
      refine ⟨p₁ * X ^ k₂ + p₂ * X ^ k₁, k₁ + k₂, fun g => ?_⟩
      have hz := AlgebraicSet.entry_ne_zero g
      rw [Pi.add_apply, h₁, h₂]
      simp only [eval_add, eval_mul, eval_pow, eval_X]
      field_simp
      ring
    · rintro f₁ f₂ _ _ ⟨p₁, k₁, h₁⟩ ⟨p₂, k₂, h₂⟩
      refine ⟨p₁ * p₂, k₁ + k₂, fun g => ?_⟩
      have hz := AlgebraicSet.entry_ne_zero g
      rw [Pi.mul_apply, h₁, h₂, eval_mul]
      field_simp
      ring
  · rintro ⟨p, k, h⟩
    have hp : ∀ q : K[X], (fun g : GL (Fin 1) K =>
        q.eval ((g : Matrix (Fin 1) (Fin 1) K) 0 0)) ∈ regularFunctions (Fin 1) K := by
      intro q
      induction q using Polynomial.induction_on with
      | C a => simpa using const_mem_regularFunctions (Fin 1) K a
      | add q₁ q₂ h₁ h₂ =>
        have := add_mem h₁ h₂
        simpa [Pi.add_def] using this
      | monomial m a _ =>
        have := mul_mem (const_mem_regularFunctions (Fin 1) K a)
          (pow_mem (entry_mem_regularFunctions (Fin 1) K 0 0) (m + 1))
        simpa [Pi.mul_def, Pi.pow_def] using this
    have hf : f = (fun g : GL (Fin 1) K => p.eval ((g : Matrix (Fin 1) (Fin 1) K) 0 0)) *
        (fun g : GL (Fin 1) K => ((g : Matrix (Fin 1) (Fin 1) K).det)⁻¹) ^ k := by
      funext g
      rw [h g, Pi.mul_apply, Pi.pow_apply, Matrix.det_fin_one, inv_pow, div_eq_mul_inv]
    rw [hf]
    exact mul_mem (hp p) (pow_mem (det_inv_mem_regularFunctions (Fin 1) K) k)

/-- Complex conjugation of the entry is not a regular function on `GL 1 ℂ`: a Laurent
polynomial that is the identity at the positive integers is the identity at `i`. -/
theorem conj_entry_notMem_regularFunctions :
    (fun g : GL (Fin 1) ℂ => (starRingEnd ℂ) ((g : Matrix (Fin 1) (Fin 1) ℂ) 0 0)) ∉
      regularFunctions (Fin 1) ℂ := by
  intro hf
  obtain ⟨p, k, h⟩ := (mem_regularFunctions_fin_one_iff ℂ _).1 hf
  have hroot : ∀ z : ℂˣ, starRingEnd ℂ (z : ℂ) = z → (p - X ^ (k + 1)).IsRoot (z : ℂ) := by
    intro z hz
    have h1 := h (scalarUnit ℂ z)
    rw [scalarUnit_apply, hz] at h1
    have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
    rw [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    field_simp at h1
    rw [pow_succ]
    linear_combination -h1
  have hzero : p - X ^ (k + 1) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + 1 : ℕ) : ℂ)) ?_ ?_
    · intro a b hab
      have := Nat.cast_injective (R := ℂ) hab
      omega
    · intro m
      have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact hroot (Units.mk0 _ hm) (by simp)
  have h2 := h (scalarUnit ℂ (Units.mk0 Complex.I Complex.I_ne_zero))
  rw [scalarUnit_apply, Units.val_mk0, Complex.conj_I, sub_eq_zero.1 hzero, eval_pow, eval_X,
    pow_succ, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (pow_ne_zero k Complex.I_ne_zero)] at h2
  exact Complex.I_ne_zero (by linear_combination (-1 / 2 : ℂ) * h2)

/-- Over an infinite field the function that is `1` at the unit element and `0` elsewhere is
not a regular function on `GL 1 K`. -/
theorem indicator_one_notMem_regularFunctions :
    Set.indicator ({1} : Set (GL (Fin 1) K)) (fun _ => (1 : K)) ∉
      regularFunctions (Fin 1) K := by
  intro hf
  obtain ⟨p, k, h⟩ := (mem_regularFunctions_fin_one_iff K _).1 hf
  have hinj : ∀ z : Kˣ, scalarUnit K z = 1 → z = 1 := by
    intro z hz
    have h1 := scalarUnit_apply z
    rw [hz] at h1
    exact Units.ext (by simpa using h1.symm)
  have hzero : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.Infinite.mono ?_ (Set.Finite.infinite_compl (Set.toFinite ({0, 1} : Set K)))
    intro z hz
    have hz0 : z ≠ 0 := fun h0 => hz (by simp [h0])
    have hz1 : z ≠ 1 := fun h1 => hz (by simp [h1])
    have h1 := h (scalarUnit K (Units.mk0 z hz0))
    rw [Set.indicator_of_notMem, scalarUnit_apply, Units.val_mk0] at h1
    · have h2 := h1.symm
      rw [div_eq_zero_iff] at h2
      exact h2.resolve_right (pow_ne_zero k hz0)
    · intro hmem
      exact hz1 (by simpa using congrArg Units.val (hinj _ hmem))
  have h2 := h 1
  rw [Set.indicator_of_mem (Set.mem_singleton _), hzero] at h2
  simp at h2

end RegularFunctions

section Zariski

/-- The set `Z` is closed for the topology `t`. -/
def IsClosedIn {X : Type*} (t : TopologicalSpace X) (Z : Set X) : Prop :=
  IsClosed[t] Z

/-- The set `s` is connected for the topology `t`. -/
def IsConnectedIn {X : Type*} (t : TopologicalSpace X) (s : Set X) : Prop :=
  @IsConnected X t s

variable (n : Type*) [Fintype n] [DecidableEq n] (K : Type*) [Field K] [Infinite K]

/-- The closed sets of the Zariski topology of `GL n K` are the common zero sets of sets of
regular functions. -/
theorem isClosedIn_zariskiTopology_iff (Z : Set (GL n K)) :
    IsClosedIn (zariskiTopology n K) Z ↔
      ∃ S : Set (GL n K → K), S ⊆ regularFunctions n K ∧ Z = {g | ∀ f ∈ S, f g = 0} := by
  change IsClosed[AlgebraicSet.zariskiTopology (regularFunctions n K)] Z ↔ _
  rw [AlgebraicSet.isClosed_iff]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨Subtype.val '' S, ?_, ?_⟩
    · rintro _ ⟨f, _, rfl⟩
      exact f.2
    · rw [hS]
      ext g
      constructor
      · rintro hg _ ⟨f, hf, rfl⟩
        exact hg f hf
      · intro hg f hf
        exact hg _ ⟨f, hf, rfl⟩
  · rintro ⟨S, hS, hU⟩
    refine ⟨{f | (f : GL n K → K) ∈ S}, ?_⟩
    rw [hU]
    ext g
    constructor
    · intro hg f hf
      exact hg _ hf
    · intro hg f hf
      exact hg ⟨f, hS hf⟩ hf

/-- The common zero set of a set of regular functions is closed for the Zariski topology. -/
theorem isClosedIn_setOf_forall_eq_zero (S : Set (GL n K → K))
    (hS : S ⊆ regularFunctions n K) :
    IsClosedIn (zariskiTopology n K) {g : GL n K | ∀ f ∈ S, f g = 0} :=
  (isClosedIn_zariskiTopology_iff n K _).2 ⟨S, hS, rfl⟩

/-- The closed sets of the Zariski topology of `GL n K` are the zero sets, in `GL n K`, of
finitely many polynomials in the matrix entries: the topology is induced from the affine space of
all matrices, and finitely many equations suffice. -/
theorem isClosedIn_zariskiTopology_iff_exists_finset (Z : Set (GL n K)) :
    IsClosedIn (zariskiTopology n K) Z ↔ ∃ S : Finset (MvPolynomial (n × n) K),
      Z = {g : GL n K | ∀ p ∈ S,
        MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p = 0} := by
  constructor
  · intro hZ
    obtain ⟨S₀, hS₀, rfl⟩ := (isClosedIn_zariskiTopology_iff n K Z).1 hZ
    obtain ⟨T, hT⟩ := (inferInstance : IsNoetherianRing (MvPolynomial (n × n) K)).noetherian
      (⨅ g : {g : GL n K | ∀ f ∈ S₀, f g = 0}, RingHom.ker
        (MvPolynomial.eval (fun q : n × n => ((g : GL n K) : Matrix n n K) q.1 q.2)))
    have hT' : Ideal.span (T : Set (MvPolynomial (n × n) K)) =
        ⨅ g : {g : GL n K | ∀ f ∈ S₀, f g = 0}, RingHom.ker
          (MvPolynomial.eval (fun q : n × n => ((g : GL n K) : Matrix n n K) q.1 q.2)) := hT
    refine ⟨T, Set.Subset.antisymm ?_ ?_⟩
    · intro g hg p hp
      have h1 : p ∈ Ideal.span (T : Set (MvPolynomial (n × n) K)) := Ideal.subset_span hp
      rw [hT', Ideal.mem_iInf] at h1
      exact RingHom.mem_ker.1 (h1 ⟨g, hg⟩)
    · intro g hg f hf
      obtain ⟨p, k, hp⟩ := (mem_regularFunctions_iff n K f).1 (hS₀ hf)
      have hpI : p ∈ Ideal.span (T : Set (MvPolynomial (n × n) K)) := by
        rw [hT', Ideal.mem_iInf]
        intro g'
        rw [RingHom.mem_ker]
        have h2 := hp g'
        rw [g'.2 f hf] at h2
        have hz : ((g' : GL n K) : Matrix n n K).det ^ k ≠ 0 :=
          pow_ne_zero k ((Matrix.isUnit_iff_isUnit_det _).mp (g' : GL n K).isUnit).ne_zero
        exact (div_eq_zero_iff.1 h2.symm).resolve_right hz
      have hker : Ideal.span (T : Set (MvPolynomial (n × n) K)) ≤ RingHom.ker
          (MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2)) :=
        Ideal.span_le.2 fun p hp => RingHom.mem_ker.2 (hg p hp)
      rw [hp g, RingHom.mem_ker.1 (hker hpI), zero_div]
  · rintro ⟨S, rfl⟩
    have h : {g : GL n K | ∀ p ∈ S,
        MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p = 0} =
        {g | ∀ f ∈ {f : GL n K → K | ∃ p ∈ S, f = fun g : GL n K =>
          MvPolynomial.eval (fun q : n × n => (g : Matrix n n K) q.1 q.2) p}, f g = 0} := by
      ext g
      constructor
      · rintro hg f ⟨p, hp, rfl⟩
        exact hg p hp
      · intro hg p hp
        exact hg _ ⟨p, hp, rfl⟩
    rw [h]
    refine isClosedIn_setOf_forall_eq_zero n K _ ?_
    rintro f ⟨p, _, rfl⟩
    exact eval_mem_regularFunctions n K p

/-- The matrices of determinant one form a closed set for the Zariski topology. -/
theorem isClosedIn_setOf_det_eq_one :
    IsClosedIn (zariskiTopology n K) {g : GL n K | (g : Matrix n n K).det = 1} := by
  have h : {g : GL n K | (g : Matrix n n K).det = 1} =
      {g | ∀ f ∈ ({(fun g : GL n K => (g : Matrix n n K).det) - 1} : Set (GL n K → K)),
        f g = 0} := by
    ext g
    simp [sub_eq_zero]
  rw [h]
  refine isClosedIn_setOf_forall_eq_zero n K _ ?_
  rintro f rfl
  exact sub_mem (det_mem_regularFunctions n K) (one_mem _)

/-- The invertible diagonal matrices form a closed set for the Zariski topology. -/
theorem isClosedIn_setOf_diagonal :
    IsClosedIn (zariskiTopology n K)
      {g : GL n K | ∀ i j : n, i ≠ j → (g : Matrix n n K) i j = 0} := by
  have h : {g : GL n K | ∀ i j : n, i ≠ j → (g : Matrix n n K) i j = 0} =
      {g | ∀ f ∈ {f : GL n K → K | ∃ i j : n, i ≠ j ∧
        f = fun g : GL n K => (g : Matrix n n K) i j}, f g = 0} := by
    ext g
    constructor
    · rintro hg f ⟨i, j, hij, rfl⟩
      exact hg i j hij
    · intro hg i j hij
      exact hg _ ⟨i, j, hij, rfl⟩
  rw [h]
  refine isClosedIn_setOf_forall_eq_zero n K _ ?_
  rintro f ⟨i, j, _, rfl⟩
  exact entry_mem_regularFunctions n K i j

/-- Points are closed for the Zariski topology. -/
theorem isClosedIn_singleton (g₀ : GL n K) : IsClosedIn (zariskiTopology n K) {g₀} := by
  have h : ({g₀} : Set (GL n K)) =
      {g | ∀ f ∈ {f : GL n K → K | ∃ i j : n,
        f = (fun g : GL n K => (g : Matrix n n K) i j) -
          fun _ => (g₀ : Matrix n n K) i j}, f g = 0} := by
    ext g
    constructor
    · rintro rfl f ⟨i, j, rfl⟩
      simp
    · intro hg
      refine Units.ext (Matrix.ext fun i j => ?_)
      have := hg _ ⟨i, j, rfl⟩
      exact sub_eq_zero.1 this
  rw [h]
  refine isClosedIn_setOf_forall_eq_zero n K _ ?_
  rintro f ⟨i, j, rfl⟩
  exact sub_mem (entry_mem_regularFunctions n K i j) (const_mem_regularFunctions n K _)

/-- A map of `GL n K` to itself that pulls regular functions back to regular functions is
continuous for the Zariski topology: the preimage of a closed set is closed. -/
theorem isClosedIn_preimage_of_comp_mem (φ : GL n K → GL n K)
    (hφ : ∀ f ∈ regularFunctions n K, (fun g : GL n K => f (φ g)) ∈ regularFunctions n K)
    (Z : Set (GL n K)) (hZ : IsClosedIn (zariskiTopology n K) Z) :
    IsClosedIn (zariskiTopology n K) (φ ⁻¹' Z) :=
  @IsClosed.preimage _ _ (zariskiTopology n K) (zariskiTopology n K) φ
    (AlgebraicSet.continuous_zariskiTopology_of_comp_mem _ _ φ hφ) Z hZ

/-- Right translations are continuous for the Zariski topology. -/
theorem isClosedIn_preimage_mul_right (h : GL n K) (Z : Set (GL n K))
    (hZ : IsClosedIn (zariskiTopology n K) Z) :
    IsClosedIn (zariskiTopology n K) ((fun g : GL n K => g * h) ⁻¹' Z) :=
  isClosedIn_preimage_of_comp_mem n K _ (comp_mul_right_mem_regularFunctions n K h) Z hZ

/-- Left translations are continuous for the Zariski topology. -/
theorem isClosedIn_preimage_mul_left (h : GL n K) (Z : Set (GL n K))
    (hZ : IsClosedIn (zariskiTopology n K) Z) :
    IsClosedIn (zariskiTopology n K) ((fun g : GL n K => h * g) ⁻¹' Z) :=
  isClosedIn_preimage_of_comp_mem n K _ (comp_mul_left_mem_regularFunctions n K h) Z hZ

/-- Inversion is continuous for the Zariski topology. -/
theorem isClosedIn_preimage_inv (Z : Set (GL n K)) (hZ : IsClosedIn (zariskiTopology n K) Z) :
    IsClosedIn (zariskiTopology n K) ((fun g : GL n K => g⁻¹) ⁻¹' Z) :=
  isClosedIn_preimage_of_comp_mem n K _ (comp_inv_mem_regularFunctions n K) Z hZ

/-- Regular functions on `GL n ℂ` are continuous for the usual topology. -/
theorem continuous_of_mem_regularFunctions (f : GL n ℂ → ℂ) (hf : f ∈ regularFunctions n ℂ) :
    Continuous f := by
  refine AlgebraicSet.continuous_of_mem_adjoin ?_ hf
  rintro f (⟨p, rfl⟩ | rfl)
  · exact Units.continuous_val.matrix_elem p.1 p.2
  · exact (Continuous.matrix_det Units.continuous_val).inv₀ fun g =>
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

/-- The usual topology of `GL n ℂ`, that of the invertible elements of the normed algebra of
matrices, is finer than the Zariski topology. -/
theorem le_zariskiTopology :
    (Units.instTopologicalSpaceUnits : TopologicalSpace (GL n ℂ)) ≤ zariskiTopology n ℂ :=
  AlgebraicSet.le_zariskiTopology_of_continuous _ _ (continuous_of_mem_regularFunctions n)

end Zariski

section FinOne

variable (K : Type*) [Field K] [Infinite K]

/-- Over an infinite field the Zariski topology of `GL 1 K` is the cofinite topology: the closed
sets are the whole group and its finite subsets. -/
theorem isClosedIn_zariskiTopology_fin_one_iff (Z : Set (GL (Fin 1) K)) :
    IsClosedIn (zariskiTopology (Fin 1) K) Z ↔ Z = Set.univ ∨ Z.Finite := by
  have hfin : ∀ f : regularFunctions (Fin 1) K, f ≠ 0 →
      (AlgebraicSet.zeroLocus (regularFunctions (Fin 1) K) {f}).Finite := by
    intro f hf
    obtain ⟨p, k, h⟩ := (mem_regularFunctions_fin_one_iff K _).1 f.2
    have hp : p ≠ 0 := by
      rintro rfl
      apply hf
      ext g
      simp [h g]
    refine Set.Finite.subset
      (Set.Finite.preimage AlgebraicSet.entry_injective.injOn
        (Polynomial.finite_setOfPred_isRoot hp)) ?_
    intro g hg
    have h1 : (f : GL (Fin 1) K → K) g = 0 := hg f rfl
    rw [h g, div_eq_zero_iff] at h1
    exact h1.resolve_right (pow_ne_zero k (AlgebraicSet.entry_ne_zero g))
  have hpt : ∀ g : GL (Fin 1) K,
      IsClosed[AlgebraicSet.zariskiTopology (regularFunctions (Fin 1) K)] ({g} : Set _) :=
    fun g => isClosedIn_singleton (Fin 1) K g
  have h := AlgebraicSet.isClosed_iff_finite_or_eq_univ (regularFunctions (Fin 1) K) hfin hpt Z
  change IsClosed[AlgebraicSet.zariskiTopology (regularFunctions (Fin 1) K)] Z ↔ _
  rw [h, or_comm]

/-- Over an infinite field the Zariski topology of `GL 1 K` is not discrete: no point is
open. -/
theorem not_isClosedIn_compl_singleton (g : GL (Fin 1) K) :
    ¬ IsClosedIn (zariskiTopology (Fin 1) K) {g}ᶜ := by
  intro h
  rcases (isClosedIn_zariskiTopology_fin_one_iff K _).1 h with h | h
  · have hg : g ∈ ({g}ᶜ : Set (GL (Fin 1) K)) := by
      rw [h]
      trivial
    exact hg rfl
  · apply AlgebraicSet.infinite_univ_fin_one K
    have := (Set.finite_singleton g).union h
    rwa [Set.union_compl_self] at this

/-- Over an infinite field `GL 1 K` is irreducible for the Zariski topology: it is not the union
of two proper closed subsets.  In particular the Zariski topology is not Hausdorff. -/
theorem eq_univ_of_isClosedIn_union (Z₁ Z₂ : Set (GL (Fin 1) K))
    (h₁ : IsClosedIn (zariskiTopology (Fin 1) K) Z₁)
    (h₂ : IsClosedIn (zariskiTopology (Fin 1) K) Z₂) (h : Z₁ ∪ Z₂ = Set.univ) :
    Z₁ = Set.univ ∨ Z₂ = Set.univ := by
  rcases (isClosedIn_zariskiTopology_fin_one_iff K Z₁).1 h₁ with h1 | h1
  · exact Or.inl h1
  rcases (isClosedIn_zariskiTopology_fin_one_iff K Z₂).1 h₂ with h2 | h2
  · exact Or.inr h2
  exfalso
  apply AlgebraicSet.infinite_univ_fin_one K
  rw [← h]
  exact h1.union h2

/-- The powers of `2` form a subgroup of `GL 1 ℂ` that is not closed for the Zariski topology:
it is infinite and does not contain `-1`. -/
theorem not_isClosedIn_zpowers_two :
    ¬ IsClosedIn (zariskiTopology (Fin 1) ℂ)
      (Subgroup.zpowers (scalarUnit ℂ (Units.mk0 2 two_ne_zero)) : Set (GL (Fin 1) ℂ)) := by
  intro h
  have hentry : ∀ m : ℤ, ((scalarUnit ℂ (Units.mk0 2 two_ne_zero) ^ m : GL (Fin 1) ℂ) :
      Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (2 : ℂ) ^ m := by
    intro m
    rw [← map_zpow, scalarUnit_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hinj : ∀ a b : ℤ, (2 : ℂ) ^ a = (2 : ℂ) ^ b → a = b := by
    intro a b hab
    have h1 : ‖(2 : ℂ) ^ a‖ = ‖(2 : ℂ) ^ b‖ := by rw [hab]
    rw [norm_zpow, norm_zpow, Complex.norm_ofNat] at h1
    exact zpow_right_injective₀ (by norm_num) (by norm_num) h1
  rcases (isClosedIn_zariskiTopology_fin_one_iff ℂ _).1 h with h0 | h0
  · have h1 : scalarUnit ℂ (Units.mk0 (-1) (neg_ne_zero.2 one_ne_zero)) ∉
        (Subgroup.zpowers (scalarUnit ℂ (Units.mk0 2 two_ne_zero)) : Set (GL (Fin 1) ℂ)) := by
      rintro ⟨m, hm⟩
      have h2 := congrArg (fun g : GL (Fin 1) ℂ => (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) hm
      simp only [hentry, scalarUnit_apply, Units.val_mk0] at h2
      have h3 : m = 0 := by
        have h4 : ‖(2 : ℂ) ^ m‖ = 1 := by rw [h2]; simp
        rw [norm_zpow, Complex.norm_ofNat] at h4
        exact zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)
          (by simpa using h4)
      rw [h3] at h2
      norm_num at h2
    rw [h0] at h1
    exact h1 trivial
  · have h1 : (Set.range fun m : ℤ => scalarUnit ℂ (Units.mk0 2 two_ne_zero) ^ m).Infinite := by
      refine Set.infinite_range_of_injective fun a b hab => ?_
      have h2 := congrArg (fun g : GL (Fin 1) ℂ => (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) hab
      simp only [hentry] at h2
      exact hinj a b h2
    exact h1 (h0.subset fun g ⟨m, hm⟩ => ⟨m, hm⟩)

end FinOne

section Reductive

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A reductive group is closed for the Zariski topology. -/
theorem IsReductive.isClosedIn (G : Subgroup (GL n ℂ)) (h : IsReductive G) :
    IsClosedIn (zariskiTopology n ℂ) (G : Set (GL n ℂ)) :=
  h.1

/-- A Zariski closed subgroup of `GL n ℂ` whose only unipotent element is the unit matrix is
reductive. -/
theorem isReductive_of_unipotent_eq_one (G : Subgroup (GL n ℂ))
    (hG : IsClosedIn (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (h : ∀ u ∈ G, IsNilpotent ((u : Matrix n n ℂ) - 1) → u = 1) : IsReductive G := by
  refine ⟨hG, ?_⟩
  intro N hNG _ _ _ hN
  exact (Subgroup.eq_bot_iff_forall N).2 fun u hu => h u (hNG hu) (hN u hu)

/-- The trivial subgroup of `GL n ℂ` is reductive. -/
theorem isReductive_bot : IsReductive (⊥ : Subgroup (GL n ℂ)) :=
  isReductive_of_unipotent_eq_one ⊥ (isClosedIn_singleton n ℂ 1)
    fun _ hu _ => Subgroup.mem_bot.1 hu

/-- The diagonal torus of `GL n ℂ`: the invertible diagonal matrices. -/
def diagonalTorus (n : Type*) [Fintype n] [DecidableEq n] : Subgroup (GL n ℂ) where
  carrier := {g | ∀ i j : n, i ≠ j → (g : Matrix n n ℂ) i j = 0}
  mul_mem' := by
    intro g h hg hh i j hij
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik
      rw [hh i j hij, mul_zero]
    · rw [hg i k hik, zero_mul]
  one_mem' := fun i j hij => Matrix.one_apply_ne hij
  inv_mem' := by
    intro g hg i j hij
    have hgd : (g : Matrix n n ℂ) = Matrix.diagonal fun i => (g : Matrix n n ℂ) i i := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab, hg a b hab]
    rw [Matrix.coe_units_inv, hgd, Matrix.inv_diagonal, Matrix.diagonal_apply_ne _ hij]

/-- The diagonal torus of `GL n ℂ` is reductive. -/
theorem isReductive_diagonalTorus : IsReductive (diagonalTorus n) :=
  isReductive_of_unipotent_eq_one _ (isClosedIn_setOf_diagonal n ℂ)
    fun u hu hn => AlgebraicSet.eq_one_of_diagonal_of_isNilpotent u hu hn

/-- The elementary matrix `1 + c E_kl`, for `k ≠ l`, as an invertible matrix. -/
def transvectionUnit (k l : n) (hkl : k ≠ l) (c : ℂ) : GL n ℂ where
  val := Matrix.transvection k l c
  inv := Matrix.transvection k l (-c)
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same k l hkl, add_neg_cancel,
      Matrix.transvection_zero]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same k l hkl, neg_add_cancel,
      Matrix.transvection_zero]

/-- A Zariski closed subgroup of `GL n ℂ` that contains the elementary matrices `1 + E_kl`,
`k ≠ l`, is reductive: a group of unipotent matrices that these matrices normalise is
trivial. -/
theorem isReductive_of_transvectionUnit_mem (G : Subgroup (GL n ℂ))
    (hG : IsClosedIn (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (h : ∀ (k l : n) (hkl : k ≠ l), transvectionUnit k l hkl 1 ∈ G) : IsReductive G := by
  refine ⟨hG, ?_⟩
  intro N _ hnorm _ _ hN
  refine (Subgroup.eq_bot_iff_forall N).2 fun u hu => ?_
  have htr : ∀ v ∈ N, ((v : Matrix n n ℂ) - 1).trace = 0 := fun v hv =>
    (Matrix.isNilpotent_trace_of_isNilpotent (hN v hv)).eq_zero
  refine AlgebraicSet.eq_one_of_diagonal_of_isNilpotent u (fun l k hlk => ?_) (hN u hu)
  have hkl : k ≠ l := fun hkl => hlk hkl.symm
  have hu1 : (u : Matrix n n ℂ) = 1 + ((u : Matrix n n ℂ) - 1) := by abel
  have hEE : Matrix.single k l (1 : ℂ) * Matrix.single k l (1 : ℂ) = 0 :=
    Matrix.single_mul_single_of_ne 1 k l k hlk 1
  have hv := hnorm _ (h k l hkl) u hu
  have hY : ((transvectionUnit k l hkl 1 * u * (transvectionUnit k l hkl 1)⁻¹ : GL n ℂ) :
      Matrix n n ℂ) - 1 = ((u : Matrix n n ℂ) - 1) +
        Matrix.single k l 1 * ((u : Matrix n n ℂ) - 1) -
        ((u : Matrix n n ℂ) - 1) * Matrix.single k l 1 -
        Matrix.single k l 1 * ((u : Matrix n n ℂ) - 1) * Matrix.single k l 1 := by
    change (1 + Matrix.single k l (1 : ℂ)) * (u : Matrix n n ℂ) *
      (1 + Matrix.single k l (-1 : ℂ)) - 1 = _
    rw [← Matrix.single_neg, hu1]
    generalize (u : Matrix n n ℂ) - 1 = X
    have e : (1 + Matrix.single k l (1 : ℂ)) * (1 + X) * (1 + -Matrix.single k l (1 : ℂ)) - 1 =
        1 + X - 1 + Matrix.single k l 1 * (1 + X - 1) - (1 + X - 1) * Matrix.single k l 1 -
          Matrix.single k l 1 * (1 + X - 1) * Matrix.single k l 1 -
          Matrix.single k l (1 : ℂ) * Matrix.single k l (1 : ℂ) := by
      noncomm_ring
    rw [e, hEE, sub_zero]
  have huv : ((u * (transvectionUnit k l hkl 1 * u * (transvectionUnit k l hkl 1)⁻¹) : GL n ℂ) :
      Matrix n n ℂ) - 1 = ((u : Matrix n n ℂ) - 1) +
        (((transvectionUnit k l hkl 1 * u * (transvectionUnit k l hkl 1)⁻¹ : GL n ℂ) :
          Matrix n n ℂ) - 1) +
        ((u : Matrix n n ℂ) - 1) *
          (((transvectionUnit k l hkl 1 * u * (transvectionUnit k l hkl 1)⁻¹ : GL n ℂ) :
            Matrix n n ℂ) - 1) := by
    rw [Units.val_mul]
    noncomm_ring
  have h1 := htr _ (N.mul_mem hu hv)
  rw [huv, Matrix.trace_add, Matrix.trace_add, htr u hu, htr _ hv, zero_add, zero_add, hY] at h1
  have hXX : (((u : Matrix n n ℂ) - 1) * ((u : Matrix n n ℂ) - 1)).trace = 0 := by
    rw [← pow_two]
    exact (Matrix.isNilpotent_trace_of_isNilpotent ((hN u hu).pow_succ 1)).eq_zero
  have hEXE : Matrix.single k l (1 : ℂ) * ((u : Matrix n n ℂ) - 1) * Matrix.single k l 1 =
      Matrix.single k l (((u : Matrix n n ℂ) - 1) l k) := by
    rw [Matrix.single_mul_mul_single]
    simp
  have hXs : (((u : Matrix n n ℂ) - 1) *
      Matrix.single k l (((u : Matrix n n ℂ) - 1) l k)).trace =
      ((u : Matrix n n ℂ) - 1) l k * ((u : Matrix n n ℂ) - 1) l k := by
    rw [Matrix.trace_mul_comm, Matrix.trace, Finset.sum_eq_single k]
    · rw [Matrix.diag_apply, Matrix.single_mul_apply_same]
    · intro a _ hak
      rw [Matrix.diag_apply, Matrix.single_mul_apply_of_ne _ _ _ _ _ hak]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hcomm : (((u : Matrix n n ℂ) - 1) * (Matrix.single k l 1 * ((u : Matrix n n ℂ) - 1))).trace =
      (((u : Matrix n n ℂ) - 1) * (((u : Matrix n n ℂ) - 1) * Matrix.single k l 1)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [mul_sub, mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hXX,
    hcomm, hEXE, hXs] at h1
  have h2 : ((u : Matrix n n ℂ) - 1) l k * ((u : Matrix n n ℂ) - 1) l k = 0 := by
    linear_combination -h1
  have h3 := mul_self_eq_zero.1 h2
  rw [Matrix.sub_apply, Matrix.one_apply_ne hlk, sub_zero] at h3
  exact h3

/-- The whole group `GL n ℂ` is reductive. -/
theorem isReductive_top : IsReductive (⊤ : Subgroup (GL n ℂ)) :=
  isReductive_of_transvectionUnit_mem ⊤
    (by rw [Subgroup.coe_top]; exact @isClosed_univ _ (zariskiTopology n ℂ))
    fun _ _ _ => Subgroup.mem_top _

/-- The special linear group, the matrices of determinant one, is a reductive subgroup of
`GL n ℂ`. -/
theorem isReductive_ker_det :
    IsReductive (Matrix.GeneralLinearGroup.det : GL n ℂ →* ℂˣ).ker := by
  refine isReductive_of_transvectionUnit_mem _ ?_ fun k l hkl => ?_
  · have h : (((Matrix.GeneralLinearGroup.det : GL n ℂ →* ℂˣ).ker : Subgroup (GL n ℂ)) :
        Set (GL n ℂ)) = {g : GL n ℂ | (g : Matrix n n ℂ).det = 1} := by
      ext g
      rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff]
      rfl
    rw [h]
    exact isClosedIn_setOf_det_eq_one n ℂ
  · rw [MonoidHom.mem_ker, Units.ext_iff]
    exact Matrix.det_transvection_of_ne k l hkl 1

/-- A conjugate of a reductive subgroup of `GL n ℂ` is reductive. -/
theorem isReductive_map_conj (P : GL n ℂ) (G : Subgroup (GL n ℂ)) (h : IsReductive G) :
    IsReductive (G.map (MulAut.conj P).toMonoidHom) := by
  have hreg : ∀ (Q : GL n ℂ) (f : GL n ℂ → ℂ), f ∈ regularFunctions n ℂ →
      (fun g : GL n ℂ => f (Q * g * Q⁻¹)) ∈ regularFunctions n ℂ := fun Q f hf =>
    comp_mul_left_mem_regularFunctions n ℂ Q _ (comp_mul_right_mem_regularFunctions n ℂ Q⁻¹ f hf)
  have hmap : ∀ (H : Subgroup (GL n ℂ)) (Q : GL n ℂ),
      ((H.map (MulAut.conj Q).toMonoidHom : Subgroup (GL n ℂ)) : Set (GL n ℂ)) =
        (fun g : GL n ℂ => Q⁻¹ * g * Q⁻¹⁻¹) ⁻¹' (H : Set (GL n ℂ)) := by
    intro H Q
    ext g
    rw [SetLike.mem_coe, Subgroup.mem_map, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [mul_assoc] using hx
    · intro hg
      exact ⟨_, hg, by simp [mul_assoc]⟩
  refine ⟨?_, ?_⟩
  · rw [hmap]
    exact isClosedIn_preimage_of_comp_mem n ℂ _ (hreg P⁻¹) _ h.1
  · intro N hNG hnorm hNc hNconn hNu
    have h1 := h.2 (N.map (MulAut.conj P⁻¹).toMonoidHom) ?_ ?_ ?_ ?_ ?_
    · exact (Subgroup.map_eq_bot_iff_of_injective N (MulAut.conj P⁻¹).injective).1 h1
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨x, hx, hxu⟩ := hNG hu
      rw [← hxu]
      simpa [mul_assoc] using hx
    · rintro g hg _ ⟨u, hu, rfl⟩
      refine ⟨(P * g * P⁻¹) * u * (P * g * P⁻¹)⁻¹, hnorm _ ⟨g, hg, rfl⟩ u hu, ?_⟩
      simp [mul_assoc]
    · rw [hmap]
      exact isClosedIn_preimage_of_comp_mem n ℂ _ (hreg P⁻¹⁻¹) _ hNc
    · rw [Subgroup.coe_map]
      exact @IsConnected.image _ _ (zariskiTopology n ℂ) (zariskiTopology n ℂ) _ hNconn _
        (@Continuous.continuousOn _ _ (zariskiTopology n ℂ) (zariskiTopology n ℂ) _ _
          (AlgebraicSet.continuous_zariskiTopology_of_comp_mem _ _ _ (hreg P⁻¹)))
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨m, hm⟩ := hNu u hu
      refine ⟨m, ?_⟩
      have e : ((MulAut.conj P⁻¹ u : GL n ℂ) : Matrix n n ℂ) - 1 =
          ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) * ((u : Matrix n n ℂ) - 1) *
            (((P⁻¹)⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
        have h1 : ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) * (((P⁻¹)⁻¹ : GL n ℂ) : Matrix n n ℂ) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [MulAut.conj_apply, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, h1]
      change (((MulAut.conj P⁻¹ u : GL n ℂ) : Matrix n n ℂ) - 1) ^ m = 0
      rw [e, Units.conj_pow, hm, mul_zero, zero_mul]

/-- The group of the upper triangular unipotent matrices `!![1, a; 0, 1]` in `GL 2 ℂ`. -/
def upperUnipotentGroup : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1}
  mul_mem' := by
    intro g h hg hh
    obtain ⟨a, rfl⟩ := (AlgebraicSet.mem_setOf_upperUnipotent_iff g).1 hg
    obtain ⟨b, rfl⟩ := (AlgebraicSet.mem_setOf_upperUnipotent_iff h).1 hh
    exact (AlgebraicSet.mem_setOf_upperUnipotent_iff _).2
      ⟨a + b, AlgebraicSet.upperUnipotent_mul a b⟩
  one_mem' := (AlgebraicSet.mem_setOf_upperUnipotent_iff _).2
    ⟨0, AlgebraicSet.upperUnipotent_zero.symm⟩
  inv_mem' := by
    intro g hg
    obtain ⟨a, rfl⟩ := (AlgebraicSet.mem_setOf_upperUnipotent_iff g).1 hg
    exact (AlgebraicSet.mem_setOf_upperUnipotent_iff _).2 ⟨-a, AlgebraicSet.upperUnipotent_inv a⟩

/-- The group `GL 2 ℂ` contains a nontrivial subgroup of unipotent matrices that is closed and
connected for the Zariski topology, the upper triangular unipotent matrices; it is not normal. -/
theorem upperUnipotentGroup_not_normal :
    IsClosedIn (zariskiTopology (Fin 2) ℂ) (upperUnipotentGroup : Set (GL (Fin 2) ℂ)) ∧
      IsConnectedIn (zariskiTopology (Fin 2) ℂ) (upperUnipotentGroup : Set (GL (Fin 2) ℂ)) ∧
      (∀ u ∈ upperUnipotentGroup, IsNilpotent ((u : Matrix (Fin 2) (Fin 2) ℂ) - 1)) ∧
      upperUnipotentGroup ≠ ⊥ ∧
      ∃ g : GL (Fin 2) ℂ, ∃ u ∈ upperUnipotentGroup, g * u * g⁻¹ ∉ upperUnipotentGroup := by
  have h1 : AlgebraicSet.upperUnipotent 1 ∈ upperUnipotentGroup :=
    (AlgebraicSet.mem_setOf_upperUnipotent_iff _).2 ⟨1, rfl⟩
  refine ⟨AlgebraicSet.isClosed_zariskiTopology_setOf_upperUnipotent (regularFunctions (Fin 2) ℂ)
      (entry_mem_regularFunctions (Fin 2) ℂ),
    AlgebraicSet.isConnected_zariskiTopology_of_le (regularFunctions (Fin 2) ℂ)
      (le_zariskiTopology (Fin 2)) AlgebraicSet.isConnected_setOf_upperUnipotent,
    fun u hu => ?_, fun h => ?_, AlgebraicSet.swapUnit, _, h1,
    AlgebraicSet.swapUnit_mul_upperUnipotent_one_mul_inv_notMem⟩
  · obtain ⟨a, rfl⟩ := (AlgebraicSet.mem_setOf_upperUnipotent_iff u).1 hu
    exact AlgebraicSet.isNilpotent_upperUnipotent_sub_one a
  · rw [h, Subgroup.mem_bot] at h1
    exact AlgebraicSet.upperUnipotent_one_ne_one h1

/-- The group of the upper triangular unipotent matrices of `GL 2 ℂ` is not reductive: it is
Zariski closed, connected, normal in itself and unipotent, and it is not trivial. -/
theorem not_isReductive_upperUnipotentGroup : ¬ IsReductive upperUnipotentGroup := by
  intro h
  obtain ⟨hc, hconn, hu, hne, -⟩ := upperUnipotentGroup_not_normal
  exact hne (h.2 upperUnipotentGroup le_rfl
    (fun g hg u hu => upperUnipotentGroup.mul_mem (upperUnipotentGroup.mul_mem hg hu)
      (upperUnipotentGroup.inv_mem hg)) hc hconn hu)

/-- The group of the invertible upper triangular matrices in `GL 2 ℂ`. -/
def upperTriangularGroup : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
  mul_mem' := by
    intro g h hg hh
    have hg' : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hg
    have hh' : (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hh
    change ((g * h : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg', hh', zero_mul, mul_zero,
      add_zero]
  one_mem' := by
    change ((1 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    rw [Units.val_one, Matrix.one_apply_ne (by decide)]
  inv_mem' := by
    intro g hg
    have hg' : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hg
    change ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.smul_apply]
    simp [hg']

/-- The group of the invertible upper triangular matrices of `GL 2 ℂ` is not reductive: the
upper triangular unipotent matrices form a nontrivial normal subgroup of it that is Zariski
closed, connected and unipotent. -/
theorem not_isReductive_upperTriangularGroup : ¬ IsReductive upperTriangularGroup := by
  intro h
  obtain ⟨hc, hconn, hu, hne, -⟩ := upperUnipotentGroup_not_normal
  refine hne (h.2 upperUnipotentGroup (fun u hu => hu.2.1) ?_ hc hconn hu)
  intro g hg u hu
  obtain ⟨a, rfl⟩ := (AlgebraicSet.mem_setOf_upperUnipotent_iff u).1 hu
  have hg' : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hg
  have hi' : ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    upperTriangularGroup.inv_mem hg
  have hmul := congrArg Units.val (mul_inv_cancel g)
  rw [Units.val_mul, Units.val_one] at hmul
  have h00 := congrFun (congrFun hmul 0) 0
  have h11 := congrFun (congrFun hmul 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two, hi', mul_zero, add_zero, Matrix.one_apply_eq] at h00
  rw [Matrix.mul_apply, Fin.sum_univ_two, hg', zero_mul, zero_add, Matrix.one_apply_eq] at h11
  rw [Matrix.coe_units_inv] at hi' h00 h11
  refine ⟨?_, ?_, ?_⟩
  · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.coe_units_inv]
    simp [AlgebraicSet.upperUnipotent, hi', h00]
  · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.coe_units_inv]
    simp [AlgebraicSet.upperUnipotent, hg', hi']
  · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.coe_units_inv]
    simp [AlgebraicSet.upperUnipotent, hg', h11]

/-- Every Zariski closed subgroup of `GL 1 ℂ` is reductive: a unipotent matrix of size one is
the unit matrix. -/
theorem isReductive_of_isClosedIn_fin_one (G : Subgroup (GL (Fin 1) ℂ))
    (hG : IsClosedIn (zariskiTopology (Fin 1) ℂ) (G : Set (GL (Fin 1) ℂ))) : IsReductive G :=
  isReductive_of_unipotent_eq_one G hG fun u _ hn =>
    AlgebraicSet.eq_one_of_diagonal_of_isNilpotent u
      (fun i j hij => (hij (Subsingleton.elim i j)).elim) hn

/-- A reductive group need not be connected: the group `{1, -1}` in `GL 1 ℂ` is reductive, and
it is not connected for the Zariski topology. -/
theorem isReductive_zpowers_neg_one :
    IsReductive (Subgroup.zpowers (scalarUnit ℂ (-1))) ∧
      ¬ IsConnectedIn (zariskiTopology (Fin 1) ℂ)
        (Subgroup.zpowers (scalarUnit ℂ (-1)) : Set (GL (Fin 1) ℂ)) := by
  have hs2 : scalarUnit ℂ (-1) * scalarUnit ℂ (-1) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  have hs1 : scalarUnit ℂ (-1) ≠ 1 := by
    intro h
    have h1 := scalarUnit_apply (-1 : ℂˣ)
    rw [h] at h1
    norm_num at h1
  have hmem : ∀ g ∈ Subgroup.zpowers (scalarUnit ℂ (-1)), g = 1 ∨ g = scalarUnit ℂ (-1) := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
    · left
      change scalarUnit ℂ (-1) ^ (2 * k) = 1
      rw [_root_.zpow_mul, zpow_two, hs2, _root_.one_zpow]
    · right
      change scalarUnit ℂ (-1) ^ (2 * k + 1) = scalarUnit ℂ (-1)
      rw [_root_.zpow_add, _root_.zpow_mul, zpow_two, hs2, _root_.one_zpow, one_mul, zpow_one]
  have hfin : (Subgroup.zpowers (scalarUnit ℂ (-1)) : Set (GL (Fin 1) ℂ)).Finite :=
    (Set.toFinite {1, scalarUnit ℂ (-1)}).subset fun g hg => by
      rcases hmem g hg with rfl | rfl <;> simp
  refine ⟨isReductive_of_isClosedIn_fin_one _
    ((isClosedIn_zariskiTopology_fin_one_iff ℂ _).2 (Or.inr hfin)), fun hconn => ?_⟩
  obtain ⟨x, -, hx1, hxs⟩ := (@isPreconnected_closed_iff _ (zariskiTopology (Fin 1) ℂ) _).1
    hconn.2 {1} {scalarUnit ℂ (-1)} (isClosedIn_singleton (Fin 1) ℂ 1)
    (isClosedIn_singleton (Fin 1) ℂ _) (fun g hg => hmem g hg)
    ⟨1, Subgroup.one_mem _, rfl⟩ ⟨_, Subgroup.mem_zpowers _, rfl⟩
  exact hs1 (hxs.symm.trans hx1)

/-- The subgroup of `GL 1 ℂ` of the powers of `2` is not reductive: it is not closed for the
Zariski topology. -/
theorem not_isReductive_zpowers_two :
    ¬ IsReductive (Subgroup.zpowers (scalarUnit ℂ (Units.mk0 2 two_ne_zero))) :=
  fun h => not_isClosedIn_zpowers_two (IsReductive.isClosedIn _ h)

/-- A unipotent matrix lies on a curve in `GL n ℂ` that is given by polynomials and passes through
its powers at the natural numbers. -/
theorem exists_polynomial_curve (u : GL n ℂ) (hu : IsNilpotent ((u : Matrix n n ℂ) - 1)) :
    ∃ (P : n × n → ℂ[X]) (γ : ℂ → GL n ℂ), (∀ t q, (γ t : Matrix n n ℂ) q.1 q.2 = (P q).eval t) ∧
      ∀ k : ℕ, γ k = u ^ k := by
  obtain ⟨m, hm⟩ := hu
  let x : Matrix n n ℂ := u - 1
  let M : ℂ → Matrix n n ℂ := fun t =>
    ∑ k ∈ Finset.range m, ((descPochhammer ℂ (k + 1)).eval t / (k + 1).factorial) • x ^ k
  have hx : ∀ t, IsUnit (1 + x * M t) := fun t =>
    IsNilpotent.isUnit_one_add (Commute.isNilpotent_mul_right (Commute.sum_right _ _ _ fun k _ =>
      ((Commute.refl x).pow_right k).smul_right _) ⟨m, hm⟩)
  refine ⟨fun q => C ((1 : Matrix n n ℂ) q.1 q.2) + ∑ k ∈ Finset.range m,
    C ((x ^ (k + 1)) q.1 q.2 / (k + 1).factorial) * descPochhammer ℂ (k + 1),
    fun t => (hx t).unit, fun t q => ?_, fun k => Units.ext ?_⟩
  · rw [IsUnit.unit_spec]
    simp only [M, Finset.mul_sum, Matrix.add_apply, Matrix.sum_apply, eval_add, eval_C,
      eval_finsetSum, eval_mul, mul_smul_comm, ← pow_succ', Matrix.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · have h1 : (u : Matrix n n ℂ) = x + 1 := by simp [x]
    have h2 : ∀ j, (descPochhammer ℂ j).eval (k : ℂ) / j.factorial = k.choose j := fun j => by
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 j.factorial_ne_zero)]
    have h3 : 1 + x * M k = ∑ j ∈ Finset.range (m + 1), (k.choose j : ℂ) • x ^ j := by
      rw [Finset.sum_range_succ', add_comm]
      simp [M, Finset.mul_sum, h2, ← pow_succ']
    rw [IsUnit.unit_spec, Units.val_pow_eq_pow_val, h1, (Commute.one_right x).add_pow, h3]
    have hN : k + 1 ≤ m + 1 + k := by lia
    have hN' : m + 1 ≤ m + 1 + k := Nat.le_add_right _ _
    refine (Finset.sum_subset (Finset.range_mono hN') fun j _ hj => ?_).trans
      ((Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm.trans
        (Finset.sum_congr rfl fun j _ => ?_))
    · rw [Finset.mem_range, not_lt] at hj
      rw [pow_eq_zero_of_le (Nat.le_of_succ_le hj) hm, smul_zero]
    · rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_smul]
    · rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

/-- A curve in `GL n ℂ` given by polynomials that meets a Zariski closed set at infinitely many
times stays in it. -/
theorem mem_of_infinite {P : n × n → ℂ[X]} {γ : ℂ → GL n ℂ}
    (hγ : ∀ t q, (γ t : Matrix n n ℂ) q.1 q.2 = (P q).eval t) {Z : Set (GL n ℂ)}
    (hZ : IsClosedIn (zariskiTopology n ℂ) Z) (h : {t | γ t ∈ Z}.Infinite) (t : ℂ) : γ t ∈ Z := by
  obtain ⟨S, rfl⟩ := (isClosedIn_zariskiTopology_iff_exists_finset n ℂ Z).1 hZ
  have he : ∀ p s, MvPolynomial.eval (fun q : n × n => (γ s : Matrix n n ℂ) q.1 q.2) p =
      (MvPolynomial.aeval P p).eval s := fun p s => by
    simp only [hγ]
    induction p using MvPolynomial.induction_on <;> simp_all
  intro p hp
  have h0 : {s | (MvPolynomial.aeval P p).IsRoot s}.Infinite := by
    refine h.mono ?_
    intro s hs
    exact (he p s).symm.trans (hs p hp)
  rw [he, eq_zero_of_infinite_isRoot _ h0, eval_zero]

/-- A Zariski closed group of unipotent matrices is connected. -/
theorem isConnectedIn_of_isNilpotent (N : Subgroup (GL n ℂ))
    (hN : IsClosedIn (zariskiTopology n ℂ) (N : Set (GL n ℂ)))
    (hu : ∀ u ∈ N, IsNilpotent ((u : Matrix n n ℂ) - 1)) :
    IsConnectedIn (zariskiTopology n ℂ) (N : Set (GL n ℂ)) := by
  have key : ∀ Z₁ Z₂ : Set (GL n ℂ), IsClosedIn (zariskiTopology n ℂ) Z₁ →
      IsClosedIn (zariskiTopology n ℂ) Z₂ → (N : Set (GL n ℂ)) ⊆ Z₁ ∪ Z₂ → 1 ∈ Z₁ →
        ∀ u ∈ N, u ∈ Z₂ → ((N : Set (GL n ℂ)) ∩ (Z₁ ∩ Z₂)).Nonempty := by
    intro Z₁ Z₂ h₁ h₂ h h1 u hu' h2
    obtain ⟨P, γ, hγ, hk⟩ := exists_polynomial_curve u (hu u hu')
    have h0 : γ 0 = 1 := by simpa using hk 0
    have h1' : γ 1 = u := by simpa using hk 1
    have hN' : {t | γ t ∈ (N : Set (GL n ℂ))}.Infinite := by
      refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
      rintro _ ⟨k, rfl⟩
      rw [Set.mem_ofPred_eq, hk]
      exact N.pow_mem hu' k
    have hmem := mem_of_infinite hγ hN hN'
    have hcov : ({t | γ t ∈ Z₁} ∪ {t | γ t ∈ Z₂}).Infinite :=
      Set.infinite_univ.mono fun t _ => h (hmem t)
    rcases Set.infinite_union.1 hcov with hi | hi
    · exact ⟨u, hu', h1' ▸ mem_of_infinite hγ h₁ hi 1, h2⟩
    · exact ⟨1, N.one_mem, h1, h0 ▸ mem_of_infinite hγ h₂ hi 0⟩
  refine ⟨⟨1, N.one_mem⟩, (@isPreconnected_closed_iff _ (zariskiTopology n ℂ) _).2 ?_⟩
  rintro Z₁ Z₂ h₁ h₂ h ⟨v, hv, hv₁⟩ ⟨u, hu', hu₂⟩
  rcases h N.one_mem with h1 | h1
  · exact key Z₁ Z₂ h₁ h₂ h h1 u hu' hu₂
  · rw [Set.inter_comm Z₁]
    exact key Z₂ Z₁ h₂ h₁ (Set.union_comm Z₁ Z₂ ▸ h) h1 v hv hv₁

/-- The connectedness in the definition can be omitted: a Zariski closed subgroup of `GL n ℂ` is
reductive exactly when it has no nontrivial closed normal subgroup of unipotent matrices. -/
theorem isReductive_iff_forall_isNilpotent (G : Subgroup (GL n ℂ)) :
    IsReductive G ↔ IsClosedIn (zariskiTopology n ℂ) (G : Set (GL n ℂ)) ∧
      ∀ N : Subgroup (GL n ℂ), N ≤ G → (∀ g ∈ G, ∀ u ∈ N, g * u * g⁻¹ ∈ N) →
        IsClosedIn (zariskiTopology n ℂ) (N : Set (GL n ℂ)) →
          (∀ u ∈ N, IsNilpotent ((u : Matrix n n ℂ) - 1)) → N = ⊥ :=
  and_congr_right fun _ => forall_congr' fun N => forall₃_congr fun _ _ hc =>
    ⟨fun h hu => h (isConnectedIn_of_isNilpotent N hc hu) hu, fun h _ => h⟩

/-- The three notions of a reductive group agree.  Let the functions on a smooth affine group over
`ℂ` be generated by the entries of a matrix `c` that is multiplicative on points.  Its values are a
reductive group of matrices exactly when the functor of points is reductive, and exactly when the
Hopf algebra of functions is. -/
theorem isReductive_pointGroup_iff {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.Smooth ℂ H]
    {m : ℕ} {c : Matrix (Fin m) (Fin m) H} (hc : HopfPoint.IsPointMatrix c) :
    (IsReductive hc.pointGroup ↔ AlgebraicGroup.IsReductive (AffineGroup.points ℂ H)) ∧
      (IsReductive hc.pointGroup ↔ HopfAlgebra.IsReductive ℂ H) :=
  have h := (Checks.ReductivePoints.isReductive_points_iff hc).symm
  ⟨h, h.trans AlgebraicGroup.GroupRepresentationSanity.isReductive_points_iff_hopfAlgebra⟩

end Reductive

end LinearAlgebraicGroup.BasicSanity
