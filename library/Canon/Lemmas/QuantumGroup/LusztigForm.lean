/-
Basic lemmas on the skew derivations and Lusztig's form of the free algebra.
-/
import Canon.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.BarField

/-!
# Lemmas on Lusztig's form on the free algebra

The defining rules of `_i r`, `r_i` and of the form as identities on all elements, the commutation
of `_i r` with `r_j` and with the twists `τ_j`, the symmetry of the form, and the stability of
its radical under left and right multiplication, under `_i r`, `r_i` and `τ_i`.
-/

namespace QuantumGroup
namespace LusztigFree

open FreeAlgebra

variable {I : Type*} (C : CartanDatum I)

/-- The monomial of the empty word is `1`. -/
theorem word_nil : word ([] : List I) = 1 := by simp [word]

/-- The monomial of `j :: w` is `θ_j` times the monomial of `w`. -/
theorem word_cons (j : I) (w : List I) : word (j :: w) = ι (RatFunc ℚ) j * word w := by
  simp [word]

/-- The monomial of a concatenation is the product of the monomials. -/
theorem word_append (u w : List I) : word (u ++ w) = word u * word w := by
  simp [word]

/-- The basis of the free algebra indexed by the free monoid consists of the monomials. -/
theorem basisFreeMonoid_eq_word (w : FreeMonoid I) :
    FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I w = word (FreeMonoid.toList w) := by
  unfold FreeAlgebra.basisFreeMonoid
  simp [word, equivMonoidAlgebraFreeMonoid, FreeMonoid.lift_apply]

/-- Two linear maps on the free algebra that agree on all monomials are equal. -/
theorem linearMap_ext_word {M : Type*} [AddCommMonoid M] [Module (RatFunc ℚ) M]
    {f g : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] M} (h : ∀ w : List I, f (word w) = g (word w)) :
    f = g := by
  refine (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).ext fun w => ?_
  rw [basisFreeMonoid_eq_word]
  exact h _

/-- Induction principle: a property of elements of the free algebra that holds for monomials and
is stable under sums and scalar multiples holds everywhere. -/
theorem induction_word {P : FreeAlgebra (RatFunc ℚ) I → Prop} (hw : ∀ w : List I, P (word w))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : RatFunc ℚ) x, P x → P (a • x))
    (x : FreeAlgebra (RatFunc ℚ) I) : P x := by
  have h0 : P 0 := by simpa using hsmul 0 _ (hw [])
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).mem_span x
  refine Submodule.span_induction (p := fun x _ => P x) ?_ h0 (fun x y _ _ => hadd x y)
    (fun a x _ => hsmul a x) this
  rintro _ ⟨w, rfl⟩
  rw [basisFreeMonoid_eq_word]
  exact hw _

/-- On a monomial, `_i r` is given by the recursion `derWord`. -/
theorem der_word (i : I) (w : List I) : der C i (word w) = derWord C i w := by
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => derWord C i (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [basisFreeMonoid_eq_word] at this
  exact this

/-- On a monomial, `r_i` is given by the recursion `derRightWord`. -/
theorem derRight_word (i : I) (w : List I) : derRight C i (word w) = derRightWord C i w := by
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => derRightWord C i (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [basisFreeMonoid_eq_word] at this
  exact this

/-- Against a monomial in the first variable, the form is the functional `formWord`. -/
theorem form_word (w : List I) : form C (word w) = formWord C w := by
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => formWord C (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [basisFreeMonoid_eq_word] at this
  exact this

/-- `_i r (1) = 0`. -/
@[simp] theorem der_one (i : I) : der C i 1 = 0 := by
  rw [← word_nil, der_word]; rfl

/-- `r_i (1) = 0`. -/
@[simp] theorem derRight_one (i : I) : derRight C i 1 = 0 := by
  rw [← word_nil, derRight_word]; rfl

open Classical in
/-- The defining rule of `_i r`: `_i r (θ_j x) = δ_ij x + q^(-i·j) θ_j _i r (x)`. -/
theorem der_ι_mul (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (ι (RatFunc ℚ) j * x) = (if j = i then x else 0) +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (ι (RatFunc ℚ) j * der C i x) := by
  induction x using induction_word with
  | hw w => rw [← word_cons, der_word, der_word]; rfl
  | hadd x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, mul_add, smul_add]
    split_ifs <;> abel
  | hsmul a x hx =>
    rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm, smul_add, smul_comm a]
    split_ifs <;> simp

open Classical in
/-- The defining rule of `r_i` on left multiples: `r_i (θ_j x) = δ_ij τ_i (x) + θ_j r_i (x)`. -/
theorem derRight_ι_mul (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    derRight C i (ι (RatFunc ℚ) j * x) = (if j = i then twist C i x else 0) +
      ι (RatFunc ℚ) j * derRight C i x := by
  induction x using induction_word with
  | hw w => rw [← word_cons, derRight_word, derRight_word]; rfl
  | hadd x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, map_add, mul_add]
    split_ifs <;> abel
  | hsmul a x hx =>
    rw [mul_smul_comm, map_smul, hx, map_smul, map_smul, mul_smul_comm, smul_add]
    split_ifs <;> simp

/-- `τ_i θ_j = q^(-i·j) θ_j`. -/
@[simp] theorem twist_ι (i j : I) : twist C i (ι (RatFunc ℚ) j) =
    ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • ι (RatFunc ℚ) j := by
  simp [twist]

/-- The constant term is unchanged by `τ_i`. -/
theorem algebraMapInv_twist (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (twist C i x) = FreeAlgebra.algebraMapInv x := by
  have : (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).comp
      (twist C i) = FreeAlgebra.algebraMapInv := by
    ext j
    simp [FreeAlgebra.algebraMapInv]
  exact congrArg (fun f => f x) this

/-- The constant term of a left multiple of a generator vanishes. -/
theorem algebraMapInv_ι_mul (j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (ι (RatFunc ℚ) j * x) = 0 := by
  simp [FreeAlgebra.algebraMapInv]

/-- `_i r τ_j = q^(-j·i) τ_j _i r`. -/
theorem der_twist (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (twist C j x) = ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i)) • twist C j (der C i x) := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons k w ih =>
      rw [word_cons, map_mul, twist_ι, smul_mul_assoc, map_smul, der_ι_mul, ih, der_ι_mul,
        map_add, map_smul, map_mul, twist_ι]
      by_cases h : k = i
      · subst h
        simp only [if_true, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc]
      · simp only [if_neg h, zero_add, smul_smul, mul_smul_comm, smul_mul_assoc, map_zero]
        congr 1
        ring
  | hadd x y hx hy => simp only [map_add, hx, hy, smul_add]
  | hsmul a x hx => simp only [map_smul, hx, smul_comm a]


/-- The skew derivations `_i r` and `r_j` commute. -/
theorem der_derRight_comm (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (derRight C j x) = derRight C j (der C i x) := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons k w ih =>
      rw [word_cons, derRight_ι_mul, map_add, der_ι_mul, ih, der_ι_mul, map_add, map_smul,
        derRight_ι_mul]
      have hsymm : C.pairing j i = C.pairing i j := by
        unfold CartanDatum.pairing; exact C.symm j i
      by_cases hj : k = j
      · subst hj
        by_cases hi : k = i
        · subst hi
          simp only [if_true, der_twist, smul_add]
          abel
        · simp only [if_true, if_neg hi, der_twist, smul_add, zero_add, map_zero, hsymm]
      · by_cases hi : k = i
        · subst hi
          simp only [if_true, if_neg hj, zero_add, map_zero]
        · simp only [if_neg hj, if_neg hi, zero_add, map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

/-- `_j r` and `r_j` have the same constant term. -/
theorem algebraMapInv_der (j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (der C j x) = FreeAlgebra.algebraMapInv (derRight C j x) := by
  classical
  induction x using induction_word with
  | hw w =>
    cases w with
    | nil => simp [word_nil]
    | cons k w =>
      rw [word_cons, der_ι_mul, derRight_ι_mul, map_add, map_add, map_smul, algebraMapInv_ι_mul,
        algebraMapInv_ι_mul]
      split_ifs <;> simp [algebraMapInv_twist]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

/-- `(1, y)` is the constant term of `y`. -/
@[simp] theorem form_one (y : FreeAlgebra (RatFunc ℚ) I) :
    form C 1 y = FreeAlgebra.algebraMapInv y := by
  rw [← word_nil, form_word]; rfl

/-- The defining rule of the form: `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))`. -/
theorem form_ι_mul (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (ι (RatFunc ℚ) i * x) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C x (der C i y) := by
  induction x using induction_word with
  | hw w => rw [← word_cons, form_word, form_word]; rfl
  | hadd x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy]
  | hsmul a x hx =>
    simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
    ring

/-- The form against right multiples: `(x θ_j, y) = (1 - q_j²)⁻¹ (x, r_j (y))`. -/
theorem form_mul_ι (j : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (x * ι (RatFunc ℚ) j) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹ * form C x (derRight C j y) := by
  induction x using induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil =>
      rw [word_nil, one_mul, form_one, ← mul_one (ι (RatFunc ℚ) j), form_ι_mul, form_one,
        algebraMapInv_der]
    | cons k w ih =>
      rw [word_cons, mul_assoc, form_ι_mul, ih, form_ι_mul, der_derRight_comm]
      ring
  | hadd x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy, mul_add]
  | hsmul a x hx =>
    simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
    ring

/-- The form against left multiples in the second variable:
`(y, θ_i x) = (1 - q_i²)⁻¹ (_i r (y), x)`. -/
theorem form_apply_ι_mul (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C y (ι (RatFunc ℚ) i * x) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C (der C i y) x := by
  classical
  induction y using induction_word generalizing x with
  | hw w =>
    induction w generalizing x with
    | nil => simp [word_nil, algebraMapInv_ι_mul]
    | cons k w ih =>
      rw [word_cons, form_ι_mul, der_ι_mul, der_ι_mul, map_add, map_smul, ih, map_add,
        LinearMap.add_apply, map_smul, LinearMap.smul_apply, form_ι_mul]
      have hsymm : C.pairing k i = C.pairing i k := by
        unfold CartanDatum.pairing; exact C.symm k i
      by_cases hi : i = k
      · subst hi
        simp only [if_true, smul_eq_mul]
      · have hi' : ¬ k = i := fun h => hi h.symm
        simp only [if_neg hi, if_neg hi', map_zero, LinearMap.zero_apply, zero_add, smul_eq_mul,
          hsymm]
        ring
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  | hsmul a x hx =>
    simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
    ring

/-- `(y, 1)` is the constant term of `y`. -/
theorem form_apply_one (y : FreeAlgebra (RatFunc ℚ) I) :
    form C y 1 = FreeAlgebra.algebraMapInv y := by
  induction y using induction_word with
  | hw w =>
    cases w with
    | nil => simp [word_nil]
    | cons k w => rw [word_cons, form_ι_mul, der_one, map_zero, mul_zero, algebraMapInv_ι_mul]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- Lusztig's form on the free algebra is symmetric. -/
theorem form_symm (x y : FreeAlgebra (RatFunc ℚ) I) : form C x y = form C y x := by
  induction x using induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil => rw [word_nil, form_one, form_apply_one]
    | cons k w ih => rw [word_cons, form_ι_mul, ih, form_apply_ι_mul]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, LinearMap.smul_apply, hx]


/-- A positive power of `q` is not `1` in `ℚ(q)`. -/
theorem X_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ n ≠ 1 := by
  intro h
  have h2 : (Polynomial.X : Polynomial ℚ) ^ n = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_pow, RatFunc.algebraMap_X, h, map_one]
  have := congrArg Polynomial.natDegree h2
  simp at this
  exact hn this

/-- The normalising constant `1 - q_i²` of the form is nonzero. -/
theorem one_sub_sq_ne_zero (i : I) : (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) ≠ 0 := by
  rw [← pow_mul, sub_ne_zero]
  exact fun h => X_pow_ne_one (Nat.mul_ne_zero (C.d_pos i).ne' two_ne_zero) h.symm

/-- The radical of the form is stable under left multiplication by a generator. -/
theorem form_ι_mul_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C (ι (RatFunc ℚ) i * x) y = 0 := by
  rw [form_ι_mul, hx, mul_zero]

/-- The radical of the form is stable under right multiplication by a generator. -/
theorem form_mul_ι_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C (x * ι (RatFunc ℚ) i) y = 0 := by
  rw [form_mul_ι, hx, mul_zero]

/-- The radical of the form is a left ideal. -/
theorem form_mul_eq_zero_left (a : FreeAlgebra (RatFunc ℚ) I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : ∀ y, form C x y = 0) (y : FreeAlgebra (RatFunc ℚ) I) : form C (a * x) y = 0 := by
  induction a using induction_word generalizing x y with
  | hw w =>
    induction w generalizing x y with
    | nil => simpa [word_nil] using hx y
    | cons k w ih => rw [word_cons, mul_assoc]; exact form_ι_mul_eq_zero C k (ih hx) y
  | hadd a b ha hb => rw [add_mul, map_add, LinearMap.add_apply, ha hx, hb hx, add_zero]
  | hsmul c a ha => rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, ha hx, smul_zero]

/-- The radical of the form is a right ideal. -/
theorem form_mul_eq_zero_right (a : FreeAlgebra (RatFunc ℚ) I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : ∀ y, form C x y = 0) (y : FreeAlgebra (RatFunc ℚ) I) : form C (x * a) y = 0 := by
  induction a using induction_word generalizing x y with
  | hw w =>
    induction w generalizing x y with
    | nil => simpa [word_nil] using hx y
    | cons k w ih => rw [word_cons, ← mul_assoc]; exact ih (form_mul_ι_eq_zero C k hx) y
  | hadd a b ha hb => rw [mul_add, map_add, LinearMap.add_apply, ha hx, hb hx, add_zero]
  | hsmul c a ha => rw [mul_smul_comm, map_smul, LinearMap.smul_apply, ha hx, smul_zero]

/-- The radical of the form is stable under `_i r`. -/
theorem form_der_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C (der C i x) y = 0 := by
  have h := form_apply_ι_mul C i y x
  rw [hx] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (one_sub_sq_ne_zero C i))

/-- The radical of the form is stable under `r_i`. -/
theorem form_derRight_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : ∀ y, form C x y = 0) (y : FreeAlgebra (RatFunc ℚ) I) :
    form C (derRight C i x) y = 0 := by
  have h := form_mul_ι C i y x
  rw [form_symm, hx, form_symm] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (one_sub_sq_ne_zero C i))

/-- `τ_i` is self-adjoint for the form. -/
theorem form_twist (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (twist C i x) y = form C x (twist C i y) := by
  induction x using induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil => simp [word_nil, algebraMapInv_twist]
    | cons k w ih =>
      rw [word_cons, map_mul, twist_ι, smul_mul_assoc, map_smul, LinearMap.smul_apply, form_ι_mul,
        ih, form_ι_mul, der_twist, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The radical of the form is stable under `τ_i`. -/
theorem form_twist_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C (twist C i x) y = 0 := by
  rw [form_twist, hx]


/-- The bar involution fixes the generators. -/
@[simp] theorem bar_ι (i : I) : bar (ι (RatFunc ℚ) i) = ι (RatFunc ℚ) i := by
  simp [bar, equivMonoidAlgebraFreeMonoid]

/-- The bar involution acts on scalars by the bar involution of `ℚ(q)`. -/
theorem bar_algebraMap (a : RatFunc ℚ) :
    bar (algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) a) =
      algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (ratFuncBar a) := by
  simp [bar, equivMonoidAlgebraFreeMonoid]
  rw [Algebra.algebraMap_eq_smul_one]

/-- The bar involution is semilinear for the bar involution of `ℚ(q)`. -/
theorem bar_smul (a : RatFunc ℚ) (x : FreeAlgebra (RatFunc ℚ) I) :
    bar (a • x) = ratFuncBar a • bar x := by
  rw [Algebra.smul_def, map_mul, bar_algebraMap, Algebra.smul_def]

/-- The bar involution fixes the monomials. -/
@[simp] theorem bar_word (w : List I) : bar (word w) = word w := by
  induction w with
  | nil => simp [word_nil]
  | cons k w ih => rw [word_cons, map_mul, bar_ι, ih]

/-- The bar involution of the free algebra is an involution. -/
@[simp] theorem bar_bar (x : FreeAlgebra (RatFunc ℚ) I) : bar (bar x) = x := by
  induction x using induction_word with
  | hw w => rw [bar_word, bar_word]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul a x hx => rw [bar_smul, bar_smul, hx, ratFuncBar_ratFuncBar]

/-- The constant term of the bar of `x` is the bar of the constant term of `x`. -/
theorem algebraMapInv_bar (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (bar x) = ratFuncBar (FreeAlgebra.algebraMapInv x) := by
  induction x using induction_word with
  | hw w =>
    cases w with
    | nil => simp [word_nil]
    | cons k w => rw [bar_word, word_cons, algebraMapInv_ι_mul, map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => rw [bar_smul, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, map_mul]

/-- The inverse `τ_i⁻¹` of the twist `τ_i`: the algebra endomorphism with `θ_j ↦ q^(i·j) θ_j`. -/
noncomputable def twistInv (i : I) :
    FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  FreeAlgebra.lift (RatFunc ℚ) fun j =>
    ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) • FreeAlgebra.ι (RatFunc ℚ) j

/-- `τ_i⁻¹ θ_j = q^(i·j) θ_j`. -/
@[simp] theorem twistInv_ι (i j : I) : twistInv C i (ι (RatFunc ℚ) j) =
    ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) • ι (RatFunc ℚ) j := by
  simp [twistInv]

/-- `τ_i τ_i⁻¹ = id`. -/
@[simp] theorem twist_twistInv (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    twist C i (twistInv C i x) = x := by
  have h : (twist C i).comp (twistInv C i) = AlgHom.id _ _ := by
    ext j
    have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
    simp [smul_smul, mul_inv_cancel₀ hX]
  exact congrArg (fun f => f x) h

/-- The constant term is unchanged by `τ_i⁻¹`. -/
theorem algebraMapInv_twistInv (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (twistInv C i x) = FreeAlgebra.algebraMapInv x := by
  have : (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).comp
      (twistInv C i) = FreeAlgebra.algebraMapInv := by
    ext j
    simp [FreeAlgebra.algebraMapInv]
  exact congrArg (fun f => f x) this

/-- `_i r τ_j⁻¹ = q^(j·i) τ_j⁻¹ _i r`. -/
theorem der_twistInv (i j : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (twistInv C j x) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing j i)) • twistInv C j (der C i x) := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons k w ih =>
      rw [word_cons, map_mul, twistInv_ι, smul_mul_assoc, map_smul, der_ι_mul, ih, der_ι_mul,
        map_add, map_smul, map_mul, twistInv_ι]
      by_cases h : k = i
      · subst h
        simp only [if_true, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc]
      · simp only [if_neg h, zero_add, smul_smul, mul_smul_comm, smul_mul_assoc, map_zero]
        congr 1
        ring
  | hadd x y hx hy => simp only [map_add, hx, hy, smul_add]
  | hsmul a x hx => simp only [map_smul, hx, smul_comm a]

/-- `τ_i⁻¹` is self-adjoint for the form. -/
theorem form_twistInv (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (twistInv C i x) y = form C x (twistInv C i y) := by
  induction x using induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil => simp [word_nil, algebraMapInv_twistInv]
    | cons k w ih =>
      rw [word_cons, map_mul, twistInv_ι, smul_mul_assoc, map_smul, LinearMap.smul_apply,
        form_ι_mul, ih, form_ι_mul, der_twistInv, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The radical of the form is stable under `τ_i⁻¹`. -/
theorem form_twistInv_eq_zero (i : I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : ∀ y, form C x y = 0) (y : FreeAlgebra (RatFunc ℚ) I) :
    form C (twistInv C i x) y = 0 := by
  rw [form_twistInv, hx]

/-- Conjugating `_i r` by the bar involution gives `q^(-i·i) r_i τ_i⁻¹`. -/
theorem bar_der_bar (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    bar (der C i (bar x)) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) • derRight C i (twistInv C i x) := by
  classical
  induction x using induction_word with
  | hw w =>
    rw [bar_word]
    induction w with
    | nil => simp [word_nil]
    | cons k w ih =>
      rw [word_cons, der_ι_mul, map_add, bar_smul, map_mul, bar_ι, ih, ratFuncBar_X_zpow, neg_neg,
        map_mul, twistInv_ι, smul_mul_assoc, map_smul, derRight_ι_mul]
      by_cases h : k = i
      · subst h
        simp only [if_true, bar_word, twist_twistInv, smul_add, smul_smul, mul_smul_comm]
        congr 1
        · rw [← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_smul]
        · congr 1
          ring
      · simp only [if_neg h, map_zero, zero_add, smul_smul, mul_smul_comm]
        congr 1
        ring
  | hadd x y hx hy => simp only [map_add, hx, hy, smul_add]
  | hsmul a x hx =>
    rw [bar_smul, map_smul, bar_smul, ratFuncBar_ratFuncBar, hx, map_smul, map_smul, smul_comm]

/-- The radical of the form is stable under the bar involution. -/
theorem form_bar_eq_zero {x : FreeAlgebra (RatFunc ℚ) I} (hx : ∀ y, form C x y = 0)
    (y : FreeAlgebra (RatFunc ℚ) I) : form C (bar x) y = 0 := by
  rw [form_symm]
  induction y using induction_word generalizing x with
  | hw w =>
    induction w generalizing x with
    | nil =>
      rw [word_nil, form_one, algebraMapInv_bar, ← form_one C, form_symm, hx, map_zero]
    | cons k w ih =>
      rw [word_cons, form_ι_mul]
      have h1 : ∀ y, form C (((RatFunc.X : RatFunc ℚ) ^ (-C.pairing k k)) •
          derRight C k (twistInv C k x)) y = 0 := by
        intro y
        rw [map_smul, LinearMap.smul_apply,
          form_derRight_eq_zero C k (form_twistInv_eq_zero C k hx) y, smul_zero]
      have h2 := ih h1
      rw [← bar_der_bar, bar_bar] at h2
      rw [h2, mul_zero]
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply, ha hx, hb hx, add_zero]
  | hsmul c a ha => rw [map_smul, LinearMap.smul_apply, ha hx, smul_zero]

/-- The Leibniz rule of `_i r`: `_i r (x y) = _i r (x) y + τ_i (x) _i r (y)`. -/
theorem der_mul (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    der C i (x * y) = der C i x * y + twist C i x * der C i y := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons j w ih =>
      rw [word_cons, mul_assoc, der_ι_mul, ih, der_ι_mul, map_mul, twist_ι]
      by_cases h : j = i
      · subst h
        simp only [if_true, smul_mul_assoc, mul_add, smul_add, add_mul, mul_assoc]
        abel
      · simp only [if_neg h, zero_add, smul_mul_assoc, mul_add, smul_add, mul_assoc]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]; abel
  | hsmul c a ha => simp only [smul_mul_assoc, map_smul, ha, smul_add]

/-- The Leibniz rule of `r_i`: `r_i (x y) = r_i (x) τ_i (y) + x r_i (y)`. -/
theorem derRight_mul (i : I) (x y : FreeAlgebra (RatFunc ℚ) I) :
    derRight C i (x * y) = derRight C i x * twist C i y + x * derRight C i y := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons j w ih =>
      rw [word_cons, mul_assoc, derRight_ι_mul, ih, derRight_ι_mul, map_mul]
      by_cases h : j = i
      · subst h
        simp only [if_true, mul_add, add_mul, mul_assoc]
        abel
      · simp only [if_neg h, zero_add, mul_add, mul_assoc]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]; abel
  | hsmul c a ha => simp only [smul_mul_assoc, map_smul, ha, smul_add]

end LusztigFree
end QuantumGroup
