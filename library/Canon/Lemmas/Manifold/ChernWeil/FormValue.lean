/-
Exterior forms with values in a field over the reals.
-/
import Canon.Lemmas.Manifold.VectorBundle.RealEvenTwoForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exterior forms with values in a field over the reals
-/

open scoped IsMulCommutative

noncomputable section

namespace ChernWeil

variable {𝕂 T T' : Type*} [Field 𝕂] [Algebra ℝ 𝕂] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup T'] [Module ℝ T']

/-- The value on the vectors `v` of the component of degree `q` of an element of the exterior
algebra of the `𝕂`-valued one-forms on `T`. -/
def formValue {q : ℕ} (v : Fin q → T) : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂) →ₗ[𝕂] 𝕂 :=
  ExteriorAlgebra.liftAlternating (Function.update 0 q
    (Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun i => LinearMap.applyₗ' 𝕂 (v i))))

/-- A product of `q` one-forms takes on `q` vectors the determinant of the values. -/
theorem formValue_ιMulti {q : ℕ} (v : Fin q → T) (φ : Fin q → T →ₗ[ℝ] 𝕂) :
    formValue v (ExteriorAlgebra.ιMulti 𝕂 q φ) = Matrix.det (Matrix.of fun i j => φ i (v j)) := by
  rw [formValue, ExteriorAlgebra.liftAlternating_apply_ιMulti, Function.update_self]
  rfl

/-- Another number of vectors gives zero. -/
theorem formValue_ιMulti_of_ne {q r : ℕ} (h : r ≠ q) (v : Fin q → T) (φ : Fin r → T →ₗ[ℝ] 𝕂) :
    formValue v (ExteriorAlgebra.ιMulti 𝕂 r φ) = 0 := by
  rw [formValue, ExteriorAlgebra.liftAlternating_apply_ιMulti, Function.update_of_ne h]
  rfl

/-- The values on vectors are linear combinations of each other if determinants are. -/
theorem formValue_eq_of_det {q : ℕ} {v v' v'' : Fin q → T} {r : 𝕂}
    (h : ∀ φ : Fin q → T →ₗ[ℝ] 𝕂, Matrix.det (Matrix.of fun i j => φ i (v j)) =
      r * Matrix.det (Matrix.of fun i j => φ i (v' j)) +
        Matrix.det (Matrix.of fun i j => φ i (v'' j)))
    (a : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) :
    formValue v a = r * formValue v' a + formValue v'' a := by
  have h1 : formValue (𝕂 := 𝕂) v = r • formValue v' + formValue v'' := by
    refine ExteriorAlgebra.lhom_ext fun k => AlternatingMap.ext fun ψ => ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rcases eq_or_ne k q with rfl | hk
    · simp only [formValue_ιMulti, h ψ]
    · simp only [formValue_ιMulti_of_ne hk, mul_zero, add_zero]
  simpa using LinearMap.congr_fun h1 a

/-- The values are zero if all determinants are. -/
theorem formValue_eq_zero_of_det {q : ℕ} {v : Fin q → T}
    (h : ∀ φ : Fin q → T →ₗ[ℝ] 𝕂, Matrix.det (Matrix.of fun i j => φ i (v j)) = 0)
    (a : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) : formValue v a = 0 := by
  have h1 := formValue_eq_of_det (v := v) (v' := v) (v'' := v) (r := (1 : 𝕂))
    (fun φ => by rw [h φ, mul_zero, add_zero]) a
  rw [one_mul] at h1
  exact left_eq_add.1 h1

/-- The matrix of values after a change of one vector. -/
theorem of_apply_update {q : ℕ} (φ : Fin q → T →ₗ[ℝ] 𝕂) (v : Fin q → T) (k : Fin q) (z : T) :
    (Matrix.of fun i j => φ i (Function.update v k z j)) =
      Matrix.updateCol (Matrix.of fun i j => φ i (v j)) k fun i => φ i z := by
  ext i j
  rcases eq_or_ne j k with rfl | hj
  · simp
  · simp [hj]

/-- The component of degree `q` as an alternating form. -/
def alternatingValue (q : ℕ) (a : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) : T [⋀^Fin q]→ₗ[ℝ] 𝕂 where
  toFun v := formValue v a
  map_update_add' {inst} v k x y := by
    obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
    refine (formValue_eq_of_det (v' := Function.update v k x) (v'' := Function.update v k y)
      (r := 1) (fun φ => ?_) a).trans (by rw [one_mul])
    simp only [of_apply_update, map_add, one_mul]
    exact Matrix.det_updateCol_add _ _ _ _
  map_update_smul' {inst} v k r x := by
    obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
    refine (formValue_eq_of_det (v' := Function.update v k x) (v'' := Function.update v k 0)
      (r := algebraMap ℝ 𝕂 r) (fun φ => ?_) a).trans ?_
    · simp only [of_apply_update, map_smul, map_zero]
      rw [Matrix.det_eq_zero_of_column_eq_zero (A := Matrix.updateCol _ k fun _ => 0) k (by simp),
        add_zero, ← Matrix.det_updateCol_smul]
      simp only [Algebra.smul_def]
      rfl
    · rw [formValue_eq_zero_of_det (v := Function.update v k 0) (fun φ => ?_) a, add_zero,
        Algebra.smul_def]
      exact Matrix.det_eq_zero_of_column_eq_zero k fun i => by simp
  map_eq_zero_of_eq' v i j h hij := formValue_eq_zero_of_det (fun φ =>
    Matrix.det_zero_of_column_eq hij fun k => congrArg (φ k) h) a

/-- The values of the component. -/
theorem alternatingValue_apply {q : ℕ} (a : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) (v : Fin q → T) :
    alternatingValue q a v = formValue v a :=
  rfl

/-- **The expansion along the first factor.** -/
theorem formValue_ι_mul {q : ℕ} (v : Fin (q + 1) → T) (φ : T →ₗ[ℝ] 𝕂)
    (a : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) :
    formValue v (ExteriorAlgebra.ι 𝕂 φ * a) =
      ∑ i : Fin (q + 1), (-1) ^ (i : ℕ) * φ (v i) * formValue (i.removeNth v) a := by
  have h : formValue v ∘ₗ LinearMap.mulLeft 𝕂 (ExteriorAlgebra.ι 𝕂 φ) =
      ∑ i : Fin (q + 1), ((-1) ^ (i : ℕ) * φ (v i)) • formValue (i.removeNth v) := by
    refine ExteriorAlgebra.lhom_ext fun r => AlternatingMap.ext fun ψ => ?_
    have h1 : ExteriorAlgebra.ι 𝕂 φ * ExteriorAlgebra.ιMulti 𝕂 r ψ =
        ExteriorAlgebra.ιMulti 𝕂 (r + 1) (Matrix.vecCons φ ψ) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      simp [Matrix.vecTail, Function.comp_def]
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      h1, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases eq_or_ne r q with rfl | hr
    · rw [formValue_ιMulti, Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [formValue_ιMulti]
      rfl
    · rw [formValue_ιMulti_of_ne (by omega)]
      exact (Finset.sum_eq_zero fun i _ => by rw [formValue_ιMulti_of_ne hr, mul_zero]).symm
  simpa using LinearMap.congr_fun h a

/-- The value on the images of vectors is the value of the pulled back element. -/
theorem formValue_comp (g : T' →ₗ[ℝ] T) {q : ℕ} (v : Fin q → T')
    (a : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) :
    formValue (g ∘ v) a = formValue v (ExteriorAlgebra.map (LinearMap.lcomp 𝕂 𝕂 g) a) := by
  have h : formValue (𝕂 := 𝕂) (g ∘ v) =
      formValue v ∘ₗ (ExteriorAlgebra.map (LinearMap.lcomp 𝕂 𝕂 g)).toLinearMap := by
    refine ExteriorAlgebra.lhom_ext fun r => AlternatingMap.ext fun ψ => ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ExteriorAlgebra.map_apply_ιMulti]
    rcases eq_or_ne r q with rfl | hr
    · rw [formValue_ιMulti, formValue_ιMulti]
      rfl
    · rw [formValue_ιMulti_of_ne hr, formValue_ιMulti_of_ne hr]
  simpa using LinearMap.congr_fun h a

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- The coordinates of a basis of a real vector space as one-forms with values in `𝕂`. -/
def coordForm (e : Module.Basis κ ℝ T) (p : κ) : T →ₗ[ℝ] 𝕂 := Algebra.linearMap ℝ 𝕂 ∘ₗ e.coord p

/-- The product of two one-forms, in the even part of the exterior algebra. -/
abbrev pair (φ ψ : T →ₗ[ℝ] 𝕂) : CliffordAlgebra.even (0 : QuadraticForm 𝕂 (T →ₗ[ℝ] 𝕂)) :=
  (CliffordAlgebra.even.ι 0).bilin φ ψ

/-- The product in the exterior algebra. -/
theorem coe_pair (φ ψ : T →ₗ[ℝ] 𝕂) : ((pair φ ψ : CliffordAlgebra.even 0) :
    ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) = ExteriorAlgebra.ι 𝕂 φ * ExteriorAlgebra.ι 𝕂 ψ := rfl

/-- A one-form in the coordinates of a basis. -/
theorem sum_smul_coordForm (e : Module.Basis κ ℝ T) (φ : T →ₗ[ℝ] 𝕂) :
    ∑ p, φ (e p) • coordForm e p = φ := by
  refine LinearMap.ext fun v => ?_
  conv_rhs => rw [← e.sum_repr v, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [coordForm, Algebra.smul_def, mul_comm]

/-- The element `∑ α (e_p, e_q) e^p e^q` of a function `α` of two vectors, in a basis `e`. -/
def twoFormElement (e : Module.Basis κ ℝ T) (α : T → T → 𝕂) :
    CliffordAlgebra.even (0 : QuadraticForm 𝕂 (T →ₗ[ℝ] 𝕂)) :=
  ∑ pq : κ × κ, α (e pq.1) (e pq.2) • pair (coordForm e pq.1) (coordForm e pq.2)

/-- The product of two one-forms in a basis. -/
theorem twoFormElement_mul (e : Module.Basis κ ℝ T) (φ ψ : T →ₗ[ℝ] 𝕂) :
    twoFormElement e (fun v w => φ v * ψ w) = pair φ ψ := by
  conv_rhs => rw [← sum_smul_coordForm e φ, ← sum_smul_coordForm e ψ]
  simp only [twoFormElement, Fintype.sum_prod_type, pair, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_comm]

/-- The element is linear in the function. -/
theorem twoFormElement_sum_mul (e : Module.Basis κ ℝ T) {J : Type*} (s : Finset J) (c : J → 𝕂)
    (β : J → T → T → 𝕂) :
    twoFormElement e (fun v w => ∑ j ∈ s, c j * β j v w) =
      ∑ j ∈ s, c j • twoFormElement e (β j) := by
  simp only [twoFormElement, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- The element depends only on the antisymmetric part of the function. -/
theorem twoFormElement_congr (e : Module.Basis κ ℝ T) {α β : T → T → 𝕂}
    (h : ∀ v w, α v w - α w v = β v w - β w v) : twoFormElement e α = twoFormElement e β := by
  have h0 : (2 : 𝕂) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℝ 𝕂) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have key : ∀ γ : T → T → 𝕂, (2 : 𝕂) • twoFormElement e γ =
      twoFormElement e fun v w => γ v w - γ w v := by
    intro γ
    have h1 : twoFormElement e γ = -∑ pq : κ × κ, γ (e pq.2) (e pq.1) •
        pair (coordForm e pq.1) (coordForm e pq.2) := by
      rw [twoFormElement, ← (Equiv.prodComm κ κ).sum_comp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun pq _ => ?_
      rw [← smul_neg]
      exact congrArg _ (ExteriorAlgebra.even_ι_bilin_swap _ _)
    rw [two_smul]
    nth_rw 2 [h1]
    simp only [twoFormElement, sub_smul, Finset.sum_sub_distrib, ← sub_eq_add_neg]
  have h2 : (2 : 𝕂) • twoFormElement e α = (2 : 𝕂) • twoFormElement e β := by
    rw [key, key]
    simp only [h]
  exact smul_right_injective _ h0 h2

/-- **Naturality.**  The element of a bilinear form pulled back by a linear map, in any bases. -/
theorem map_twoFormElement (g : T' →ₗ[ℝ] T) (e : Module.Basis κ ℝ T) (e' : Module.Basis κ' ℝ T')
    (α : T →ₗ[ℝ] T →ₗ[ℝ] 𝕂) :
    ExteriorAlgebra.map (LinearMap.lcomp 𝕂 𝕂 g)
        (twoFormElement e fun v w => α v w : CliffordAlgebra.even 0) =
      (twoFormElement e' fun v w => α (g v) (g w) : CliffordAlgebra.even 0) := by
  have h : (fun v w => α (g v) (g w)) = fun v w => ∑ pq : κ × κ, α (e pq.1) (e pq.2) *
      (coordForm (𝕂 := 𝕂) e pq.1 (g v) * coordForm (𝕂 := 𝕂) e pq.2 (g w)) := by
    funext v w
    conv_lhs => rw [← e.sum_repr (g v), ← e.sum_repr (g w)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp [coordForm, Algebra.smul_def]
    ring
  rw [h, twoFormElement_sum_mul]
  simp only [← LinearMap.comp_apply (coordForm (𝕂 := 𝕂) e _) g, twoFormElement_mul]
  simp only [twoFormElement, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, map_sum,
    map_smul, coe_pair, map_mul, ExteriorAlgebra.map_apply_ι]
  rfl

omit [Algebra ℝ 𝕂] in
/-- Values of a polynomial at corresponding elements of two commutative subalgebras correspond. -/
theorem map_coe_aeval {σ A A' : Type*} [Ring A] [Algebra 𝕂 A] [Ring A'] [Algebra 𝕂 A']
    {S : Subalgebra 𝕂 A} [IsMulCommutative S] {S' : Subalgebra 𝕂 A'} [IsMulCommutative S']
    (f : A →ₐ[𝕂] A') {W : σ → S} {W' : σ → S'} (h : ∀ s, f (W s) = W' s) (P : MvPolynomial σ 𝕂) :
    f (MvPolynomial.aeval W P : S) = (MvPolynomial.aeval W' P : S') := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P t hP => simp [hP, h]

/-- The value on vectors of the form `P (W)`, for a polynomial `P` and elements `W` of even
degree. -/
def polynomialValue {σ : Type*} (P : MvPolynomial σ 𝕂)
    (W : σ → CliffordAlgebra.even (0 : QuadraticForm 𝕂 (T →ₗ[ℝ] 𝕂))) {q : ℕ} (v : Fin q → T) : 𝕂 :=
  formValue v (MvPolynomial.aeval W P : CliffordAlgebra.even (0 : QuadraticForm 𝕂 (T →ₗ[ℝ] 𝕂)))

/-- **Naturality of the values of a polynomial** at a family of bilinear forms. -/
theorem polynomialValue_comp {σ : Type*} (P : MvPolynomial σ 𝕂) (g : T' →ₗ[ℝ] T)
    (e : Module.Basis κ ℝ T) (e' : Module.Basis κ' ℝ T') (α : σ → T →ₗ[ℝ] T →ₗ[ℝ] 𝕂) {q : ℕ}
    (v : Fin q → T') :
    polynomialValue P (fun s => twoFormElement e fun v w => α s v w) (g ∘ v) =
      polynomialValue P (fun s => twoFormElement e' fun v w => α s (g v) (g w)) v := by
  rw [polynomialValue, polynomialValue, formValue_comp]
  congr 1
  exact map_coe_aeval _ (fun s => map_twoFormElement g e e' (α s)) P

/-- The values of an invariant polynomial at a matrix of bilinear forms do not change when the
matrix is conjugated. -/
theorem polynomialValue_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {P : MvPolynomial (ι × ι) 𝕂}
    (hP : Matrix.IsInvariantPolynomial P) {g g' : Matrix ι ι 𝕂} (hg : g' * g = 1)
    (e : Module.Basis κ ℝ T) (α : ι × ι → T → T → 𝕂) {q : ℕ} (v : Fin q → T) :
    polynomialValue P (fun ij => twoFormElement e fun v w =>
        ∑ ab : ι × ι, (g ij.1 ab.1 * g' ab.2 ij.2) * α ab v w) v =
      polynomialValue P (fun ij => twoFormElement e (α ij)) v := by
  have : Infinite 𝕂 := .of_injective _ (algebraMap ℝ 𝕂).injective
  rw [polynomialValue, polynomialValue,
    ← hP.aeval_conj_of_infinite hg fun ij => twoFormElement e (α ij)]
  simp only [twoFormElement_sum_mul]
  simp only [Fintype.sum_prod_type]

omit [Algebra ℝ 𝕂] in
/-- The matrix of an endomorphism in a basis, in terms of its matrix in another basis. -/
theorem repr_apply_eq_sum {A ι : Type*} [AddCommGroup A] [Module 𝕂 A] [Fintype ι]
    (s h : Module.Basis ι 𝕂 A) (L : A →ₗ[𝕂] A) (i j : ι) :
    s.repr (L (s i)) j = ∑ ab : ι × ι, (h.repr (s i) ab.1 * s.repr (h ab.2) j) *
      h.repr (L (h ab.1)) ab.2 := by
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [← h.sum_repr (s i), map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  conv_lhs => rw [← h.sum_repr (L (h a)), map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- **The values of an invariant polynomial at a two-form with values in the endomorphisms** of a
space, in any basis `s`, pulled back by a linear map and read in another basis `h`. -/
theorem polynomialValue_endomorphisms {A ι : Type*} [AddCommGroup A] [Module 𝕂 A] [Fintype ι]
    {P : MvPolynomial (ι × ι) 𝕂} (hP : Matrix.IsInvariantPolynomial P) (g : T' →ₗ[ℝ] T)
    (e : Module.Basis κ ℝ T) (e' : Module.Basis κ' ℝ T') (s h : Module.Basis ι 𝕂 A)
    {B : T → T → A →ₗ[𝕂] A} {β : ι × ι → T →ₗ[ℝ] T →ₗ[ℝ] 𝕂}
    (hβ : ∀ i j v w, β (i, j) v w = s.repr (B v w (s i)) j) {Ω : ι × ι → T' → T' → 𝕂}
    (hΩ : ∀ i j v w, h.repr (B (g v) (g w) (h i)) j = Ω (i, j) v w - Ω (i, j) w v) {q : ℕ}
    (v : Fin q → T') :
    polynomialValue P (fun ij => twoFormElement e fun v w => 2⁻¹ * β ij v w) (g ∘ v) =
      polynomialValue P (fun ij => twoFormElement e' (Ω ij)) v := by
  classical
  have h0 : (2 : 𝕂) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℝ 𝕂) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have h1 : (fun ij : ι × ι => twoFormElement e' fun v w => 2⁻¹ * β ij (g v) (g w)) =
      fun ij => twoFormElement e' fun v w => ∑ ab : ι × ι,
        (h.repr (s ij.1) ab.1 * s.repr (h ab.2) ij.2) *
          (2⁻¹ * h.repr (B (g v) (g w) (h ab.1)) ab.2) := by
    funext ij
    congr 1
    funext v w
    rw [hβ, repr_apply_eq_sum s h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ab _ => mul_left_comm _ _ _
  refine (polynomialValue_comp P g e e' (fun ij => (2⁻¹ : 𝕂) • β ij) v).trans ?_
  refine (congrArg (fun W => polynomialValue P W v) h1).trans ?_
  refine (polynomialValue_conj hP (g := Matrix.of fun i a => h.repr (s i) a)
    (g' := Matrix.of fun c j => s.repr (h c) j) ?_ e'
    (fun ab v w => 2⁻¹ * h.repr (B (g v) (g w) (h ab.1)) ab.2) v).trans ?_
  · ext c a
    have h2 := congrArg (fun z => h.repr z a) (s.sum_repr (h c))
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self] at h2
    rw [Matrix.mul_apply]
    exact h2.trans (by rw [Finsupp.single_apply, Matrix.one_apply])
  · congr 1
    funext ij
    refine twoFormElement_congr e' fun v w => ?_
    rw [hΩ, hΩ]
    field_simp
    ring

end ChernWeil
