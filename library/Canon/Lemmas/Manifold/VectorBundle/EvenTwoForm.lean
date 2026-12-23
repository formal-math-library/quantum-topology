/-
Two-forms as even elements of an exterior algebra, and the values of invariant polynomials on
matrices of such elements.
-/
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Two-forms as even elements of the exterior algebra

The complex-valued exterior forms on a real vector space `T` are the elements of the exterior
algebra over `ℂ` of the space `T →ₗ[ℝ] ℂ` of the complex-valued one-forms.  The elements of even
degree make up a commutative subalgebra, the even subalgebra of the Clifford algebra of the
quadratic form zero.

## Main definitions

* `Module.Basis.evenOfTwoForm e α`: the even element `½ Σ_{p, q} α (e_p, e_q) e^p e^q` which
  stands for the two-form `α`, written out in the basis `e` of `T`.

## Main results

* `ExteriorAlgebra.isMulCommutative_even`: the even part of an exterior algebra is commutative.
* `Module.Basis.evenOfTwoForm_wedge`: the two-form `φ ∧ ψ` is the product `φ ψ`.
* `Module.Basis.evenOfTwoForm_eq`: the element of an alternating bilinear form does not depend on
  the basis.
* `Matrix.IsInvariantPolynomial.aeval_conj`: an invariant polynomial takes the same value on a
  matrix `Ω` with entries in a commutative complex algebra and on `T Ω T⁻¹`.
-/

open scoped IsMulCommutative

noncomputable section

section Exterior

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]

/-- In an exterior algebra, a product of two vectors commutes with every element. -/
theorem ExteriorAlgebra.commute_ι_mul_ι (a b : W) (y : ExteriorAlgebra R W) :
    Commute (ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b) y := by
  have h2 (u v : W) : ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R u) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)
  induction y using ExteriorAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | ι w =>
    change _ * _ * _ = _ * (_ * _)
    rw [mul_assoc, h2 b w, mul_neg, ← mul_assoc, h2 a w, neg_mul, neg_neg, mul_assoc]
  | mul x y hx hy => exact hx.mul_right hy
  | add x y hx hy => exact hx.add_right hy

/-- The even part of an exterior algebra, the even subalgebra of the Clifford algebra of the
quadratic form zero, is commutative: its elements commute with every element of the exterior
algebra. -/
instance ExteriorAlgebra.isMulCommutative_even :
    IsMulCommutative (CliffordAlgebra.even (0 : QuadraticForm R W)) := by
  refine .of_setLike_mul_comm fun x hx y _ => ?_
  have hx' : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R W) 0 := hx
  have key : ∀ y : ExteriorAlgebra R W, Commute x y := by
    refine CliffordAlgebra.even_induction (0 : QuadraticForm R W)
      (motive := fun x _ => ∀ y : ExteriorAlgebra R W, Commute x y)
      (fun r y => Algebra.commutes r y) (fun x y _ _ ihx ihy z => (ihx z).add_left (ihy z))
      (fun m₁ m₂ x _ ih z => (ExteriorAlgebra.commute_ι_mul_ι m₁ m₂ z).mul_left (ih z)) x hx'
  exact (key y).eq

/-- In the even part of an exterior algebra the product of two vectors changes sign when the
vectors are exchanged. -/
theorem ExteriorAlgebra.even_ι_bilin_swap (a b : W) :
    (CliffordAlgebra.even.ι (0 : QuadraticForm R W)).bilin b a =
      -(CliffordAlgebra.even.ι (0 : QuadraticForm R W)).bilin a b := by
  apply Subtype.ext
  change ExteriorAlgebra.ι R b * ExteriorAlgebra.ι R a =
    -(ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b)
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap b a)

/-- The family of alternating maps which is a given alternating bilinear map in degree two and
zero in the other degrees. -/
def AlternatingMap.degreeTwoFamily (D : W [⋀^Fin 2]→ₗ[R] R) : ∀ i, W [⋀^Fin i]→ₗ[R] R
  | 2 => D
  | _ => 0

/-- **A product of two vectors of an exterior algebra is not zero when an alternating bilinear
form does not vanish on them.** -/
theorem ExteriorAlgebra.ι_mul_ι_ne_zero (D : W [⋀^Fin 2]→ₗ[R] R) {a b : W}
    (h : D ![a, b] ≠ 0) : ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b ≠ 0 := by
  intro h0
  have h1 : ExteriorAlgebra.ιMulti R 2 ![a, b] = ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b := by
    simp [ExteriorAlgebra.ιMulti_apply]
  have h2 := ExteriorAlgebra.liftAlternating_apply_ιMulti (AlternatingMap.degreeTwoFamily D)
    ![a, b]
  rw [h1, h0, map_zero] at h2
  exact h h2.symm

end Exterior

section Basis

variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- The even element of the exterior algebra over `ℂ` of the complex-valued one-forms on a real
vector space `T` which stands for a complex-valued two-form `α` on `T`, written out in a basis
`e` of `T`: with `e^p` the one-forms dual to the basis, it is `½ Σ_{p, q} α (e_p, e_q) e^p e^q`,
the sum over all pairs of indices. -/
def Module.Basis.evenOfTwoForm (e : Module.Basis κ ℝ T) (α : T → T → ℂ) :
    CliffordAlgebra.even (0 : QuadraticForm ℂ (T →ₗ[ℝ] ℂ)) :=
  (2 : ℂ)⁻¹ • ∑ p, ∑ q, α (e p) (e q) •
    (CliffordAlgebra.even.ι 0).bilin (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord p)
      (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord q)

/-- Exchanging a sum over a finite set with a double sum of multiples, with the factor `½`. -/
theorem Finset.inv_two_smul_sum_sum_smul_eq {J A : Type*} [AddCommGroup A] [Module ℂ A]
    (B : κ → κ → A) (s : Finset J) (c : J → ℂ) (γ : J → κ → κ → ℂ) :
    (2 : ℂ)⁻¹ • ∑ p, ∑ q, (∑ k ∈ s, c k * γ k p q) • B p q =
      ∑ k ∈ s, c k • ((2 : ℂ)⁻¹ • ∑ p, ∑ q, γ k p q • B p q) := by
  have h : ∀ k, c k • ((2 : ℂ)⁻¹ • ∑ p, ∑ q, γ k p q • B p q) =
      (2 : ℂ)⁻¹ • ∑ p, ∑ q, (c k * γ k p q) • B p q := fun k => by
    rw [smul_comm]
    simp only [Finset.smul_sum, mul_smul]
  simp only [h, ← Finset.smul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_smul]

/-- The double sum of the multiples `α (e_p, e_q) e^p e^q` is twice the element of the two-form
`α`. -/
theorem Module.Basis.sum_sum_smul_eq_two_smul_evenOfTwoForm (e : Module.Basis κ ℝ T)
    (α : T → T → ℂ) :
    ∑ p, ∑ q, α (e p) (e q) •
      (CliffordAlgebra.even.ι (0 : QuadraticForm ℂ (T →ₗ[ℝ] ℂ))).bilin
        (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord p)
        (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord q) = (2 : ℂ) • e.evenOfTwoForm α := by
  unfold Module.Basis.evenOfTwoForm
  rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]

/-- The element of a two-form is additive and homogeneous in the form. -/
theorem Module.Basis.evenOfTwoForm_sum_mul (e : Module.Basis κ ℝ T) {J : Type*} (s : Finset J)
    (c : J → ℂ) (β : J → T → T → ℂ) :
    e.evenOfTwoForm (fun v w => ∑ k ∈ s, c k * β k v w) =
      ∑ k ∈ s, c k • e.evenOfTwoForm (β k) :=
  Finset.inv_two_smul_sum_sum_smul_eq _ s c fun k p q => β k (e p) (e q)

/-- A complex-valued one-form is the combination of the dual one-forms of a basis with its
values on the basis as coefficients. -/
theorem Module.Basis.sum_apply_smul_ofReal_coord (e : Module.Basis κ ℝ T) (φ : T →ₗ[ℝ] ℂ) :
    ∑ p, φ (e p) • (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord p) = φ := by
  classical
  refine e.ext fun q => ?_
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, ContinuousLinearMap.coe_coe,
    Complex.ofRealCLM_apply, smul_eq_mul]
  rw [Finset.sum_eq_single q]
  · simp
  · intro p _ hp
    simp [hp]
  · simp

/-- **The wedge of two one-forms is their product.**  The two-form `φ ∧ ψ` with
`(φ ∧ ψ)(v, w) = φ v ψ w - φ w ψ v` stands for the product `φ ψ` in the exterior algebra, in
every basis. -/
theorem Module.Basis.evenOfTwoForm_wedge (e : Module.Basis κ ℝ T) (φ ψ : T →ₗ[ℝ] ℂ) :
    e.evenOfTwoForm (fun v w => φ v * ψ w - φ w * ψ v) =
      (CliffordAlgebra.even.ι (0 : QuadraticForm ℂ (T →ₗ[ℝ] ℂ))).bilin φ ψ := by
  have h1 : (CliffordAlgebra.even.ι (0 : QuadraticForm ℂ (T →ₗ[ℝ] ℂ))).bilin φ ψ =
      ∑ p, ∑ q, (φ (e p) * ψ (e q)) •
        (CliffordAlgebra.even.ι (0 : QuadraticForm ℂ (T →ₗ[ℝ] ℂ))).bilin
          (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord p)
          (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord q) := by
    conv_lhs => rw [← e.sum_apply_smul_ofReal_coord φ, ← e.sum_apply_smul_ofReal_coord ψ]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm]
  have h2 : ∑ p, ∑ q, (φ (e p) * ψ (e q) - φ (e q) * ψ (e p)) •
        (CliffordAlgebra.even.ι (0 : QuadraticForm ℂ (T →ₗ[ℝ] ℂ))).bilin
          (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord p)
          (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord q) =
      (2 : ℂ) • ∑ p, ∑ q, (φ (e p) * ψ (e q)) •
        (CliffordAlgebra.even.ι (0 : QuadraticForm ℂ (T →ₗ[ℝ] ℂ))).bilin
          (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord p)
          (Complex.ofRealCLM.toLinearMap ∘ₗ e.coord q) := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [two_smul, sub_eq_add_neg]
    congr 1
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ExteriorAlgebra.even_ι_bilin_swap, smul_neg, neg_neg]
  unfold Module.Basis.evenOfTwoForm
  rw [h2, h1, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The two-form `c (φ ∧ ψ)` stands for the multiple `c φ ψ` of the product. -/
theorem Module.Basis.evenOfTwoForm_mul_wedge (e : Module.Basis κ ℝ T) (c : ℂ)
    (φ ψ : T →ₗ[ℝ] ℂ) :
    e.evenOfTwoForm (fun v w => c * (φ v * ψ w - φ w * ψ v)) =
      c • (CliffordAlgebra.even.ι (0 : QuadraticForm ℂ (T →ₗ[ℝ] ℂ))).bilin φ ψ := by
  have h := e.evenOfTwoForm_sum_mul {()} (fun _ => c) fun _ v w => φ v * ψ w - φ w * ψ v
  simp only [Finset.sum_singleton] at h
  rw [h, e.evenOfTwoForm_wedge]

/-- The two-form zero stands for the element zero. -/
theorem Module.Basis.evenOfTwoForm_zero (e : Module.Basis κ ℝ T) :
    e.evenOfTwoForm (fun _ _ => 0) = 0 := by
  have h := e.evenOfTwoForm_sum_mul (∅ : Finset Unit) (fun _ => 0) fun _ _ _ => 0
  simpa only [Finset.sum_empty] using h

/-- A two-form all of whose values are zero stands for the element zero. -/
theorem Module.Basis.evenOfTwoForm_zero_of_forall (e : Module.Basis κ ℝ T) {α : T → T → ℂ}
    (h : ∀ v w, α v w = 0) : e.evenOfTwoForm α = 0 := by
  have h0 : α = fun _ _ => 0 := by
    funext v w
    exact h v w
  rw [h0, e.evenOfTwoForm_zero]

/-- **The element of a two-form does not depend on the basis.**  For a real bilinear alternating
form `α` with complex values, the elements written out in two bases of `T` are equal. -/
theorem Module.Basis.evenOfTwoForm_eq (e : Module.Basis κ ℝ T) (f : Module.Basis κ' ℝ T)
    {α : T → T → ℂ} (hadd : ∀ v v' w, α (v + v') w = α v w + α v' w)
    (hsmul : ∀ (c : ℝ) v w, α (c • v) w = c * α v w) (hswap : ∀ v w, α w v = -α v w) :
    e.evenOfTwoForm α = f.evenOfTwoForm α := by
  have hadd' : ∀ v w w', α v (w + w') = α v w + α v w' := fun v w w' => by
    rw [hswap (w + w') v, hadd, hswap v w, hswap v w']
    ring
  have hsmul' : ∀ (c : ℝ) v w, α v (c • w) = c * α v w := fun c v w => by
    rw [hswap (c • w) v, hsmul, hswap v w]
    ring
  let β : T →ₗ[ℝ] T →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ α hadd
    (fun c v w => by rw [hsmul, Complex.real_smul]) hadd'
    (fun c v w => by rw [hsmul', Complex.real_smul])
  have hβ : ∀ v w, α v w = ∑ p, ∑ q, ((f.repr v p : ℂ) * (f.repr w q : ℂ)) * α (f p) (f q) := by
    intro v w
    change β v w = ∑ p, ∑ q, ((f.repr v p : ℂ) * (f.repr w q : ℂ)) * β (f p) (f q)
    conv_lhs => rw [← f.sum_repr v, ← f.sum_repr w]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
      Complex.real_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have h2 : α = fun v w => ∑ pq : κ' × κ', ((2 : ℂ)⁻¹ * α (f pq.1) (f pq.2)) *
      ((Complex.ofRealCLM.toLinearMap ∘ₗ f.coord pq.1) v *
          (Complex.ofRealCLM.toLinearMap ∘ₗ f.coord pq.2) w -
        (Complex.ofRealCLM.toLinearMap ∘ₗ f.coord pq.1) w *
          (Complex.ofRealCLM.toLinearMap ∘ₗ f.coord pq.2) v) := by
    funext v w
    have hvw : α v w = (2 : ℂ)⁻¹ * (α v w - α w v) := by
      rw [hswap v w]
      ring
    rw [hvw, hβ v w, hβ w v, Fintype.sum_prod_type, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [LinearMap.comp_apply, Module.Basis.coord_apply, ContinuousLinearMap.coe_coe,
      Complex.ofRealCLM_apply]
    ring
  conv_lhs => rw [h2, e.evenOfTwoForm_sum_mul]
  simp only [Module.Basis.evenOfTwoForm_wedge]
  unfold Module.Basis.evenOfTwoForm
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_smul]

end Basis

section Invariant

variable {ι : Type*} [Fintype ι]

/-- **An invariant polynomial is unchanged by conjugation, over a commutative complex algebra.**
Let `P` be an invariant polynomial on the complex matrices and `T`, `T'` complex matrices with
`T' T = 1`.  For a matrix `Ω` with entries in a commutative `ℂ`-algebra, `P (T Ω T') = P (Ω)`:
the two sides are the values at `Ω` of two polynomials which agree at all complex matrices. -/
theorem Matrix.IsInvariantPolynomial.aeval_conj [DecidableEq ι] {P : MvPolynomial (ι × ι) ℂ}
    (hP : Matrix.IsInvariantPolynomial P) {A : Type*} [CommRing A] [Algebra ℂ A]
    {T T' : Matrix ι ι ℂ} (hT : T' * T = 1) (Ω : ι × ι → A) :
    MvPolynomial.aeval (fun ij : ι × ι => ∑ a, ∑ b, (T ij.1 a * T' b ij.2) • Ω (a, b)) P =
      MvPolynomial.aeval Ω P := by
  let g : ι × ι → MvPolynomial (ι × ι) ℂ := fun ij =>
    ∑ a, ∑ b, MvPolynomial.C (T ij.1 a * T' b ij.2) * MvPolynomial.X (a, b)
  have hQ : MvPolynomial.bind₁ g P = P := by
    refine MvPolynomial.funext fun x => ?_
    have h1 : MvPolynomial.eval x (MvPolynomial.bind₁ g P) =
        MvPolynomial.eval (fun ij => MvPolynomial.eval x (g ij)) P :=
      MvPolynomial.aeval_bind₁ x g P
    have h2 : (fun ij : ι × ι => MvPolynomial.eval x (g ij)) =
        fun ij => (T * Matrix.of (fun i j => x (i, j)) * T') ij.1 ij.2 := by
      funext ij
      simp only [g, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    have h3 : (fun ij : ι × ι => (T' * (T * Matrix.of (fun i j => x (i, j)))) ij.1 ij.2) = x := by
      rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
      funext ij
      rfl
    rw [h1, h2, hP (T * Matrix.of (fun i j => x (i, j))) T', h3]
  have h4 : (fun ij : ι × ι => ∑ a, ∑ b, (T ij.1 a * T' b ij.2) • Ω (a, b)) =
      fun ij => MvPolynomial.aeval Ω (g ij) := by
    funext ij
    simp only [g, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.smul_def]
  rw [h4, ← MvPolynomial.aeval_bind₁, hQ]

/-- Every polynomial in the entry of a matrix with one row and one column is invariant. -/
theorem Matrix.isInvariantPolynomial_unit (P : MvPolynomial (Unit × Unit) ℂ) :
    Matrix.IsInvariantPolynomial P := by
  intro X Y
  have h : X * Y = Y * X := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  rw [h]

variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] {T : Type*} [AddCommGroup T] [Module ℝ T]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Change of the basis of the fibre.**  Let `k` be a two-form on `T` with values in the
endomorphisms of a complex vector space `W`, and `s`, `s'` two bases of `W`.  The matrix of
`k` in the basis `s'` is `A Ω A'`, where `Ω` is the matrix in the basis `s` and `A`, `A'` are
the matrices of the change of basis: `s'_i = Σ_a A_ia s_a` and `s_b = Σ_j A'_bj s'_j`. -/
theorem Module.Basis.evenOfTwoForm_repr_eq_sum (e : Module.Basis κ ℝ T)
    (s s' : Module.Basis ι ℂ W) (k : T → T → W →ₗ[ℂ] W) (i j : ι) :
    e.evenOfTwoForm (fun v w => s'.repr (k v w (s' i)) j) =
      ∑ a, ∑ b, (s.repr (s' i) a * s'.repr (s b) j) •
        e.evenOfTwoForm (fun v w => s.repr (k v w (s a)) b) := by
  have h1 : ∀ y : W, s'.repr y j = ∑ b, s.repr y b * s'.repr (s b) j := fun y => by
    conv_lhs => rw [← s.sum_repr y]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  have h2 : (fun v w => s'.repr (k v w (s' i)) j) = fun v w =>
      ∑ ab : ι × ι, (s.repr (s' i) ab.1 * s'.repr (s ab.2) j) * s.repr (k v w (s ab.1)) ab.2 := by
    funext v w
    have h3 : k v w (s' i) = ∑ a, s.repr (s' i) a • k v w (s a) := by
      conv_lhs => rw [← s.sum_repr (s' i)]
      simp only [map_sum, map_smul]
    rw [h3, Fintype.sum_prod_type]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h2, e.evenOfTwoForm_sum_mul, Fintype.sum_prod_type]

/-- **The value of an invariant polynomial on the matrix of a two-form does not depend on the
bases.**  Let `k` be a real bilinear alternating form on `T` with values in the endomorphisms of
a complex vector space `W`.  For an invariant polynomial `P`, the value of `P` at the matrix of
the even elements of the coefficient two-forms of `k` is the same for every basis of `T` and
every basis of `W`. -/
theorem Matrix.IsInvariantPolynomial.aeval_evenOfTwoForm_eq {P : MvPolynomial (ι × ι) ℂ}
    (hP : Matrix.IsInvariantPolynomial P) (e : Module.Basis κ ℝ T) (e' : Module.Basis κ' ℝ T)
    (s s' : Module.Basis ι ℂ W) {k : T → T → W →ₗ[ℂ] W}
    (hadd : ∀ v v' w, k (v + v') w = k v w + k v' w)
    (hsmul : ∀ (c : ℝ) v w, k (c • v) w = (c : ℂ) • k v w) (hswap : ∀ v w, k w v = -k v w) :
    MvPolynomial.aeval (fun ij : ι × ι =>
        e'.evenOfTwoForm fun v w => s'.repr (k v w (s' ij.1)) ij.2) P =
      MvPolynomial.aeval (fun ij : ι × ι =>
        e.evenOfTwoForm fun v w => s.repr (k v w (s ij.1)) ij.2) P := by
  classical
  have h1 : (fun ij : ι × ι => e'.evenOfTwoForm fun v w => s'.repr (k v w (s' ij.1)) ij.2) =
      fun ij => ∑ a, ∑ b, (s.repr (s' ij.1) a * s'.repr (s b) ij.2) •
        e.evenOfTwoForm (fun v w => s.repr (k v w (s a)) b) := by
    funext ij
    rw [← e.evenOfTwoForm_repr_eq_sum s s' k ij.1 ij.2]
    refine e'.evenOfTwoForm_eq e (fun v v' w => ?_) (fun c v w => ?_) (fun v w => ?_)
    · rw [hadd, LinearMap.add_apply, map_add, Finsupp.add_apply]
    · rw [hsmul, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    · rw [hswap, LinearMap.neg_apply, map_neg, Finsupp.neg_apply]
  have hT : (Matrix.of fun b j => s'.repr (s b) j) * (Matrix.of fun i a => s.repr (s' i) a) =
      1 := by
    ext b a
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h2 : ∑ j, s'.repr (s b) j * s.repr (s' j) a = s.repr (s b) a := by
      conv_rhs => rw [← s'.sum_repr (s b)]
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    rw [h2, Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  rw [h1]
  exact Matrix.IsInvariantPolynomial.aeval_conj hP (T := Matrix.of fun i a => s.repr (s' i) a)
    (T' := Matrix.of fun b j => s'.repr (s b) j) hT
    (fun ab : ι × ι => e.evenOfTwoForm fun v w => s.repr (k v w (s ab.1)) ab.2)

/-- **The value of an invariant polynomial on the matrix of an alternating two-form with values
in endomorphisms does not depend on the bases.**  Here the two-form is a continuous alternating
map `k` on a real topological vector space `T` with values in the continuous complex
endomorphisms of `W`. -/
theorem Matrix.IsInvariantPolynomial.aeval_evenOfTwoForm_alternating_eq
    {P : MvPolynomial (ι × ι) ℂ} (hP : Matrix.IsInvariantPolynomial P) [TopologicalSpace T]
    [Module ℝ W] [IsScalarTower ℝ ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] (k : T [⋀^Fin 2]→L[ℝ] (W →L[ℂ] W)) (e : Module.Basis κ ℝ T)
    (e' : Module.Basis κ' ℝ T) (s s' : Module.Basis ι ℂ W) :
    MvPolynomial.aeval (fun ij : ι × ι =>
        e'.evenOfTwoForm fun v w => s'.repr (k ![v, w] (s' ij.1)) ij.2) P =
      MvPolynomial.aeval (fun ij : ι × ι =>
        e.evenOfTwoForm fun v w => s.repr (k ![v, w] (s ij.1)) ij.2) P := by
  refine hP.aeval_evenOfTwoForm_eq e e' s s'
    (k := fun v w => (k ![v, w] : W →ₗ[ℂ] W)) (fun v v' w => ?_) (fun c v w => ?_)
    (fun v w => ?_)
  · have h := k.toAlternatingMap.map_vecCons_add ![w] v v'
    refine LinearMap.ext fun z => ?_
    exact congrArg (fun L : W →L[ℂ] W => L z) h
  · have h := k.toAlternatingMap.map_vecCons_smul ![w] c v
    refine LinearMap.ext fun z => ?_
    have h1 : (k ![c • v, w]) z = c • (k ![v, w]) z :=
      congrArg (fun L : W →L[ℂ] W => L z) h
    rw [LinearMap.smul_apply]
    exact h1.trans (IsScalarTower.algebraMap_smul ℂ c _).symm
  · have h := k.toAlternatingMap.map_swap ![v, w] (i := 0) (j := 1) (by decide)
    have h1 : (![v, w] : Fin 2 → T) ∘ Equiv.swap 0 1 = ![w, v] := by
      funext i
      fin_cases i <;> simp
    rw [h1] at h
    refine LinearMap.ext fun z => ?_
    exact congrArg (fun L : W →L[ℂ] W => L z) h

end Invariant
