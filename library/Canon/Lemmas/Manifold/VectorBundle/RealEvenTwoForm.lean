/-
Real two-forms as even elements of an exterior algebra, and the values of invariant polynomials
on matrices of such elements.
-/
import Canon.Lemmas.Manifold.VectorBundle.EvenTwoForm
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Real two-forms as even elements of the exterior algebra

The elements of even degree of the exterior algebra over `ℝ` of the dual of a real vector space
`T` make up a commutative algebra, in which the alternating bilinear forms on `T` sit in degree
two.  An invariant polynomial takes the same value at the matrices of a two-form with values in
the endomorphisms of a real vector space in all bases.

## Main definitions

* `Module.Basis.realEvenOfTwoForm e α`: the even element `½ Σ_{a, b} α (e_a, e_b) e^a e^b` of the
  bilinear form `α`.

## Main results

* `Module.Basis.realEvenOfTwoForm_mul_wedge`: the form `φ ∧ ψ` gives the product `φ ψ`.
* `Matrix.IsInvariantPolynomial.aeval_conj_of_infinite`: an invariant polynomial over an infinite
  field is unchanged by conjugation, over every commutative algebra.
* `Matrix.IsInvariantPolynomial.aeval_realEvenOfTwoForm_eq`: the value of an invariant polynomial
  on the matrix of a two-form does not depend on the bases.
-/

open scoped IsMulCommutative

noncomputable section

section Conj

variable {ι : Type*} [Fintype ι] {k : Type*} [Field k] [Infinite k]

/-- **An invariant polynomial over an infinite field is unchanged by conjugation, over every
commutative algebra**: for `T' T = 1` the two sides of `P (T Ω T') = P (Ω)` are the values at `Ω`
of two polynomials which agree at all matrices over the field. -/
theorem Matrix.IsInvariantPolynomial.aeval_conj_of_infinite [DecidableEq ι]
    {P : MvPolynomial (ι × ι) k} (hP : Matrix.IsInvariantPolynomial P) {A : Type*} [CommRing A]
    [Algebra k A] {T T' : Matrix ι ι k} (hT : T' * T = 1) (Ω : ι × ι → A) :
    MvPolynomial.aeval (fun ij : ι × ι => ∑ a, ∑ b, (T ij.1 a * T' b ij.2) • Ω (a, b)) P =
      MvPolynomial.aeval Ω P := by
  let g : ι × ι → MvPolynomial (ι × ι) k := fun ij =>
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

end Conj

section Basis

variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- The even element `½ Σ_{a, b} α (e_a, e_b) e^a e^b` of the exterior algebra of the dual of `T`
given by a function `α` of two vectors and a basis `e` of `T`, the sum over all pairs. -/
def Module.Basis.realEvenOfTwoForm (e : Module.Basis κ ℝ T) (α : T → T → ℝ) :
    CliffordAlgebra.even (0 : QuadraticForm ℝ (Module.Dual ℝ T)) :=
  (2 : ℝ)⁻¹ • ∑ a, ∑ b, α (e a) (e b) •
    (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ T))).bilin (e.coord a) (e.coord b)

/-- The element of a two-form is additive and homogeneous in the form. -/
theorem Module.Basis.realEvenOfTwoForm_sum_mul (e : Module.Basis κ ℝ T) {J : Type*}
    (s : Finset J) (c : J → ℝ) (β : J → T → T → ℝ) :
    e.realEvenOfTwoForm (fun v w => ∑ j ∈ s, c j * β j v w) =
      ∑ j ∈ s, c j • e.realEvenOfTwoForm (β j) := by
  simp only [Module.Basis.realEvenOfTwoForm, Finset.sum_smul, mul_smul, Finset.smul_sum,
    smul_comm (c _)]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

/-- The two-form zero gives the element zero. -/
theorem Module.Basis.realEvenOfTwoForm_zero_of_forall (e : Module.Basis κ ℝ T) {α : T → T → ℝ}
    (h : ∀ v w, α v w = 0) : e.realEvenOfTwoForm α = 0 := by
  simp [Module.Basis.realEvenOfTwoForm, h]

/-- **The wedge of two one-forms is their product.**  The two-form
`(v, w) ↦ c (φ v ψ w - φ w ψ v)` gives the element `c φ ψ`, in every basis. -/
theorem Module.Basis.realEvenOfTwoForm_mul_wedge (e : Module.Basis κ ℝ T) (c : ℝ)
    (φ ψ : Module.Dual ℝ T) :
    e.realEvenOfTwoForm (fun v w => c * (φ v * ψ w - φ w * ψ v)) =
      c • (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ T))).bilin φ ψ := by
  have h1 : (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ T))).bilin φ ψ =
      ∑ p, ∑ q, (φ (e p) * ψ (e q)) •
        (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ T))).bilin
          (e.coord p) (e.coord q) := by
    conv_lhs => rw [← e.sum_dual_apply_smul_coord φ, ← e.sum_dual_apply_smul_coord ψ]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm]
  have h2 : ∑ p, ∑ q, (φ (e q) * ψ (e p)) •
        (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ T))).bilin
          (e.coord p) (e.coord q) =
      -∑ p, ∑ q, (φ (e p) * ψ (e q)) •
        (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ T))).bilin
          (e.coord p) (e.coord q) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ExteriorAlgebra.even_ι_bilin_swap, smul_neg]
  unfold Module.Basis.realEvenOfTwoForm
  simp only [mul_smul c, sub_smul, ← Finset.smul_sum, Finset.sum_sub_distrib]
  rw [h2, sub_neg_eq_add, ← h1, smul_comm, ← two_smul ℝ, smul_smul (2 : ℝ)⁻¹,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **The element of an alternating bilinear form does not depend on the basis.** -/
theorem Module.Basis.realEvenOfTwoForm_eq (e : Module.Basis κ ℝ T) (f : Module.Basis κ' ℝ T)
    (β : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (hswap : ∀ v w, β w v = -β v w) :
    e.realEvenOfTwoForm (fun v w => β v w) = f.realEvenOfTwoForm (fun v w => β v w) := by
  have hβ : ∀ v w, β v w = ∑ p, ∑ q, (f.repr v p * f.repr w q) * β (f p) (f q) := by
    intro v w
    conv_lhs => rw [← f.sum_repr v, ← f.sum_repr w]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have h2 : (fun v w => β v w) = fun v w => ∑ pq : κ' × κ', ((2 : ℝ)⁻¹ * β (f pq.1) (f pq.2)) *
      (f.coord pq.1 v * f.coord pq.2 w - f.coord pq.1 w * f.coord pq.2 v) := by
    funext v w
    have hvw : β v w = (2 : ℝ)⁻¹ * (β v w - β w v) := by
      rw [hswap v w]
      ring
    rw [hvw, hβ v w, hβ w v, Fintype.sum_prod_type, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Module.Basis.coord_apply]
    ring
  conv_lhs => rw [h2, e.realEvenOfTwoForm_sum_mul]
  have h3 : ∀ a b, e.realEvenOfTwoForm
      (fun v w => f.coord a v * f.coord b w - f.coord a w * f.coord b v) =
      (CliffordAlgebra.even.ι (0 : QuadraticForm ℝ (Module.Dual ℝ T))).bilin
        (f.coord a) (f.coord b) := by
    intro a b
    simpa only [one_mul, one_smul] using e.realEvenOfTwoForm_mul_wedge 1 (f.coord a) (f.coord b)
  simp only [h3]
  unfold Module.Basis.realEvenOfTwoForm
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  simp only [Finset.smul_sum, smul_smul]

variable {ι : Type*} [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- **The value of an invariant polynomial on the matrix of an alternating two-form with values
in the endomorphisms of a real vector space does not depend on the bases.** -/
theorem Matrix.IsInvariantPolynomial.aeval_realEvenOfTwoForm_eq {P : MvPolynomial (ι × ι) ℝ}
    (hP : Matrix.IsInvariantPolynomial P) [TopologicalSpace T] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] (k : T [⋀^Fin 2]→L[ℝ] (W →L[ℝ] W))
    (e : Module.Basis κ ℝ T) (e' : Module.Basis κ' ℝ T) (s s' : Module.Basis ι ℝ W) :
    MvPolynomial.aeval (fun ij : ι × ι =>
        e'.realEvenOfTwoForm fun v w => s'.repr (k ![v, w] (s' ij.1)) ij.2) P =
      MvPolynomial.aeval (fun ij : ι × ι =>
        e.realEvenOfTwoForm fun v w => s.repr (k ![v, w] (s ij.1)) ij.2) P := by
  classical
  have hadd : ∀ v v' w z, k ![v + v', w] z = k ![v, w] z + k ![v', w] z := fun v v' w z =>
    congrArg (fun L : W →L[ℝ] W => L z) (k.toAlternatingMap.map_vecCons_add ![w] v v')
  have hsmul : ∀ (c : ℝ) v w z, k ![c • v, w] z = c • k ![v, w] z := fun c v w z =>
    congrArg (fun L : W →L[ℝ] W => L z) (k.toAlternatingMap.map_vecCons_smul ![w] c v)
  have hswap : ∀ v w z, k ![w, v] z = -k ![v, w] z := fun v w z => by
    have h := k.toAlternatingMap.map_swap ![v, w] (i := 0) (j := 1) (by decide)
    have h1 : (![v, w] : Fin 2 → T) ∘ Equiv.swap 0 1 = ![w, v] := by
      funext i
      fin_cases i <;> simp
    rw [h1] at h
    exact congrArg (fun L : W →L[ℝ] W => L z) h
  let β : ι → ι → T →ₗ[ℝ] T →ₗ[ℝ] ℝ := fun a b =>
    LinearMap.mk₂ ℝ (fun v w => s'.repr (k ![v, w] (s' a)) b)
      (fun v v' w => by rw [hadd, map_add, Finsupp.add_apply])
      (fun c v w => by rw [hsmul, map_smul, Finsupp.smul_apply])
      (fun v w w' => by
        rw [hswap (w + w') v, hadd, hswap w v, hswap w' v]
        simp only [map_add, map_neg, Finsupp.add_apply, Finsupp.neg_apply]
        ring)
      (fun c v w => by
        rw [hswap (c • w) v, hsmul, hswap w v]
        simp only [map_smul, map_neg, Finsupp.neg_apply, Finsupp.smul_apply, smul_neg])
  have hrepr : ∀ (b : Module.Basis ι ℝ W) (y : W) (j : ι),
      s'.repr y j = ∑ c, b.repr y c * s'.repr (b c) j := fun b y j => by
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  have h1 : (fun ij : ι × ι =>
        e'.realEvenOfTwoForm fun v w => s'.repr (k ![v, w] (s' ij.1)) ij.2) =
      fun ij => ∑ a, ∑ b, (s.repr (s' ij.1) a * s'.repr (s b) ij.2) •
        e.realEvenOfTwoForm (fun v w => s.repr (k ![v, w] (s a)) b) := by
    funext ij
    refine (e'.realEvenOfTwoForm_eq e (β ij.1 ij.2) fun v w => ?_).trans ?_
    · change s'.repr (k ![w, v] (s' ij.1)) ij.2 = -s'.repr (k ![v, w] (s' ij.1)) ij.2
      rw [hswap, map_neg, Finsupp.neg_apply]
    have h2 : (fun v w => β ij.1 ij.2 v w) = fun v w => ∑ ab : ι × ι,
        (s.repr (s' ij.1) ab.1 * s'.repr (s ab.2) ij.2) *
          s.repr (k ![v, w] (s ab.1)) ab.2 := by
      funext v w
      change s'.repr (k ![v, w] (s' ij.1)) ij.2 = _
      have h3 : k ![v, w] (s' ij.1) = ∑ a, s.repr (s' ij.1) a • k ![v, w] (s a) := by
        conv_lhs => rw [← s.sum_repr (s' ij.1)]
        simp only [map_sum, map_smul]
      rw [h3, Fintype.sum_prod_type]
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hrepr s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [h2, e.realEvenOfTwoForm_sum_mul, Fintype.sum_prod_type]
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
  exact hP.aeval_conj_of_infinite (T := Matrix.of fun i a => s.repr (s' i) a)
    (T' := Matrix.of fun b j => s'.repr (s b) j) hT
    (fun ab : ι × ι => e.realEvenOfTwoForm fun v w => s.repr (k ![v, w] (s ab.1)) ab.2)

end Basis
