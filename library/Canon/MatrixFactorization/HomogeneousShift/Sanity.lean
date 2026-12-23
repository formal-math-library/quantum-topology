import Canon.MatrixFactorization.HomogeneousShift
import Canon.MatrixFactorization.Homogeneous.Sanity
import Canon.MatrixFactorization.Operations
import Canon.Lemmas.MatrixFactorization.HomogeneousCubic
import Mathlib.Tactic

/-!
# Tests for the shifts of graded factorizations

The grading shift `M{m}` raises the degree of every element of the two modules by `m` and keeps
the two maps; the shifts by `m` and `m'` compose to the shift by `m + m'`, and the shift by `0`
does nothing. The cohomological shift `M⟨1⟩` exchanges the two modules with their gradings and
changes the sign of the two maps; applied twice it gives `M` back, and it commutes with the
grading shift. The values are computed on the factorization `ℚ[x] --x--> ℚ[x]{1} --x²--> ℚ[x]`
of `x³` and on the factorizations `{a, b}`, for which `{a, b}⟨1⟩` is `{b, a}{deg b - n - 1}` up
to the sign of one generator. Both shifts agree with the shifts of the theorem library.
-/

namespace MatrixFactorization

namespace HomogeneousFactorization

open MvPolynomial

section Degree

variable {k ι : Type} [Field k] {wt : ι → ℤ} {n : ℤ} {w : MvPolynomial ι k}

/-- The element `x` of the module `M⁰` is homogeneous of degree `j`: its coefficient at each
basis element `e` is a homogeneous polynomial of degree `j - deg e`. -/
def gradingShift.Test.HasDegree₀ (M : HomogeneousFactorization k ι wt n w) (x : M.M₀) (j : ℤ) :
    Prop :=
  ∀ g, IsWeightedHomogeneous wt (M.basis₀.repr x g) (j - M.deg₀ g)

/-- The element `y` of the module `M¹` is homogeneous of degree `j`: its coefficient at each
basis element `e` is a homogeneous polynomial of degree `j - deg e`. -/
def gradingShift.Test.HasDegree₁ (M : HomogeneousFactorization k ι wt n w) (y : M.M₁) (j : ℤ) :
    Prop :=
  ∀ g, IsWeightedHomogeneous wt (M.basis₁.repr y g) (j - M.deg₁ g)

end Degree

namespace gradingShift.Test

section General

variable {k ι : Type} [Field k] {wt : ι → ℤ} {n : ℤ} {w : MvPolynomial ι k}

/-- Property. The grading is raised by `m`: an element of `M⁰` has degree `j` in `M` exactly
when it has degree `j + m` in `M{m}`, and the same holds for the elements of `M¹`. -/
theorem hasDegree_gradingShift_iff (M : HomogeneousFactorization k ι wt n w) (m j : ℤ)
    (x : M.M₀) (y : M.M₁) :
    (HasDegree₀ (M.gradingShift m) x (j + m) ↔ HasDegree₀ M x j) ∧
      (HasDegree₁ (M.gradingShift m) y (j + m) ↔ HasDegree₁ M y j) := by
  constructor
  · refine forall_congr' fun g => ?_
    have e : j + m - (M.deg₀ g + m) = j - M.deg₀ g := by ring
    show IsWeightedHomogeneous wt _ (j + m - (M.deg₀ g + m)) ↔ _
    rw [e]
    exact Iff.rfl
  · refine forall_congr' fun g => ?_
    have e : j + m - (M.deg₁ g + m) = j - M.deg₁ g := by ring
    show IsWeightedHomogeneous wt _ (j + m - (M.deg₁ g + m)) ↔ _
    rw [e]
    exact Iff.rfl

/-- Value. The basis elements of `M⁰{m}` and of `M¹{m}` are those of `M⁰` and of `M¹`, with
`m` added to their degrees. -/
theorem gradingShift_deg (M : HomogeneousFactorization k ι wt n w) (m : ℤ) (g : M.G₀)
    (h : M.G₁) :
    (M.gradingShift m).basis₀ g = M.basis₀ g ∧ (M.gradingShift m).deg₀ g = M.deg₀ g + m ∧
      (M.gradingShift m).basis₁ h = M.basis₁ h ∧ (M.gradingShift m).deg₁ h = M.deg₁ h + m :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Property. The two maps of `M{m}` are the two maps of `M`. -/
theorem gradingShift_d (M : HomogeneousFactorization k ι wt n w) (m : ℤ) :
    (M.gradingShift m).d₀ = M.d₀ ∧ (M.gradingShift m).d₁ = M.d₁ :=
  ⟨rfl, rfl⟩

/-- Property. The grading shift by `0` does nothing. -/
theorem gradingShift_zero (M : HomogeneousFactorization k ι wt n w) : M.gradingShift 0 = M := by
  cases M
  simp [gradingShift]

/-- Property. Shifting the grading by `m` and then by `m'` is shifting it by `m + m'`. -/
theorem gradingShift_gradingShift (M : HomogeneousFactorization k ι wt n w) (m m' : ℤ) :
    (M.gradingShift m).gradingShift m' = M.gradingShift (m + m') := by
  cases M
  simp [gradingShift, add_assoc]

/-- Property. The grading shift by `-m` undoes the grading shift by `m`. -/
theorem gradingShift_neg_gradingShift (M : HomogeneousFactorization k ι wt n w) (m : ℤ) :
    (M.gradingShift m).gradingShift (-m) = M := by
  rw [gradingShift_gradingShift, add_neg_cancel, gradingShift_zero]

/-- Property. The cohomological shift commutes with the grading shift:
`(M{m})⟨1⟩ = (M⟨1⟩){m}`. -/
theorem parityShift_gradingShift (M : HomogeneousFactorization k ι wt n w) (m : ℤ) :
    (M.gradingShift m).parityShift = M.parityShift.gradingShift m :=
  rfl

/-- Value. The grading shift of `{a, b}`, which is `R --a--> R{n + 1 - deg a} --b--> R`, is
`R{m} --a--> R{n + 1 - deg a + m} --b--> R{m}`. -/
theorem gradingShift_koszulPair {a b : MvPolynomial ι k} {α : ℤ}
    (ha : IsWeightedHomogeneous wt a α) (hb : IsWeightedHomogeneous wt b (2 * (n + 1) - α))
    (m : ℤ) (p : MvPolynomial ι k) :
    ((koszulPair wt n ha hb).gradingShift m).deg₀ () = m ∧
      ((koszulPair wt n ha hb).gradingShift m).deg₁ () = n + 1 - α + m ∧
      ((koszulPair wt n ha hb).gradingShift m).d₀ p = a * p ∧
      ((koszulPair wt n ha hb).gradingShift m).d₁ p = b * p :=
  ⟨zero_add m, rfl, rfl, rfl⟩

end General

section Cubic

/-- Value. For `M = ℚ[x] --x--> ℚ[x]{1} --x²--> ℚ[x]`, with `x` of degree `2`, the generators
of `M{3}` have the degrees `3` and `4`, and its maps are the multiplications by `x` and by
`x²`. -/
theorem gradingShift_cubic :
    (cubic.gradingShift 3).deg₀ () = 3 ∧ (cubic.gradingShift 3).deg₁ () = 4 ∧
      (cubic.gradingShift 3).d₀ (1 : MvPolynomial Unit ℚ) = X () ∧
      (cubic.gradingShift 3).d₁ (1 : MvPolynomial Unit ℚ) = X () ^ 2 := by
  refine ⟨by show (0 : ℤ) + 3 = 3; norm_num, by show (1 : ℤ) + 3 = 4; norm_num, ?_, ?_⟩
  · show (X () : MvPolynomial Unit ℚ) • (1 : MvPolynomial Unit ℚ) = X ()
    rw [smul_eq_mul, mul_one]
  · show (X () ^ 2 : MvPolynomial Unit ℚ) • (1 : MvPolynomial Unit ℚ) = X () ^ 2
    rw [smul_eq_mul, mul_one]

/-- Value. In `ℚ[x]{m}`, the first module of the shift by `m` of `ℚ[x] --x--> ℚ[x]{1} -->
ℚ[x]`, the polynomial `1` has degree `m` and `x` has degree `2 + m`. -/
theorem hasDegree₀_gradingShift_cubic (m : ℤ) :
    HasDegree₀ (cubic.gradingShift m) (1 : MvPolynomial Unit ℚ) m ∧
      HasDegree₀ (cubic.gradingShift m) (X () : MvPolynomial Unit ℚ) (2 + m) := by
  constructor
  · intro g
    show IsWeightedHomogeneous _
      ((Module.Basis.singleton Unit (MvPolynomial Unit ℚ)).repr 1 ()) (m - (0 + m))
    rw [Module.Basis.singleton_repr]
    have e : m - (0 + m) = 0 := by ring
    rw [e]
    exact isWeightedHomogeneous_one ℚ _
  · intro g
    show IsWeightedHomogeneous _
      ((Module.Basis.singleton Unit (MvPolynomial Unit ℚ)).repr (X ()) ()) (2 + m - (0 + m))
    rw [Module.Basis.singleton_repr]
    have e : 2 + m - (0 + m) = 2 := by ring
    rw [e]
    exact isWeightedHomogeneous_X ℚ (fun _ : Unit => (2 : ℤ)) ()

/-- Non-example. The grading is raised, not lowered: in `ℚ[x]{1}` the polynomial `1` does not
have the degree `-1`. -/
theorem not_hasDegree₀_gradingShift_cubic :
    ¬ HasDegree₀ (cubic.gradingShift 1) (1 : MvPolynomial Unit ℚ) (-1) := by
  intro h
  have h1 := h ()
  have h2 := (hasDegree₀_gradingShift_cubic 1).1 ()
  have := IsWeightedHomogeneous.inj_right (by
    show (Module.Basis.singleton Unit (MvPolynomial Unit ℚ)).repr 1 () ≠ 0
    rw [Module.Basis.singleton_repr]
    exact one_ne_zero) h1 h2
  omega

/-- Non-example. A grading shift by a non-zero integer changes the factorization. -/
theorem gradingShift_cubic_ne {m : ℤ} (hm : m ≠ 0) : cubic.gradingShift m ≠ cubic := by
  intro h
  have key : ∀ M : HomogeneousFactorization ℚ Unit (fun _ => 2) 2 (X () * X () ^ 2),
      M = cubic → ∀ g, M.deg₀ g = 0 := by
    rintro _ rfl g
    rfl
  have h3 : (0 : ℤ) + m = 0 := key _ h ()
  omega

end Cubic

section Link

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Link. Under the passage from a pair `M⁰ ⇄ M¹` to the graded factorizations of the theorem
library, which keep one module `M⁰ ⊕ M¹`, the grading shift is the grading shift of the
theorem library. -/
theorem toGradedFactorization_gradingShift
    (M : HomogeneousFactorization ℚ ι (fun _ => 2) n w) (m : ℤ) :
    (M.gradingShift m).toGradedFactorization = M.toGradedFactorization.gradingShift m := by
  unfold toGradedFactorization GradedFactorization.gradingShift gradingShift
  congr 1
  funext g
  cases g <;> rfl

end Link

end gradingShift.Test

namespace parityShift.Test

open gradingShift.Test

section General

variable {k ι : Type} [Field k] {wt : ι → ℤ} {n : ℤ} {w : MvPolynomial ι k}

/-- Value. The maps of `M⟨1⟩` are `-d¹ : M¹ → M⁰` and `-d⁰ : M⁰ → M¹`. -/
theorem parityShift_d (M : HomogeneousFactorization k ι wt n w) (x : M.M₀) (y : M.M₁) :
    M.parityShift.d₀ y = -M.d₁ y ∧ M.parityShift.d₁ x = -M.d₀ x :=
  ⟨rfl, rfl⟩

/-- Property. The cohomological shift leaves the gradings of `M⁰` and `M¹` as they are: the
elements of degree `j` of the first module of `M⟨1⟩` are the elements of degree `j` of `M¹`,
and those of its second module are the elements of degree `j` of `M⁰`. -/
theorem hasDegree_parityShift_iff (M : HomogeneousFactorization k ι wt n w) (j : ℤ) (x : M.M₀)
    (y : M.M₁) :
    (HasDegree₀ M.parityShift y j ↔ HasDegree₁ M y j) ∧
      (HasDegree₁ M.parityShift x j ↔ HasDegree₀ M x j) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Property. The cohomological shift applied twice gives the factorization back. -/
theorem parityShift_parityShift (M : HomogeneousFactorization k ι wt n w) :
    M.parityShift.parityShift = M := by
  cases M
  simp only [parityShift]
  congr 1 <;> exact neg_neg _

/-- Value. The source's formula `{a, b}⟨1⟩ = {b, a}{deg b - n - 1}`, for `a` of degree `α` and
`b` of degree `β` with `α + β = 2 (n + 1)`: the generators of the two sides have the same
degrees, and the maps of the left side are the negatives of the maps of the right side, so
that the two sides differ by the sign of one generator. -/
theorem parityShift_koszulPair {a b : MvPolynomial ι k} {α β : ℤ}
    (ha : IsWeightedHomogeneous wt a α) (hb : IsWeightedHomogeneous wt b (2 * (n + 1) - α))
    (hb' : IsWeightedHomogeneous wt b β) (ha' : IsWeightedHomogeneous wt a (2 * (n + 1) - β))
    (hαβ : α + β = 2 * (n + 1)) (p : MvPolynomial ι k) :
    (koszulPair wt n ha hb).parityShift.deg₀ () =
        ((koszulPair wt n hb' ha').gradingShift (β - n - 1)).deg₀ () ∧
      (koszulPair wt n ha hb).parityShift.deg₁ () =
        ((koszulPair wt n hb' ha').gradingShift (β - n - 1)).deg₁ () ∧
      (koszulPair wt n ha hb).parityShift.d₀ p =
        -((koszulPair wt n hb' ha').gradingShift (β - n - 1)).d₀ p ∧
      (koszulPair wt n ha hb).parityShift.d₁ p =
        -((koszulPair wt n hb' ha').gradingShift (β - n - 1)).d₁ p := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · show n + 1 - α = 0 + (β - n - 1)
    linarith
  · show (0 : ℤ) = n + 1 - β + (β - n - 1)
    ring

end General

section Cubic

/-- Value. For `M = ℚ[x] --x--> ℚ[x]{1} --x²--> ℚ[x]` the shift `M⟨1⟩` is
`ℚ[x]{1} --(-x²)--> ℚ[x] --(-x)--> ℚ[x]{1}`. -/
theorem parityShift_cubic :
    cubic.parityShift.deg₀ () = 1 ∧ cubic.parityShift.deg₁ () = 0 ∧
      cubic.parityShift.d₀ (1 : MvPolynomial Unit ℚ) = -X () ^ 2 ∧
      cubic.parityShift.d₁ (1 : MvPolynomial Unit ℚ) = -X () := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show -((X () ^ 2 : MvPolynomial Unit ℚ) • (1 : MvPolynomial Unit ℚ)) = -X () ^ 2
    rw [smul_eq_mul, mul_one]
  · show -((X () : MvPolynomial Unit ℚ) • (1 : MvPolynomial Unit ℚ)) = -X ()
    rw [smul_eq_mul, mul_one]

/-- Non-example. The signs matter: the first map of the shift of
`ℚ[x] --x--> ℚ[x]{1} --x²--> ℚ[x]` does not send `1` to `x²`. -/
theorem parityShift_cubic_d₀_ne :
    cubic.parityShift.d₀ (1 : MvPolynomial Unit ℚ) ≠ X () ^ 2 := by
  rw [parityShift_cubic.2.2.1]
  exact fun h => X_sq_ne_neg_X_sq h.symm

/-- Non-example. The cohomological shift is not a grading shift: no grading shift of
`M = ℚ[x] --x--> ℚ[x]{1} --x²--> ℚ[x]` has the first map of `M⟨1⟩`. -/
theorem parityShift_cubic_ne_gradingShift (m : ℤ) :
    cubic.parityShift.d₀ (1 : MvPolynomial Unit ℚ) ≠
      (cubic.gradingShift m).d₀ (1 : MvPolynomial Unit ℚ) := by
  rw [parityShift_cubic.2.2.1]
  intro h
  have h' : -(X () : MvPolynomial Unit ℚ) ^ 2 = X () := by
    refine h.trans ?_
    show (X () : MvPolynomial Unit ℚ) • (1 : MvPolynomial Unit ℚ) = X ()
    rw [smul_eq_mul, mul_one]
  exact X_ne_neg_X_sq h'.symm

end Cubic

section Link

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Link. Under the passage from a pair `M⁰ ⇄ M¹` to the graded factorizations of the theorem
library, which keep one module `M⁰ ⊕ M¹` with a parity on its basis, the cohomological shift is
the shift of the theorem library: the exchange of the two summands is an isomorphism that
commutes with the differentials and carries each basis element to the same basis element, with
the same parity and the same degree. -/
theorem exists_linearEquiv_toGradedFactorization_parityShift
    (M : HomogeneousFactorization ℚ ι (fun _ => 2) n w) :
    ∃ e : M.parityShift.toGradedFactorization.carrier ≃ₗ[MvPolynomial ι ℚ]
        M.toGradedFactorization.shift.carrier,
      (∀ x, e (M.parityShift.toGradedFactorization.d x) =
        M.toGradedFactorization.shift.d (e x)) ∧
      ∀ g, e (M.parityShift.toGradedFactorization.basis g) =
          M.toGradedFactorization.shift.basis g.swap ∧
        M.parityShift.toGradedFactorization.parity g =
          M.toGradedFactorization.shift.parity g.swap ∧
        M.parityShift.toGradedFactorization.deg g =
          M.toGradedFactorization.shift.deg g.swap := by
  refine ⟨LinearEquiv.prodComm (MvPolynomial ι ℚ) M.M₁ M.M₀, ?_, ?_⟩
  · rintro ⟨b, a⟩
    show (-M.d₁ b, -M.d₀ a) = -(M.d₁ b, M.d₀ a)
    rfl
  · rintro (g | g)
    · refine ⟨?_, ?_, rfl⟩
      · rw [(toGradedFactorization_inl M.parityShift g).1]
        exact ((toGradedFactorization_inr M g).1).symm
      · show (0 : ZMod 2) = 1 + 1
        decide
    · refine ⟨?_, ?_, rfl⟩
      · rw [(toGradedFactorization_inr M.parityShift g).1]
        exact ((toGradedFactorization_inl M g).1).symm
      · show (1 : ZMod 2) = 0 + 1
        decide

end Link

end parityShift.Test

end HomogeneousFactorization

end MatrixFactorization
