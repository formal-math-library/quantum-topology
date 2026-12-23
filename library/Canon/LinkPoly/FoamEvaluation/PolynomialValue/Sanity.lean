/-
Tests for the evaluation as a symmetric polynomial.
-/
import Canon.LinkPoly.FoamEvaluation.PolynomialValue
import Canon.LinkPoly.FoamEvaluation.Evaluation.Sanity
import Canon.LinkPoly.FoamEvaluation.Foam.Sanity
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading

/-!
# Tests for the evaluation as a symmetric polynomial

* The empty foam has value `1`; for `N = 1` the sphere with `xᵏ` has value `-x₁ᵏ`; for `N = 2` the
  sphere with one dot has value `-1` and the theta foam with one dot `-1`.
* A foam that is not closed gets `0`.
* The value has the variables of positive degree: for `N = 2` the sphere of thickness `2` with
  `x + y` has value `-(x₁ + x₂)`, also over `ℤ/2`, and the surface of genus two with one dot
  `-(x₁ - x₂)²`; for `N = 3` the sphere with two dots has value `-1`.
* Of a closed foam with homogeneous decorations every monomial has twice its degree equal to the
  degree of the foam, a Kempe move of neighbouring pigments changes the sign exponent as the lemma
  of the source says, and a change of coefficients maps the value to the value.
-/

namespace GlFoam.PolynomialValueTest

set_option maxSynthPendingDepth 3

open Witness EvaluationTest

/-- A decorated foam with a given evaluation has the corresponding value over every ring. -/
theorem value_of_evaluation {α : Type} [DecidableEq α] (F : DecoratedFoam α)
    (hF : F.toFoam.IsClosed) (N : ℕ) (k : Type) [CommRing k] (p : SymPoly N ℤ)
    (h : algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p.1 =
      F.evaluation N) :
    (F.polynomialValue N k).1 = MvPolynomial.map (Int.castRingHom k) p.1 := by
  show MvPolynomial.map (Int.castRingHom k) (F.integralValue N).1 = _
  rw [F.integralValue_eq N hF p h]

/-- The empty foam has the value `1`. -/
theorem empty_value (N : ℕ) (k : Type) [CommRing k] :
    emptyDecorated.polynomialValue N k = 1 := by
  refine Subtype.ext ((value_of_evaluation emptyDecorated (fun s => s.1.elim0) N k 1 ?_).trans ?_)
  · rw [empty_evaluation]
    exact map_one _
  · exact map_one _

/-- For `N = 1` the sphere with decoration `xᵐ` has the value `-x₁ᵐ`. -/
theorem sphere_value_one (m : ℕ) (k : Type) [CommRing k] :
    ((dottedSphere m).polynomialValue 1 k).1 = -MvPolynomial.X 0 ^ m := by
  have hs : (-MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℤ) ∈
      MvPolynomial.symmetricSubalgebra (Fin 1) ℤ := fun e => by
    rw [Subsingleton.elim e 1]
    simp
  refine (value_of_evaluation (dottedSphere m) (sphere_isClosed 1 Nat.one_pos) 1 k ⟨_, hs⟩
    ?_).trans ?_
  · rw [sphere_evaluation_one]
    simp [var]
  · simp

/-- For `N = 2` the sphere with one dot and the theta foam with one dot have the value `-1`. -/
theorem sphere_theta_value_two (k : Type) [CommRing k] :
    (dottedSphere 1).polynomialValue 2 k = -1 ∧ (dottedTheta 1).polynomialValue 2 k = -1 := by
  constructor
  · refine Subtype.ext ((value_of_evaluation (dottedSphere 1) (sphere_isClosed 1 Nat.one_pos) 2 k
      (-1) ?_).trans ?_)
    · rw [sphere_evaluation_two.2]
      simp
    · simp
  · refine Subtype.ext ((value_of_evaluation (dottedTheta 1)
      (theta_isClosed 1 1 Nat.one_pos Nat.one_pos) 2 k (-1) ?_).trans ?_)
    · rw [theta_values.2]
      simp
    · simp

/-- A disc, not being closed, gets the value `0`. -/
theorem disc_value (N : ℕ) (k : Type) [CommRing k] :
    ({ FoamTest.disc with decoration := fun _ => 1 } : DecoratedFoam (Fin 3)).polynomialValue N k =
      0 := by
  refine Subtype.ext ?_
  show MvPolynomial.map (Int.castRingHom k) (DecoratedFoam.integralValue _ N).1 = 0
  rw [DecoratedFoam.integralValue, dif_neg FoamTest.disc_not_closed]
  simp

/-- A foam that is not closed has the value `0`, whatever it is. -/
theorem value_of_not_closed {α : Type} [DecidableEq α] (F : DecoratedFoam α)
    (hF : ¬ F.toFoam.IsClosed) (N : ℕ) (k : Type) [CommRing k] : F.polynomialValue N k = 0 := by
  refine Subtype.ext ?_
  show MvPolynomial.map (Int.castRingHom k) (DecoratedFoam.integralValue _ N).1 = 0
  rw [DecoratedFoam.integralValue, dif_neg hF]
  simp

/-- For a closed foam with homogeneous decorations every monomial of the value has twice its
degree equal to the degree of the foam, over every ring. -/
theorem value_homogeneous {α : Type} [DecidableEq α] (F : DecoratedFoam α)
    (hF : F.toFoam.IsClosed) (hh : F.IsHomogeneous) (N : ℕ) (k : Type) [CommRing k]
    {d : Fin N →₀ ℕ} (hd : d ∈ (F.polynomialValue N k).1.support) :
    2 * (d.degree : ℤ) = F.degree N :=
  F.two_mul_degree_eq_of_mem_support_polynomialValue hF hh hd

/-- A change of coefficients maps the value to the value, and renaming the variables keeps it. -/
theorem value_natural {α : Type} [DecidableEq α] (F : DecoratedFoam α) (N : ℕ) {k k' : Type}
    [CommRing k] [CommRing k'] (φ : k →+* k') :
    MvPolynomial.map φ (F.polynomialValue N k).1 = (F.polynomialValue N k').1 ∧
      ∀ π : Equiv.Perm (Fin N),
        MvPolynomial.rename π (F.polynomialValue N k).1 = (F.polynomialValue N k).1 := by
  refine ⟨?_, (F.polynomialValue N k).2⟩
  show MvPolynomial.map φ (MvPolynomial.map (Int.castRingHom k) _) = _
  rw [MvPolynomial.map_map, Subsingleton.elim (φ.comp (Int.castRingHom k)) (Int.castRingHom k')]
  rfl

/-- For `N = 2` the sphere of thickness `2` decorated by `x + y` has the value `-(x₁ + x₂)`, with
coefficients in any ring. -/
theorem double_sphere_value (k : Type) [CommRing k] :
    (doubleSphere.polynomialValue 2 k).1 = -(MvPolynomial.X 0 + MvPolynomial.X 1) := by
  have hs : (-(MvPolynomial.X 0 + MvPolynomial.X 1) : MvPolynomial (Fin 2) ℤ) ∈
      MvPolynomial.symmetricSubalgebra (Fin 2) ℤ := by
    have e : (-(MvPolynomial.X 0 + MvPolynomial.X 1) : MvPolynomial (Fin 2) ℤ) =
        -MvPolynomial.psum (Fin 2) ℤ 1 := by simp [MvPolynomial.psum, Fin.sum_univ_two]
    rw [e]
    exact neg_mem (MvPolynomial.psum_isSymmetric _ _ _)
  refine (value_of_evaluation doubleSphere (sphere_isClosed 2 Nat.two_pos) 2 k ⟨_, hs⟩ ?_).trans ?_
  · rw [double_sphere_evaluation]
    simp [var]
  · simp

/-- A negative Euler characteristic: the surface of genus two with one dot has for `N = 2` the
value `-(x₁ - x₂)²`. -/
theorem genus_two_value (k : Type) [CommRing k] :
    (dottedGenusTwo.polynomialValue 2 k).1 = -(MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 := by
  have hs : (-(MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 : MvPolynomial (Fin 2) ℤ) ∈
      MvPolynomial.symmetricSubalgebra (Fin 2) ℤ := fun e => by
    have hc : e = 1 ∨ e = Equiv.swap 0 1 := by revert e; decide
    rcases hc with rfl | rfl
    · simp
    · simp
      ring
  refine (value_of_evaluation dottedGenusTwo genusTwo_isClosed 2 k ⟨_, hs⟩ ?_).trans ?_
  · rw [genus_two_evaluation]
    simp [var]
  · simp

/-- For `N = 3` the sphere with two dots has the value `-1`. -/
theorem sphere_value_three (k : Type) [CommRing k] :
    (dottedSphere 2).polynomialValue 3 k = -1 := by
  refine Subtype.ext ((value_of_evaluation (dottedSphere 2) (sphere_isClosed 1 Nat.one_pos) 3 k
    (-1) ?_).trans ?_)
  · rw [sphere_evaluation_three.2.2]
    simp
  · simp

/-- The lemma behind the proposition: the value over the integers is the sum of the values of the
colourings, and a Kempe move of neighbouring pigments changes the sign exponent of such a summand
by half the Euler characteristic of the part moved, modulo two. -/
theorem value_kempe_sign {α : Type} [DecidableEq α] {N : ℕ} {F : DecoratedFoam α}
    (hF : F.toFoam.IsClosed) (c : Colouring N F.toFoam) {a b : Fin N} (hab : (a : ℕ) + 1 = b)
    {A : Finset (Fin F.numTriangles)} (hA : c.IsKempeClosed a b A) :
    algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (F.polynomialValue N ℤ).1 = ∑ d : Colouring N F.toFoam, F.colourValue d ∧
      Even ((c.kempe hA).sign - c.sign - eulerChar F.vertex A / 2) := by
  refine ⟨?_, kempe_sign hF c hab hA⟩
  show algebraMap _ _ (MvPolynomial.map (Int.castRingHom ℤ) (F.integralValue N).1) = _
  rw [Subsingleton.elim (Int.castRingHom ℤ) (RingHom.id ℤ), MvPolynomial.map_id,
    F.algebraMap_integralValue N hF]
  rfl

/-- A closed foam whose value over the integers has a variable. -/
theorem exists_value_variable : ∃ F : DecoratedFoam (Fin 4), F.toFoam.IsClosed ∧
    (F.polynomialValue 1 ℤ).1 = -MvPolynomial.X 0 :=
  ⟨dottedSphere 1, sphere_isClosed 1 Nat.one_pos, by rw [sphere_value_one, pow_one]⟩

/-- The empty foam has the value `1` in every number of variables. -/
theorem exists_empty_value : ∃ F : DecoratedFoam (Fin 1), F.numTriangles = 0 ∧
    ∀ N : ℕ, F.polynomialValue N ℤ = 1 :=
  ⟨emptyDecorated, rfl, fun N => empty_value N ℤ⟩

end GlFoam.PolynomialValueTest
