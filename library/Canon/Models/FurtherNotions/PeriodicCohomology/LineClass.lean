/-
Products of integral classes of degree two with coefficients of degree minus two.
-/
import Canon.Models.FurtherNotions.PeriodicCohomology.DegreeZero

/-!
# Products of integral classes of degree two with coefficients

Let `A` be periodic singular cohomology with coefficients in a ring split by weights.  The ring
`A⁰(X)` is an algebra over `A⁰(pt)`.  The product of an integral class of degree two with an element
of `A⁻²(pt)` is an element of `A⁰(X)`.

## Main definitions and results

* `ComplementaryLemmas.PeriodicCohomology.RingWeights.cls_smul`: the action of `A⁰(pt)`.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.lineClass`: the product.
-/

open CategoryTheory Opposite TopPair AlgebraicTopology SingularCohomology SingularCup DirectSum

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

variable {R : Type} [CommRing R]

/-- A class of degree zero of the point is a multiple of the unit. -/
theorem comparison_point (y : (cohomology R (ModuleCat.of R R) 0).obj
    (op (incl.obj (TopCat.of PUnit.{1})))) :
    comparison (TopCat.of PUnit) 0 y = value (TopCat.of PUnit) vertex y •
      (GradedMonoid.GOne.one : singularCohomologyB R PUnit R 0) := by
  change relComparison R (TopCat.of PUnit) 0 (pairEquiv R (incl.obj (TopCat.of PUnit)) 0 y) =
    relValue (R := R) (TopCat.of PUnit) {absSet (TopCat.of PUnit)} vertex
      (pairEquiv R (incl.obj (TopCat.of PUnit)) 0 y) • _
  generalize pairEquiv R (incl.obj (TopCat.of PUnit)) 0 y = y'
  induction y' using Submodule.Quotient.induction_on with | _ z => ?_
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  exact (congrArg z.1 (Subsingleton.elim σ vertex)).trans (mul_one _).symm

namespace RingWeights

variable (p : RingWeights R) {X Y : TopCat.{0}}

/-- The class of degree zero of a constant. -/
theorem cls_algebraMap (k : p.theory.coeff 0) :
    p.cls (algebraMap _ (p.theory.DegreeZero X) k) 0 =
      p.coefficient 0 k • (GradedMonoid.GOne.one : singularCohomologyB R X R 0) := by
  refine (p.cls_map _ _ 0).trans ((congrArg _ (comparison_point _)).trans ?_)
  rw [map_smul]
  rfl

/-- The other classes of a constant. -/
theorem cls_algebraMap_succ (k : p.theory.coeff 0) (n : ℕ) :
    p.cls (algebraMap _ (p.theory.DegreeZero X) k) (n + 1) = 0 := by
  refine (p.cls_map _ _ (n + 1)).trans ((congrArg _ (Subsingleton.elim
    (h := subsingleton_singularCohomology_of_subsingleton R PUnit.{1} R n.succ_ne_zero) _ 0)).trans
      (map_zero _))

/-- The classes of the product with an element of `A⁰(pt)`. -/
theorem cls_smul (k : p.theory.coeff 0) (a : p.theory.DegreeZero X) (n : ℕ) :
    p.cls (k • a) n = p.coefficient 0 k • p.cls a n := by
  apply DirectSum.of_injective (β := fun n => singularCohomologyB R X R n) n
  rw [Algebra.smul_def, of_cls_mul, Finset.sum_eq_single (0, n)]
  · rw [cls_algebraMap]
    refine (congrArg (· * _) (DirectSum.of_smul R 0 _ _)).trans ?_
    rw [smul_mul_assoc]
    exact (congrArg _ (one_mul _)).trans (DirectSum.of_smul R n _ _).symm
  · rintro ⟨i, j⟩ h h'
    match i with
    | 0 => exact absurd (by simpa using h) (fun hb => h' (by rw [← hb]))
    | i + 1 => rw [cls_algebraMap_succ, map_zero, zero_mul]
  · simp

/-- The element of the ring given by an element of `A⁻²(pt)`. -/
def lineValue : p.theory.self.coeff (-2) →+ R :=
  p.coefficient (-2)

/-- The element of the ring of a product with an element of `A⁰(pt)`. -/
theorem lineValue_smul (k : p.theory.coeff 0) (l : p.theory.self.coeff (-2)) :
    p.lineValue (k • l) = p.coefficient 0 k * p.lineValue l :=
  p.coefficient_mul (zero_add (-2)) k l

/-- The elements of `A⁻²(pt)` have weight one. -/
theorem part_lineValue (l : p.theory.self.coeff (-2)) : p.part 1 (p.lineValue l) = p.lineValue l :=
  p.part_coefficient (n := -2) (k := 1) (by norm_num) l

/-- Every element of weight one comes from `A⁻²(pt)`. -/
theorem exists_lineValue {s : R} (hs : p.part 1 s = s) : ∃ l, p.lineValue l = s :=
  p.exists_coefficient (n := -2) (k := 1) (by norm_num) s hs

/-- The product of an integral class of degree two with an element of `A⁻²(pt)`. -/
def lineClass (c : singularCohomologyB ℤ X ℤ 2) :
    p.theory.self.coeff (-2) →ₗ[p.theory.coeff 0] p.theory.DegreeZero X where
  toFun l := p.ofClasses (DirectSum.of (fun n => singularCohomologyB R X R n) 2
      (p.lineValue l • coefficientClassMap (Int.castRingHom R) 2 c))
    (fun k => by
      by_cases hk : k = 1
      · subst hk
        have e := DirectSum.of_eq_same (β := fun n => singularCohomologyB R X R n) 2
          (p.lineValue l • coefficientClassMap (Int.castRingHom R) 2 c)
        refine (congrArg _ e).trans (Eq.trans ?_ e.symm)
        refine (additiveClassMap_smul _ 2 _ c).trans ?_
        exact congrArg (· • _) (p.part_lineValue l)
      · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), map_zero])
    fun n hn => DirectSum.of_eq_of_ne _ _ _ (by
      rintro rfl
      exact absurd hn (by decide))
  map_add' l l' := p.cls_ext fun n => by
    rw [cls_add, cls_ofClasses, cls_ofClasses, cls_ofClasses, map_add, add_smul, map_add,
      DirectSum.add_apply]
  map_smul' k l := p.cls_ext fun n => by
    rw [RingHom.id_apply, cls_smul, cls_ofClasses, cls_ofClasses, lineValue_smul, mul_smul]
    exact congrFun (congrArg DFunLike.coe (DirectSum.of_smul R 2 _ _)) n

/-- The classes of the product. -/
theorem cls_lineClass (c : singularCohomologyB ℤ X ℤ 2) (l : p.theory.self.coeff (-2)) (n : ℕ) :
    p.cls (p.lineClass c l) n = DirectSum.of (fun n => singularCohomologyB R X R n) 2
      (p.lineValue l • coefficientClassMap (Int.castRingHom R) 2 c) n :=
  (theoryComparison X n).apply_symm_apply _

/-- The product is additive in the integral class. -/
theorem lineClass_add (c c' : singularCohomologyB ℤ X ℤ 2) (l : p.theory.self.coeff (-2)) :
    p.lineClass (c + c') l = p.lineClass c l + p.lineClass c' l :=
  p.cls_ext fun n => by
    rw [cls_add, cls_lineClass, cls_lineClass, cls_lineClass, map_add, smul_add, map_add,
      DirectSum.add_apply]

/-- The pull-back of the product. -/
theorem map_lineClass (f : X ⟶ Y) (c : singularCohomologyB ℤ Y ℤ 2)
    (l : p.theory.self.coeff (-2)) :
    p.theory.degreeZeroMap f (p.lineClass c l) =
      p.lineClass (singularCohomologyB.map ℤ ℤ 2 f.hom c) l :=
  p.cls_ext fun n => by
    rw [cls_map, cls_lineClass, cls_lineClass]
    by_cases hn : n = 2
    · subst hn
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same, map_smul]
      congr 1
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ hn, DirectSum.of_eq_of_ne _ _ _ hn, map_zero]

section Evaluate

variable {p} {C : Type} [CommRing C] {E : (⨁ n, singularCohomologyB R X R n) →+* C} {N : ℕ}
  (hN : ∀ n ≥ N, ∀ a, E (DirectSum.of (fun n => singularCohomologyB R X R n) n a) = 0)

/-- The value at an element with one class. -/
theorem evaluate_eq {a : p.theory.DegreeZero X} (m : ℕ) (h : ∀ n, n ≠ m → p.cls a n = 0) :
    p.evaluate E hN a = E (DirectSum.of (fun n => singularCohomologyB R X R n) m (p.cls a m)) := by
  change ∑ n ∈ Finset.range N, E (DirectSum.of _ n (p.cls a n)) = _
  refine Finset.sum_eq_single m (fun n _ hn => by rw [h n hn, map_zero, map_zero]) fun hm => ?_
  exact hN m (not_lt.1 fun hlt => hm (Finset.mem_range.2 hlt)) _

/-- The value at a constant. -/
theorem evaluate_algebraMap (k : p.theory.coeff 0) :
    p.evaluate E hN (algebraMap _ _ k) = E (p.coefficient 0 k • 1) := by
  rw [evaluate_eq hN 0 fun n hn => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact p.cls_algebraMap_succ k n, cls_algebraMap]
  exact congrArg E (DirectSum.of_smul R 0 _ _)

/-- The value at the product of an integral class with an element of `A⁻²(pt)`. -/
theorem evaluate_lineClass (c : singularCohomologyB ℤ X ℤ 2) (l : p.theory.self.coeff (-2)) :
    p.evaluate E hN (p.lineClass c l) = E (p.lineValue l •
      DirectSum.of (fun n => singularCohomologyB R X R n) 2
        (coefficientClassMap (Int.castRingHom R) 2 c)) := by
  rw [evaluate_eq hN 2 fun n hn => by
    rw [cls_lineClass, DirectSum.of_eq_of_ne _ _ _ hn], cls_lineClass, DirectSum.of_eq_same]
  exact congrArg E (DirectSum.of_smul R 2 _ _)

end Evaluate

end RingWeights

end ComplementaryLemmas.PeriodicCohomology
