/-
The groups of ordinary singular cohomology and the singular cohomology of a space.
-/
import Canon.Lemmas.ComplementaryLemmas.PeriodicCohomology.AdditiveMap
import Canon.Models.FurtherNotions.PeriodicCohomology.Point

/-!
# The groups of the singular theory and the singular cohomology of a space

The groups of the theory of singular cohomology of pairs, at a space, are the singular cohomology
groups of the space.  The comparison respects pull-backs, products and additive maps of the
coefficients.

## Main definitions and results

* `ComplementaryLemmas.PeriodicCohomology.comparison`: the comparison.
* `ComplementaryLemmas.PeriodicCohomology.comparison_map`,
  `ComplementaryLemmas.PeriodicCohomology.comparison_mul`,
  `ComplementaryLemmas.PeriodicCohomology.comparison_one`,
  `ComplementaryLemmas.PeriodicCohomology.comparison_coefficientMap`.
-/

open CategoryTheory Opposite TopPair AlgebraicTopology Simplicial SingularCohomology SingularCup

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

variable {R : Type} [CommRing R] (X : TopCat.{0})

/-- Every cochain vanishes on the simplices of the empty subset. -/
theorem mem_cochains (n : ℕ) (φ : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    φ ∈ relativeSingularCochains R R X {absSet X} n := by
  simp only [relativeSingularCochains, Submodule.mem_iInf]
  rintro σ ⟨A, hA, hσ⟩
  rw [Set.mem_singleton_iff] at hA
  subst hA
  rw [absSet_eq_empty, Set.subset_empty_iff] at hσ
  exact absurd hσ (Set.range_nonempty _).ne_empty

/-- The two coboundaries differ by a sign. -/
theorem singularCochainCoboundary_eq (n : ℕ) (φ : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    singularCochainCoboundary R R X n φ = (-1 : ℤ) ^ n • singularCoboundary R X R n φ := by
  funext σ
  simp only [singularCochainCoboundary, singularCoboundary, LinearMap.smul_apply,
    LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, LinearMap.funLeft_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- The cocycles are the same. -/
theorem cocycles_eq (n : ℕ) :
    relativeSingularCocycles R R X {absSet X} n = singularCocyclesB R X R n := by
  ext φ
  refine ⟨fun h => LinearMap.mem_ker.2 ?_, fun h => ⟨mem_cochains X n φ, LinearMap.mem_ker.2 ?_⟩⟩
  · have e := LinearMap.mem_ker.1 h.2
    rw [singularCochainCoboundary_eq] at e
    have e' := congrArg ((-1 : ℤ) ^ n • ·) e
    simpa only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, smul_zero] using e'
  · rw [singularCochainCoboundary_eq, LinearMap.mem_ker.1 h, smul_zero]

/-- The coboundaries are the same. -/
theorem coboundaries_eq (n : ℕ) :
    relativeSingularCoboundaries R R X {absSet X} n = singularCoboundariesB R X R n := by
  match n with
  | 0 => rfl
  | n + 1 =>
    ext φ
    constructor
    · rintro ⟨ψ, -, rfl⟩
      refine ⟨(-1 : ℤ) ^ n • ψ, ?_⟩
      rw [map_zsmul, singularCochainCoboundary_eq]
    · rintro ⟨ψ, rfl⟩
      refine ⟨(-1 : ℤ) ^ n • ψ, mem_cochains X n _, ?_⟩
      rw [map_zsmul, singularCochainCoboundary_eq, smul_smul, ← mul_pow, neg_mul_neg, one_mul,
        one_pow, one_smul]

variable (R) in
/-- The cohomology of relative cochains of the empty subset is singular cohomology. -/
def relComparison (n : ℕ) :
    relativeSingularCohomology R R X {absSet X} n ≃ₗ[R] singularCohomologyB R X R n :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (cocycles_eq X n)) (by
    ext φ
    simp only [Submodule.mem_map, Submodule.mem_comap]
    constructor
    · rintro ⟨ψ, h, rfl⟩
      exact (coboundaries_eq X n).le h
    · intro h
      exact ⟨⟨φ.1, (cocycles_eq X n).ge φ.2⟩, (coboundaries_eq X n).ge h, rfl⟩)

/-- The comparison on the class of a cocycle. -/
theorem relComparison_mk (n : ℕ) (φ : relativeSingularCocycles R R X {absSet X} n) :
    relComparison R X n (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨φ.1, (cocycles_eq X n).le φ.2⟩ :=
  rfl

/-- The groups of the singular theory are the singular cohomology groups. -/
def comparison (n : ℕ) : (cohomology R (ModuleCat.of R R) n).obj (op (incl.obj X)) ≃+
    singularCohomologyB R X R n :=
  (pairEquiv R (incl.obj X) n).trans (relComparison R X n).toAddEquiv

variable {X}

/-- The comparison respects pull-backs. -/
theorem comparison_map {Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : (cohomology R (ModuleCat.of R R) n).obj (op (incl.obj Y))) :
    comparison X n (((cohomology R (ModuleCat.of R R) n).map (incl.map f).op).hom a) =
      singularCohomologyB.map R R n f.hom (comparison Y n a) := by
  refine (congrArg (relComparison R X n)
    (pairEquiv_natural R (incl.obj X) (incl.obj Y) (incl.map f) n a)).trans ?_
  change relComparison R X n
      (relativeSingularCohomologyMap R R f _ n (pairEquiv R (incl.obj Y) n a)) =
    singularCohomologyB.map R R n f.hom (relComparison R Y n (pairEquiv R (incl.obj Y) n a))
  generalize pairEquiv R (incl.obj Y) n a = y
  induction y using Submodule.Quotient.induction_on with | _ z => ?_
  rfl

/-- The comparison respects additive maps of the coefficients. -/
theorem comparison_coefficientMap (f : R →+ R) (n : ℕ)
    (a : (cohomology R (ModuleCat.of R R) n).obj (op (incl.obj X))) :
    comparison X n (coefficientMap f n (incl.obj X) a) =
      additiveClassMap f n (comparison X n a) := by
  refine (congrArg (relComparison R X n) (pairEquiv_coefficientMap f n _ a)).trans ?_
  change relComparison R X n (relMap f X {absSet X} n (pairEquiv R (incl.obj X) n a)) =
    additiveClassMap f n (relComparison R X n (pairEquiv R (incl.obj X) n a))
  generalize pairEquiv R (incl.obj X) n a = y
  induction y using Submodule.Quotient.induction_on with | _ z => ?_
  rfl

/-- The comparison respects the unit. -/
theorem comparison_one : comparison X 0 (oneZ R X) =
    (GradedMonoid.GOne.one : singularCohomologyB R X R 0) :=
  congrArg (relComparison R X 0) (absEquiv_oneZ R X)

/-- The comparison respects products. -/
theorem comparison_mul (k l : ℕ) (h : (k : ℤ) + l = (k + l : ℕ))
    (a : (cohomology R (ModuleCat.of R R) k).obj (op (incl.obj X)))
    (b : (cohomology R (ModuleCat.of R R) l).obj (op (incl.obj X))) :
    comparison X (k + l) (mulZ R X h a b) =
      cupProductB (LinearMap.mul R R) (comparison X k a) (comparison X l b) := by
  refine (congrArg (relComparison R X (k + l))
    (pairEquiv_relCupZ R (incl.obj X) k l h a b)).trans ?_
  change relComparison R X (k + l) (cupRel R X (absSet X) (absSet X) k l
      (pairEquiv R (incl.obj X) k a) (pairEquiv R (incl.obj X) l b)) =
    cupProductB (LinearMap.mul R R) (relComparison R X k (pairEquiv R (incl.obj X) k a))
      (relComparison R X l (pairEquiv R (incl.obj X) l b))
  generalize pairEquiv R (incl.obj X) k a = a'
  generalize pairEquiv R (incl.obj X) l b = b'
  induction a' using Submodule.Quotient.induction_on with | _ z => ?_
  induction b' using Submodule.Quotient.induction_on with | _ w => ?_
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  have e₁ : SimplexCategory.subinterval 0 k (by omega) = frontFace k (k + l) := by
    ext i
    have hi : i.val < k + 1 := i.2
    change i.val + 0 = min i.val (k + l)
    omega
  have e₂ : SimplexCategory.subinterval k l le_rfl = backFace l (k + l) := by
    ext i
    have hi : i.val < l + 1 := i.2
    change i.val + k = k + l - (l - i.val)
    omega
  change z.1 _ * w.1 _ = z.1 _ * w.1 _
  rw [e₁, e₂]

end ComplementaryLemmas.PeriodicCohomology
