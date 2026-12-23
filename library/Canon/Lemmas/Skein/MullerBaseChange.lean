/-
Change of coefficients for the relations of the skein module of a marked surface.
-/
import Canon.Skein.Muller
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Change of coefficients for the skein module of a marked surface

A homomorphism of commutative rings `f : R → R'` that sends the unit `q` to the unit `q'`,
applied to every coefficient, sends the relations of the skein module of a marked surface over
`R` at `q` to the relations over `R'` at `q'`.  The case of the evaluation of Laurent polynomials
at a unit gives the specialisation of the quantum parameter.

## Main statements

* `Skein.MullerSkein.mullerSubmodule_le_comap_mapRange`: the submodule of relations at `q` is
  sent into the submodule of relations at `q'`.
* `Skein.MullerSkein.mullerSubmodule_le_comap_eval₂`: the case of the evaluation at a unit.
-/

open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) {R : Type*} [CommRing R] {R' : Type*} [CommRing R']

/-- A ring homomorphism sending the unit `q` to the unit `q'` sends `q⁻¹` to `q'⁻¹`. -/
theorem map_units_inv_eq (f : R →+* R') {q : Rˣ} {q' : R'ˣ} (hq : f (q : R) = (q' : R')) :
    f ((q⁻¹ : Rˣ) : R) = ((q'⁻¹ : R'ˣ) : R') := by
  have h : Units.map (f : R →* R') q = q' := Units.ext hq
  rw [← h]
  rfl

/-- The image of an expression `a - u b - v c` of a free module under a ring homomorphism applied
to every coefficient. -/
theorem mapRange_single_sub_smul_sub_smul {X : Type*} (f : R →+* R') (a b c : X) {u v : R}
    {u' v' : R'} (hu : f u = u') (hv : f v = v') :
    Finsupp.mapRange.linearMap f.toSemilinearMap
        (Finsupp.single a 1 - u • Finsupp.single b 1 - v • Finsupp.single c 1) =
      Finsupp.single a 1 - u' • Finsupp.single b 1 - v' • Finsupp.single c 1 := by
  simp [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_sub, hu, hv]

/-- The image of an expression `a + u b` of a free module under a ring homomorphism applied to
every coefficient. -/
theorem mapRange_single_add_smul {X : Type*} (f : R →+* R') (a b : X) {u : R} {u' : R'}
    (hu : f u = u') :
    Finsupp.mapRange.linearMap f.toSemilinearMap (Finsupp.single a 1 + u • Finsupp.single b 1) =
      Finsupp.single a 1 + u' • Finsupp.single b 1 := by
  simp [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_add, hu]

/-- Applying a ring homomorphism `f` with `f q = q'` to every coefficient sends the relations of
the skein module of a marked surface at `q` into the relations at `q'`: a skein expression, a
trivial loop expression and the class of a tangle with a trivial arc go to the expressions of
the same kind for the same tangles. -/
theorem mullerSubmodule_le_comap_mapRange (f : R →+* R') {q : Rˣ} {q' : R'ˣ}
    (hq : f (q : R) = (q' : R')) :
    mullerSubmodule o P R q ≤
      (mullerSubmodule o P R' q').comap (Finsupp.mapRange.linearMap f.toSemilinearMap) := by
  have hinv := map_units_inv_eq f hq
  refine Submodule.span_le.2 ?_
  rintro _ ((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩)
  · exact Submodule.subset_span (Or.inl (Or.inl ⟨Tp, T0, Ti, h,
      mapRange_single_sub_smul_sub_smul f _ _ _ hq hinv⟩))
  · exact Submodule.subset_span (Or.inl (Or.inr ⟨T, T', h,
      mapRange_single_add_smul f _ _ (by rw [map_add, map_mul, map_mul, hq, hinv])⟩))
  · refine Submodule.subset_span (Or.inr ⟨T, T', h, ?_⟩)
    exact (Finsupp.mapRange_single (f := f) (hf := map_zero f)).trans
      (congrArg (Finsupp.single _) (map_one f))

/-- The evaluation of Laurent polynomials at the unit `a` sends the variable to `a`. -/
theorem eval₂_isUnit_T_unit (a : Rˣ) :
    LaurentPolynomial.eval₂ (RingHom.id R) a
      (((LaurentPolynomial.isUnit_T 1).unit : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = (a : R) := by
  rw [IsUnit.unit_spec, LaurentPolynomial.eval₂_T, zpow_one]

/-- Evaluating every coefficient at the unit `a` sends the relations of the skein module of a
marked surface over the Laurent polynomials, at the variable, into the relations over `R` at
`a`. -/
theorem mullerSubmodule_le_comap_eval₂ (a : Rˣ) :
    mullerSubmodule o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit ≤
      (mullerSubmodule o P R a).comap (Finsupp.mapRange.linearMap
        (LaurentPolynomial.eval₂ (RingHom.id R) a).toSemilinearMap) :=
  mullerSubmodule_le_comap_mapRange o P _ (eval₂_isUnit_T_unit a)

end Skein.MullerSkein
