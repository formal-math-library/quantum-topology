/-
Change of coefficients for the stated skein module, as a semilinear map.
-/
import Canon.Skein.Stated
import Canon.Lemmas.Skein.MullerBaseChange
import Canon.Lemmas.Skein.F9

/-!
# The change of coefficients of the stated skein module

A homomorphism of commutative rings `f : R → R'` that sends the unit `r` to the unit `r'`,
applied to every coefficient, sends the defining relations of the stated skein module over `R`
at `r` to the defining relations over `R'` at `r'`: each relation goes to the relation of the
same kind for the same stated tangles.  It therefore induces an `f`-semilinear map between the
stated skein modules, which sends the class of a stated tangle to the class of the same stated
tangle.  A class that is not zero over `R'` at `r'` is then not zero over `R` at `r`; the
evaluation of Laurent polynomials at a unit is such a homomorphism, from the ring with the
generic parameter.

## Main definitions and statements

* `Skein.statedSkeinSubmodule_le_comap_mapRange`: the submodule of relations at `r` is sent into
  the submodule of relations at `r'`.
* `Skein.StatedSkein.baseChange`, `Skein.StatedSkein.baseChange_mk`: the semilinear map and its
  values on the classes of stated tangles.
* `Skein.StatedSkein.mk_ne_of_map`, `Skein.StatedSkein.mk_ne_zero_of_map`: classes that are
  different, or not zero, over `R'` are so over `R`.
* `Skein.coe_unit_T_zpow`, `Skein.T_eq_one_iff`, `Skein.eval₂_unit_T_F9`: the unit `T` of the
  ring `ℤ[T;T⁻¹]` is not a root of unity, and the evaluation at the unit `i` of `𝔽₃[i]` sends it
  to `i`.
-/

open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
  {r : Rˣ} {r' : R'ˣ}

/-- Applying a ring homomorphism `f` with `f r = r'` to every coefficient sends the defining
relations of the stated skein module at `r` into the defining relations at `r'`: a skein
expression, a trivial loop expression, a trivial arc expression and a state exchange expression
go to the expressions of the same kind for the same stated tangles. -/
theorem statedSkeinSubmodule_le_comap_mapRange (f : R →+* R') (hr : f (r : R) = (r' : R')) :
    statedSkeinSubmodule o R r ≤
      (statedSkeinSubmodule o R' r').comap (Finsupp.mapRange.linearMap f.toSemilinearMap) := by
  have hinv := MullerSkein.map_units_inv_eq f hr
  have hq : f ((r ^ 2 : Rˣ) : R) = ((r' ^ 2 : R'ˣ) : R') := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, hr]
  have hqinv := MullerSkein.map_units_inv_eq f hq
  have h4 : f ((r ^ 4 : Rˣ) : R) = ((r' ^ 4 : R'ˣ) : R') := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, hr]
  refine Submodule.span_le.2 ?_
  rintro _ ((((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) |
    ⟨T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩)
  · exact Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨Tp, T0, Ti, h,
      MullerSkein.mapRange_single_sub_smul_sub_smul f _ _ _ hq hqinv⟩))))
  · exact Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨T, T', h,
      MullerSkein.mapRange_single_add_smul f _ _
        (by rw [map_add, map_mul, map_mul, hq, hqinv])⟩))))
  · refine Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨T, T', h, ?_⟩)))
    have h1 := MullerSkein.mapRange_single_add_smul f (Quot.mk _ T' :
      StatedTangle.Class I (I.boundary S) ℤˣ) (Quot.mk _ T) (u := -((r⁻¹ : Rˣ) : R))
      (u' := -((r'⁻¹ : R'ˣ) : R')) (by rw [map_neg, hinv])
    simp only [neg_smul, ← sub_eq_add_neg] at h1
    exact h1
  · refine Submodule.subset_span (Or.inl (Or.inr ⟨T, T', h, ?_⟩))
    exact (Finsupp.mapRange_single (f := f) (hf := map_zero f)).trans
      (congrArg (Finsupp.single _) (map_one f))
  · exact Submodule.subset_span (Or.inr ⟨T₁, T₂, T₃, h,
      MullerSkein.mapRange_single_sub_smul_sub_smul f _ _ _ h4 hinv⟩)

namespace StatedSkein

/-- The change of coefficients of the stated skein module along a ring homomorphism
`f : R → R'` with `f r = r'`: the `f`-semilinear map from the stated skein module over `R` at
`r` to the stated skein module over `R'` at `r'` that applies `f` to every coefficient of a
combination of stated tangles and keeps the stated tangles. -/
def baseChange (f : R →+* R') (hr : f (r : R) = (r' : R')) :
    StatedSkein o R r →ₛₗ[f] StatedSkein o R' r' :=
  (statedSkeinSubmodule o R r).mapQ (statedSkeinSubmodule o R' r')
    (Finsupp.mapRange.linearMap f.toSemilinearMap) (statedSkeinSubmodule_le_comap_mapRange o f hr)

/-- The change of coefficients sends the class of a stated tangle to the class of the same
stated tangle. -/
theorem baseChange_mk (f : R →+* R') (hr : f (r : R) = (r' : R'))
    (T : StatedSurfaceTangle I S) :
    baseChange o f hr (mk o R r T) = mk o R' r' T := by
  refine (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk ?_)
  exact (Finsupp.mapRange_single (f := f) (hf := map_zero f)).trans
    (congrArg (Finsupp.single _) (map_one f))

/-- Two stated tangles whose classes are different over `R'` at `r' = f r` have different
classes over `R` at `r`. -/
theorem mk_ne_of_map (f : R →+* R') (hr : f (r : R) = (r' : R')) {T T' : StatedSurfaceTangle I S}
    (h : mk o R' r' T ≠ mk o R' r' T') : mk o R r T ≠ mk o R r T' := fun h0 =>
  h (by rw [← baseChange_mk o f hr T, ← baseChange_mk o f hr T', h0])

/-- A stated tangle whose class is not zero over `R'` at `r' = f r` has a non-zero class over
`R` at `r`. -/
theorem mk_ne_zero_of_map (f : R →+* R') (hr : f (r : R) = (r' : R'))
    {T : StatedSurfaceTangle I S} (h : mk o R' r' T ≠ 0) : mk o R r T ≠ 0 := fun h0 =>
  h (by rw [← baseChange_mk o f hr T, h0, map_zero])

end StatedSkein

section Laurent

open LaurentPolynomial

/-- The powers of the unit `T` of the ring of Laurent polynomials with integer coefficients are
the monomials `T ^ n`. -/
theorem coe_unit_T_zpow (n : ℤ) :
    (((isUnit_T 1).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  have key : ∀ m : ℕ, (((isUnit_T 1).unit ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T m := fun m => by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_one]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]
    exact key m
  · rw [zpow_neg, zpow_natCast]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [key, ← T_add, add_neg_cancel, T_zero])

/-- A monomial `T ^ n` of the ring of Laurent polynomials with integer coefficients is `1` only
for `n = 0`. -/
theorem T_eq_one_iff (n : ℤ) : (T n : ℤ[T;T⁻¹]) = 1 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, T_zero]⟩
  have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff n) (h.trans T_zero.symm)
  simp only [T_apply, if_true] at h1
  by_contra hn
  rw [if_neg (fun h0 : (0 : ℤ) = n => hn h0.symm)] at h1
  exact one_ne_zero h1

/-- The evaluation of Laurent polynomials with integer coefficients at the unit `i` of `𝔽₃[i]`
sends the unit `T` to `i`. -/
theorem eval₂_unit_T_F9 :
    eval₂ (Int.castRingHom F9) F9.i (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((F9.i : F9ˣ) : F9) := by
  rw [IsUnit.unit_spec, eval₂_T, zpow_one]

end Laurent

end Skein
