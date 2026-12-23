/-
The kernel and the image of the evaluation of the coefficients in the skein module of a marked
surface.
-/
import Canon.Lemmas.Skein.MullerBaseChangeMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.QuotSMulTop

/-!
# Evaluating the quantum parameter: kernel and image

Evaluating every coefficient at a unit `a` sends the skein module of a marked surface over
`R[q, q⁻¹]`, at the variable `q`, onto the skein module over `R` at `a`, and its kernel is the
submodule of the multiples of `q - a`.  So the skein module at `a` is the quotient of the generic
one by `(q - a)`.

The argument has three steps: a Laurent polynomial that vanishes at `a` is divisible by `q - a`,
so the combinations of tangles whose values at `a` vanish are the multiples of `q - a`; every
relator at `a` is the value of the relator of the same kind at `q`; so a combination whose value
is a relation at `a` differs from a relation at `q` by a multiple of `q - a`.

## Main statements

* `Skein.MullerSkein.baseChange_eval₂_surjective`: the evaluation is surjective.
* `Skein.MullerSkein.ker_baseChange_eval₂`: its kernel is `(q - a)` times the skein module.
-/

open scoped Manifold ContDiff LaurentPolynomial Pointwise

noncomputable section

namespace Skein.MullerSkein

variable {R : Type*} [CommRing R] (a : Rˣ)

/-- The evaluation at a unit is a surjection of rings, with the constants as a section. -/
theorem eval₂_laurent_surjective :
    Function.Surjective (LaurentPolynomial.eval₂ (RingHom.id R) a) := fun r =>
  ⟨LaurentPolynomial.C r, by rw [LaurentPolynomial.eval₂_C, RingHom.id_apply]⟩

/-- A Laurent polynomial that vanishes at the unit `a` is a multiple of `T 1 - C a`. -/
theorem exists_mul_of_eval₂_eq_zero {r : R[T;T⁻¹]}
    (h : LaurentPolynomial.eval₂ (RingHom.id R) a r = 0) :
    ∃ s : R[T;T⁻¹], r = (LaurentPolynomial.T 1 - LaurentPolynomial.C (a : R)) * s := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow r
  have hroot : p.IsRoot (a : R) := by
    have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id R) a) hp
    rwa [map_mul, h, zero_mul, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id] at e
  obtain ⟨t, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  refine ⟨Polynomial.toLaurent t * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
  rw [map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C] at hp
  rw [← mul_assoc, hp, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, mul_one]

/-- A combination with Laurent polynomials as coefficients whose values at `a` all vanish is a
multiple of `T 1 - C a`. -/
theorem exists_smul_of_mapRange_eval₂_eq_zero {X : Type*} {c : X →₀ R[T;T⁻¹]}
    (h : Finsupp.mapRange.linearMap (LaurentPolynomial.eval₂ (RingHom.id R) a).toSemilinearMap c
      = 0) :
    ∃ d : X →₀ R[T;T⁻¹],
      c = (LaurentPolynomial.T 1 - LaurentPolynomial.C (a : R) : R[T;T⁻¹]) • d := by
  have hc : c ∈ LinearMap.range (LinearMap.lsmul R[T;T⁻¹] (X →₀ R[T;T⁻¹])
      (LaurentPolynomial.T 1 - LaurentPolynomial.C (a : R))) := by
    rw [← c.sum_single]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi : LaurentPolynomial.eval₂ (RingHom.id R) a (c i) = 0 := by
      have e := DFunLike.congr_fun h i
      simpa using e
    obtain ⟨s, hs⟩ := exists_mul_of_eval₂_eq_zero a hi
    exact ⟨Finsupp.single i s, by
      rw [LinearMap.lsmul_apply, Finsupp.smul_single, smul_eq_mul, ← hs]⟩
  obtain ⟨d, hd⟩ := hc
  exact ⟨d, hd.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- Every relation at `a` is the value at `q = a` of a relation at the variable `q`. -/
theorem exists_mapRange_eval₂_eq {y : StatedTangle.Class I P Unit →₀ R}
    (hy : y ∈ mullerSubmodule o P R a) :
    ∃ n ∈ mullerSubmodule o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit,
      Finsupp.mapRange.linearMap (LaurentPolynomial.eval₂ (RingHom.id R) a).toSemilinearMap n
        = y := by
  have : RingHomSurjective (LaurentPolynomial.eval₂ (RingHom.id R) a) :=
    ⟨eval₂_laurent_surjective a⟩
  have hq := eval₂_isUnit_T_unit a
  have hinv := map_units_inv_eq _ hq
  refine Submodule.mem_map.1 (Submodule.span_le.2 ?_ hy :
    y ∈ (mullerSubmodule o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit).map
      (Finsupp.mapRange.linearMap
        (LaurentPolynomial.eval₂ (RingHom.id R) a).toSemilinearMap))
  rintro _ ((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩)
  · exact ⟨_, Submodule.subset_span (Or.inl (Or.inl ⟨Tp, T0, Ti, h, rfl⟩)),
      mapRange_single_sub_smul_sub_smul _ _ _ _ hq hinv⟩
  · exact ⟨_, Submodule.subset_span (Or.inl (Or.inr ⟨T, T', h, rfl⟩)),
      mapRange_single_add_smul _ _ _ (by rw [map_add, map_mul, map_mul, hq, hinv])⟩
  · exact ⟨_, Submodule.subset_span (Or.inr ⟨T, T', h, rfl⟩),
      (Finsupp.mapRange_single (f := LaurentPolynomial.eval₂ (RingHom.id R) a)
        (hf := map_zero _)).trans (congrArg (Finsupp.single _) (map_one _))⟩

/-- Evaluating the coefficients at `a` is a surjection onto the skein module at `a`. -/
theorem baseChange_eval₂_surjective :
    Function.Surjective (baseChange o P (LaurentPolynomial.eval₂ (RingHom.id R) a)
      (eval₂_isUnit_T_unit a)) := by
  intro y
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (mullerSubmodule o P R a) y
  refine ⟨Submodule.Quotient.mk
    (Finsupp.mapRange LaurentPolynomial.C (map_zero _) c), ?_⟩
  refine (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk ?_)
  ext i
  simp

/-- **The kernel of the specialisation.**  The elements of the generic skein module whose
coefficients can be evaluated at `q = a` to zero are exactly the multiples of `q - a`. -/
theorem ker_baseChange_eval₂ :
    LinearMap.ker (baseChange o P (LaurentPolynomial.eval₂ (RingHom.id R) a)
        (eval₂_isUnit_T_unit a)) =
      (LaurentPolynomial.T 1 - LaurentPolynomial.C (a : R) : R[T;T⁻¹]) • ⊤ := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective
      (mullerSubmodule o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) x
    have hc := (Submodule.Quotient.mk_eq_zero _).1 ((Submodule.mapQ_apply _ _ _ _).symm.trans hx)
    obtain ⟨n, hn, hnc⟩ := exists_mapRange_eval₂_eq a o P hc
    obtain ⟨d, hd⟩ := exists_smul_of_mapRange_eval₂_eq_zero a
      (c := c - n) (by rw [map_sub, hnc, sub_self])
    refine ⟨Submodule.Quotient.mk d, Submodule.mem_top, ?_⟩
    refine (Submodule.Quotient.mk_smul _ _ d).symm.trans ((Submodule.Quotient.eq _).2 ?_)
    rw [← hd, sub_sub_cancel_left]
    exact Submodule.neg_mem _ hn
  · rintro ⟨y, -, rfl⟩
    rw [map_smulₛₗ, map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C, zpow_one,
      RingHom.id_apply, sub_self, zero_smul]

end Skein.MullerSkein
