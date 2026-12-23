import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.SatakeTheory.HiggsCovectors.ContractedTransition
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Opposite Borel subgroups meet in the torus

A cocharacter contracts the points of a Borel subgroup to the torus at the parameter zero, and those
of the opposite one at infinity.  So it does not move a point of both.

## Main results

* `HopfAlgebra.IsReductive.apply_eq_zero_of_opposite`: the functions that vanish on the torus.
* `HopfAlgebra.IsReductive.exists_comp_torusInclusion_eq`: points of the group schemes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement SatakeTheory.MainEquivalence
open scoped LaurentPolynomial Polynomial

/-- A polynomial that is also one in the inverse of the variable is constant. -/
theorem Polynomial.eq_C_of_toLaurent_eq_invert {A : Type*} [CommRing A] {p q : A[X]}
    (h : toLaurent p = LaurentPolynomial.invert (toLaurent q)) : p = C (p.coeff 0) := by
  ext (_ | n)
  · rw [coeff_C_zero]
  · rw [coeff_C_succ]
    by_contra hn
    have h1 : ((n + 1 : ℕ) : ℤ) ∈ (toLaurent p).coeff.support := by
      rw [LaurentPolynomial.support_coeff_toLaurent]
      exact Finset.mem_map_of_mem _ (mem_support_iff.2 hn)
    rw [h, Finsupp.mem_support_iff, LaurentPolynomial.invert_apply, ← Finsupp.mem_support_iff,
      LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map] at h1
    obtain ⟨m, -, hm⟩ := h1
    change (m : ℤ) = _ at hm
    omega

namespace HopfAlgebra.IsReductive

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P Q : BorelTorus k H Λ} (hQ : Q.torus = P.torus)
  (hQ' : ∀ α, α ∈ Q.positiveRoots ↔ -α ∈ P.positiveRoots)

include hH hQ hQ'

/-- **Opposite Borel subgroups meet in the torus**: a point of both kills the functions that vanish
on the torus. -/
theorem apply_eq_zero_of_opposite {A : Type u} [CommRing A] [Algebra k A] {g : Points k H A}
    (hg : ∀ f ∈ P.borel, g.toAlgHom f = 0) (hg' : ∀ f ∈ Q.borel, g.toAlgHom f = 0) {f : H}
    (hf : P.torus f = 0) : g.toAlgHom f = 0 := by
  classical
  have := hH.1
  obtain ⟨l, -, hl, -⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨t, ht, -, hc⟩ := exists_contractedPoint P hH hl hg
  obtain ⟨_, -, -, hc'⟩ := exists_contractedPoint Q hH (l := -l)
    (fun β hβ => by simpa using hl _ ((hQ' β).1 hβ)) hg'
  obtain ⟨u, hu₀, hu⟩ := hc Polynomial.CAlgHom .X
  obtain ⟨u', -, hu'⟩ := hc' Polynomial.CAlgHom .X
  -- the orbit of `g` under the cocharacter is a polynomial in the parameter and in its inverse
  let j : A[X] →ₐ[k] A[T;T⁻¹] := Polynomial.toLaurentAlg.restrictScalars k
  let j' : A[X] →ₐ[k] A[T;T⁻¹] := (LaurentPolynomial.invert.toAlgHom.restrictScalars k).comp j
  let τ : Multiplicative Λ →* A[T;T⁻¹] :=
    { toFun := fun β => LaurentPolynomial.T (-l β.toAdd)
      map_one' := by rw [toAdd_one, map_zero, neg_zero, LaurentPolynomial.T_zero]
      map_mul' := fun β γ => by rw [toAdd_mul, map_add, neg_add, LaurentPolynomial.T_add] }
  have hj : j .X = .T 1 := Polynomial.toLaurent_X
  have hj' : j' .X = .T (-1) := (congrArg _ hj).trans (LaurentPolynomial.invert_T 1)
  have hjj : j.comp Polynomial.CAlgHom = j'.comp Polynomial.CAlgHom := AlgHom.ext fun a =>
    (Polynomial.toLaurent_C a).trans ((LaurentPolynomial.invert_C a).symm.trans
      (congrArg LaurentPolynomial.invert (Polynomial.toLaurent_C a).symm))
  have h1 := hu j τ fun β n hn => by
    change LaurentPolynomial.T (-l β) * _ = 1
    rw [hj, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    simp [hn]
  have h2 := hu' j' τ fun β n hn => by
    change LaurentPolynomial.T (-l β) * _ = 1
    rw [hj', LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    simp [hn]
  rw [hQ, ← hjj, ← h1] at h2
  have h3 : u.toAlgHom f = .C ((u.toAlgHom f).coeff 0) := Polynomial.eq_C_of_toLaurent_eq_invert
    (congrArg (fun p => Points.toAlgHom p f) (mul_left_cancel h2)).symm
  -- its values at zero and one
  have h4 := congrArg (fun p => Points.toAlgHom p f)
    (hu ((Polynomial.aeval (1 : A)).restrictScalars k) 1 fun β n _ => by simp)
  rw [torusPoint_one, one_mul, mul_one] at h4
  have h5 := congrArg (fun p => Points.toAlgHom p f)
    (hu₀ ((Polynomial.aeval (0 : A)).restrictScalars k) (by simp))
  change Polynomial.aeval 1 (u.toAlgHom f) = Polynomial.aeval 1 (.C (g.toAlgHom f)) at h4
  change Polynomial.aeval 0 (u.toAlgHom f) = Polynomial.aeval 0 (.C (t.toAlgHom f)) at h5
  rw [h3, Polynomial.aeval_C, Polynomial.aeval_C] at h4 h5
  exact h4.symm.trans (h5.trans (ht f hf))

/-- **Opposite Borel subgroups meet in the torus**, as group schemes. -/
theorem exists_comp_torusInclusion_eq {A : CommAlgCat.{u} k} (b : testScheme A ⟶ P.borelGroup)
    (c : testScheme A ⟶ Q.borelGroup) (h : b ≫ P.borelInclusion = c ≫ Q.borelInclusion) :
    ∃ τ : testScheme A ⟶ P.torusGroup, τ ≫ P.torusInclusion = b ∧ τ ≫ Q.torusInclusion = c := by
  obtain ⟨b, rfl⟩ : ∃ b' : H ⧸ P.borel →ₐ[k] A, algHomEquivSpec b' = b :=
    algHomEquivSpec.surjective b
  obtain ⟨c, rfl⟩ : ∃ c' : H ⧸ Q.borel →ₐ[k] A, algHomEquivSpec c' = c :=
    algHomEquivSpec.surjective c
  replace h : b.comp (Ideal.Quotient.mkₐ k P.borel) = c.comp (Ideal.Quotient.mkₐ k Q.borel) :=
    algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans
      (h.trans (algHomEquivSpec_comp _ _).symm))
  let g : Points k H A := Points.ofAlgHom k H (b.comp (Ideal.Quotient.mkₐ k P.borel))
  have hg (f : H) (hf : f ∈ P.borel) : g.toAlgHom f = 0 :=
    (congrArg b (Ideal.Quotient.eq_zero_iff_mem.2 hf)).trans (map_zero b)
  have hg' (f : H) (hf : f ∈ Q.borel) : g.toAlgHom f = 0 := (AlgHom.congr_fun h f).trans
    ((congrArg c (Ideal.Quotient.eq_zero_iff_mem.2 hf)).trans (map_zero c))
  let τ := AlgHom.liftOfSurjective (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) P.torus_surjective
    (b.comp (Ideal.Quotient.mkₐ k P.borel)) fun f => apply_eq_zero_of_opposite hH hQ hQ' hg hg'
  have hτ : τ.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) = b.comp (Ideal.Quotient.mkₐ k _) :=
    AlgHom.liftOfSurjective_comp _ _ _ _
  refine ⟨algHomEquivSpec τ, ?_, ?_⟩
  · exact (algHomEquivSpec_comp _ _).symm.trans (congrArg _ (Ideal.Quotient.algHom_ext _ hτ))
  · refine (algHomEquivSpec_comp _ _).symm.trans (congrArg _ (Ideal.Quotient.algHom_ext _ ?_))
    exact AlgHom.ext fun f => (congrArg τ congr($hQ f)).trans (AlgHom.congr_fun (hτ.trans h) f)

end HopfAlgebra.IsReductive

end
