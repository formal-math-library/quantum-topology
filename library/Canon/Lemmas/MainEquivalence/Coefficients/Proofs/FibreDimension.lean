import Canon.Lemmas.ClassicalLanglands.LocalFrame.Dimension
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FibreVanishing
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ScaledCoefficient

/-!
# Coefficients of complexes with rotation and small fibres

Let `K` be a complex of modules over the operators of a smooth domain `R` with `n` coordinates, with
a rotation that multiplies a function `ψ` by the variable. Suppose that the derived inverse image of
`K` to each prime `P` vanishes below twice the dimension of `R ⧸ P`, and in this degree too if `ψ`
vanishes at `P`. Then the direct image to a point of the twist of `K` by the exponential of `ψ`
vanishes in the degrees up to `2 * n`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.card_le_of_disjoint`: the number of coordinates that are
  independent at a prime.
* `SatakeTheory.CoarseFunctor.Joint.isZero_homology_directImage_of_vanishesOver`: the vanishing.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits LaurentPolynomial
open DerivedCategory (homologyFunctor)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {R : Type u} [CommRing R] [Algebra k R]
  [Algebra.Smooth k R] {n : ℕ} (c : CoordinateSystem k R (Fin n))

/-- If no nonzero polynomial in some coordinates vanishes at a prime, their number is at most the
dimension of the quotient. -/
theorem card_le_of_disjoint {T : Finset (Fin n)} {P : Ideal R} [P.IsPrime]
    (h : Disjoint (coordinateFunctions c T : Set R) P) {d : ℕ} (hd : ringKrullDim (R ⧸ P) = d) :
    T.card ≤ d := by
  classical
  have hx : AlgebraicIndependent k fun i : T => Ideal.Quotient.mk P (c.coord i) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => by_contra fun hp₀ => ?_
    refine Set.disjoint_left.1 h ⟨MvPolynomial.rename Subtype.val p, ?_, ?_, rfl⟩ ?_
    · exact fun h₀ => hp₀ (MvPolynomial.rename_injective _ Subtype.val_injective
        (h₀.trans (map_zero _).symm))
    · intro i hi
      obtain ⟨j, -, rfl⟩ := MvPolynomial.mem_vars_rename _ _ hi
      exact j.2
    · refine Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ hp)
      rw [MvPolynomial.aeval_rename]
      exact MvPolynomial.comp_aeval_apply _ (Ideal.Quotient.mkₐ k P) p
  obtain ⟨m, hm, hm'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := R ⧸ P)
  obtain rfl : m = d := by exact_mod_cast hm'.symm.trans hd
  have := hx.lift_cardinalMk_le_trdeg
  rw [hm] at this
  simpa using this

variable [IsDomain R]

include c in
/-- The dimension of the quotient by a prime. -/
theorem exists_ringKrullDim_quotient (P : Ideal R) [P.IsPrime] {e : ℕ} (he : P.height = e) :
    ∃ d : ℕ, ringKrullDim (R ⧸ P) = d ∧ e + d = n := by
  obtain ⟨d, hd⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := R ⧸ P)
  have h := Algebra.FiniteType.height_add_ringKrullDim_quotient k P
  have h₀ : ringKrullDim (R ⧸ (⊥ : Ideal R)) = n :=
    c.ringKrullDim_quotient_minimalPrime (by simp [IsDomain.minimalPrimes_eq_singleton_bot])
  rw [he, hd, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R).symm, h₀] at h
  exact ⟨d, hd, by exact_mod_cast h⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include c in
/-- **The vanishing for complexes with rotation from their fibres**: the fibre at a prime vanishes
below twice the dimension of its closure, and in this degree too if `ψ` vanishes there. -/
theorem isZero_homology_directImage_of_vanishesOver {α : R →ₐ[k] R[T;T⁻¹]}
    {ev : R[T;T⁻¹] →ₐ[k] R} (hev : ev.comp α = AlgHom.id k R) {ψ : R}
    (hψ : α ψ = T 1 * algebraMap R R[T;T⁻¹] ψ)
    (hψ' : ψ = 0 ∨ Prime ψ ∧ IsRegularRing (R ⧸ Ideal.span {ψ}))
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (a : (derivedPullback α).obj K ≅
      (derivedPullback (IsScalarTower.toAlgHom k R R[T;T⁻¹])).obj K)
    (h : ∀ (P : Ideal R) [P.IsPrime] (d : ℕ), ringKrullDim (R ⧸ P) = d →
      VanishesOver K P (2 * d) ∧ (ψ ∈ P → VanishesOver K P (2 * d + 1)))
    {i : ℤ} (hi : i ≤ 2 * n) :
    IsZero ((homologyFunctor _ i).obj
      ((directImage (Algebra.ofId k R)).obj ((exponentialTwist ψ).obj K))) := by
  refine isZero_homology_directImage c hev hψ a (e := n) (fun i T hi v => ?_)
    (fun i T hi v hv => ?_) (by omega)
  · refine exists_smul_eq_zero_of_vanishesOver c _ (fun P _ e he hU => ?_) hi v
    obtain ⟨d, hd, hn⟩ := exists_ringKrullDim_quotient c P he
    have := card_le_of_disjoint c hU hd
    exact (h P d hd).1.mono (by omega)
  · obtain rfl | ⟨hψ₁, hψ₂⟩ := hψ'
    · refine exists_smul_eq_zero_of_vanishesOver c _ (m := n + T.card + 1) (fun P _ e he hU => ?_)
        (by omega) v
      obtain ⟨d, hd, hn⟩ := exists_ringKrullDim_quotient c P he
      have := card_le_of_disjoint c hU hd
      exact ((h P d hd).2 P.zero_mem).mono (by omega)
    · have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
      refine exists_smul_eq_zero_of_vanishesOver_of_smul c
        (mem_nonZeroDivisors_of_ne_zero hψ₁.ne_zero) _ (fun P _ e he hU => ?_) hi v hv
      have : (Ideal.span {ψ}).IsPrime := (Ideal.span_singleton_prime hψ₁.ne_zero).2 hψ₁
      obtain ⟨d', hd', hn'⟩ := exists_ringKrullDim_quotient c (Ideal.span {ψ}) (e := 1)
        (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hψ₁.ne_zero) hψ₁.not_isUnit)
      obtain ⟨d, hd⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := R ⧸ P.under R)
      have h₁ := Algebra.FiniteType.height_add_ringKrullDim_quotient k P
      let f : R →+* (R ⧸ Ideal.span {ψ}) ⧸ P := (Ideal.Quotient.mk P).comp (Ideal.Quotient.mk _)
      have h₂ : ringKrullDim (R ⧸ P.under R) = ringKrullDim ((R ⧸ Ideal.span {ψ}) ⧸ P) :=
        ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq (Ideal.ext fun _ =>
          (Ideal.Quotient.eq_zero_iff_mem (I := P)).symm)).trans
            (RingHom.quotientKerEquivOfSurjective (f := f)
              (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)))
      have := card_le_of_disjoint c hU hd
      have hP : ψ ∈ P.under R := Ideal.mem_comap.2 ((Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_span_singleton_self ψ)).symm ▸ P.zero_mem)
      rw [he, ← h₂, hd, hd'] at h₁
      have h₃ : e + d = d' := by exact_mod_cast h₁
      exact ((h _ d hd).2 hP).mono (by omega)

end SatakeTheory.CoarseFunctor.Joint
