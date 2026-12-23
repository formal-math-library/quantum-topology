import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.FiniteLevel
import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.NormalComponent
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Normal étale neighbourhoods of a section of the affine line

Let `A` be a Noetherian normal domain, `E` an étale algebra over `A[X]` and `φ` a homomorphism from
`E` to a local ring `C` that does not send `X - a` to a unit. Then `φ` factors through a normal
domain `D`, étale over `A[X]`, in which the closed subset `X = a` is integral and normal.

## Main result

* `EtaleTube.exists_normal_neighbourhood`.
-/

universe u v

open Polynomial IsLocalRing

namespace StatementNotions.EtaleTube

/-- Homomorphisms from étale algebras over `A[X]` to a local ring in which `X - a` is no unit factor
through normal étale neighbourhoods of the section `X = a`. -/
theorem exists_normal_neighbourhood {A E : Type u} {C : Type v} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [CommRing E] [Algebra A[X] E] [Algebra.Etale A[X] E]
    [CommRing C] [IsLocalRing C] (φ : E →+* C) (a : A)
    (ha : ¬ IsUnit (φ (algebraMap A[X] E (X - Polynomial.C a)))) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra A[X] D) (ψ : E →ₐ[A[X]] D) (φ' : D →+* C),
      (IsDomain D ∧ IsIntegrallyClosed D ∧ Algebra.Etale A[X] D) ∧
        (Ideal.span {algebraMap A[X] D (X - Polynomial.C a)}).IsPrime ∧
        IsIntegrallyClosed (D ⧸ Ideal.span {algebraMap A[X] D (X - Polynomial.C a)}) ∧
        ∀ x, φ' (ψ x) = φ x := by
  obtain ⟨D₁, _, _, ψ₁, φ₁, -, ⟨_, _, _⟩, -, hφ₁, -⟩ :=
    exists_isIntegrallyClosed_factor (A := A[X]) φ
  let _ : Algebra A D₁ := ((algebraMap A[X] D₁).comp Polynomial.C).toAlgebra
  have : IsScalarTower A A[X] D₁ := .of_algebraMap_eq' rfl
  set t := algebraMap A[X] D₁ (X - Polynomial.C a) with ht
  have hG := etale_quotient (D := D₁) a
  rw [← ht] at hG
  let q : D₁ →+* D₁ ⧸ Ideal.span {t} := Ideal.Quotient.mk _
  have htm : φ₁ t ∈ maximalIdeal C := by
    rw [mem_maximalIdeal, mem_nonunits_iff, ht, ← ψ₁.commutes, hφ₁]
    exact ha
  have : Nontrivial (C ⧸ Ideal.span {φ₁ t}) := Ideal.Quotient.nontrivial_iff.2 fun h =>
    (maximalIdeal.isMaximal C).ne_top (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem _).2 htm))
  have : IsLocalRing (C ⧸ Ideal.span {φ₁ t}) := .of_surjective' (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective
  let φq : D₁ ⧸ Ideal.span {t} →+* C ⧸ Ideal.span {φ₁ t} := Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp φ₁) fun x hx => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
      rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨G, _, _, ψ₂, -, ε, ⟨_, _, _⟩, hψ₂, -, hε, hψε, hker⟩ :=
    exists_isIntegrallyClosed_factor (A := A) φq
  obtain ⟨h, rfl⟩ : ∃ h, q h = ε := Ideal.Quotient.mk_surjective ε
  have hφh : IsUnit (φ₁ h) := by
    by_contra hno
    have h1 : φ₁ h - 1 ∈ maximalIdeal C :=
      (Ideal.span_singleton_le_iff_mem _).2 htm (Ideal.Quotient.eq.1 hε)
    refine (mem_maximalIdeal (1 : C)).1 ?_ isUnit_one
    rw [← sub_sub_cancel (φ₁ h) 1]
    exact sub_mem ((mem_maximalIdeal _).2 hno) h1
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hφh
    exact not_isUnit_zero hφh
  let D := Localization.Away h
  have hle : Submonoid.powers h ≤ nonZeroDivisors D₁ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh0
  have : IsDomain D := IsLocalization.isDomain_localization hle
  have : IsIntegrallyClosed D := isIntegrallyClosed_of_isLocalization D (Submonoid.powers h) hle
  have : Algebra.Etale D₁ D := .of_isLocalizationAway h
  have : Algebra.Etale A[X] D := .comp A[X] D₁ D
  -- the closed subset `X = a` is the spectrum of `G`
  let χ : D →+* G := IsLocalization.Away.lift h (g := (ψ₂ : _ →+* G).comp q) (by
    rw [RingHom.comp_apply]
    exact (congrArg IsUnit hψε).mpr isUnit_one)
  have hχ (x : D₁) : χ (algebraMap D₁ D x) = ψ₂ (q x) := IsLocalization.Away.lift_eq h _ x
  have hsurj : Function.Surjective χ := fun g => by
    obtain ⟨g', rfl⟩ := hψ₂ g
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective g'
    exact ⟨algebraMap D₁ D x, hχ x⟩
  have hkerχ : RingHom.ker χ = Ideal.span {algebraMap A[X] D (X - Polynomial.C a)} := by
    have htD : algebraMap A[X] D (X - Polynomial.C a) = algebraMap D₁ D t := rfl
    rw [htD]
    refine le_antisymm (fun d hd => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers h) d
      have hx : ψ₂ (q x) = 0 := by
        rw [← hχ, ← (show d * algebraMap D₁ D s = algebraMap D₁ D x from hs), map_mul,
          RingHom.mem_ker.1 hd, zero_mul]
      rw [hker, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
      have := Ideal.mem_span_singleton.2 (map_dvd (algebraMap D₁ D) hx)
      rw [map_mul, ← (show d * algebraMap D₁ D s = algebraMap D₁ D x from hs)] at this
      exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units D s)).1
        ((Ideal.unit_mul_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit h)).1 this)
    · rw [RingHom.mem_ker, hχ, (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self t) :
        q t = 0), map_zero]
  refine ⟨D, inferInstance, inferInstance, (IsScalarTower.toAlgHom A[X] D₁ D).comp ψ₁,
    IsLocalization.Away.lift h hφh, ⟨inferInstance, inferInstance, inferInstance⟩, ?_, ?_,
    fun x => ?_⟩
  · rw [← hkerχ]
    exact RingHom.ker_isPrime χ
  · rw [← hkerχ]
    exact .of_equiv (RingHom.quotientKerEquivOfSurjective hsurj).symm
  · rw [← hφ₁]
    exact IsLocalization.Away.lift_eq h hφh (ψ₁ x)

end StatementNotions.EtaleTube
