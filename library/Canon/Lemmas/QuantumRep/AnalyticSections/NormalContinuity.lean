/-
A continuous rational function on a normal affine variety is regular.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Connected
import Canon.Lemmas.FurtherProofs.BundleQuotient.DensePoints
import Mathlib.RingTheory.Polynomial.Ideal

/-!
# Continuous rational functions on a normal variety

Let `A` be an integrally closed domain of finite type over the complex numbers and `φ` a continuous
function on its complex points with `φ q = p` for elements `p` and `q ≠ 0` of `A`.  Then `φ` is
the function of an element of `A`.

The fraction `ψ = p / q` is integral over `A`: otherwise `ψ⁻¹` has a zero on the variety of
`A[ψ⁻¹]`, and at points with `q ≠ 0` that converge to this zero `φ` is unbounded.

## Main results

* `FurtherNotions.WeightFiltration.exists_apply_eq_of_tendsto`: for the points of a ring.
* `FurtherNotions.WeightFiltration.exists_eval_eq_of_continuous`: for the zero set of an ideal.
-/

open Filter MvPolynomial Topology

namespace FurtherNotions.WeightFiltration

/-- **A continuous rational function on a normal affine variety is regular.** -/
theorem exists_apply_eq_of_tendsto {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] {φ : (A →ₐ[ℂ] ℂ) → ℂ}
    (hφ : ∀ (F : Ultrafilter (A →ₐ[ℂ] ℂ)) (x : A →ₐ[ℂ] ℂ),
      (∀ r, Tendsto (fun y : A →ₐ[ℂ] ℂ => y r) F (𝓝 (x r))) → Tendsto φ F (𝓝 (φ x)))
    {p q : A} (hq : q ≠ 0) (h : ∀ x : A →ₐ[ℂ] ℂ, φ x * x q = x p) :
    ∃ a : A, ∀ x : A →ₐ[ℂ] ℂ, φ x = x a := by
  -- it is enough that `q` divides `p`
  suffices hpq : ∃ a : A, p = a * q by
    obtain ⟨a, rfl⟩ := hpq
    refine ⟨a, fun x => ?_⟩
    obtain ⟨F, hF, hFx⟩ := BundleQuotient.exists_ultrafilter_ne_zero x hq
    refine tendsto_nhds_unique (hφ F x hFx) ((hFx a).congr' (hF.mono fun y hy => ?_))
    exact (mul_right_cancel₀ hy ((h y).trans (map_mul y a q))).symm
  obtain rfl | hp := eq_or_ne p 0
  · exact ⟨0, (zero_mul q).symm⟩
  let K := FractionRing A
  have hq' : algebraMap A K q ≠ 0 := by simpa using hq
  have hp' : algebraMap A K p ≠ 0 := by simpa using hp
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K, ψ * algebraMap A K q = algebraMap A K p := ⟨_, div_mul_cancel₀ _ hq'⟩
  have hψ0 : ψ ≠ 0 := by
    rintro rfl
    exact hp' (by rw [← hψ, zero_mul])
  suffices hint : IsIntegral A ψ by
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    exact ⟨a, IsFractionRing.injective A K (by rw [map_mul, ha, hψ])⟩
  have := invertibleOfNonzero (inv_ne_zero hψ0)
  let B := Algebra.adjoin A {ψ⁻¹}
  let z : B := ⟨ψ⁻¹, Algebra.subset_adjoin rfl⟩
  by_contra hint
  -- otherwise the inverse has a zero `x`
  have hz : Ideal.span {z} ≠ ⊤ := fun heq => by
    obtain ⟨P, hP, hPψ⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top
      ψ⁻¹ (⊥ : Ideal A) bot_ne_top (top_unique (heq.ge.trans le_sup_right))
    refine hint ⟨P, by simpa [Polynomial.Monic, sub_eq_zero] using hP, ?_⟩
    rwa [invOf_eq_inv, inv_inv] at hPψ
  have : Algebra.FiniteType A B :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩)
  have : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨M, hM, hzM⟩ := Ideal.exists_le_maximal _ hz
  let _ := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ M)
  let x : B →ₐ[ℂ] ℂ := (IsAlgClosed.lift : (B ⧸ M) →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ M)
  have hx : x z = 0 := by
    change IsAlgClosed.lift (M := ℂ) (Ideal.Quotient.mk M z) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hzM (Ideal.subset_span rfl)), map_zero]
  -- near `x` there are points at which `q` does not vanish
  have hqB : algebraMap A B q ≠ 0 := fun h0 => hq' (congrArg Subtype.val h0)
  obtain ⟨F, hF, hFx⟩ := BundleQuotient.exists_ultrafilter_ne_zero x hqB
  let ι : A →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ A B
  have h₁ := hφ (F.map fun y => y.comp ι) (x.comp ι) fun r => by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact hFx (ι r)
  rw [Ultrafilter.coe_map, tendsto_map'_iff] at h₁
  have h₂ := h₁.mul (hFx z)
  rw [hx, mul_zero] at h₂
  refine one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' (hF.mono fun y hy => ?_)) h₂)
  have h₃ : ι p * z = ι q := Subtype.ext (by
    change algebraMap A K p * ψ⁻¹ = algebraMap A K q
    rw [← hψ, mul_right_comm, mul_inv_cancel₀ hψ0, one_mul])
  have h₄ : φ (y.comp ι) * y (ι q) = y (ι p) := h (y.comp ι)
  refine mul_right_cancel₀ hy ?_
  change 1 * y (ι q) = φ (y.comp ι) * y z * y (ι q)
  rw [one_mul, mul_right_comm, h₄, ← map_mul, h₃]

/-- **A continuous function on a normal affine variety that is a quotient of polynomials is a
polynomial.** -/
theorem exists_eval_eq_of_continuous {σ : Type*} [Finite σ] {P : Ideal (MvPolynomial σ ℂ)}
    [P.IsPrime] [IsIntegrallyClosed (MvPolynomial σ ℂ ⧸ P)] {φ : Zeros P → ℂ} (hφ : Continuous φ)
    {p q : MvPolynomial σ ℂ} (hq : q ∉ P) (h : ∀ x, φ x * eval x.1 q = eval x.1 p) :
    ∃ a : MvPolynomial σ ℂ, ∀ x, φ x = eval x.1 a := by
  let A := MvPolynomial σ ℂ ⧸ P
  have hmk (y : A →ₐ[ℂ] ℂ) (r : MvPolynomial σ ℂ) :
      eval (fun i => y (Ideal.Quotient.mk P (X i))) r = y (Ideal.Quotient.mk P r) := by
    have h : aeval (fun i => y (Ideal.Quotient.mk P (X i))) = y.comp (Ideal.Quotient.mkₐ ℂ P) :=
      MvPolynomial.algHom_ext fun i => aeval_X _ i
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, h]
    rfl
  let pt (y : A →ₐ[ℂ] ℂ) : Zeros P := ⟨fun i => y (Ideal.Quotient.mk P (X i)), fun r hr => by
    rw [hmk, Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]⟩
  obtain ⟨a, ha⟩ := exists_apply_eq_of_tendsto (φ := fun y => φ (pt y))
    (fun F y hy => (hφ.tendsto (pt y)).comp
      (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => hy _)))
    (p := Ideal.Quotient.mk P p) (q := Ideal.Quotient.mk P q)
    (fun h0 => hq (Ideal.Quotient.eq_zero_iff_mem.1 h0)) fun y => by
      rw [← hmk, ← hmk]
      exact h (pt y)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨a, fun x => ?_⟩
  let y : A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P (aeval x.1) fun r hr => x.2 r hr
  have hy : pt y = x := Subtype.ext (funext fun i => aeval_X x.1 i)
  rw [← hy, ha, ← hmk]

end FurtherNotions.WeightFiltration
