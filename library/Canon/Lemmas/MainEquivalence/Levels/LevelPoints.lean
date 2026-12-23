import Canon.Lemmas.MainEquivalence.Levels.WeilRestriction
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.TruncatedDisc
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.CompletePoints
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Versal points on the disc

Let `T` be a smooth algebra with non-empty fibres over the functions on the disc with parameters in
an algebra `R`.  After a smooth covering of the parameters `T` has a point with values in the
functions on the disc to which every other point is equal, up to a given order, after a change of
the parameters.

## Main results

* `LanglandsTheory.exists_levelPoint`
-/

noncomputable section

universe u

open SatakeTheory.OneLabel
open scoped PowerSeries TensorProduct

namespace LanglandsTheory

section Truncated

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (m : ℕ)

/-- Truncated polynomials change with the ring of coefficients by extension of scalars. -/
def truncatedTensor : TruncatedDisc R m ⊗[R] A ≃ₐ[R] TruncatedDisc A m :=
  .ofAlgHom (Algebra.TensorProduct.lift (TruncatedDisc.map (Algebra.ofId R A))
      (Algebra.algHom R A (TruncatedDisc A m)) fun _ _ => .all _ _)
    (AdjoinRoot.liftAlgHom _ Algebra.TensorProduct.includeRight (TruncatedDisc.coord R m ⊗ₜ 1) (by
      rw [Polynomial.eval₂_X_pow, Algebra.TensorProduct.tmul_pow,
        TruncatedDisc.coord_pow_eq_zero le_rfl, TensorProduct.zero_tmul]))
    (AdjoinRoot.algHom_ext' (AlgHom.ext fun a => by simp) (by simp [TruncatedDisc.map_coord]))
    (Algebra.TensorProduct.ext (AdjoinRoot.algHom_ext (by simp [TruncatedDisc.map_coord]))
      (AlgHom.ext fun a => by simp))

variable {R A m}

theorem truncatedTensor_tmul (a : TruncatedDisc R m) (b : A) : truncatedTensor R A m (a ⊗ₜ b) =
    TruncatedDisc.map (Algebra.ofId R A) a * algebraMap A _ b :=
  rfl

/-- The change of the ring of coefficients is natural. -/
theorem truncatedTensor_map {A₀ : Type u} [CommRing A₀] [Algebra R A₀] (p : A →ₐ[R] A₀)
    (z : TruncatedDisc R m ⊗[R] A) : truncatedTensor R A₀ m
      (Algebra.TensorProduct.map (AlgHom.id (TruncatedDisc R m) (TruncatedDisc R m)) p z) =
        TruncatedDisc.map p (truncatedTensor R A m z) := by
  induction z with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, truncatedTensor_tmul, truncatedTensor_tmul, map_mul,
      TruncatedDisc.map_algebraMap, ← TruncatedDisc.map_comp, AlgHom.id_apply,
      show p.comp (Algebra.ofId R A) = Algebra.ofId R A₀ from AlgHom.ext p.commutes]

variable (A m) in
/-- Series are complete along those that vanish to a given order. -/
theorem isAdicComplete_ker_ofSeries (hm : m ≠ 0) :
    IsAdicComplete (RingHom.ker (TruncatedDisc.ofSeries : A⟦X⟧ →ₐ[A] TruncatedDisc A m)) A⟦X⟧ := by
  have hker (f : A⟦X⟧) : f ∈ RingHom.ker (TruncatedDisc.ofSeries : A⟦X⟧ →ₐ[A] TruncatedDisc A m) ↔
      PowerSeries.X ^ m ∣ f := by
    rw [RingHom.mem_ker, PowerSeries.X_pow_dvd_iff]
    refine ⟨fun h n hn => ?_, fun h => TruncatedDisc.ext_coeff fun n hn => ?_⟩
    · rw [← TruncatedDisc.coeff_ofSeries hn, h, map_zero]
    · rw [map_zero, TruncatedDisc.coeff_ofSeries hn, h n hn]
  refine SatakeTheory.isAdicComplete_of_le (I := Ideal.span {PowerSeries.X}) (fun f hf => ?_)
    (c := m) ?_
  · exact Ideal.mem_span_singleton.2 ((dvd_pow_self _ hm).trans ((hker f).1 hf))
  · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, hker]

end Truncated

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R⟦X⟧ T]

/-- **Versal points on the disc**: smooth locally on the parameters there is a point with values in
the functions on the disc to which all others are equal to a given order. -/
theorem exists_levelPoint [Algebra.Smooth R⟦X⟧ T] [Module.FaithfullyFlat R⟦X⟧ T] {m : ℕ}
    (hm : m ≠ 0) :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra R W) (σ : T →ₐ[R⟦X⟧] W⟦X⟧),
      Algebra.Smooth R W ∧ Function.Surjective (PrimeSpectrum.comap (algebraMap R W)) ∧
      ∀ ⦃A A₀ : Type u⦄ [CommRing A] [CommRing A₀] [Algebra R A] [Algebra R A₀] (p : A →ₐ[R] A₀),
        Function.Surjective p → ∀ (φ₀ : W →ₐ[R] A₀) (τ : T →ₐ[R⟦X⟧] A⟦X⟧),
          (∀ t, PowerSeries.map p.toRingHom (τ t) = PowerSeries.map φ₀.toRingHom (σ t)) →
            ∃ φ : W →ₐ[R] A, p.comp φ = φ₀ ∧
              ∀ t, (TruncatedDisc.ofSeries (τ t) : TruncatedDisc A m) =
                TruncatedDisc.ofSeries (PowerSeries.map φ.toRingHom (σ t)) := by
  let Γ := TruncatedDisc R m
  let _ : Algebra R⟦X⟧ Γ := (TruncatedDisc.ofSeries : R⟦X⟧ →ₐ[R] Γ).toRingHom.toAlgebra
  have : IsScalarTower R R⟦X⟧ Γ := .of_algebraMap_eq fun r =>
    ((TruncatedDisc.ofSeries : R⟦X⟧ →ₐ[R] Γ).commutes r).symm
  have := (Polynomial.monic_X_pow (R := R) m).finite_adjoinRoot
  have := (Polynomial.monic_X_pow (R := R) m).free_adjoinRoot
  have hΓ (A : Type u) [CommRing A] [Algebra R A] (r : R⟦X⟧) :
      truncatedTensor R A m (algebraMap R⟦X⟧ Γ r ⊗ₜ 1) =
        TruncatedDisc.ofSeries (algebraMap R⟦X⟧ A⟦X⟧ r) := by
    rw [truncatedTensor_tmul, map_one, mul_one]
    exact TruncatedDisc.map_ofSeries _ r
  -- points on the disc have a truncation
  have hx {A : Type u} [CommRing A] [Algebra R A] (τ : T →ₐ[R⟦X⟧] A⟦X⟧) :
      ∃ x : Γ ⊗[R⟦X⟧] T →ₐ[Γ] Γ ⊗[R] A,
        ∀ t, truncatedTensor R A m (x (1 ⊗ₜ t)) = TruncatedDisc.ofSeries (τ t) := by
    let g : T →ₐ[R⟦X⟧] Γ ⊗[R] A :=
      { (truncatedTensor R A m).symm.toRingHom.comp
          ((TruncatedDisc.ofSeries : A⟦X⟧ →ₐ[A] _).toRingHom.comp τ.toRingHom) with
        commutes' := fun r => by
          show (truncatedTensor R A m).symm (TruncatedDisc.ofSeries (τ (algebraMap R⟦X⟧ T r))) =
            algebraMap R⟦X⟧ Γ r ⊗ₜ 1
          rw [AlgEquiv.symm_apply_eq, hΓ, τ.commutes] }
    refine ⟨Algebra.TensorProduct.lift (Algebra.ofId Γ _) g fun _ _ => .all _ _, fun t => ?_⟩
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact (truncatedTensor R A m).apply_symm_apply _
  obtain ⟨W, _, _, u, _, hu⟩ := exists_isVersalPoint R Γ (Γ ⊗[R⟦X⟧] T)
  -- the versal truncated point lifts to the disc
  let p : W⟦X⟧ →ₐ[W] TruncatedDisc W m := TruncatedDisc.ofSeries
  have := isAdicComplete_ker_ofSeries W m hm
  let e := RingHom.quotientKerEquivOfSurjective (f := p.toRingHom) TruncatedDisc.ofSeries_surjective
  have he (f : W⟦X⟧) : e.symm (p f) = Ideal.Quotient.mk _ f := e.symm_apply_eq.2 rfl
  let f : T →ₐ[R⟦X⟧] W⟦X⟧ ⧸ RingHom.ker p :=
    { e.symm.toRingHom.comp ((truncatedTensor R W m).toRingHom.comp (u.toRingHom.comp
        (Algebra.TensorProduct.includeRight : T →ₐ[R⟦X⟧] Γ ⊗[R⟦X⟧] T).toRingHom)) with
      commutes' := fun r => by
        have h1 : (1 : Γ) ⊗ₜ[R⟦X⟧] algebraMap R⟦X⟧ T r = algebraMap Γ _ (algebraMap R⟦X⟧ Γ r) := by
          rw [← Algebra.TensorProduct.algebraMap_apply', ← IsScalarTower.algebraMap_apply]
        show e.symm (truncatedTensor R W m (u (1 ⊗ₜ algebraMap R⟦X⟧ T r))) =
          Ideal.Quotient.mk _ (algebraMap R⟦X⟧ W⟦X⟧ r)
        rw [← he, h1, u.commutes]
        exact congrArg e.symm (hΓ W r) }
  obtain ⟨σ, hσ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  have hσu (t : T) : truncatedTensor R W m (u (1 ⊗ₜ t)) = p (σ t) :=
    (e.symm.injective ((he _).trans (AlgHom.congr_fun hσ t))).symm
  have hmap {A : Type u} [CommRing A] [Algebra R A] (φ : W →ₐ[R] A) (t : T) :
      truncatedTensor R A m (Algebra.TensorProduct.map (AlgHom.id Γ Γ) φ (u (1 ⊗ₜ t))) =
        TruncatedDisc.ofSeries (PowerSeries.map φ.toRingHom (σ t)) := by
    rw [truncatedTensor_map, hσu]
    exact TruncatedDisc.map_ofSeries φ (σ t)
  refine ⟨W, _, _, σ, hu.smooth, hu.surjective_comap, fun A A₀ _ _ _ _ q hq φ₀ τ h => ?_⟩
  obtain ⟨x, hx⟩ := hx τ
  obtain ⟨φ, hφ, hφx⟩ := hu q hq φ₀ x (Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun t =>
    (truncatedTensor R A₀ m).injective (((truncatedTensor_map q (x (1 ⊗ₜ t))).trans (by
      rw [hx, TruncatedDisc.map_ofSeries, h])).trans (hmap φ₀ t).symm)))
  exact ⟨φ, hφ, fun t => (hx t).symm.trans ((congrArg (truncatedTensor R A m)
    (AlgHom.congr_fun hφx (1 ⊗ₜ t))).symm.trans (hmap φ t))⟩

end LanglandsTheory

end
