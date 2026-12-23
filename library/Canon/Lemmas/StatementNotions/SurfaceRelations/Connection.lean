/-
Connections on finite-dimensional modules over polynomials.
-/
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Derivatives of endomorphisms

Let `D` be a derivation of a field `E` of characteristic zero and `n` an additive map of a vector
space over `E` which satisfies the Leibniz rule.  Then the derivative `n T - T n` of an endomorphism
`T` is linear.  If `T` is a zero of a polynomial whose coefficients are killed by `D`, then the
derivative is a commutator `θ T - T θ`: as a module over the polynomials the space is a sum of
quotients by prime powers, which `D` preserves, and so there is a second map with the Leibniz rule
that commutes with `T`.

## Main results

* `StatementNotions.SurfaceRelations.pow_dvd_derivation`: prime powers are preserved.
* `StatementNotions.SurfaceRelations.exists_lie_eq_of_aeval_eq_zero`: the commutator.
-/

open Polynomial

noncomputable section

namespace StatementNotions.SurfaceRelations

variable {R E : Type*} [CommRing R] [Field E] [CharZero E] [Algebra R E]

/-- A derivation of polynomials that kills `P ≠ 0` preserves the multiples of the prime powers that
divide `P`. -/
theorem pow_dvd_derivation (d : Derivation R E[X] E[X]) {P p q : E[X]} (hP : P ≠ 0) (hd : d P = 0)
    (hp : Irreducible p) {e : ℕ} (heP : p ^ e ∣ P) (hq : p ^ e ∣ q) : p ^ e ∣ d q := by
  rcases e with _ | e
  · simp
  have hpd : p ∣ d p := by
    obtain ⟨m, Q, hQ, rfl⟩ := WfDvdMonoid.max_power_factor hP hp
    rcases m with _ | m
    · exact absurd ((dvd_pow_self p e.succ_ne_zero).trans (by simpa using heP)) hQ
    rw [Derivation.leibniz, Derivation.leibniz_pow] at hd
    have h₁ : p ^ m * (p * d Q + (m + 1 : ℕ) * Q * d p) = 0 := by
      rw [← hd]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
    have h₂ : p ∣ (m + 1 : ℕ) * Q * d p := (dvd_add_right (dvd_mul_right p (d Q))).1
      ((mul_eq_zero.1 h₁).resolve_left (pow_ne_zero _ hp.ne_zero) ▸ dvd_zero p)
    refine (hp.prime.dvd_or_dvd h₂).resolve_left fun h₃ => ?_
    refine (hp.prime.dvd_or_dvd h₃).elim (fun h₄ => hp.not_isUnit (isUnit_of_dvd_unit h₄ ?_)) hQ
    rw [← C_eq_natCast]
    exact isUnit_C.2 (by simp [m.cast_add_one_ne_zero])
  obtain ⟨r, rfl⟩ := hq
  obtain ⟨s, hs⟩ := hpd
  rw [Derivation.leibniz, Derivation.leibniz_pow, hs]
  refine dvd_add (dvd_mul_right _ _) ⟨r * ((e + 1 : ℕ) * s), ?_⟩
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  ring

/-- The derivative of an endomorphism whose minimal polynomial is constant is a commutator. -/
theorem exists_lie_eq_of_aeval_eq_zero {W : Type*} [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] (D : Derivation R E E)
    (n : W →+ W) (hn : ∀ (e : E) (w : W), n (e • w) = D e • w + e • n w) (T : Module.End E W)
    {P : Polynomial E} (hP : P ≠ 0) (hPD : ∀ i, D (P.coeff i) = 0)
    (hPT : Polynomial.aeval T P = 0) :
    ∃ θ : Module.End E W, ∀ w, n (T w) - T (n w) = θ (T w) - T (θ w) := by
  let d : Derivation R E[X] E[X] := PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs
  have hd (p : E[X]) (i : ℕ) : (d p).coeff i = D (p.coeff i) := rfl
  have hdP : d P = 0 := Polynomial.ext hPD
  obtain ⟨ι, _, p, hp, e, ⟨f₀⟩⟩ := Module.equiv_directSum_of_isTorsion
    (Module.AEval.isTorsion_of_finiteDimensional E W T)
  classical
  let f : Module.AEval' T ≃ₗ[E[X]] ∀ i, E[X] ⧸ (E[X] ∙ p i ^ e i) :=
    f₀.trans (DirectSum.linearEquivFunOnFintype E[X] ι _)
  let g : (ι → E[X]) →ₗ[E[X]] Module.AEval' T :=
    f.symm.toLinearMap ∘ₗ LinearMap.pi fun i => Submodule.mkQ _ ∘ₗ LinearMap.proj i
  have hg : Function.Surjective g := f.symm.surjective.comp fun x => by
    choose q hq using fun i => Submodule.mkQ_surjective _ (x i)
    exact ⟨q, funext hq⟩
  have hgk (q : ι → E[X]) : g q = 0 ↔ ∀ i, p i ^ e i ∣ q i := by
    refine f.symm.map_eq_zero_iff.trans (funext_iff.trans (forall_congr' fun i => ?_))
    exact (Submodule.Quotient.mk_eq_zero _).trans Ideal.mem_span_singleton
  have hpP (i : ι) : p i ^ e i ∣ P := by
    have h₁ : g (P • Pi.single i 1) = 0 := by
      rw [map_smul]
      exact (Module.AEval'.of T).symm.injective (by simp [hPT])
    simpa using (hgk _).1 h₁ i
  let δ : (ι → E[X]) →+ (ι → E[X]) :=
    AddMonoidHom.mk' (fun q i => d (q i)) fun _ _ => funext fun _ => map_add d _ _
  let g' : (ι → E[X]) →+ W :=
    (Module.AEval'.of T).symm.toLinearMap.toAddMonoidHom.comp g.toAddMonoidHom
  have hg' : Function.Surjective g' := (Module.AEval'.of T).symm.surjective.comp hg
  have hgk' (q : ι → E[X]) : g' q = 0 ↔ ∀ i, p i ^ e i ∣ q i :=
    (Module.AEval'.of T).symm.map_eq_zero_iff.trans (hgk q)
  have hgs (c : E[X]) (q : ι → E[X]) : g' (c • q) = aeval T c (g' q) :=
    congrArg (Module.AEval'.of T).symm (g.map_smul c q)
  let n' : W →+ W := g'.liftOfSurjective hg' ⟨g'.comp δ, fun q hq => (hgk' _).2 fun i =>
    pow_dvd_derivation d hP hdP (hp i) (hpP i) ((hgk' q).1 hq i)⟩
  have hn' (q : ι → E[X]) : n' (g' q) = g' (δ q) := AddMonoidHom.liftOfRightInverse_comp_apply ..
  have hδ (c : E[X]) (q : ι → E[X]) : δ (c • q) = d c • q + c • δ q := funext fun i =>
    ((d.leibniz c (q i)).trans (add_comm _ _)).trans (congrArg (· + _) (mul_comm _ _))
  have hn₁ (c : E[X]) (w : W) : n' (aeval T c w) = aeval T (d c) w + aeval T c (n' w) := by
    obtain ⟨q, rfl⟩ := hg' w
    rw [← hgs, hn', hn', hδ, map_add, hgs, hgs]
  have hC (c : E) : d (C c) = C (D c) := by
    ext i
    rw [hd, coeff_C, coeff_C]
    split_ifs <;> simp
  have hX : d X = 0 := by
    ext i
    rw [hd, coeff_X]
    split_ifs <;> simp
  refine ⟨{ toFun := fun w => n w - n' w, map_add' := fun v w => ?_, map_smul' := fun c w => ?_ },
    fun w => ?_⟩
  · rw [map_add, map_add, add_sub_add_comm]
  · have h := hn₁ (C c) w
    simp only [hC, aeval_C, Module.algebraMap_end_apply] at h
    rw [hn, h, add_sub_add_left_eq_sub, RingHom.id_apply, smul_sub]
  · have h := hn₁ X w
    rw [hX, map_zero, LinearMap.zero_apply, zero_add, aeval_X] at h
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [h, map_sub, sub_sub_sub_cancel_right]

end StatementNotions.SurfaceRelations
