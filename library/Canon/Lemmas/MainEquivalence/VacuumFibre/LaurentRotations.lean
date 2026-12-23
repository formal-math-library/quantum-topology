import Canon.Lemmas.MainEquivalence.Scaling.Rotations
import Canon.Lemmas.MainEquivalence.VacuumFibre.RotationExponents
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeAction

/-!
# Exponents of modules with a rotation

Let `f : A → A[T, T⁻¹]` multiply coordinates by powers of `T ^ N`, and let `t` multiply `T` by a
primitive root of unity `ζ` of order `N`.  A module over the differential operators of `A` is seen
in a module over those of `A[T, T⁻¹]` along the constants, where `t` fixes it, and along `f`.  If
`t` is `ζ ^ p` on its image along `f`, then the Euler field has the exponent `p / N` modulo
integers.

## Main results

* `SatakeTheory.MainEquivalence.hasExponents_of_laurentRotation`
-/

noncomputable section

universe u

open DerivedGeometry LaurentPolynomial SatakeTheory.CoarseFunctor.Spencer

namespace SatakeTheory.MainEquivalence

/-- **Exponents of modules over differential operators with a rotation.** -/
theorem hasExponents_of_laurentRotation {k A B : Type u} {M M' : Type*} [Field k] [CharZero k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [AddCommGroup M]
    [Module (differentialOperators k A) M] [AddCommGroup M']
    [Module (differentialOperators k B) M'] {e : A[T;T⁻¹] ≃ₐ[k] B} {n : ℕ}
    {x : Fin n → A} (hx : Function.Surjective (MvPolynomial.aeval (R := k) x)) {f : A →ₐ[k] B}
    {N : ℕ} [NeZero N] {c : Fin n → ℤ} (hf : ∀ q, f (x q) = e (.single (N * c q) (x q)))
    {E : Derivation k A A} (hE : ∀ q, E (x q) = c q • x q) {t : B →ₐ[k] B} {ζ : kˣ}
    (hζ : IsPrimitiveRoot ζ N) (ht : ∀ r, t (e (C r)) = e (C r))
    (hT : t (e (T 1)) = (ζ : k) • e (T 1)) {u u' : M →+ M'} {v : M' →+ M'}
    (hu : ∀ x, relativeOperator k k _ ((extendDerivation (0 : Derivation k A A) 1).conj e) • u x =
      0)
    (huc : ∀ y, y ∈ AddSubgroup.closure {y | ∃ (r : B) (x : M),
      (mulOperator r : differentialOperators k B) • u x = y})
    (hus : ∀ (P : differentialOperators k B) (Q : differentialOperators k A),
      (∀ r, (P : Module.End k B) (f r) = f ((Q : Module.End k A) r)) → ∀ x, P • u' x = u' (Q • x))
    (hui : ∀ e : B →+* A, (∀ r, e (f r) = r) → Function.Injective u')
    (hv : ∀ (r : B) y, v ((mulOperator r : differentialOperators k B) • y) =
      (mulOperator (t r) : differentialOperators k B) • v y)
    (hvu : ∀ x, v (u x) = u x) {p : ℤ}
    (hvu' : ∀ x, v (u' x) = algebraMap k (differentialOperators k B) ((ζ ^ p : kˣ) : k) • u' x)
    (y : M) : HasExponents .univ (Module.toModuleEnd ℤ M (relativeOperator k k _ E +
      mulOperator (algebraMap k _ (-(p / N : k))))) y := by
  let δ : Derivation k B B := (extendDerivation (0 : Derivation k A A) 1).conj e
  let P := relativeOperator k k _ δ
  have hδ (i : ℤ) (r : A) : δ (e (.single i r)) = i • e (.single i r) := by
    rw [Derivation.conj_apply, extendDerivation_single, ← map_zsmul, one_mul,
      AddMonoidAlgebra.smul_single]
    simp
  have hP (s : B) : P * mulOperator s = mulOperator s * P + mulOperator (δ s) :=
    Subtype.ext (LinearMap.ext fun t => by
      change δ (s * t) = s * δ t + δ s * t
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm t])
  rw [show (mulOperator (algebraMap k _ (-(p / N : k))) : differentialOperators k A) =
    algebraMap k _ (-(p / N : k)) from mulOperator.commutes _]
  have hc (c : k) := hus (algebraMap k _ c) (algebraMap k _ c) fun r => (map_smul f c r).symm
  refine hasExponents_of_rotation (D := differentialOperators k A)
    (D' := differentialOperators k B) (E := relativeOperator k k _ E) (P := P) (v := v)
    (IsPrimitiveRoot.coe_units_iff.2 hζ)
    (hui ((eval₂ (.id _) 1).comp e.symm.toRingHom) (eval₂_symm_of_scaling hx hf))
    (fun c x => (hc c x).symm) (fun x => ?_) (fun y => ?_) (j := p) (fun x => ?_) y
  · rw [← map_nsmul, ← smul_assoc]
    refine hus _ _ (fun r => (conj_of_scaling hx hf hE r).trans ?_) x
    rw [natCast_zsmul, ← map_nsmul]
    exact congrArg f (DFunLike.congr_fun (map_nsmul (differentialOperators k A).val N
      (relativeOperator k k _ E)) r).symm
  · refine (AddSubgroup.closure_le _).2 ?_ (huc y)
    rintro _ ⟨s, x, rfl⟩
    obtain ⟨s, rfl⟩ := e.surjective s
    induction s using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, zero_smul]; exact zero_mem _
    | add s t hs ht => rw [map_add, map_add, add_smul]; exact add_mem hs ht
    | single i r =>
      refine AddSubgroup.subset_closure ⟨i, ?_, ?_⟩
      · rw [← mul_smul, hP, add_smul, mul_smul, hu, smul_zero, zero_add, hδ, map_zsmul, smul_assoc]
      · rw [hv, hvu, map_single_of_map_T ht hT, map_smul, Units.val_zpow_eq_zpow_val,
          Algebra.smul_def, mul_smul]
  · rw [hvu', Units.val_zpow_eq_zpow_val]

end SatakeTheory.MainEquivalence

end
