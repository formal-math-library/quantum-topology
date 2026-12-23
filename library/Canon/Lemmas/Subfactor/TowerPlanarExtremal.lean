import Canon.Lemmas.Subfactor.TowerMatching
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.TowerPresentationProperties
import Canon.Lemmas.PlanarAlgebra.PresentationBasics

/-!
# Extremality from the pictures

If the relative commutants of a Jones tower carry a presentation in which boxes, the tangle `E 1`
and the closure of the first string have the values they have in the planar algebra of a
subfactor, the inclusion is extremal.
-/

open PlanarAlgebraB

universe u v

namespace Subfactor

namespace Tower

/-- A Jones tower of index `δ ^ 2` whose relative commutants have a presentation with the box of
`x` equal to `x`, the tangle `E 1` equal to `δ • e 1` and the closed first string equal to `δ`
times the trace-preserving expectation onto `(T 1)' ∩ T k` comes from an extremal inclusion:
straightening `E 1` shows that `e 1` is independent of `(T 1)' ∩ T 2` for the trace. -/
theorem isExtremal_of_toFun_capLeft {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {B : Type v} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hJ : IsJonesTower N M T e tr) {δ : ℝ} (hδ : 0 < δ)
    (hindex : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2))
    {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
    (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hjones : (Φ.toFun 2 (MonoidAlgebra.of ℂ _ (TangleB.jonesE 2 1)) : B) = (δ : ℂ) • e 1)
    {E' : ℕ → B → B}
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        (δ : ℂ) • E' (k + 1) x) :
    IsExtremal N M := by
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hτ : (δ : ℂ) ^ 2 * tr (e 1) = 1 := by
    rw [tr_e_one_eq_of_jonesIndex_eq hJ hδ hindex, mul_inv_cancel₀ (pow_ne_zero 2 hδ0)]
  refine isExtremal_of_tr_e_one_mul_eq hJ fun z hz => ?_
  have hc := IsAlgebraicJonesTower.toFun_capLeft Φ hbox hcap (TangleB.jonesE 2 1)
  rw [TangleB.capLeft_jonesE (k := 0), Φ.toFun_of_one, hjones, OneMemClass.coe_one] at hc
  have hd : (δ : ℂ) • e 1 ∈ relativeCommutant (T 0) (T 2) := hjones ▸ (Φ.toFun 2 _).2
  have he : e 1 ∈ relativeCommutant (T 0) (T 2) := by
    have h := StarSubalgebra.smul_mem _ hd (δ : ℂ)⁻¹
    rwa [inv_smul_smul₀ hδ0] at h
  -- the trace of `z` is `δ` times that of `z * E' 2 (δ • e 1)`, hence `δ ^ 2` times that of `z * e 1`
  have h2 : tr z = (δ : ℂ) ^ 2 * tr (z * e 1) := by
    calc tr z = tr (z * ((δ : ℂ) • E' 2 ((δ : ℂ) • e 1))) := by rw [← hc, mul_one]
      _ = (δ : ℂ) * tr (z * ((δ : ℂ) • e 1)) := by
          rw [mul_smul_comm, map_smul, smul_eq_mul, ((hE' 2).apply_mem _ hd).2 z hz]
      _ = (δ : ℂ) ^ 2 * tr (z * e 1) := by
          rw [mul_smul_comm, map_smul, smul_eq_mul]; ring
  rw [(hE' 2).tr_mul_comm _ he _ ((hE' 2).le hz), h2, ← mul_assoc, mul_comm (tr (e 1)), hτ,
    one_mul]

end Tower

end Subfactor
