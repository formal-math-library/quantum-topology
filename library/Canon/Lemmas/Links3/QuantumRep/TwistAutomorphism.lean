/-
An automorphism of the state space of the torus that moves operators as a Dehn twist moves links.
-/
import Canon.Lemmas.WRT.SkeinImplementer

/-!
# The Dehn twist on the state space of the torus at a primitive twelfth root of unity

At a primitive twelfth root of unity the state space of the torus has an explicit automorphism that
conjugates the operator of every framed link to that of its image under the Dehn twist. This file
adds that the square of this automorphism does not commute with all operators, so the automorphism
does not belong to the inverse twist.

## Main results

* `Published3.QuantumRep.conj_eq_iff`: conjugation in terms of composites.
* `Published3.QuantumRep.exists_twist_automorphism`: the automorphism and its square.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.QuantumRep

open Skein _root_.QuantumRep _root_.WRT _root_.WRT.HeegaardSplitting

/-- Conjugation by `T` carries `X` to `Y` exactly when `T X = Y T`. -/
theorem conj_eq_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V ≃ₗ[ℂ] V)
    (X Y : Module.End ℂ V) : T.conj X = Y ↔ T.toLinearMap ∘ₗ X = Y ∘ₗ T.toLinearMap := by
  rw [LinearEquiv.conj_apply]
  constructor
  · rintro rfl
    ext v
    simp
  · intro h
    rw [h]
    ext v
    simp

/-- Let `c` be an involution and `z ^ 2 = -1`. If the square of the automorphism
`(1 - z) / 2 - (1 + z) / 2 c` commutes with `X`, then `c` commutes with `X`. -/
theorem commute_of_conj_conj {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V ≃ₗ[ℂ] V)
    {c X : Module.End ℂ V} {z : ℂ} (hz : z ^ 2 = -1) (hc : c * c = 1)
    (hT : T.toLinearMap = ((1 - z) / 2) • (1 : Module.End ℂ V) + (-(1 + z) / 2) • c)
    (e : T.conj (T.conj X) = X) : c * X = X * c := by
  have hTT : T.toLinearMap * T.toLinearMap = -c := by
    rw [hT]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hc]
    have h1 : (1 - z) / 2 * ((1 - z) / 2) + -(1 + z) / 2 * (-(1 + z) / 2) = 0 := by
      linear_combination hz / 2
    have h2 : (1 - z) / 2 * (-(1 + z) / 2) + -(1 + z) / 2 * ((1 - z) / 2) = -1 := by
      linear_combination hz / 2
    calc _ = ((1 - z) / 2 * ((1 - z) / 2) + -(1 + z) / 2 * (-(1 + z) / 2)) •
              (1 : Module.End ℂ V) +
            ((1 - z) / 2 * (-(1 + z) / 2) + -(1 + z) / 2 * ((1 - z) / 2)) • c := by module
      _ = -c := by rw [h1, h2]; module
  have h1 : T.toLinearMap * T.conj X = X * T.toLinearMap := (conj_eq_iff T _ _).1 e
  have h2 : T.toLinearMap * X = T.conj X * T.toLinearMap := (conj_eq_iff T _ _).1 rfl
  have h3 : T.toLinearMap * T.toLinearMap * X = X * (T.toLinearMap * T.toLinearMap) := by
    rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  rw [hTT, neg_mul, mul_neg, neg_inj] at h3
  exact h3

/-- At a primitive twelfth root of unity the state space of the torus has the automorphism
`a + b c`, with `a = (1 - A³) / 2`, `b = -(1 + A³) / 2` and `c` the operator of the curve of slope
`(1, 0)`, which moves the operators of links as the Dehn twist `(z, w) ↦ (z w, w)` moves the links;
the square of this automorphism moves the operator of some link. -/
theorem exists_twist_automorphism (s : HeegaardSplitting Surface.torusOrientation 1) {A : ℂˣ}
    (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) :
    ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A,
      T.toLinearMap = ((1 - (A : ℂ) ^ 3) / 2) • (1 : Module.End ℂ (BHMVSpace s ℂ A)) +
        (-(1 + (A : ℂ) ^ 3) / 2) • skeinOperator s ℂ A
          (puncturedAlgHom A (puncturedSlopeClass A 1 0)) ∧
      (∀ L L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
        (L' : Set ((Circle × Circle) × ℝ)) =
            Prod.map (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :
              Circle × Circle ≃ₜ Circle × Circle) id '' (L : Set ((Circle × Circle) × ℝ)) →
          T.conj (skeinOperator s ℂ A
              (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L)) =
            skeinOperator s ℂ A
              (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L')) ∧
      ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
        T.conj (T.conj (skeinOperator s ℂ A
            (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L))) ≠
          skeinOperator s ℂ A
            (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L) := by
  obtain ⟨C, T, rfl, hC, ⟨L, hL⟩, hT, h⟩ := s.exists_twist_intertwiner hA
  refine ⟨T, hT, fun L L' hLL' => (conj_eq_iff T _ _).2 (h L L' hLL'), L, fun e => hL ?_⟩
  refine commute_of_conj_conj T ?_ hC hT e
  rw [← pow_mul]
  exact pow_six_eq_neg_one_of_sq_add_sq A hA

end Published3.QuantumRep
