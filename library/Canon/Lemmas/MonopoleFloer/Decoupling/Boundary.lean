/-
The decoupled operators at the points of the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Decoupling.Basic
import Canon.Lemmas.MonopoleFloer.Reducible.Hessian

/-!
# Decoupled operators on the boundary of the blow-up

At the point `(a, 0, φ)` the decoupled operator takes `(ξ, b, Φ)` to a function and a one-form which
do not depend on the spinor `Φ`.  On the spinors it is the Dirac operator of `a` minus the rate plus
a multiple of the projection to the complex line of `φ`.

## Main results

* `MonopoleFloer.decoupledHessian_boundary`: the operator.
* `MonopoleFloer.decoupledHessian_spinorSMul`: it is complex linear on spinors.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a b : Y → Fin 3 → ℝ} {φ Φ : Y → ℍ[ℝ]}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **The decoupled operator** at a point of the boundary. -/
theorem decoupledHessian_boundary (ε : ℝ) (hc : IsConfiguration e ⟨a, 0, φ⟩) (ξ : Y → ℝ)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ) :
    decoupledHessian he u q ε ⟨a, 0, φ⟩ (ξ, (b, Φ)) =
      (fun y => orbitAdjoint he u (a, 0) (b, 0) y - ξ y,
        (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0) +
          orbitDirection he u (a, 0) ξ).1, fun y => diracVariation he u q a b φ y -
            (∫ z, ⟪φ z, diracVariation he u q a b φ z⟫ ∂frameVolume e) • φ y +
              ξ y • spinorSMul (direction he u y) Complex.I (φ y) + (reducibleDirac he u q a Φ y -
                rate he u q ⟨a, 0, φ⟩ • Φ y + ε • ((∫ z, ⟪φ z, Φ z⟫ ∂frameVolume e) • φ y +
                  (∫ z, ⟪spinorSMul (direction he u z) Complex.I (φ z), Φ z⟫ ∂frameVolume e) •
                    spinorSMul (direction he u y) Complex.I (φ y)))) := by
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.2
  have hK := contMDiff_reducibleDirac hu hu0 hq ha hφ
  set Λ := rate he u q ⟨a, 0, φ⟩ with hΛ
  set t := ∫ z, ⟪φ z, Φ z⟫ ∂frameVolume e with ht
  have hv := isTangent_toTangent he hc (h := (b, Φ)) ⟨hb, hΦ⟩
  have h1 : toTangent e ⟨a, 0, φ⟩ (b, Φ) = (b, t, fun y => Φ y - t • φ y) := rfl
  rw [h1] at hv
  have h2 := hessian_boundary hu hu0 hq ha hb hφ hv.1.2 t
  have hs (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s • φ) :=
    (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ
  have h3 : reducibleDirac he u q a (fun y => Φ y - t • φ y) =
      reducibleDirac he u q a Φ - t • reducibleDirac he u q a φ := by
    have h4 := reducibleDirac_add hu hu0 hq ha hΦ (hs (-t))
    rw [reducibleDirac_smul hu hu0 hq ha hφ, neg_smul, neg_smul, ← sub_eq_add_neg,
      ← sub_eq_add_neg] at h4
    exact h4
  have h4 : (blownGradient he u q ⟨a, 0, φ⟩).2.2 =
      fun y => reducibleDirac he u q a φ y - Λ • φ y := by
    funext y
    simp only [blownGradient, spinorGradient_reducible]
    rfl
  have i1 := integrable_frameVolume he (hK.continuous.inner hΦ.continuous)
  have i2 := integrable_frameVolume he (hφ.continuous.inner hΦ.continuous)
  have i3 := integrable_frameVolume he (hK.continuous.inner hφ.continuous)
  have h5 : ∫ y, ⟪reducibleDirac he u q a φ y - Λ • φ y, Φ y⟫ ∂frameVolume e =
      ∫ y, ⟪reducibleDirac he u q a φ y, Φ y - t • φ y⟫ ∂frameVolume e := by
    have h6 : ∫ y, ⟪reducibleDirac he u q a φ y, φ y⟫ ∂frameVolume e = Λ := by
      rw [hΛ, rate, spinorGradient_reducible]
      exact integral_congr_ae (ae_of_all _ fun y => real_inner_comm _ _)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [integral_sub i1 (i2.const_mul _), integral_sub i1 (i3.const_mul _), integral_const_mul,
      integral_const_mul, h6, ← ht, mul_comm]
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · simp only [decoupledHessian, extendedHessian, gaugeFixing, orbitAdjoint]
    simp
    ring
  · simp only [decoupledHessian, extendedHessian, h1, h2]
    exact add_zero _
  · simp only [decoupledHessian, extendedHessian, h1, h2, h3, h4, h5]
    simp [gaugeDirection]
    module

/-- **On spinors the decoupled operator is complex linear.** -/
theorem decoupledHessian_spinorSMul (ε : ℝ) (hc : IsConfiguration e ⟨a, 0, φ⟩)
    (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ) :
    (decoupledHessian he u q ε ⟨a, 0, φ⟩ (0, (0, fun y =>
      spinorSMul (direction he u y) Complex.I (Φ y)))).2.2 = fun y =>
        spinorSMul (direction he u y) Complex.I
          ((decoupledHessian he u q ε ⟨a, 0, φ⟩ (0, (0, Φ))).2.2 y) := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hJ := contMDiff_spinorSMul hn (g := fun _ => Complex.I) contMDiff_const hΦ
  have h0 : diracVariation he u q a 0 φ = 0 := funext fun y => by simp [diracVariation]
  have key {Ψ : Y → ℍ[ℝ]} (hΨ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Ψ) (y : Y) :
      (decoupledHessian he u q ε ⟨a, 0, φ⟩ (0, (0, Ψ))).2.2 y = reducibleDirac he u q a Ψ y -
        rate he u q ⟨a, 0, φ⟩ • Ψ y + ε • ((∫ z, ⟪φ z, Ψ z⟫ ∂frameVolume e) • φ y +
          (∫ z, ⟪spinorSMul (direction he u z) Complex.I (φ z), Ψ z⟫ ∂frameVolume e) •
            spinorSMul (direction he u y) Complex.I (φ y)) := by
    have h1 := congrFun (congrArg (fun w : Extended Y => w.2.2)
      (decoupledHessian_boundary hu hu0 hq ε hc 0 (b := 0) contMDiff_const hΨ)) y
    refine h1.trans ?_
    simp [h0]
  funext y
  have h1 (y : Y) := SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
  have h2 (y : Y) (ψ : ℍ[ℝ]) : spinorSMul (direction he u y) Complex.I
      (spinorSMul (direction he u y) Complex.I ψ) = -ψ := by
    rw [SeibergWitten.spinorSMul_spinorSMul (h1 y), Complex.I_mul_I]
    simp [spinorSMul]
  have h3 : ∫ z, ⟪φ z, spinorSMul (direction he u z) Complex.I (Φ z)⟫ ∂frameVolume e =
      -∫ z, ⟪spinorSMul (direction he u z) Complex.I (φ z), Φ z⟫ ∂frameVolume e := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = -⟪spinorSMul (direction he u z) Complex.I (φ z), Φ z⟫
    rw [← inner_spinorSMul (h1 z) Complex.norm_I, h2, inner_neg_left, neg_neg]
  have h4 : ∫ z, ⟪spinorSMul (direction he u z) Complex.I (φ z), spinorSMul (direction he u z)
      Complex.I (Φ z)⟫ ∂frameVolume e = ∫ z, ⟪φ z, Φ z⟫ ∂frameVolume e :=
    integral_congr_ae (ae_of_all _ fun z => inner_spinorSMul (h1 z) Complex.norm_I _ _)
  rw [key hJ, key hΦ, reducibleDirac_spinorSMul hu hu0 hq hc.1.1 hΦ, h3, h4, sub_eq_add_neg,
    sub_eq_add_neg, ← neg_smul, ← neg_smul]
  simp only [SeibergWitten.spinorSMul_add, SeibergWitten.spinorSMul_smul, h2]
  module

end MonopoleFloer
