import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Power
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps of tori up to homotopy

A map from the torus to the circle is homotopic to a character `(z, w) ↦ z ^ a * w ^ b`, so a map
of the torus to itself is homotopic to one given by an integer matrix.
-/

noncomputable section

open Topology Real

namespace Canon

/-- The map `(z, w) ↦ z ^ a * w ^ b` of the torus to the circle. -/
def torusCharacter (a b : ℤ) : C(Torus, Circle) := ⟨fun p => p.1 ^ a * p.2 ^ b, by fun_prop⟩

/-- The map `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus. -/
def torusMatrixMap (a b c d : ℤ) : C(Torus, Torus) :=
  (torusCharacter a b).prodMk (torusCharacter c d)

theorem exists_eq_exp_mul_torusCharacter (φ : C(Torus, Circle)) :
    ∃ (θ : C(Torus, ℝ)) (a b : ℤ), ∀ p, φ p = Circle.exp (θ p) * torusCharacter a b p := by
  let E : C(ℝ × ℝ, Torus) := ⟨fun v => (Circle.exp v.1, Circle.exp v.2), by fun_prop⟩
  obtain ⟨a₀, ha₀⟩ : ∃ r, Circle.exp r = φ (E 0) := ⟨_, Circle.exp_arg _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (φ.comp E) 0 a₀ ha₀
  have hL' : ∀ v, Circle.exp (L v) = φ (E v) := congr_fun hL
  have period : ∀ u : ℝ × ℝ, (∀ v, E (v + u) = E v) →
      ∃ n : ℤ, ∀ v, L (v + u) = L v + n * (2 * π) := fun u hu => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (L u) = Circle.exp (L 0) by rw [hL', hL', ← hu 0, zero_add])
    refine ⟨n, fun v => ?_⟩
    have hc := Circle.isCoveringMap_exp.const_of_comp (g := fun v => L (v + u) - L v)
      (by fun_prop) (fun v w => by simp [Circle.exp_sub, hL', hu]) v 0
    simp only [zero_add] at hc
    linarith
  have he : ∀ x : ℝ, Circle.exp (x + 2 * π) = Circle.exp x := fun x => by simp [Circle.exp_add]
  obtain ⟨a, ha⟩ := period (2 * π, 0) fun v => by simp [E, he]
  obtain ⟨b, hb⟩ := period (0, 2 * π) fun v => by simp [E, he]
  let M : C(ℝ × ℝ, ℝ) := ⟨fun v => L v - a * v.1 - b * v.2, by fun_prop⟩
  have hM1 : Function.Periodic (fun x => M x) (2 * π, (0 : ℝ)) := fun v => by
    simp [M, ha]; ring
  have hM2 : Function.Periodic (fun x => M x) ((0 : ℝ), 2 * π) := fun v => by
    simp [M, hb]; ring
  have hq : IsQuotientMap E :=
    (Circle.isCoveringMap_exp.isOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap).isQuotientMap
      E.continuous (Function.Surjective.prodMap (fun z => ⟨_, Circle.exp_arg z⟩)
        fun z => ⟨_, Circle.exp_arg z⟩)
  have hfac : Function.FactorsThrough M E := fun v w e => by
    simp only [E, ContinuousMap.coe_mk, Prod.mk.injEq, Circle.exp_eq_exp] at e
    obtain ⟨⟨m, hm⟩, n, hn⟩ := e
    have hv : v = w + m • (2 * π, (0 : ℝ)) + n • ((0 : ℝ), 2 * π) := by
      ext <;> simp [hm, hn]
    rw [hv]
    exact ((hM2.zsmul n) _).trans ((hM1.zsmul m) w)
  let θ : C(Torus, ℝ) := hq.lift M hfac
  have hθ : ∀ p, φ p = Circle.exp (θ p) * torusCharacter a b p := fun p => by
    obtain ⟨v, rfl⟩ := hq.surjective p
    have : θ (E v) = M v := congrArg (fun F => F v) (hq.lift_comp M hfac)
    rw [this, ← hL' v]
    simp only [M, torusCharacter, E, ContinuousMap.coe_mk, ← Circle.exp_zsmul, ← Circle.exp_add,
      zsmul_eq_mul]
    ring_nf
  exact ⟨θ, a, b, hθ⟩

theorem exists_homotopic_torusCharacter (φ : C(Torus, Circle)) :
    ∃ a b, φ.Homotopic (torusCharacter a b) := by
  obtain ⟨θ, a, b, hθ⟩ := exists_eq_exp_mul_torusCharacter φ
  exact ⟨a, b, ⟨⟨⟨fun x => Circle.exp ((1 - (x.1 : ℝ)) * θ x.2) * torusCharacter a b x.2,
    by fun_prop⟩, fun p => by simp [hθ], fun p => by simp⟩⟩⟩

theorem exists_homotopic_torusMatrixMap (Φ : C(Torus, Torus)) :
    ∃ a b c d, Φ.Homotopic (torusMatrixMap a b c d) := by
  obtain ⟨a, b, ⟨H₁⟩⟩ := exists_homotopic_torusCharacter (ContinuousMap.fst.comp Φ)
  obtain ⟨c, d, ⟨H₂⟩⟩ := exists_homotopic_torusCharacter (ContinuousMap.snd.comp Φ)
  exact ⟨a, b, c, d, ⟨⟨⟨fun x => (H₁ x, H₂ x), by fun_prop⟩, fun p => by simp,
    fun p => by simp [torusMatrixMap]⟩⟩⟩

/-- A map of the circle to itself is a power times the exponential of a real function. -/
theorem exists_eq_exp_mul_zpow (k : C(Circle, Circle)) :
    ∃ (θ : C(Circle, ℝ)) (a : ℤ), ∀ z, k z = Circle.exp (θ z) * z ^ a := by
  obtain ⟨θ, a, b, hθ⟩ := exists_eq_exp_mul_torusCharacter (k.comp ContinuousMap.fst)
  exact ⟨θ.comp ⟨fun z => (z, 1), by fun_prop⟩, a, fun z => by
    simpa [torusCharacter] using hθ (z, 1)⟩

/-- Homotopic characters of the torus have the same exponents. -/
theorem torusCharacter_inj {a b a' b' : ℤ}
    (h : (torusCharacter a b).Homotopic (torusCharacter a' b')) : a = a' ∧ b = b' := by
  have h1 := h.comp (ContinuousMap.Homotopic.refl
    (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Torus)))
  have h2 := h.comp (ContinuousMap.Homotopic.refl
    (⟨fun z => (1, z), by fun_prop⟩ : C(Circle, Torus)))
  exact ⟨Circle.eq_of_homotopic_zpow (fun z => by simp [torusCharacter])
      (fun z => by simp [torusCharacter]) h1,
    Circle.eq_of_homotopic_zpow (fun z => by simp [torusCharacter])
      (fun z => by simp [torusCharacter]) h2⟩

end Canon
