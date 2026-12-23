import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles
import Canon.Other.Proofs.Manifold.SolidTorus

/-!
# Self-maps of the solid torus from homeomorphisms of the torus

A homeomorphism of the torus turns every torus about the core of the solid torus in the same way.
Off the core this is a continuous injection which preserves the distance from the core.

## Main definitions

* `Canon.torusTurn`
* `Canon.conjSnd`: the torus with the second circle reversed.
-/

noncomputable section

open Set Topology Complex
open scoped ComplexConjugate

namespace Canon

open SolidTorus

/-- The torus with the second circle reversed. -/
def conjSnd : Torus ≃ₜ Torus := (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)

/-- The homeomorphism of the torus on every torus about the core. -/
def torusTurn (φ : Torus ≃ₜ Torus) (p : SolidTorus) : SolidTorus :=
  ((φ (p.1, Circle.exp (p.2 : ℂ).arg)).1,
    ⟨(‖(p.2 : ℂ)‖ : ℂ) * (φ (p.1, Circle.exp (p.2 : ℂ).arg)).2, mem_closedBall_zero_iff.2 (by
      simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 p.2.2)⟩)

/-- The map keeps the distance from the core. -/
theorem norm_torusTurn (φ : Torus ≃ₜ Torus) (p : SolidTorus) :
    ‖((torusTurn φ p).2 : ℂ)‖ = ‖(p.2 : ℂ)‖ := by
  simp [torusTurn, Circle.norm_coe]

/-- A complex number is its norm times its direction. -/
theorem norm_mul_exp_arg (x : ℂ) : (‖x‖ : ℂ) * (Circle.exp x.arg : ℂ) = x := by
  rw [Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I x

/-- The direction of a positive multiple of a point of the circle is that point. -/
theorem exp_arg_ofReal_mul {r : ℝ} (hr : 0 < r) (u : Circle) :
    Circle.exp ((r : ℂ) * u).arg = u := by
  rw [Complex.arg_real_mul _ hr, Circle.exp_arg]

/-- Reversing the second circle conjugates the disc. -/
theorem torusTurn_conjSnd (p : SolidTorus) :
    (torusTurn conjSnd p).1 = p.1 ∧ ((torusTurn conjSnd p).2 : ℂ) = conj (p.2 : ℂ) := by
  refine ⟨rfl, ?_⟩
  conv_rhs => rw [← norm_mul_exp_arg (p.2 : ℂ), map_mul, Complex.conj_ofReal,
    ← Circle.coe_inv_eq_conj]
  rfl

/-- Reversing the second circle twice changes nothing. -/
theorem torusTurn_conjSnd_conjSnd (p : SolidTorus) :
    torusTurn conjSnd (torusTurn conjSnd p) = p :=
  Prod.ext ((torusTurn_conjSnd _).1.trans (torusTurn_conjSnd p).1) (Subtype.ext (by
    rw [(torusTurn_conjSnd _).2, (torusTurn_conjSnd p).2, Complex.conj_conj]))

/-- An inverse homeomorphism of the torus undoes the map off the core. -/
theorem torusTurn_torusTurn {φ ψ : Torus ≃ₜ Torus} (h : ∀ t, ψ (φ t) = t) {p : SolidTorus}
    (hp : (p.2 : ℂ) ≠ 0) : torusTurn ψ (torusTurn φ p) = p := by
  have e : Circle.exp ((torusTurn φ p).2 : ℂ).arg = (φ (p.1, Circle.exp (p.2 : ℂ).arg)).2 :=
    exp_arg_ofReal_mul (norm_pos_iff.2 hp) _
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (ψ ((torusTurn φ p).1, Circle.exp ((torusTurn φ p).2 : ℂ).arg)).1 = _
    rw [e]
    exact congrArg Prod.fst (h _)
  · show (‖((torusTurn φ p).2 : ℂ)‖ : ℂ) *
      (ψ ((torusTurn φ p).1, Circle.exp ((torusTurn φ p).2 : ℂ).arg)).2 = _
    rw [e, norm_torusTurn]
    exact (congrArg (fun t : Torus => (‖(p.2 : ℂ)‖ : ℂ) * t.2) (h _)).trans (norm_mul_exp_arg _)

/-- The map is injective off the core. -/
theorem injOn_torusTurn (φ : Torus ≃ₜ Torus) :
    InjOn (torusTurn φ) {p | (p.2 : ℂ) ≠ 0} := fun p hp q hq e => by
  rw [← torusTurn_torusTurn φ.symm_apply_apply hp, e,
    torusTurn_torusTurn φ.symm_apply_apply hq]

/-- On the boundary the map is the homeomorphism of the torus. -/
theorem torusTurn_boundaryMap (φ : Torus ≃ₜ Torus) (t : Torus) :
    torusTurn φ (boundaryMap t) = boundaryMap (φ t) := by
  refine Prod.ext ?_ (Subtype.ext ?_) <;>
    simp [torusTurn, boundaryMap, Circle.norm_coe, Circle.exp_arg]

/-- The map is continuous off the core. -/
theorem continuousOn_torusTurn (φ : Torus ≃ₜ Torus) :
    ContinuousOn (torusTurn φ) {p | (p.2 : ℂ) ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hu : Continuous fun p : {p : SolidTorus | (p.2 : ℂ) ≠ 0} =>
      Circle.exp (p.1.2 : ℂ).arg :=
    continuous_fst.comp (continuousOn_exchangeCircles.comp_continuous
      (f := fun p : {p : SolidTorus | (p.2 : ℂ) ≠ 0} => ((p.1.1, (p.1.2 : ℂ)) : Circle × ℂ))
      (by fun_prop) fun p => p.2)
  have hφ := φ.continuous.comp ((continuous_subtype_val.fst).prodMk hu)
  exact hφ.fst.prodMk (Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (continuous_subtype_val.comp hφ.snd)) _)

/-- The map after a continuous map avoiding the core is continuous. -/
theorem continuous_torusTurn_comp {A : Type*} [TopologicalSpace A] {f : A → SolidTorus}
    (hf : Continuous f) (φ : Torus ≃ₜ Torus) (h : ∀ a, ((f a).2 : ℂ) ≠ 0) :
    Continuous fun a => torusTurn φ (f a) :=
  (continuousOn_torusTurn φ).comp_continuous hf h

end Canon

end
