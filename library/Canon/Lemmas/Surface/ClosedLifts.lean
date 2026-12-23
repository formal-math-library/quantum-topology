/-
Subsets on which a circle-valued map has degree zero along every closed path.
-/
import Canon.Lemmas.Surface.PeripheralLift
import Canon.Lemmas.Surface.Curve

/-!
# Closed lifts of circle-valued maps along closed paths

For a map `χ` from a space `X` to the circle and a subset `K` of `X`, the condition
`Surface.HasClosedLifts χ K` says that `χ` has degree zero along every closed path in `K`: every
continuous lift of `χ` along such a path to the real line, through `Circle.exp`, closes up.  The
condition holds on contractible curves, and it passes from the image of `K` under a map
homotopic to the identity back to `K`.

## Main definitions and results

* `Surface.HasClosedLifts`: the map has degree zero along every closed path in the subset.
* `Surface.HasClosedLifts.of_image_of_homotopic`: invariance under maps homotopic to the
  identity.
* `Surface.IsContractibleCurve.hasClosedLifts`: contractible curves.
-/

open Set
open scoped unitInterval

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The map `χ` to the circle has **closed lifts** over the subset `K`: for every closed path
`ℓ` in `K`, every continuous real function `a` on the unit interval with
`Circle.exp (a t) = χ (ℓ t)` takes the same value at the two ends. -/
def HasClosedLifts (χ : X → Circle) (K : Set X) : Prop :=
  ∀ (ℓ : I → X) (a : I → ℝ), Continuous ℓ → Continuous a → ℓ 0 = ℓ 1 → (∀ t, ℓ t ∈ K) →
    (∀ t, Circle.exp (a t) = χ (ℓ t)) → a 1 = a 0

/-- If a continuous map to the circle has closed lifts over the image of `K` under a map
homotopic to the identity, it has closed lifts over `K`. -/
theorem HasClosedLifts.of_image_of_homotopic {χ : C(X, Circle)} {K : Set X} {φ : C(X, X)}
    (hφ : φ.Homotopic (ContinuousMap.id X)) (h : HasClosedLifts χ (φ '' K)) :
    HasClosedLifts χ K := by
  obtain ⟨G⟩ := hφ
  intro ℓ a hℓ ha hclosed hK hlift
  have cov := Circle.isCoveringMap_exp
  -- a lift of `χ ∘ φ ∘ ℓ`, which closes up by the hypothesis
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (χ (φ (ℓ 0)))
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : C(I, ℝ), ∀ t, Circle.exp (a₀ t) = χ (φ (ℓ t)) :=
    ⟨cov.liftPath ((χ.comp φ).comp ⟨ℓ, hℓ⟩) e₀ he₀.symm,
      fun t => congr_fun (cov.liftPath_lifts ((χ.comp φ).comp ⟨ℓ, hℓ⟩) e₀ he₀.symm) t⟩
  have h₀ : a₀ 1 = a₀ 0 :=
    h (fun t => φ (ℓ t)) a₀ (φ.continuous.comp hℓ) a₀.continuous (congrArg φ hclosed)
      (fun t => mem_image_of_mem φ (hK t)) ha₀
  -- the quotient of `χ` along the homotopy by `χ ∘ φ ∘ ℓ` extends the difference over a disc
  have hcont : Continuous fun p : I × I => χ (G (p.1, ℓ p.2)) * (χ (φ (ℓ p.2)))⁻¹ :=
    (χ.continuous.comp (G.continuous.comp (continuous_fst.prodMk (hℓ.comp continuous_snd)))).mul
      (χ.continuous.comp (φ.continuous.comp (hℓ.comp continuous_snd))).inv
  have key : a 1 - a₀ 1 = a 0 - a₀ 0 :=
    lift_one_eq_lift_zero (a := fun t => a t - a₀ t) ⟨_, hcont⟩
      (fun t => by
        simp only [ContinuousMap.coe_mk, ContinuousMap.Homotopy.apply_zero, mul_inv_cancel])
      (fun s => by simp only [ContinuousMap.coe_mk, hclosed])
      (ha.sub a₀.continuous)
      (fun t => by
        simp only [ContinuousMap.coe_mk, ContinuousMap.Homotopy.apply_one, ContinuousMap.id_apply]
        rw [Circle.exp_sub, hlift, ha₀, div_eq_mul_inv])
  linarith

/-- Every continuous map to the circle has closed lifts over a contractible curve. -/
theorem IsContractibleCurve.hasClosedLifts {K : Set X} (h : IsContractibleCurve K)
    (χ : C(X, Circle)) : HasClosedLifts χ K := by
  obtain ⟨γ, hγ, rfl, y, ⟨G⟩⟩ := h
  intro ℓ a hℓ ha hclosed hK hlift
  -- the path in the coordinate of the circle
  choose θ hθ using hK
  have hθcont : Continuous θ := by
    rw [hγ.continuous_iff]
    exact hℓ.congr fun t => (hθ t).symm
  have hθ01 : θ 0 = θ 1 := hγ.injective ((hθ 0).trans (hclosed.trans (hθ 1).symm))
  -- the null-homotopy of the curve extends the path over a disc
  have hcont : Continuous fun p : I × I => χ (G.symm (p.1, θ p.2)) :=
    χ.continuous.comp (G.symm.continuous.comp (continuous_fst.prodMk (hθcont.comp continuous_snd)))
  exact lift_one_eq_lift_zero ⟨_, hcont⟩
    (fun t => by
      simp only [ContinuousMap.coe_mk, ContinuousMap.Homotopy.apply_zero,
        ContinuousMap.const_apply])
    (fun s => by simp only [ContinuousMap.coe_mk, hθ01]) ha
    (fun t => by
      simp only [ContinuousMap.coe_mk, ContinuousMap.Homotopy.apply_one, hθ, hlift])

end Surface
