/-
The solid torus fibred as a product has no exceptional fibres.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Manifold3.FibredTube

/-!
# Fibred solid tori in a product

A fibred solid torus of type `(p, α)` in the solid torus fibred by the circles `{z} × S¹` has
`α = 1`.  Its core and the fibres on its boundary are such circles, and a fibre on the boundary is
freely homotopic to the `α`-th power of the core.
-/

open Manifold3

namespace Published3.Seifert

/-- The solid torus fibred as a product has no exceptional fibres. -/
theorem multiplicity_eq_one_of_product
    {S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle)}
    (hS : S.fibres = fibredSolidTorus 0 1) (W : S.FibredTube) : W.α = 1 := by
  have hW := W.isClosedEmbedding
  have hp : Continuous fun θ : Circle => θ ^ W.p := continuous_zpow W.p
  have hm (s : unitInterval) (θ : Circle) :
      ((s : ℝ) : ℂ) * (θ ^ W.p : Circle) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg s.2.1]
    exact s.2.2
  have hc : Continuous fun x : unitInterval × Circle =>
      (W.toFun (⟨_, hm x.1 x.2⟩, x.2 ^ W.α)).2 := by
    refine (hW.continuous.comp ((Continuous.subtype_mk ?_ _).prodMk (continuous_snd.pow _))).snd
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (hp.comp continuous_snd))
  let f (s : unitInterval) : C(Circle, Circle) :=
    ⟨fun θ => (W.toFun (⟨_, hm s θ⟩, θ ^ W.α)).2, hc.comp (.prodMk_right s)⟩
  have hf : Function.Injective (f 1) := by
    intro θ η h
    have hr : fibredSolidTorus 0 1 (W.toFun (⟨_, hm 1 θ⟩, θ ^ W.α))
        (W.toFun (⟨_, hm 1 η⟩, η ^ W.α)) := by
      rw [← hS]
      refine (Setoid.comap_rel W.toFun S.fibres _ _).1 ?_
      rw [W.comap_fibres]
      exact ⟨η / θ, by simp [div_zpow, zpow_ne_zero], by simp [← mul_pow]⟩
    obtain ⟨ζ, h₁, -⟩ := hr
    have h' := hW.injective (Prod.ext (Subtype.ext (by simpa using h₁.symm)) h)
    have h₂ : θ ^ W.p = η ^ W.p := Circle.ext (by simpa using congrArg (fun v => (v.1 : ℂ)) h')
    have h₃ : θ ^ (W.α : ℤ) = η ^ (W.α : ℤ) := by simpa using congrArg Prod.snd h'
    obtain ⟨a, b, hab⟩ := W.isCoprime
    rw [← zpow_one θ, ← zpow_one η, ← hab, zpow_add, zpow_add, mul_comm a, mul_comm b, zpow_mul,
      zpow_mul, zpow_mul, zpow_mul, h₂, h₃]
  have hd : Circle.degree (f 1) = Circle.degree ⟨fun w => (W.toFun (⟨0, by simp⟩, w)).2,
      (hW.continuous.comp (by fun_prop)).snd⟩ * W.α := by
    rw [← Circle.degree_zpow W.α, ← Circle.degree_comp]
    refine (Circle.degree_eq_of_homotopic ⟨⟨⟨fun x => f x.1 x.2, hc⟩, fun θ => ?_,
      fun _ => rfl⟩⟩).symm
    exact congrArg (fun v => (W.toFun v).2) (Prod.ext (Subtype.ext (by simp)) (by simp))
  have h1 : (W.α : ℤ) ∣ 1 := by
    rcases Circle.degree_eq_one_or_neg_one_of_injective _ hf with h | h
    · exact h ▸ hd ▸ dvd_mul_left _ _
    · exact (dvd_neg.1 (h ▸ hd ▸ dvd_mul_left _ _) :)
  exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1

end Published3.Seifert
