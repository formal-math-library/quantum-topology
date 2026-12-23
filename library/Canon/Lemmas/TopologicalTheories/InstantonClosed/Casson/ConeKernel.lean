/-
The kernel of the extended Hessian at a transverse meeting.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.Cone
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The kernel of the Hessian under an exact cone

Over an exact cone whose finite part is bijective, the kernel of the extended Hessian consists of
the parallel functions: a closed one-form is a velocity of the finite complex, this is in the image
of its first map, so the form is exact, and a coclosed exact form vanishes.

## Main results

* `FarTopology.InstantonClosed.Casson.ConeData.IsExact.eq_zero_of_hessian_eq_zero`.
* `FarTopology.InstantonClosed.Casson.ConeData.IsExact.snd_eq_zero_of_hessian_eq_zero`.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace FarTopology.InstantonClosed.Casson.ConeData

variable {V₀ V₁ F₀ F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]
  [FiniteDimensional ℝ F₀] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
  [FiniteDimensional ℝ F₃] {c : ConeData V₀ V₁ F₀ F₁ F₂ F₃}

/-- Where the finite part is bijective, the finite complex is exact in degree one. -/
theorem exists_eq_J_of_D_eq_zero (hT : Function.Injective c.corner)
    (hdim : Module.finrank ℝ (F₂ × F₀) = Module.finrank ℝ (F₁ × F₃)) {f : F₁} (hf : c.D f = 0) :
    ∃ a, f = c.J a := by
  obtain ⟨⟨g, a⟩, hx⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hT (f, 0)
  have h1 : -c.Dt g - c.J a = f := congrArg Prod.fst hx
  have h2 : ⟪c.Dt g, c.Dt g⟫ = 0 := by
    have h3 : c.D (c.Dt g) = 0 := by
      have := congrArg c.D h1
      simpa [c.D_J, hf] using this
    rw [c.inner_Dt, h3, inner_zero_right]
  refine ⟨-a, ?_⟩
  rw [← h1, inner_self_eq_zero.1 h2, map_neg, neg_zero, zero_sub]

/-- **At a transverse meeting the kernel of the Hessian has no one-form**, and its function is
parallel. -/
theorem IsExact.snd_eq_zero_of_hessian_eq_zero (h : c.IsExact) (hT : Function.Injective c.corner)
    (hdim : Module.finrank ℝ (F₂ × F₀) = Module.finrank ℝ (F₁ × F₃)) {y : V₀ × V₁}
    (hy : c.hessian y = 0) : y.2 = 0 ∧ c.d y.1 = 0 := by
  obtain ⟨γ, b⟩ := y
  have hδ : c.δ b = 0 := congrArg Prod.fst hy
  have h2 : c.d γ + c.P b = 0 := congrArg Prod.snd hy
  have hdγ : c.d γ = 0 := by
    have e : ⟪c.d γ + c.P b, c.d γ⟫ = 0 := by rw [h2, inner_zero_left]
    rwa [inner_add_left, c.inner_P, c.P_d, inner_zero_right, add_zero, inner_self_eq_zero] at e
  obtain ⟨η, f, hb, hf⟩ := h.middle b 0 (by simpa [hdγ] using h2) (map_zero _)
  obtain ⟨a, rfl⟩ := exists_eq_J_of_D_eq_zero hT hdim (neg_eq_zero.1 hf.symm)
  refine ⟨?_, hdγ⟩
  show b = 0
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  nth_rw 2 [hb]
  rw [← c.d_Φ₀, ← map_add, ← c.inner_δ, hδ, inner_zero_left]

/-- **At a transverse meeting without parallel functions the Hessian is injective.** -/
theorem IsExact.eq_zero_of_hessian_eq_zero (h : c.IsExact) (hT : Function.Injective c.corner)
    (hdim : Module.finrank ℝ (F₂ × F₀) = Module.finrank ℝ (F₁ × F₃))
    (hd : ∀ γ, c.d γ = 0 → γ = 0) {y : V₀ × V₁} (hy : c.hessian y = 0) : y = 0 :=
  have e := h.snd_eq_zero_of_hessian_eq_zero hT hdim hy
  Prod.ext (hd _ e.2) e.1

end FarTopology.InstantonClosed.Casson.ConeData

end
