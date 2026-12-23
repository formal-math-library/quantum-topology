/-
The slope curves of the torus as loops: smoothness in the angle, and products of their classes.
-/
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Torus.SlopeParam

/-!
# The slope curves of the torus as loops

The curve `z ↦ (z ^ p, z ^ q)` of the torus, as a function of the angle, is smooth and, unless
`p = q = 0`, regular.  The winding numbers add under multiplication in the fundamental group, so
the products of elements representing slope curves represent the slope curves of the sums.
-/

open scoped Manifold ContDiff

namespace Torus

/-- The slope map as a function of the angle. -/
theorem slopeMap_exp (p q : ℤ) :
    (fun t : ℝ => ((Circle.exp t ^ p, Circle.exp t ^ q) : Circle × Circle)) =
      fun t => (Circle.exp (p * t), Circle.exp (q * t)) :=
  funext fun t => by rw [Circle.exp_intCast_mul, Circle.exp_intCast_mul]

/-- The slope map is smooth in the angle. -/
theorem contMDiff_slopeMap_exp (p q : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞
      (fun t : ℝ => ((Circle.exp t ^ p, Circle.exp t ^ q) : Circle × Circle)) := by
  have hlin : ∀ c : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => c * t :=
    fun c => (contDiff_const.mul contDiff_id).contMDiff
  rw [slopeMap_exp]
  exact (contMDiff_circleExp.comp (hlin p)).prodMk (contMDiff_circleExp.comp (hlin q))

/-- The slope map is regular in the angle unless both slopes vanish. -/
theorem mfderiv_slopeMap_exp_ne_zero {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1))
      (fun t : ℝ => ((Circle.exp t ^ p, Circle.exp t ^ q) : Circle × Circle)) t ≠ 0 := by
  rw [slopeMap_exp]
  have hd : ∀ c : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (c * t)) t :=
    fun c => ((contMDiff_circleExp (m := 1)).comp
      ((contDiff_const.mul contDiff_id).contMDiff (f := fun t : ℝ => c * t))).mdifferentiableAt
        one_ne_zero
  have hval : ∀ n : ℤ, n ≠ 0 → (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
      (fun t : ℝ => Circle.exp ((n : ℝ) * t)) t (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro n hn
    rw [mfderiv_circleExp_comp_mul]
    exact smul_ne_zero (Int.cast_ne_zero.mpr hn) (Manifold.circleExpVelocity_ne_zero _)
  intro h0
  have hprod : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1))
      (fun t : ℝ => (Circle.exp ((p : ℝ) * t), Circle.exp ((q : ℝ) * t))) t =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp ((p : ℝ) * t)) t).prod
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp ((q : ℝ) * t)) t) :=
    mfderiv_prodMk (hd p) (hd q)
  have h1 : ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp ((p : ℝ) * t)) t).prod
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp ((q : ℝ) * t)) t)) (1 : ℝ) = 0 := by
    rw [← hprod, h0]
    rfl
  rcases h with hp | hq
  · exact hval p hp (congrArg Prod.fst h1)
  · exact hval q hq (congrArg Prod.snd h1)

/-- An element represents the slope curve `(p, q)` exactly when its winding numbers are `p`
and `q`. -/
theorem representsLoop_slopeMap_iff (p q : ℤ) {x₀ : Circle × Circle}
    (g : FundamentalGroup (Circle × Circle) x₀) :
    FundamentalGroup.RepresentsLoop g ⟨fun z : Circle => (z ^ p, z ^ q), continuous_slopeMap p q⟩ ↔
      Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ g) =
          Multiplicative.ofAdd p ∧
        Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ g) =
          Multiplicative.ofAdd q := by
  rw [representsLoop_iff, loopClass_slopeMap]
  simp

/-- The product of elements representing two slope curves represents the curve of the sum of
the slopes, and their quotient that of the difference. -/
theorem representsLoop_slopeMap_mul {p q p' q' : ℤ} {x₀ : Circle × Circle}
    {g g' : FundamentalGroup (Circle × Circle) x₀}
    (hg : FundamentalGroup.RepresentsLoop g
      ⟨fun z : Circle => (z ^ p, z ^ q), continuous_slopeMap p q⟩)
    (hg' : FundamentalGroup.RepresentsLoop g'
      ⟨fun z : Circle => (z ^ p', z ^ q'), continuous_slopeMap p' q'⟩) :
    FundamentalGroup.RepresentsLoop (g * g')
        ⟨fun z : Circle => (z ^ (p + p'), z ^ (q + q')), continuous_slopeMap _ _⟩ ∧
      FundamentalGroup.RepresentsLoop (g * g'⁻¹)
        ⟨fun z : Circle => (z ^ (p - p'), z ^ (q - q')), continuous_slopeMap _ _⟩ := by
  rw [representsLoop_slopeMap_iff] at hg hg'
  let w₁ : FundamentalGroup (Circle × Circle) x₀ →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv x₀.1).toMonoidHom.comp
      (FundamentalGroup.map ContinuousMap.fst x₀)
  let w₂ : FundamentalGroup (Circle × Circle) x₀ →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv x₀.2).toMonoidHom.comp
      (FundamentalGroup.map ContinuousMap.snd x₀)
  have h1 : w₁ g = Multiplicative.ofAdd p := hg.1
  have h2 : w₂ g = Multiplicative.ofAdd q := hg.2
  have h1' : w₁ g' = Multiplicative.ofAdd p' := hg'.1
  have h2' : w₂ g' = Multiplicative.ofAdd q' := hg'.2
  rw [representsLoop_slopeMap_iff, representsLoop_slopeMap_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show w₁ (g * g') = _
    rw [map_mul, h1, h1', ofAdd_add]
  · show w₂ (g * g') = _
    rw [map_mul, h2, h2', ofAdd_add]
  · show w₁ (g * g'⁻¹) = _
    rw [map_mul, map_inv, h1, h1', ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]
  · show w₂ (g * g'⁻¹) = _
    rw [map_mul, map_inv, h2, h2', ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]

end Torus
