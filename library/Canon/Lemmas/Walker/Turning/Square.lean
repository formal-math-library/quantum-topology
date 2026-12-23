/-
The relative Chern number of a square, computed in the frame over all characters.
-/
import Canon.Lemmas.Walker.Turning.Argument
import Canon.Lemmas.Walker.Turning.Path
import Canon.Lemmas.Walker.Turning.Shift

/-!
# The Chern number of a square

The normal spaces have one explicit unitary frame over the space of all logarithms of characters.
In it the Lagrangian subspaces of the two handlebodies are unitary matrices, and the arguments of
their determinants along the four sides of a square of characters give its relative Chern number,
up to the angles between the two subspaces at the corners.

## Main result

* `ComparisonTheorems.Walker.IsChernNumber.eq_add`
-/

open Set Matrix unitInterval
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F}

/-- **The relative Chern number of a square** is the number of turns of the Lagrangian subspaces
round the boundary, corrected at the four corners by the angles between the two subspaces. -/
theorem IsChernNumber.eq_add {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {v₁ v₂ : Additive F →+ ℝ} {N : ℤ}
    (h : IsChernNumber a b Q₁ Q₂ v₁ v₂ N) {θ₀ θ₁ η₀ η₁ : I → ℝ}
    (hθ₀ : IsArgument a b (fun s : I => (s : ℝ) • v₁)
      (fun s => normalVectors (Q₁ s) (character ((s : ℝ) • v₁))) θ₀)
    (hθ₁ : IsArgument a b (fun s : I => (s : ℝ) • v₁ - v₂)
      (fun s => normalVectors (Q₁ (1 - s)) (character ((s : ℝ) • v₁ - v₂))) θ₁)
    (hη₀ : IsArgument a b (fun t : I => -((t : ℝ) • v₂))
      (fun t => normalVectors Q₂ (character (-((t : ℝ) • v₂)))) η₀)
    (hη₁ : IsArgument a b (fun t : I => v₁ - (t : ℝ) • v₂)
      (fun t => normalVectors Q₂ (character (v₁ - (t : ℝ) • v₂))) η₁) :
    N = θ₀ 1 - θ₀ 0 - (θ₁ 1 - θ₁ 0) + (η₁ 1 - η₁ 0) - (η₀ 1 - η₀ 0)
      - (meetingAngle a b v₁ (normalVectors (Q₁ 1) (character v₁))
            (normalVectors Q₂ (character v₁))
          - meetingAngle a b 0 (normalVectors (Q₁ 0) (character 0))
            (normalVectors Q₂ (character 0))
          + meetingAngle a b (-v₂) (normalVectors (Q₁ 1) (character (-v₂)))
            (normalVectors Q₂ (character (-v₂)))
          - meetingAngle a b (v₁ - v₂) (normalVectors (Q₁ 0) (character (v₁ - v₂)))
            (normalVectors Q₂ (character (v₁ - v₂)))) := by
  obtain ⟨e, U₀, U₁, θ, he, hL₂, hL₁, hU, hdet, hN⟩ := h
  -- the blocks of the frame
  let w : I × I → Additive F →+ ℝ := fun p => (p.1 : ℝ) • v₁ - (p.2 : ℝ) • v₂
  let A := fun p => coordinateMatrix a b (w p) 1 (e p ∘ Sum.inl)
  let B := fun p => coordinateMatrix a b (w p) 1 (e p ∘ Sum.inr)
  let C := fun p => coordinateMatrix a b (w p) (-1) (e p ∘ Sum.inl)
  let D := fun p => coordinateMatrix a b (w p) (-1) (e p ∘ Sum.inr)
  have hP (p) : IsPseudounitary (A p) (B p) (C p) (D p) := (he p.1 p.2).isPseudounitary
  have hw (γ : F) : Continuous fun p => w p (.ofMul γ) := by
    simp only [w, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul]
    fun_prop
  have hel : Continuous fun p => e p ∘ Sum.inl := by
    refine continuous_pi fun k => ?_
    exact (continuous_apply (Sum.inl k)).comp e.continuous
  have her : Continuous fun p => e p ∘ Sum.inr := by
    refine continuous_pi fun k => ?_
    exact (continuous_apply (Sum.inr k)).comp e.continuous
  have hA : Continuous A :=
    continuous_coordinateMatrix (fun i => hw _) (fun i => hw _) hel (.inl rfl)
  have hB : Continuous B :=
    continuous_coordinateMatrix (fun i => hw _) (fun i => hw _) her (.inl rfl)
  have hC : Continuous C :=
    continuous_coordinateMatrix (fun i => hw _) (fun i => hw _) hel (.inr rfl)
  have hD : Continuous D :=
    continuous_coordinateMatrix (fun i => hw _) (fun i => hw _) her (.inr rfl)
  -- the graph of `1`
  have hAB (p) : IsUnit (A p + B p) := by
    have h1 := (hP p).swap.det_add_ne_zero (M := 1) (by simp)
    rw [mul_one] at h1
    exact (Matrix.isUnit_iff_isUnit_det _).2 h1.isUnit
  let W := fun p => (C p + D p) * (A p + B p)⁻¹
  have hW (p) : W p * (A p + B p) = C p + D p := by
    rw [mul_assoc, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hAB p)), mul_one]
  have hWc : Continuous W := (hC.add hD).mul (continuous_matrix_inv (hA.add hB) hAB)
  have hWU (p) : W p ∈ unitaryGroup (Fin g) ℂ :=
    (hP p).mem_unitaryGroup (one_mem _) (by rw [mul_one, mul_one, hW])
  -- its argument over the square
  have hw₀ (t : I) : w (0, t) = -((t : ℝ) • v₂) := by simp [w]
  have hw₁ (t : I) : w (1, t) = v₁ - (t : ℝ) • v₂ := by simp [w]
  have hw₂ (s : I) : w (s, 0) = (s : ℝ) • v₁ := by simp [w]
  have hw₃ (s : I) : w (s, 1) = (s : ℝ) • v₁ - v₂ := by simp [w]
  have h₀ (t : I) : HasMatrix a b (-((t : ℝ) • v₂)) (W (0, t))
      (normalVectors Q₂ (character (-((t : ℝ) • v₂)))) := by
    rw [← hw₀]
    exact (hL₂ t).1.hasMatrix (he 0 t) (by
      rw [OneMemClass.coe_one, mul_one, mul_one]; exact hW (0, t))
  have h₁ (t : I) : HasMatrix a b (v₁ - (t : ℝ) • v₂) (W (1, t))
      (normalVectors Q₂ (character (v₁ - (t : ℝ) • v₂))) := by
    rw [← hw₁]
    exact (hL₂ t).2.hasMatrix (he 1 t) (by
      rw [OneMemClass.coe_one, mul_one, mul_one]; exact hW (1, t))
  have hWD : Continuous fun p => unitaryDet ⟨W p, hWU p⟩ :=
    continuous_unitaryDet.comp (Continuous.subtype_mk hWc _)
  have hl (t : I) : unitaryDet ⟨W (0, t), hWU (0, t)⟩ = Circle.exp (2 * π * η₀ t) := by
    refine Subtype.ext ((hη₀.det_eq (h₀ t)).trans ?_)
    rw [Circle.coe_exp]
    push_cast
    ring_nf
  obtain ⟨ω, hω, hω₀⟩ : ∃ ω : C(I × I, ℝ),
      (∀ p, unitaryDet ⟨W p, hWU p⟩ = Circle.exp (ω p)) ∧ ∀ t, ω (0, t) = 2 * π * η₀ t := by
    have hη := hη₀.1
    refine ⟨Circle.isCoveringMap_exp.liftHomotopy ⟨_, hWD⟩ ⟨fun t => 2 * π * η₀ t, by fun_prop⟩ hl,
      fun p => ?_, fun t => Circle.isCoveringMap_exp.liftHomotopy_zero _ _ hl t⟩
    exact (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts ⟨_, hWD⟩
      ⟨fun t => 2 * π * η₀ t, by fun_prop⟩ hl) p).symm
  have hω₁ : ω (1, 1) - ω (1, 0) = 2 * π * (η₁ 1 - η₁ 0) := by
    have hη := hη₁.1
    have h2 := sub_eq_sub_of_exp (f := fun t => ω (1, t)) (g := fun t => 2 * π * η₁ t)
      (by fun_prop) (by fun_prop) 1 (fun t => by
        rw [mul_one, ← hω]
        refine Subtype.ext ((hη₁.det_eq (h₁ t)).trans ?_)
        rw [Circle.coe_exp]
        push_cast
        ring_nf) 0 1
    linarith
  -- one side of the square
  have side (p : C(I, I × I)) (U : C(I, unitaryGroup (Fin g) ℂ)) (L : I → Set (F → ℂ))
      (L₀ L₁ : Set (F → ℂ)) (τ : C(I, ℝ)) {ϑ : I → ℝ}
      (hL : ∀ s, IsGraph (e (p s)) (U s) (L s)) (hϑ : IsArgument a b (fun s => w (p s)) L ϑ)
      (hτ : ∀ s, (U s).1.det = Complex.exp (2 * π * τ s * Complex.I)) (hU₀ : U 0 ^ 2 = 1)
      (hU₁ : U 1 ^ 2 = 1) (hL₀ : HasMatrix a b (w (p 0)) (W (p 0)) L₀)
      (hL₁ : HasMatrix a b (w (p 1)) (W (p 1)) L₁) :
      ϑ 1 - ϑ 0 - (ω (p 1) - ω (p 0)) / (2 * π) - (τ 1 - τ 0) =
        meetingAngle a b (w (p 1)) (L 1) L₁ - meetingAngle a b (w (p 0)) (L 0) L₀ := by
    let V := fun s => (C (p s) + D (p s) * (U s).1) * (A (p s) + B (p s) * (U s).1)⁻¹
    have hV (s) : V s * (A (p s) + B (p s) * (U s).1) = C (p s) + D (p s) * (U s).1 := by
      have h2 := (hP (p s)).swap.det_add_ne_zero fun v =>
        (normSqVec_mulVec_of_mem (Unitary.star_mem (U s).2) v).le
      rw [mul_assoc, nonsing_inv_mul _ h2.isUnit, mul_one]
    have hV' (s) : HasMatrix a b (w (p s)) (V s) (L s) :=
      (hL s).hasMatrix (he (p s).1 (p s).2) (hV s)
    have corner (s : I) (L' : Set (F → ℂ)) (hs : U s ^ 2 = 1)
        (hL' : HasMatrix a b (w (p s)) (W (p s)) L') :
        (phase (1 + (D (p s))⁻¹ * (C (p s) * (U s).1ᴴ)) - phase (1 + (D (p s))⁻¹ * C (p s))) / π =
          meetingAngle a b (w (p s)) (L s) L' := by
      have h2 : (U s).1 * (U s).1 = 1 := by rw [← pow_two]; exact congrArg Subtype.val hs
      have h3 : (U s).1ᴴ = (U s).1 := by
        have h4 : (U s)⁻¹ = U s := inv_eq_of_mul_eq_one_left (by rw [← pow_two, hs])
        exact congrArg Subtype.val h4
      rw [(hV' s).meetingAngle_eq hL', h3,
        (hP (p s)).phase_sub_phase h2 h3 (hWU (p s)) (hV s) (hW (p s))]
    have h2 := argument_sub_eq (fun s => hP (p s)) (hC.comp p.continuous) (hD.comp p.continuous)
      (U := fun s => (U s).1) (by fun_prop) (fun s => (U s).2) hV (fun s => hW (p s)) hϑ.1
      (η := fun s => ω (p s) / (2 * π)) (by fun_prop) τ.continuous (fun s => hϑ.det_eq (hV' s))
      (fun s => by
        refine (congrArg Subtype.val (hω (p s))).trans ?_
        rw [Circle.coe_exp]
        congr 2
        have := Real.pi_ne_zero
        push_cast
        field_simp) hτ 0 1
    have h3 := corner 0 L₀ hU₀ hL₀
    have h4 := corner 1 L₁ hU₁ hL₁
    rw [h3, h4] at h2
    rw [sub_div]
    linarith
  -- the two sides with the moving subspaces
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ : C(I, ℝ), ∀ s, (U₁ s).1.det =
      Complex.exp (2 * π * τ s * Complex.I) := by
    let f : C(I, Circle) := ⟨fun s => unitaryDet (U₁ s), continuous_unitaryDet.comp U₁.continuous⟩
    obtain ⟨x, hx⟩ := Circle.exp_surjective (f 0)
    obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts f x hx.symm
    refine ⟨⟨fun s => Γ s / (2 * π), by fun_prop⟩, fun s => ?_⟩
    have h2 : Circle.exp (Γ s) = unitaryDet (U₁ s) := congrFun hΓ s
    refine (congrArg Subtype.val h2).symm.trans ?_
    rw [Circle.coe_exp]
    congr 2
    have := Real.pi_ne_zero
    simp only [ContinuousMap.coe_mk]
    push_cast
    field_simp
  have h2 := side ⟨fun s => (s, 0), by fun_prop⟩ U₀
    (fun s => normalVectors (Q₁ s) (character ((s : ℝ) • v₁))) _ _ (τ₁ + θ) (ϑ := θ₀)
    (fun s => by simpa using (hL₁ s).1) (by simpa only [ContinuousMap.coe_mk, hw₂] using hθ₀)
    (fun s => by
      rw [hdet, hτ₁, Circle.coe_exp, ← Complex.exp_add, ContinuousMap.add_apply]
      push_cast
      ring_nf) hU.1 hU.2.1 (by simpa only [ContinuousMap.coe_mk, hw₀] using h₀ 0)
    (by simpa only [ContinuousMap.coe_mk, hw₁] using h₁ 0)
  have h3 := side ⟨fun s => (s, 1), by fun_prop⟩ U₁
    (fun s => normalVectors (Q₁ (1 - s)) (character ((s : ℝ) • v₁ - v₂))) _ _ τ₁ (ϑ := θ₁)
    (fun s => by simpa using (hL₁ s).2) (by simpa only [ContinuousMap.coe_mk, hw₃] using hθ₁)
    hτ₁ hU.2.2.1 hU.2.2.2 (by simpa only [ContinuousMap.coe_mk, hw₀] using h₀ 1)
    (by simpa only [ContinuousMap.coe_mk, hw₁] using h₁ 1)
  have e1 : w (1, 0) = v₁ := by simp [w]
  have e2 : w (0, 0) = 0 := by simp [w]
  have e3 : w (1, 1) = v₁ - v₂ := by simp [w]
  have e4 : w (0, 1) = -v₂ := by simp [w]
  simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, e1, e2, e3, e4, Icc.coe_one,
    Icc.coe_zero, one_smul, zero_smul, sub_zero, sub_self, zero_sub, neg_zero, hω₀] at h2 h3
  have h4 : (ω (1, 1) - ω (1, 0)) / (2 * π) = η₁ 1 - η₁ 0 := by
    rw [hω₁, mul_div_cancel_left₀ _ (by positivity)]
  have h5 : (2 * π * η₀ 1 - 2 * π * η₀ 0) / (2 * π) = η₀ 1 - η₀ 0 := by
    rw [← mul_sub, mul_div_cancel_left₀ _ (by positivity)]
  rw [sub_div] at h2 h3 h4 h5
  rw [hN]
  linarith

end ComparisonTheorems.Walker
