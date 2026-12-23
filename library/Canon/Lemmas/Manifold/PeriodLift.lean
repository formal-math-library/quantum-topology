/-
Circle-valued maps of class zero are exponentials of real functions.
-/
import Canon.Lemmas.Manifold.PeriodSum

/-!
# Maps to the circle of class zero

A map `F` from a path connected, locally path connected space to the unit circle whose class in
`H¹(X; ℤ) = Hom(H₁(X), ℤ)` is zero is `exp (2 π i g)` for a continuous real function `g`: the
loops of the space lift to loops of the line, so the map lifts through the covering of the
circle by the line.  Hence two maps of the same class differ by such a factor.

## Main results

* `AlgebraicTopology.isWindingHom_div`: the class of a quotient is the difference of the classes.
* `AlgebraicTopology.exists_real_lift_of_isWindingHom_zero`: a map of class zero is
  `exp (2 π i g)`.
* `AlgebraicTopology.exists_real_lift_of_isWindingHom_eq`: two maps of the same class differ by
  a factor `exp (2 π i g)`.
-/

universe u

open CategoryTheory

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {F₁ F₂ : X → ℂ}
  {α₁ α₂ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ}

/-- The class of the quotient of two maps to the unit circle is the difference of their
classes. -/
theorem isWindingHom_div (h₁ : IsWindingHom F₁ α₁) (h₂ : IsWindingHom F₂ α₂) :
    IsWindingHom (fun x => F₁ x / F₂ x) (α₁ - α₂) := by
  have hne : ∀ x, F₂ x ≠ 0 := by
    intro x h0
    have h4 := h₂.2.1 x
    rw [h0, norm_zero] at h4
    exact zero_ne_one h4
  refine ⟨h₁.1.div h₂.1 hne, fun x => ?_, fun σ θ hσ hθ => ?_⟩
  · rw [norm_div, h₁.2.1, h₂.2.1, div_one]
  · obtain ⟨θ₂, hθ₂⟩ := exists_angle_stdSimplex
      ⟨fun s => F₂ (σ s), h₂.1.comp σ.continuous⟩ (fun s => h₂.2.1 (σ s))
    have hθ₂' : ∀ s, F₂ (σ s) = Complex.exp (2 * Real.pi * θ₂ s * Complex.I) := hθ₂
    have hθ' : ∀ s, F₁ (σ s) / F₂ (σ s) = Complex.exp (2 * Real.pi * θ s * Complex.I) := hθ
    have hθ₁ : ∀ s, F₁ (σ s) = Complex.exp (2 * Real.pi * (θ + θ₂) s * Complex.I) := by
      intro s
      have h5 : F₁ (σ s) = F₁ (σ s) / F₂ (σ s) * F₂ (σ s) := (div_mul_cancel₀ _ (hne _)).symm
      rw [h5, hθ' s, hθ₂' s, ← Complex.exp_add]
      congr 1
      simp only [ContinuousMap.add_apply, Complex.ofReal_add]
      ring
    have e1 := h₁.2.2 σ (θ + θ₂) hσ hθ₁
    have e2 := h₂.2.2 σ θ₂ hσ hθ₂'
    have h4 : (α₁ - α₂) (cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ)) =
        α₁ (cycleClass ℤ (singularChainComplexB ℤ X) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ)) -
        α₂ (cycleClass ℤ (singularChainComplexB ℤ X) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ)) := rfl
    rw [h4, Int.cast_sub, e1, e2]
    simp only [ContinuousMap.add_apply]
    ring

/-- A map to the unit circle of class zero, on a path connected and locally path connected
space, is `exp (2 π i g)` for a continuous real function `g`. -/
theorem exists_real_lift_of_isWindingHom_zero [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {F : X → ℂ}
    (h : IsWindingHom F (0 : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ)) :
    ∃ g : C(X, ℝ), ∀ x, F x = Complex.exp (2 * Real.pi * g x * Complex.I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let f : C(X, Circle) :=
    ⟨fun x => ⟨F x, mem_sphere_zero_iff_norm.2 (h.2.1 x)⟩, h.1.subtype_mk _⟩
  obtain ⟨a₀⟩ : Nonempty X := inferInstance
  -- two lifts of paths with the same ends have the same end
  have key : ∀ γ γ' : C(unitInterval, X), ∀ Γ Γ' : C(unitInterval, ℝ), γ 0 = a₀ → γ' 0 = a₀ →
      Γ 0 = Complex.arg (f a₀) → Γ' 0 = Complex.arg (f a₀) → Circle.exp ∘ Γ = f.comp γ →
      Circle.exp ∘ Γ' = f.comp γ' → γ 1 = γ' 1 → Γ 1 = Γ' 1 := by
    intro γ γ' Γ Γ' hγ hγ' hΓ hΓ' hl hl' h1
    have hexp : Circle.exp (Γ 1 - Γ' 1) = 1 := by
      have e1 : Circle.exp (Γ 1) = f (γ 1) := congrFun hl 1
      have e2 : Circle.exp (Γ' 1) = f (γ' 1) := congrFun hl' 1
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, e1, e2, h1, mul_inv_cancel]
    let p : Path a₀ (γ 1) := ⟨γ, hγ, rfl⟩
    let p' : Path a₀ (γ 1) := ⟨γ', hγ', h1.symm⟩
    let q : Path (Complex.arg (f a₀)) (Γ 1) := ⟨Γ, hΓ, rfl⟩
    let q' : Path (Complex.arg (f a₀) + (Γ 1 - Γ' 1)) (Γ 1) :=
      ⟨⟨fun t => Γ' t + (Γ 1 - Γ' 1), Γ'.continuous.add continuous_const⟩,
        by show Γ' 0 + (Γ 1 - Γ' 1) = _; rw [hΓ'],
        by show Γ' 1 + (Γ 1 - Γ' 1) = _; ring⟩
    have hlift : ∀ t, f ((p.trans p'.symm) t) = Circle.exp ((q.trans q'.symm) t) := by
      intro t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · exact (congrFun hl _).symm
      · show f (γ' _) = Circle.exp (Γ' _ + (Γ 1 - Γ' 1))
        rw [Circle.exp_add, hexp, mul_one]
        exact (congrFun hl' _).symm
    let e := stdSimplexHomeomorphUnitInterval
    let σ : C(stdSimplex ℝ (Fin 2), X) :=
      ⟨fun s => (p.trans p'.symm) (e s), (p.trans p'.symm).continuous.comp e.continuous⟩
    let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
      ⟨fun s => (q.trans q'.symm) (e s) / (2 * Real.pi),
        ((q.trans q'.symm).continuous.comp e.continuous).div_const _⟩
    have e0 : e (stdSimplex.vertex 0) = 0 := rfl
    have e1 : e (stdSimplex.vertex 1) = 1 := rfl
    have hσ : σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) := by
      show (p.trans p'.symm) (e _) = (p.trans p'.symm) (e _)
      rw [e0, e1, Path.source, Path.target]
    have hθ : ∀ s, F (σ s) = Complex.exp (2 * Real.pi * θ s * Complex.I) := by
      intro s
      have h2 : (f ((p.trans p'.symm) (e s)) : ℂ) =
          Complex.exp (((q.trans q'.symm) (e s) : ℝ) * Complex.I) := by
        rw [hlift (e s), Circle.coe_exp]
      show (f ((p.trans p'.symm) (e s)) : ℂ) = Complex.exp
        (2 * Real.pi * (((q.trans q'.symm) (e s) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      rw [h2]
      congr 1
      push_cast
      field_simp
    have h3 := h.2.2 σ θ hσ hθ
    have h5 : θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) =
        (Γ 1 - Γ' 1) / (2 * Real.pi) := by
      show (q.trans q'.symm) (e _) / (2 * Real.pi) - (q.trans q'.symm) (e _) / (2 * Real.pi) = _
      rw [e0, e1, Path.source, Path.target]
      ring
    have h6 : (Γ 1 - Γ' 1) / (2 * Real.pi) = 0 := h5.symm.trans (h3.symm.trans Int.cast_zero)
    have h7 : Γ 1 - Γ' 1 = 0 := by
      rcases div_eq_zero_iff.1 h6 with h8 | h8
      · exact h8
      · exact absurd h8 (by positivity)
    linarith
  obtain ⟨G, ⟨-, hG⟩, -⟩ := isLocalHomeomorph_circleExp.existsUnique_continuousMap_lifts f a₀
    (Complex.arg (f a₀)) (Circle.exp_arg _) (fun γ hγ => by
      obtain ⟨Γ, hΓ, hΓ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (f.comp γ)
        (Complex.arg (f a₀)) (by rw [ContinuousMap.comp_apply, hγ, Circle.exp_arg])
      exact ⟨Γ, hΓ0, hΓ⟩) key
  refine ⟨⟨fun x => G x / (2 * Real.pi), G.continuous.div_const _⟩, fun x => ?_⟩
  have h2 : (f x : ℂ) = Complex.exp ((G x : ℝ) * Complex.I) := by
    rw [← congrFun hG x]
    exact Circle.coe_exp _
  show (f x : ℂ) = Complex.exp (2 * Real.pi * ((G x / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
  rw [h2]
  congr 1
  push_cast
  field_simp

/-- Two maps to the unit circle of the same class, on a path connected and locally path
connected space, differ by a factor `exp (2 π i g)` for a continuous real function `g`. -/
theorem exists_real_lift_of_isWindingHom_eq [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (h₁ : IsWindingHom F₁ α₁) (h₂ : IsWindingHom F₂ α₁) :
    ∃ g : C(X, ℝ), ∀ x, F₁ x = F₂ x * Complex.exp (2 * Real.pi * g x * Complex.I) := by
  have h := isWindingHom_div h₁ h₂
  rw [sub_self] at h
  obtain ⟨g, hg⟩ := exists_real_lift_of_isWindingHom_zero h
  refine ⟨g, fun x => ?_⟩
  have hne : F₂ x ≠ 0 := by
    intro h0
    have h4 := h₂.2.1 x
    rw [h0, norm_zero] at h4
    exact zero_ne_one h4
  rw [← hg x, mul_div_cancel₀ _ hne]

end AlgebraicTopology
