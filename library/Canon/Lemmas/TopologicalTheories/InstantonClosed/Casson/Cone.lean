/-
The cone of a map from a finite complex to the deformation complex of a critical connection.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The bordered operator of a map of deformation complexes

A critical connection has the complex `V₀ → V₁ → V₁ → V₀` of `d`, `P` and `δ`, the adjoint of `d`,
with `P` symmetric, and its extended Hessian is the roll-up `(γ, b) ↦ (δ b, d γ + P b)`.  A chain
map into it from a finite complex `F₀ → F₁ → F₂ → F₃` gives a bordered operator, the roll-up of
the cone.  Three elementary exactness properties make it injective, at degenerate points too.
Scaling the chain map keeps them, so where the Hessian has an inverse the Schur complement of the
bordered operator has the sign of the roll-up of the finite complex.

## Main definitions

* `FarTopology.InstantonClosed.Casson.ConeData`: the two complexes and the chain map.
* `FarTopology.InstantonClosed.Casson.ConeData.IsExact`: the three properties.

## Main results

* `FarTopology.InstantonClosed.Casson.ConeData.IsExact.injective_bordered`.
* `FarTopology.InstantonClosed.Casson.ConeData.IsExact.injective_schur`.
* `FarTopology.InstantonClosed.Casson.ConeData.IsExact.det_schur_mul_pos`: the sign.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace FarTopology.InstantonClosed.Casson

variable (V₀ V₁ F₀ F₁ F₂ F₃ : Type*)
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]

/-- A self-adjoint deformation complex, a finite complex, and a map from the second to the first
with the transposes of two of its components. -/
structure ConeData where
  /-- The infinitesimal gauge action. -/
  d : V₀ →ₗ[ℝ] V₁
  /-- Its adjoint. -/
  δ : V₁ →ₗ[ℝ] V₀
  /-- The linearised critical equation. -/
  P : V₁ →ₗ[ℝ] V₁
  /-- The first map of the finite complex. -/
  J : F₀ →ₗ[ℝ] F₁
  /-- The second map. -/
  D : F₁ →ₗ[ℝ] F₂
  /-- The last map. -/
  R : F₂ →ₗ[ℝ] F₃
  /-- The transpose of the second map. -/
  Dt : F₂ →ₗ[ℝ] F₁
  /-- The chain map in degree zero. -/
  Φ₀ : F₀ →ₗ[ℝ] V₀
  /-- In degree one. -/
  Φ₁ : F₁ →ₗ[ℝ] V₁
  /-- In degree two. -/
  Φ₂ : F₂ →ₗ[ℝ] V₁
  /-- In degree three. -/
  Φ₃ : F₃ →ₗ[ℝ] V₀
  /-- The transpose in degree one. -/
  Ψ₁ : V₁ →ₗ[ℝ] F₁
  /-- The transpose in degree three. -/
  Ψ₃ : V₀ →ₗ[ℝ] F₃
  /-- `δ` is adjoint to `d`. -/
  inner_δ : ∀ b γ, ⟪δ b, γ⟫ = ⟪b, d γ⟫
  /-- `P` is symmetric. -/
  inner_P : ∀ b b', ⟪P b, b'⟫ = ⟪b, P b'⟫
  /-- `Dt` is the transpose of `D`. -/
  inner_Dt : ∀ g f, ⟪Dt g, f⟫ = ⟪g, D f⟫
  /-- `Ψ₁` is the transpose of `Φ₁`. -/
  inner_Ψ₁ : ∀ b f, ⟪Ψ₁ b, f⟫ = ⟪b, Φ₁ f⟫
  /-- `Ψ₃` is the transpose of `Φ₃`. -/
  inner_Ψ₃ : ∀ γ f, ⟪Ψ₃ γ, f⟫ = ⟪γ, Φ₃ f⟫
  /-- Gauge invariance. -/
  P_d : ∀ γ, P (d γ) = 0
  /-- The finite complex composes to zero. -/
  D_J : ∀ f, D (J f) = 0
  /-- The chain map at the bottom. -/
  d_Φ₀ : ∀ f, d (Φ₀ f) = Φ₁ (J f)
  /-- The chain map at the top. -/
  δ_Φ₂ : ∀ f, δ (Φ₂ f) = Φ₃ (R f)

variable {V₀ V₁ F₀ F₁ F₂ F₃}

namespace ConeData

variable (c : ConeData V₀ V₁ F₀ F₁ F₂ F₃)

/-- The roll-up of the deformation complex: the extended Hessian. -/
def hessian : V₀ × V₁ →ₗ[ℝ] V₀ × V₁ :=
  LinearMap.prod (c.δ ∘ₗ LinearMap.snd ℝ V₀ V₁)
    (c.d ∘ₗ LinearMap.fst ℝ V₀ V₁ + c.P ∘ₗ LinearMap.snd ℝ V₀ V₁)

/-- The finite part in the cone. -/
def corner : F₂ × F₀ →ₗ[ℝ] F₁ × F₃ :=
  LinearMap.prod (-(c.Dt ∘ₗ LinearMap.fst ℝ F₂ F₀) - c.J ∘ₗ LinearMap.snd ℝ F₂ F₀)
    (-(c.R ∘ₗ LinearMap.fst ℝ F₂ F₀))

/-- The border from the finite part. -/
def border : F₂ × F₀ →ₗ[ℝ] V₀ × V₁ :=
  LinearMap.prod (c.Φ₀ ∘ₗ LinearMap.snd ℝ F₂ F₀) (c.Φ₂ ∘ₗ LinearMap.fst ℝ F₂ F₀)

/-- The border to the finite part. -/
def coborder : V₀ × V₁ →ₗ[ℝ] F₁ × F₃ :=
  LinearMap.prod (c.Ψ₁ ∘ₗ LinearMap.snd ℝ V₀ V₁) (c.Ψ₃ ∘ₗ LinearMap.fst ℝ V₀ V₁)

/-- The bordered operator, with the chain map scaled by `ε`. -/
def bordered (ε : ℝ) : (V₀ × V₁) × (F₂ × F₀) →ₗ[ℝ] (V₀ × V₁) × (F₁ × F₃) :=
  LinearMap.prod
    (c.hessian ∘ₗ LinearMap.fst ℝ _ _ + ε • c.border ∘ₗ LinearMap.snd ℝ _ _)
    (ε • c.coborder ∘ₗ LinearMap.fst ℝ _ _ + c.corner ∘ₗ LinearMap.snd ℝ _ _)

/-- The components of the bordered operator. -/
theorem bordered_apply (ε : ℝ) (γ : V₀) (b : V₁) (g : F₂) (f : F₀) :
    c.bordered ε ((γ, b), (g, f)) =
      ((c.δ b + ε • c.Φ₀ f, c.d γ + c.P b + ε • c.Φ₂ g),
        (ε • c.Ψ₁ b + (-c.Dt g - c.J f), ε • c.Ψ₃ γ + -c.R g)) :=
  rfl

/-- The Schur complement of the bordered operator, for a solution `G` of `L ∘ G = border`. -/
def schur (G : F₂ × F₀ →ₗ[ℝ] V₀ × V₁) (ε : ℝ) : F₂ × F₀ →ₗ[ℝ] F₁ × F₃ :=
  c.corner - ε ^ 2 • c.coborder ∘ₗ G

/-- The three exactness properties: injectivity at the bottom and at the top, and exactness of
the cone in the middle. -/
structure IsExact : Prop where
  /-- Injectivity at the bottom. -/
  bottom : ∀ f, c.Φ₀ f = 0 → c.J f = 0 → f = 0
  /-- Exactness of the cone in the middle. -/
  middle : ∀ b g, c.P b + c.Φ₂ g = 0 → c.R g = 0 →
    ∃ γ f, b = c.d γ + c.Φ₁ f ∧ g = -c.D f
  /-- Injectivity at the top. -/
  top : ∀ γ, c.d γ = 0 → c.Ψ₃ γ = 0 → γ = 0

variable {c}

/-- **The bordered operator is injective.** -/
theorem IsExact.injective_bordered (h : c.IsExact) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (c.bordered ε) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨⟨γ, b⟩, ⟨g, f⟩⟩ hx
  simp only [bordered_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hx
  obtain ⟨⟨h0, h2⟩, h1, h3⟩ := hx
  -- the two halves of the image in each degree are orthogonal
  have e0 : ⟪c.δ b, c.Φ₀ f⟫ + ⟪ε • c.Ψ₁ b - c.Dt g, -(ε⁻¹ • c.J f)⟫ = 0 := by
    rw [c.inner_δ, c.d_Φ₀, inner_neg_right, inner_smul_right, inner_sub_left, real_inner_smul_left,
      c.inner_Ψ₁, c.inner_Dt, c.D_J, inner_zero_right, sub_zero]
    field_simp
    ring
  have h1' : ε • c.Ψ₁ b - c.Dt g = c.J f := by
    rw [← sub_eq_zero, ← h1]
    abel
  have hJ : c.J f = 0 ∧ c.δ b = 0 := by
    have hδ : c.δ b = -(ε • c.Φ₀ f) := eq_neg_of_add_eq_zero_left h0
    rw [hδ, h1', inner_neg_left, real_inner_smul_left, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e0
    have hsum : ε ^ 2 * ‖c.Φ₀ f‖ ^ 2 + ‖c.J f‖ ^ 2 = 0 := by
      field_simp at e0
      linear_combination -e0
    obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 hsum
    rw [mul_eq_zero, or_iff_right (pow_ne_zero 2 hε), sq_eq_zero_iff, norm_eq_zero] at ha
    rw [sq_eq_zero_iff, norm_eq_zero] at hb
    exact ⟨hb, by rw [hδ, ha, smul_zero, neg_zero]⟩
  obtain ⟨hJ, hδ⟩ := hJ
  have hf : f = 0 := h.bottom f (by
    rw [hδ, zero_add, smul_eq_zero] at h0
    exact h0.resolve_left hε) hJ
  have hγ : c.d γ = 0 ∧ c.Ψ₃ γ = 0 := by
    have e2 : ⟪c.P b + ε • c.Φ₂ g, c.d γ⟫ - ⟪c.R g, ε • c.Ψ₃ γ⟫ = 0 := by
      rw [inner_add_left, real_inner_smul_left, c.inner_P, c.P_d, inner_zero_right, zero_add,
        ← c.inner_δ, c.δ_Φ₂, inner_smul_right, real_inner_comm (c.Ψ₃ γ) (c.R g), c.inner_Ψ₃,
        real_inner_comm γ (c.Φ₃ (c.R g)), sub_self]
    have hP : c.P b + ε • c.Φ₂ g = -c.d γ := by
      rw [eq_neg_iff_add_eq_zero, ← h2]
      abel
    have hR : c.R g = ε • c.Ψ₃ γ := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← h3]
      abel
    rw [hP, hR, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e2
    obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg ‖c.d γ‖)
      (sq_nonneg ‖ε • c.Ψ₃ γ‖)).1 (by linarith)
    rw [sq_eq_zero_iff, norm_eq_zero] at ha hb
    exact ⟨ha, (smul_eq_zero.1 hb).resolve_left hε⟩
  obtain ⟨hdγ, hΨ⟩ := hγ
  have hγ0 := h.top γ hdγ hΨ
  subst hf hγ0
  have hR : c.R g = 0 := by simpa using h3
  have hmid : c.P (ε⁻¹ • b) + c.Φ₂ g = 0 := by
    have := congrArg (ε⁻¹ • ·) h2
    simpa [smul_add, smul_smul, inv_mul_cancel₀ hε] using this
  obtain ⟨η, k, hb, hg⟩ := h.middle _ _ hmid hR
  have hb' : b = ε • (c.d η + c.Φ₁ k) := by rw [← hb, smul_smul, mul_inv_cancel₀ hε, one_smul]
  -- the pair is a boundary, orthogonal to the boundaries
  have hDt : c.Dt g = ε • c.Ψ₁ b := by
    rw [hJ, sub_eq_zero] at h1'
    exact h1'.symm
  have hg1 : ⟪g, g⟫ = -(ε * ⟪b, c.Φ₁ k⟫) := by
    nth_rw 2 [hg]
    rw [inner_neg_right, ← c.inner_Dt, hDt, real_inner_smul_left, c.inner_Ψ₁]
  have hb1 : ⟪b, b⟫ = ε * ⟪b, c.Φ₁ k⟫ := by
    nth_rw 2 [hb']
    rw [inner_smul_right, inner_add_right, ← c.inner_δ, hδ, inner_zero_left, zero_add]
  obtain ⟨hb0, hg0⟩ := (add_eq_zero_iff_of_nonneg (real_inner_self_nonneg (x := b))
    (real_inner_self_nonneg (x := g))).1 (by rw [hg1, hb1, add_neg_cancel])
  rw [inner_self_eq_zero] at hb0 hg0
  simp [hb0, hg0]

/-- **The Schur complement is injective** along the scaling. -/
theorem IsExact.injective_schur (h : c.IsExact) {G : F₂ × F₀ →ₗ[ℝ] V₀ × V₁}
    (hG : ∀ x, c.hessian (G x) = c.border x) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (c.schur G ε) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h0 : c.bordered ε (-(ε • G x), x) = 0 := by
    refine Prod.ext ?_ ?_
    · simp [bordered, map_smul, hG]
    · show (c.bordered ε (-(ε • G x), x)).2 = 0
      simpa [bordered, schur, map_smul, smul_smul, pow_two, ← sub_eq_neg_add] using hx
  exact (Prod.ext_iff.1 (h.injective_bordered hε (h0.trans (map_zero _).symm))).2

/-- **The sign of the Schur complement** is that of the roll-up of the finite complex, read
through any identification of source and target. -/
theorem IsExact.det_schur_mul_pos [FiniteDimensional ℝ F₂] [FiniteDimensional ℝ F₀]
    (h : c.IsExact) {G : F₂ × F₀ →ₗ[ℝ] V₀ × V₁} (hG : ∀ x, c.hessian (G x) = c.border x)
    (hT : Function.Injective c.corner) (θ : (F₁ × F₃) ≃ₗ[ℝ] F₂ × F₀) :
    0 < LinearMap.det (θ.toLinearMap ∘ₗ c.schur G 1) *
      LinearMap.det (θ.toLinearMap ∘ₗ c.corner) := by
  classical
  let B := Module.finBasis ℝ (F₂ × F₀)
  let φ : ℝ → ℝ := fun ε => LinearMap.det (θ.toLinearMap ∘ₗ c.schur G ε)
  have hφ : Continuous φ := by
    have e : φ = fun ε => (LinearMap.toMatrix B B (θ.toLinearMap ∘ₗ c.corner) -
        ε ^ 2 • LinearMap.toMatrix B B (θ.toLinearMap ∘ₗ c.coborder ∘ₗ G)).det := funext fun ε => by
      rw [← map_smul, ← map_sub, LinearMap.det_toMatrix, ← LinearMap.comp_smul,
        ← LinearMap.comp_sub]
      rfl
    rw [e]
    exact (continuous_const.sub ((continuous_pow 2).smul continuous_const)).matrix_det
  have hne : ∀ ε, φ ε ≠ 0 := fun ε => by
    have hi : Function.Injective (c.schur G ε) := by
      by_cases hε : ε = 0
      · simpa [hε, schur] using hT
      · exact h.injective_schur hG hε
    exact (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2
      (LinearMap.ker_eq_bot.2 (θ.injective.comp hi)))).ne_zero
  have h0 : c.schur G 0 = c.corner := by simp [schur]
  rw [← h0]
  by_contra hle
  rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc zero_le_one hφ.continuousOn ⟨h2, h1⟩
    exact hne x hx
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc' zero_le_one hφ.continuousOn ⟨h1, h2⟩
    exact hne x hx

end ConeData

end FarTopology.InstantonClosed.Casson

end
