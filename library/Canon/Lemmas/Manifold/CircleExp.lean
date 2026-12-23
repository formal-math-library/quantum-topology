/-
Products of local diffeomorphisms, and the exponential map of the circle.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Products of local diffeomorphisms, and the exponential map of the circle

A product of two maps is a local diffeomorphism at a point where both factors are.

The map `Circle.exp : ℝ → Circle`, `t ↦ exp (i t)`, restricts to a diffeomorphism from the
interval `(t₀ - π, t₀ + π)` onto the circle without the point `- exp (i t₀)`; its inverse is a
branch of the argument.  Hence `Circle.exp` is a local diffeomorphism, and so is the covering
`(x, t) ↦ (x, exp (i t))` of a product with the circle.

## Main results

* `PartialDiffeomorph.prod`, `IsLocalDiffeomorphAt.prodMap`, `IsLocalDiffeomorph.prodMap`:
  products of partial and of local diffeomorphisms.
* `Manifold.circleExpPartialDiffeomorph n t₀`: the restriction of `Circle.exp` to
  `(t₀ - π, t₀ + π)`, as a partial diffeomorphism.
* `Manifold.isLocalDiffeomorph_circleExp`: `Circle.exp` is a local diffeomorphism.
* `Manifold.isLocalDiffeomorph_circleExp_mul`: so is `t ↦ exp (i c t)` for `c ≠ 0`.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

section Prod

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {G' : Type*} [TopologicalSpace G']
  {J' : ModelWithCorners 𝕜 F' G'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
  {n : WithTop ℕ∞}

/-- The product of two partial diffeomorphisms, as a partial diffeomorphism between the
products. -/
def PartialDiffeomorph.prod (Φ : PartialDiffeomorph I I' M M' n)
    (Ψ : PartialDiffeomorph J J' N N' n) :
    PartialDiffeomorph (I.prod J) (I'.prod J') (M × N) (M' × N') n where
  toPartialEquiv := Φ.toPartialEquiv.prod Ψ.toPartialEquiv
  open_source := Φ.open_source.prod Ψ.open_source
  open_target := Φ.open_target.prod Ψ.open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.prodMap Ψ.contMDiffOn_toFun
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.prodMap Ψ.contMDiffOn_invFun

end Prod

section ProdMapAt

-- the universes are named, so that the general lemma has one type wherever it is declared
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_11 u_12 u_13 u_14 u_15 u_16

variable {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
  {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type u_4} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type u_5} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type u_7} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞} {f : M → N}

/-- The product of two maps is a local diffeomorphism at a point where both factors are. -/
theorem IsLocalDiffeomorphAt.prodMap {E₁ : Type u_11} {H₁ : Type u_12}
    {P₁ : Type u_13} {E₂ : Type u_14} {H₂ : Type u_15} {P₂ : Type u_16}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners 𝕜 E₁ H₁} [TopologicalSpace P₁] [ChartedSpace H₁ P₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners 𝕜 E₂ H₂} [TopologicalSpace P₂] [ChartedSpace H₂ P₂]
    {x : M} {g : P₁ → P₂} {z : P₁}
    (hf : IsLocalDiffeomorphAt I J n f x) (hg : IsLocalDiffeomorphAt I₁ I₂ n g z) :
    IsLocalDiffeomorphAt (I.prod I₁) (J.prod I₂) n (Prod.map f g) (x, z) := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  obtain ⟨Ψ, hz, hΨ⟩ := hg
  exact ⟨{ toPartialEquiv := Φ.toPartialEquiv.prod Ψ.toPartialEquiv
           open_source := Φ.open_source.prod Ψ.open_source
           open_target := Φ.open_target.prod Ψ.open_target
           contMDiffOn_toFun := Φ.contMDiffOn_toFun.prodMap Ψ.contMDiffOn_toFun
           contMDiffOn_invFun := Φ.contMDiffOn_invFun.prodMap Ψ.contMDiffOn_invFun },
    ⟨hx, hz⟩, fun _ hy ↦ Prod.ext (hΦ hy.1) (hΨ hy.2)⟩

end ProdMapAt

section ProdMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ E₂ E₃ E₄ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂]
  [NormedSpace 𝕜 E₂] [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] [NormedAddCommGroup E₄]
  [NormedSpace 𝕜 E₄]
  {H₁ H₂ H₃ H₄ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  [TopologicalSpace H₄]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {I₃ : ModelWithCorners 𝕜 E₃ H₃} {I₄ : ModelWithCorners 𝕜 E₄ H₄}
  {M₁ M₂ M₃ M₄ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [TopologicalSpace M₄] [ChartedSpace H₄ M₄] {n : WithTop ℕ∞}

/-- The product of two local diffeomorphisms is a local diffeomorphism. -/
theorem IsLocalDiffeomorph.prodMap {f : M₁ → M₂} {g : M₃ → M₄}
    (hf : IsLocalDiffeomorph I₁ I₂ n f) (hg : IsLocalDiffeomorph I₃ I₄ n g) :
    IsLocalDiffeomorph (I₁.prod I₃) (I₂.prod I₄) n (Prod.map f g) := by
  rintro ⟨x, y⟩
  exact (hf x).prodMap (hg y)

end ProdMap

namespace Manifold

variable {n : WithTop ℕ∞}

/-- For `|t - t₀| < π` the quotient `exp (i t) / exp (i t₀)` is not a negative real number. -/
theorem circleExp_mul_inv_mem_slitPlane {t₀ t : ℝ} (ht : t ∈ Ioo (t₀ - π) (t₀ + π)) :
    (Circle.exp t : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane := by
  have h : (Circle.exp t : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ = (Circle.exp (t - t₀) : ℂ) := by
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.coe_mul, Circle.coe_inv]
  rw [h, Complex.mem_slitPlane_iff_arg]
  refine ⟨?_, Circle.coe_ne_zero _⟩
  rw [Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])]
  linarith [ht.2]

/-- The branch of the argument centred at `t₀` inverts `t ↦ exp (i t)` on `(t₀ - π, t₀ + π)`. -/
theorem arg_circleExp_mul_inv_add {t₀ t : ℝ} (ht : t ∈ Ioo (t₀ - π) (t₀ + π)) :
    Complex.arg ((Circle.exp t : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀ = t := by
  have h : (Circle.exp t : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ = (Circle.exp (t - t₀) : ℂ) := by
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.coe_mul, Circle.coe_inv]
  rw [h, Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])]
  ring

/-- The exponential of the branch of the argument centred at `t₀` is the identity. -/
theorem circleExp_arg_mul_inv_add (t₀ : ℝ) (z : Circle) :
    Circle.exp (Complex.arg ((z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀) = z := by
  have h : (z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ = ((z / Circle.exp t₀ : Circle) : ℂ) := by
    simp [div_eq_mul_inv]
  rw [Circle.exp_add, h, Circle.exp_arg]
  simp

/-- The branch of the argument centred at `t₀` is smooth on the circle away from the point
`- exp (i t₀)`. -/
theorem contMDiffOn_arg_mul_inv_add (t₀ : ℝ) :
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) n
      (fun z : Circle => Complex.arg ((z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀)
      {z : Circle | (z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane} := by
  intro z hz
  have h1 : ContDiffAt ℝ n
      (fun w : ℂ => Complex.arg (w * (Circle.exp t₀ : ℂ)⁻¹) + t₀) (z : ℂ) := by
    have h2 : ContDiffAt ℝ n (fun w : ℂ => w * (Circle.exp t₀ : ℂ)⁻¹) (z : ℂ) :=
      contDiffAt_id.mul contDiffAt_const
    exact ((contDiffAt_arg hz).comp (z : ℂ) h2).add contDiffAt_const
  exact (h1.contMDiffAt.comp z (contMDiff_circle_coe z)).contMDiffWithinAt

/-- The restriction of `t ↦ exp (i t)` to the interval `(t₀ - π, t₀ + π)`, as a partial
diffeomorphism onto the circle without the point `- exp (i t₀)`; the inverse is the branch
`z ↦ arg (z / exp (i t₀)) + t₀` of the argument. -/
def circleExpPartialDiffeomorph (n : WithTop ℕ∞) (t₀ : ℝ) :
    PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle n where
  toFun := Circle.exp
  invFun z := Complex.arg ((z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀
  source := Ioo (t₀ - π) (t₀ + π)
  target := {z : Circle | (z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane}
  map_source' _ ht := circleExp_mul_inv_mem_slitPlane ht
  map_target' z hz := by
    have h := Complex.mem_slitPlane_iff_arg.1 hz
    constructor
    · linarith [Complex.neg_pi_lt_arg ((z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹)]
    · have := lt_of_le_of_ne (Complex.arg_le_pi ((z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹)) h.1
      linarith
  left_inv' _ ht := arg_circleExp_mul_inv_add ht
  right_inv' z _ := circleExp_arg_mul_inv_add t₀ z
  open_source := isOpen_Ioo
  open_target := Complex.isOpen_slitPlane.preimage (by fun_prop)
  contMDiffOn_toFun := contMDiff_circleExp.contMDiffOn
  contMDiffOn_invFun := contMDiffOn_arg_mul_inv_add t₀

/-- The map `t ↦ exp (i t)` from the real line to the circle is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleExp : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) n Circle.exp :=
  fun t => ⟨circleExpPartialDiffeomorph n t, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩,
    fun _ _ => rfl⟩

/-- For `c ≠ 0` the map `t ↦ exp (i c t)` from the real line to the circle is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_circleExp_mul {c : ℝ} (hc : c ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) n fun t : ℝ => Circle.exp (c * t) := by
  let Φ : ℝ ≃ₘ^n⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toEquiv := Equiv.mulLeft₀ c hc
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n fun t : ℝ => c * t
        exact (contDiff_const.mul contDiff_id).contMDiff
      contMDiff_invFun := by
        change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n fun t : ℝ => c⁻¹ * t
        exact (contDiff_const.mul contDiff_id).contMDiff }
  intro t
  exact IsLocalDiffeomorphAt.comp (𝓡 1) Circle (Φ.isLocalDiffeomorph t)
    (isLocalDiffeomorph_circleExp (Φ t))

end Manifold
