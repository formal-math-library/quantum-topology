/-
The stacks of arcs span the stated skein module of the bigon without a point of its right edge.
-/
import Canon.Lemmas.Skein.BigonTriangleCollar
import Canon.Lemmas.Skein.BigonTriangleParamLift
import Canon.Lemmas.Skein.BigonTriangleSqueezeLeft
import Canon.Lemmas.Skein.BigonTriangleSqueezeRight

/-!
# The stacks of arcs span the stated skein module of the model triangle

The model triangle `Skein.BigonTriangle.surface` is the strip `[0, 1] × ℝ` without the point
`(1, 1/2)` of its right edge.  A *stack* is the stated tangle of lower arcs, from the left edge
to the lower right edge, below upper arcs, from the left edge to the upper right edge
(`Skein.BigonTriangle.stackTangle`).  This file proves that the classes of the stacks span the
stated skein module of the model triangle, given a counit of the bigon and a coaction of the
middle line of the triangle.

The middle line cuts the triangle into a bigon and a triangle, and the coaction `Δ` of the middle
line (`Skein.BigonTriangle.IsMidCoaction`) is the state sum of this cut, with values in the
tensor product of the stated skein modules of the bigon and of the triangle.  Every stated tangle
is isotopic to a collared one (`Skein.BigonTriangle.exists_isCollaredParam`).  For a collared
tangle `T`, squeezed into the left half, `Δ [T]` is a combination of tensors whose second factor
is the class of a stack (`Skein.BigonTriangle.IsCollaredParam.midCoaction_mem_span_stack`);
squeezed into the right half, it is contracted by a counit `ε` of the bigon to the class of `T`
(`Skein.BigonTriangle.IsCollaredParam.counit_midCoaction`).  So `[T] = (ε ⊗ id) (Δ [T])` is a
combination of classes of stacks.

## Main statements

* `Skein.BigonTriangle.IsCollaredParam.mk_mem_span_stack`: the class of a collared stated tangle
  is a combination of classes of stacks.
* `Skein.BigonTriangle.span_stack_of_isMidCoaction`: the classes of the stacks span the stated
  skein module of the model triangle.
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The contraction, by a linear form on the stated skein module of the bigon, of a combination
of tensors whose second factor is the class of a stack is a combination of classes of stacks. -/
theorem lid_rTensor_mem_span_stack (ε : StatedSkein Bigon.orientation R r →ₗ[R] R)
    {z : StatedSkein Bigon.orientation R r ⊗[R] StatedSkein orientation R r}
    (hz : z ∈ Submodule.span R
      {z : StatedSkein Bigon.orientation R r ⊗[R] StatedSkein orientation R r |
        ∃ (x : StatedSkein Bigon.orientation R r) (n m : ℕ) (ηD μD : Fin n → ℤˣ)
          (ηU μU : Fin m → ℤˣ),
          z = x ⊗ₜ[R] StatedSkein.mk orientation R r (stackTangle ηD μD ηU μU)}) :
    TensorProduct.lid R (StatedSkein orientation R r)
        (LinearMap.rTensor (StatedSkein orientation R r) ε z) ∈
      Submodule.span R {x : StatedSkein orientation R r |
        ∃ (n m : ℕ) (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ),
          x = StatedSkein.mk orientation R r (stackTangle ηD μD ηU μU)} := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, n, m, ηD, μD, ηU, μU, rfl⟩
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, m, ηD, μD, ηU, μU, rfl⟩)
  · rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  · intro t x _ hx
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _ hx

variable {R r}

/-- **The class of a collared stated tangle is a combination of classes of stacks**, given a
coaction of the middle line and a counit of the bigon. -/
theorem IsCollaredParam.mk_mem_span_stack {δ : ℝ} {nL nD nU n m : ℕ}
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
    {T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface}
    {Δ : StatedSkein orientation R r →ₗ[R]
      StatedSkein Bigon.orientation R r ⊗[R] StatedSkein orientation R r}
    (hcol : IsCollaredParam δ nL nD nU c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : incl '' T₁.1.1 = bandSystemSet c a) (hT' : ∀ l, incl '' T₁.1.2 l = bandEnds a σ l)
    (hΔ : IsMidCoaction R r Δ) (ε : StatedSkein Bigon.orientation R r →ₗ[R] R)
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (Bigon.arcs R r η μ) = if η = μ then 1 else 0) :
    StatedSkein.mk orientation R r T₁ ∈ Submodule.span R {x : StatedSkein orientation R r |
      ∃ (n m : ℕ) (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ),
        x = StatedSkein.mk orientation R r (stackTangle ηD μD ηU μU)} := by
  rw [← hcol.counit_midCoaction h hT hT' hΔ ε hε]
  exact lid_rTensor_mem_span_stack R r ε (hcol.midCoaction_mem_span_stack h hT hT' hΔ)

/-- **The stacks span the stated skein module of the model triangle.**  Given a coaction of the
middle line of the model triangle and a counit of the bigon, the classes of the stacks of upper
arcs above lower arcs span the stated skein module of the model triangle: every stated tangle is
isotopic to a collared one. -/
theorem span_stack_of_isMidCoaction
    {Δ : StatedSkein orientation R r →ₗ[R]
      StatedSkein Bigon.orientation R r ⊗[R] StatedSkein orientation R r}
    (hΔ : IsMidCoaction R r Δ) (ε : StatedSkein Bigon.orientation R r →ₗ[R] R)
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (Bigon.arcs R r η μ) = if η = μ then 1 else 0) :
    Submodule.span R {x : StatedSkein orientation R r |
      ∃ (n m : ℕ) (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ),
        x = StatedSkein.mk orientation R r (stackTangle ηD μD ηU μU)} = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← StatedSkein.span_range_mk orientation R r]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, rfl⟩
  have hmk : ∀ T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface,
      Relation.ReflTransGen StatedTangle.IsotopicB T T' →
      StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r T' := by
    intro T' hT'
    induction hT' with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (StatedSkein.mk_eq_of_isotopic hstep)
  obtain ⟨T₁, δ, nL, nD, nU, n, m, c, a, σ, hiso, h, hT, hT', hcol⟩ := exists_isCollaredParam T
  rw [SetLike.mem_coe, hmk T₁ hiso]
  exact hcol.mk_mem_span_stack h hT hT' hΔ ε hε

end BigonTriangle

end Skein
