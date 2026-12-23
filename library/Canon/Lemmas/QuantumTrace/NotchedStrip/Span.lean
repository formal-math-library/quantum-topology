/-
The stacks of arcs span the stated skein module of the strip without points of its right edge.
-/
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.NotchedStrip.Collar
import Canon.Lemmas.Skein.NotchedStrip.MidCoactionTheorem
import Canon.Lemmas.Skein.NotchedStrip.SqueezeLeft
import Canon.Lemmas.Skein.NotchedStrip.SqueezeRight

/-!
# The arcs generate the stated skein algebra of the notched strip

Let `N` be a closed set of real numbers and `Skein.NotchedStrip.surface N` the strip
`[0, 1] × ℝ` without the points `(1, y)`, `y ∈ N`, of its right edge.  A *stack of arcs* is the
stated tangle of arcs across the strip at levels that are not removed, one at each of the
heights `0, 1, …` (`Skein.NotchedStrip.flatStack`).  This file proves that the classes of the
stacks of arcs span the stated skein module of the surface, and hence that the classes of the
arcs generate its stated skein algebra.

The middle line cuts the surface into a bigon and a copy of the surface, and the coaction `Δ`
of the middle line (`Skein.NotchedStrip.IsMidCoaction`) is the state sum of this cut, with
values in the tensor product of the stated skein modules of the bigon and of the surface.  Every
stated tangle is isotopic to a collared one (`Skein.NotchedStrip.exists_isCollaredParam`).  For
a collared tangle `T`, squeezed into the left half, `Δ [T]` is a combination of tensors whose
second factor is the class of a stack of arcs
(`Skein.NotchedStrip.IsCollaredParam.midCoaction_mem_span_flatStack`); squeezed into the right
half, it is contracted by a counit `ε` of the bigon to the class of `T`
(`Skein.NotchedStrip.IsCollaredParam.counit_midCoaction`).  So `[T] = (ε ⊗ id) (Δ [T])` is a
combination of classes of stacks of arcs, and the class of a stack of arcs is the product of
the classes of its arcs (`Skein.NotchedStrip.mk_flatStack`).

## Main statements

* `Skein.NotchedStrip.IsCollaredParam.mk_mem_span_flatStack`: the class of a collared stated
  tangle is a combination of classes of stacks of arcs.
* `Skein.NotchedStrip.span_flatStack`: the classes of the stacks of arcs span the stated skein
  module of the surface.
* `Skein.NotchedStrip.adjoin_arcTangle`: the classes of the arcs generate the stated skein
  algebra of the surface.
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Skein

namespace NotchedStrip

variable {N : TopologicalSpace.Closeds ℝ} (R : Type*) [CommRing R] (r : Rˣ)

/-- The contraction, by a linear form on the stated skein module of the bigon, of a combination
of tensors whose second factor is the class of a stack of arcs is a combination of classes of
stacks of arcs. -/
theorem lid_rTensor_mem_span_flatStack (ε : StatedSkein Bigon.orientation R r →ₗ[R] R)
    {z : StatedSkein Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r}
    (hz : z ∈ Submodule.span R
      {z : StatedSkein Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r |
        ∃ (x : StatedSkein Bigon.orientation R r) (n : ℕ) (y : Fin n → ℝ) (hy : ∀ k, y k ∉ N)
          (σ : Fin n → Bool → ℤˣ),
          z = x ⊗ₜ[R] StatedSkein.mk (orientation N) R r (flatStack N y hy σ)}) :
    TensorProduct.lid R (StatedSkein (orientation N) R r)
        (LinearMap.rTensor (StatedSkein (orientation N) R r) ε z) ∈
      Submodule.span R {x : StatedSkein (orientation N) R r |
        ∃ (n : ℕ) (y : Fin n → ℝ) (hy : ∀ k, y k ∉ N) (σ : Fin n → Bool → ℤˣ),
          x = StatedSkein.mk (orientation N) R r (flatStack N y hy σ)} := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, n, y, hy, σ, rfl⟩
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, y, hy, σ, rfl⟩)
  · rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  · intro t x _ hx
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _ hx

variable {R r}

/-- **The class of a collared stated tangle is a combination of classes of stacks of arcs**,
given a coaction of the middle line and a counit of the bigon. -/
theorem IsCollaredParam.mk_mem_span_flatStack {δ : ℝ} {nL nR n m : ℕ} {Y : ℕ → ℝ}
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
    {T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)}
    {Δ : StatedSkein (orientation N) R r →ₗ[R]
      StatedSkein Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r}
    (hcol : IsCollaredParam N δ nL nR Y c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : incl N '' T₁.1.1 = bandSystemSet c a)
    (hT' : ∀ l, incl N '' T₁.1.2 l = bandEnds a σ l)
    (hΔ : IsMidCoaction N R r Δ) (ε : StatedSkein Bigon.orientation R r →ₗ[R] R)
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (Bigon.arcs R r η μ) = if η = μ then 1 else 0) :
    StatedSkein.mk (orientation N) R r T₁ ∈
      Submodule.span R {x : StatedSkein (orientation N) R r |
        ∃ (n : ℕ) (y : Fin n → ℝ) (hy : ∀ k, y k ∉ N) (σ : Fin n → Bool → ℤˣ),
          x = StatedSkein.mk (orientation N) R r (flatStack N y hy σ)} := by
  rw [← hcol.counit_midCoaction h hT hT' hΔ ε hε]
  exact lid_rTensor_mem_span_flatStack R r ε (hcol.midCoaction_mem_span_flatStack h hT hT' hΔ)

variable (N R r)

/-- **The stacks of arcs span the stated skein module of the notched strip.**  The classes of
the stacks of arcs across the strip at levels that are not removed span the stated skein module
of the strip without the points `(1, y)`, `y ∈ N`: every stated tangle is isotopic to a collared
one, whose class is computed by the coaction of the middle line and the counit of the bigon. -/
theorem span_flatStack :
    Submodule.span R {x : StatedSkein (orientation N) R r |
      ∃ (n : ℕ) (y : Fin n → ℝ) (hy : ∀ k, y k ∉ N) (σ : Fin n → Bool → ℤˣ),
        x = StatedSkein.mk (orientation N) R r (flatStack N y hy σ)} = ⊤ := by
  obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
  obtain ⟨Δ, hΔ⟩ := exists_isMidCoaction N R r
  refine eq_top_iff.2 ?_
  rw [← StatedSkein.span_range_mk (orientation N) R r]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, rfl⟩
  have hmk : ∀ T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N),
      Relation.ReflTransGen StatedTangle.IsotopicB T T' →
      StatedSkein.mk (orientation N) R r T = StatedSkein.mk (orientation N) R r T' := by
    intro T' hT'
    induction hT' with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (StatedSkein.mk_eq_of_isotopic hstep)
  obtain ⟨T₁, δ, nL, nR, Y, n, m, c, a, σ, hiso, h, hT, hT', hcol⟩ := exists_isCollaredParam T
  rw [SetLike.mem_coe, hmk T₁ hiso]
  exact hcol.mk_mem_span_flatStack h hT hT' hΔ ε hε

/-- **The arcs generate the stated skein algebra of the notched strip.**  The classes of the
arcs across the strip at levels that are not removed generate the stated skein algebra of the
strip without the points `(1, y)`, `y ∈ N`: the stacks of arcs span it, and the class of a stack
is the product of the classes of its arcs. -/
theorem adjoin_arcTangle :
    Algebra.adjoin R {x : StatedSkein (orientation N) R r |
      ∃ (y : ℝ) (hy : y ∉ N) (τ : Bool → ℤˣ),
        x = StatedSkein.mk (orientation N) R r (arcTangle N y hy τ)} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ Submodule.span R {x : StatedSkein (orientation N) R r |
      ∃ (n : ℕ) (y : Fin n → ℝ) (hy : ∀ k, y k ∉ N) (σ : Fin n → Bool → ℤˣ),
        x = StatedSkein.mk (orientation N) R r (flatStack N y hy σ)} := by
    rw [span_flatStack]
    exact Submodule.mem_top
  refine (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin R _))).2 ?_ hx
  rintro _ ⟨n, y, hy, σ, rfl⟩
  rw [mk_flatStack]
  refine Subalgebra.list_prod_mem _ fun z hz => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hz
  obtain ⟨k, rfl⟩ := hz
  exact Algebra.subset_adjoin ⟨y k, hy k, σ k, rfl⟩

end NotchedStrip

end Skein
