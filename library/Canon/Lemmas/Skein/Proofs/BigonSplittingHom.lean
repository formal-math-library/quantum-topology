/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonComultiplication
import Canon.Skein.Splitting.Witnesses.StripHalves

/-!
# The coproduct of the bigon is the splitting homomorphism of its middle line

The cut of the bigon along its middle line gives two bigons, glued along the right edge of the
first and the left edge of the second.  The splitting homomorphism of this cut
(`Skein.IsSplittingHom`) goes to the stated skein algebra of the disjoint union of the two
bigons, and this is the tensor square of the stated skein algebra of the bigon, a pair of stated
tangles corresponding to their disjoint union.  Read in the tensor square, the splitting
homomorphism is the coproduct.

## Main results

* `Skein.Bigon.exists_linearEquiv_isCoproduct_iff`: a homomorphism of algebras to the tensor
  square is the coproduct exactly when it is the splitting homomorphism, read in the tensor
  square.
-/

open scoped Manifold ContDiff TensorProduct
open Set

namespace Skein.Bigon

/-- **The coproduct of the bigon is the splitting homomorphism of its middle line.**  The tensor
square of the stated skein algebra of the bigon is the stated skein module of the disjoint union
of two bigons: there is a linear equivalence `e` which sends the tensor product of the classes of
two stated tangles to the class of their disjoint union.  A homomorphism of algebras `Δ` to the
tensor square is the coproduct exactly when `e ∘ Δ` is the splitting homomorphism of the cut of
the bigon along its middle line, into two bigons glued along the right edge of the first and the
left edge of the second. -/
theorem exists_linearEquiv_isCoproduct_iff (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ e : (⨂[R] _ : Fin 2, StatedSkein orientation R r) ≃ₗ[R]
        StatedSkein (orientation.sum orientation) R r,
      (∀ (T₀ : Fin 2 → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
        (T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))),
        T₁.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.1 →
        (∀ l, T₁.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.2 l) →
        e (PiTensorProduct.tprod R fun f => StatedSkein.mk orientation R r (T₀ f)) =
          StatedSkein.mk (orientation.sum orientation) R r T₁) ∧
      ∀ Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
        IsCoproduct R r Δ ↔
          ∃ θ : StatedSkein orientation R r →ₐ[R] StatedSkein (orientation.sum orientation) R r,
            IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
              (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0})
              (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) θ ∧ ∀ x, θ x = e (Δ x) := by
  obtain ⟨ed, hed, -⟩ := StatedSkein.existsUnique_linearEquiv_sum orientation orientation R r
  let p : StatedSkein orientation R r ⊗[R] StatedSkein orientation R r ≃ₗ[R]
      ⨂[R] _ : Fin 2, StatedSkein orientation R r :=
    LinearEquiv.ofBijective (IsComultiplication.pair R (StatedSkein orientation R r)).toLinearMap
      IsComultiplication.pair_bijective
  let e : (⨂[R] _ : Fin 2, StatedSkein orientation R r) ≃ₗ[R]
      StatedSkein (orientation.sum orientation) R r := p.symm.trans ed
  have he : ∀ (T₀ : Fin 2 → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))),
      T₁.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.1 →
      (∀ l, T₁.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.2 l) →
      e (PiTensorProduct.tprod R fun f => StatedSkein.mk orientation R r (T₀ f)) =
        StatedSkein.mk (orientation.sum orientation) R r T₁ := by
    intro T₀ T₁ h1 h2
    rw [← hed (T₀ 0) (T₀ 1) T₁ h1 h2]
    refine congrArg ed (p.symm_apply_eq.2 ?_)
    refine Eq.trans ?_ (IsComultiplication.pair_tmul _ _).symm
    congr 1
    funext f
    revert f
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  refine ⟨e, he, fun Δ => ?_⟩
  have hpr : Sum.elim stripLeft stripRight =
      Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) := by
    rw [half_zero_eq_stripLeft, half_one_eq_stripRight]
  have hc : Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) ''
      (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1}) = midLine := by
    rw [← hpr, image_image]
    exact stripLeft_image_line_one
  -- the sum over the lifts to the disjoint union is the sum over the lifts to the two halves
  have hsum : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) T,
          StatedSkein.mk (orientation.sum orientation) R r T₁ =
        e (∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts IsCoproduct.half T,
          PiTensorProduct.tprod R fun f => StatedSkein.mk orientation R r (T₀ f)) := by
    intro T
    have hg : Function.Injective e.toLinearMap.toAddMonoidHom := e.injective
    rw [IsTriangularDecomposition.finsum_lifts_sumElim orientation IsCoproduct.half T _
      (fun T₀ => e (PiTensorProduct.tprod R fun f => StatedSkein.mk orientation R r (T₀ f)))
      fun T₀ T₁ h1 h2 => (he T₀ T₁ h1 h2).symm]
    refine Eq.symm ((AddMonoidHom.map_finsum_of_injective _ hg _).trans
      (finsum_congr fun T₀ => ?_))
    exact AddMonoidHom.map_finsum_of_injective _ hg _
  constructor
  · intro hΔ
    obtain ⟨θ, hθ, -⟩ := StripHalves.existsUnique_isSplittingHom R r
    rw [hpr] at hθ
    refine ⟨θ, hθ, fun x => ?_⟩
    induction x using StatedSkein.induction_on with
    | hmk T =>
      obtain ⟨T', hT', h⟩ := KRel.exists_isWallTransverse_class (by simp) orientation
        isWallCurve_midLine (Quot.mk _ T)
      have hmk : StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r T' := by
        rw [StatedSkein.mk, StatedSkein.mk, h]
      have hv := (isWallTransverse_midLine_iff T').1 hT'
      rw [hmk, hΔ.apply_mk hv, hθ.2 T' (hc ▸ hv), hsum]
    | hzero => rw [map_zero, map_zero, map_zero]
    | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | hsmul c x hx => rw [map_smul, map_smul, map_smul, hx]
  · rintro ⟨θ, hθ, h⟩
    refine isCoproduct_iff.2 fun T hT => e.injective ?_
    rw [← h, hθ.2 T (hc ▸ hT), hsum]

end Skein.Bigon
