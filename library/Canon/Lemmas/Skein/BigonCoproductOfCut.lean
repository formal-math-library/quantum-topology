/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.HalfLineProdReal
import Canon.Lemmas.Skein.BigonCoproductExists
import Canon.Lemmas.Skein.CutModelChange
import Canon.Lemmas.Skein.CutPair
import Canon.Lemmas.Skein.StatedDisjointSum
import Canon.Lemmas.Skein.Wall.WallPresentation

/-!
# The coproduct of the bigon from the cut of the strip charted over the half-plane

The strip `[0, 1] × ℝ` is charted over the product of the half-line and the line, and the
theorems on cutting a surface along a wall are stated for surfaces charted over the half-plane.
This file carries a linear map with the state sum property for the cut of the strip along its
middle line, all charted over the half-plane, to a coproduct of the stated skein algebra of the
bigon.

The cut surface is the disjoint union of two strips, and the cut map is
`Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)`.  A linear map for the surfaces charted
over the half-plane gives one for the strip itself
(`Skein.StatedSkein.exists_linearMap_finsum_lifts_of_modelChange`); the stated skein module of
the disjoint union is the tensor square (`Skein.StatedSkein.existsUnique_linearEquiv_sum`), and
the lifts to the disjoint union are the pairs of lifts to the two halves
(`Skein.IsTriangularDecomposition.finsum_lifts_sumElim`).

## Main results

* `Skein.Bigon.exists_linearMap_tmul_pair`: the linear map from the tensor square to the tensor
  square indexed by `Fin 2`.
* `Skein.Bigon.exists_isCoproduct_of_cut`: a coproduct of the bigon, from a linear state sum
  for the cut of the strip charted over the half-plane.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set Manifold

namespace Skein

namespace Bigon

/-- The tensor square maps linearly to the tensor square indexed by `Fin 2`, with
`x ⊗ y ↦ x ⊗ y`. -/
theorem exists_linearMap_tmul_pair {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] :
    ∃ τ : A ⊗[R] A →ₗ[R] ⨂[R] _ : Fin 2, A,
      ∀ x y, τ (x ⊗ₜ[R] y) = PiTensorProduct.tprod R ![x, y] := by
  have h0 : ∀ a b c : A, Function.update ![a, b] 0 c = ![c, b] := fun a b c => by
    ext i; fin_cases i <;> simp
  have h1 : ∀ a b c : A, Function.update ![a, b] 1 c = ![a, c] := fun a b c => by
    ext i; fin_cases i <;> simp
  refine ⟨TensorProduct.lift (LinearMap.mk₂ R (fun x y => PiTensorProduct.tprod R ![x, y])
    (fun m₁ m₂ n => ?_) (fun c m n => ?_) (fun m n₁ n₂ => ?_) fun c m n => ?_), fun x y => ?_⟩
  · rw [← h0 m₁ n (m₁ + m₂), MultilinearMap.map_update_add, h0, h0]
  · rw [← h0 m n (c • m), MultilinearMap.map_update_smul, h0]
  · rw [← h1 m n₁ (n₁ + n₂), MultilinearMap.map_update_add, h1, h1]
  · rw [← h1 m n (c • n), MultilinearMap.map_update_smul, h1]
  · rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- **The coproduct of the bigon from the cut of the strip.**  Suppose that, for the strip and
the disjoint union of two strips charted over the half-plane, a linear map of the stated skein
modules sends the class of every stated tangle transverse to the wall over the middle line to
the sum of the classes of its lifts along the map `Sum.elim (half 0) (half 1)` of the two
halves.  Then the stated skein algebra of the bigon has a coproduct: every isotopy class of
stated tangles of the strip has a representative transverse to the wall over the middle line
(`Skein.KRel.exists_isWallTransverse_class`), and on these the coproduct is the state sum. -/
theorem exists_isCoproduct_of_cut (R : Type*) [CommRing R] (r : Rˣ)
    (hcut : ∃ θ' : StatedSkein (HalfLineProdRealOverHalfSpace.orientation orientation) R r →ₗ[R]
        StatedSkein (HalfLineProdRealOverHalfSpace.orientation (orientation.sum orientation))
          R r,
      ∀ T' : StatedSurfaceTangle (𝓡∂ 2) (HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ)),
        T'.IsWallTransverse (HalfLineProdRealOverHalfSpace.equiv (Icc (0 : ℝ) 1 × ℝ) '' midLine) →
        θ' (StatedSkein.mk _ R r T') =
          ∑ᶠ T₁' ∈ IsSplittingHom.lifts
              (fun x => HalfLineProdRealOverHalfSpace.equiv (Icc (0 : ℝ) 1 × ℝ)
                (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)
                  ((HalfLineProdRealOverHalfSpace.equiv
                    ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))).symm x))) T',
            StatedSkein.mk _ R r T₁') :
    ∃ Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
      IsCoproduct R r Δ := by
  obtain ⟨θ', hθ'⟩ := hcut
  -- back to the strip charted over the product
  obtain ⟨θ₁, hθ₁⟩ := StatedSkein.exists_linearMap_finsum_lifts_of_modelChange
    (contMDiffOn_halfLineProdReal ∞ _) (contMDiffOn_halfLineProdReal_symm ∞ _)
    (orientation.sum orientation) orientation
    (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) midLine θ' hθ'
  -- the stated skein module of the disjoint union is the tensor square
  obtain ⟨ed, hed, -⟩ := StatedSkein.existsUnique_linearEquiv_sum orientation orientation R r
  obtain ⟨τ, hτ⟩ := exists_linearMap_tmul_pair (R := R) (A := StatedSkein orientation R r)
  have hG : ∀ (T₀ : Fin 2 → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))),
      T₁.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.1 →
      (∀ l, T₁.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.2 l) →
      τ (ed.symm (StatedSkein.mk (orientation.sum orientation) R r T₁)) =
        PiTensorProduct.tprod R fun f => StatedSkein.mk orientation R r (T₀ f) := by
    intro T₀ T₁ h1 h2
    rw [← hed (T₀ 0) (T₀ 1) T₁ h1 h2, LinearEquiv.symm_apply_apply, hτ]
    congr 1
    funext f
    revert f
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hfin : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      (IsSplittingHom.lifts (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) T).Finite :=
    fun T => (StatedTangle.finite_setOf_fst_eq _).subset fun T₁ hT₁ => hT₁.1 ()
  refine (exists_isCoproduct_of_linearMap (τ ∘ₗ ed.symm.toLinearMap ∘ₗ θ₁) (fun T hT => ?_)
    (KRel.exists_isWallTransverse_class (by simp) orientation isWallCurve_midLine)).imp
    fun Δ hΔ => hΔ.1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hθ₁ T hT,
    ← IsTriangularDecomposition.finsum_lifts_sumElim orientation IsCoproduct.half T _ _ hG]
  exact AddMonoidHom.map_finsum_mem _ (τ ∘ₗ ed.symm.toLinearMap).toAddMonoidHom (hfin T)

end Bigon

end Skein
