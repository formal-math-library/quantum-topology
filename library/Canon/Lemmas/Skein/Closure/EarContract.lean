/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.Cut
import Canon.Lemmas.Skein.Closure.EarForm
import Canon.Lemmas.Skein.Closure.EarWord
import Canon.Lemmas.Skein.Closure.Forms
import Canon.Lemmas.Skein.SummandContract

/-!
# Reopening a closed-up tangle by the ear forms

Let `P` be a closure pattern of a labelling of the sides of finitely many ideal triangles, with
glued space `S`, closure `S^` and cut closure `S_c`, the disjoint union of `S` and of the
triangles of the fans.  The cut map along the wall of the fans, from the stated skein module of
`S^` to that of `S_c`, followed by the contraction of the triangles of the fans by linear forms
(`Skein.StatedSkein.exists_linearMap_smul_boundaryPart`), is a linear map from the stated skein
module of the closure to that of `S`.

For the *ear forms* of given states `s` of the strands, this map sends a closed-up stated
tangle back to the tangle it came from, with the states `s` on its ends: the ear forms select,
among the states on the wall, those which repeat the states `s` along the strands
(`Surface.ClosurePattern.eq_stateOf_iff`).

## Main statements

* `Surface.ClosurePattern.exists_earForms`: the ear forms of the triangles of the fans.
* `Surface.ClosurePattern.contract_cut_eq_mk`: the reopening map on a closed-up tangle.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

open Classical in
/-- **The ear forms of the triangles of the fans.**  Let `ψ` be an isomorphism from Lê's
presented algebra of the triangle onto the stated skein algebra of the model triangle, and `s`
states of the strands.  There are linear forms `Λ y` on the stated skein module of the model
triangle, one for every triangle `y` of the fans, with the following property.  Let `κ` be
states on the wall and `K y` stated tangles of the model triangle such that the class of `K y`
is the image under `ψ` of the word of the ear `y` in the states `κ`, for every ear, and `K y`
is empty for every cap.  Then the product of the values of the forms on the classes of the
`K y` is `1` if `κ` repeats the states `s` along the strands, and `0` otherwise. -/
theorem exists_earForms [Fintype P.Ear] (R : Type*) [CommRing R] (r : Rˣ)
    (ψ : TriangleAlgebra R r ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R r)
    (s : P.End → ℤˣ) :
    ∃ Λ : P.Ear → StatedSkein ModelTriangle.orientation.{u} R r →ₗ[R] R,
      ∀ (κ : P.Crossing → ℤˣ) (K : P.Ear → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}),
        (∀ x : P.End, StatedSkein.mk ModelTriangle.orientation R r (K (P.earOf x)) =
          ψ (TriangleAlgebra.gen R r (1, P.baseState κ x x.2, κ (Sum.inr (Sum.inr (P.pair x)))) *
            ((P.earTail κ x).map fun p => TriangleAlgebra.gen R r (2, p.1, p.2)).prod)) →
        (∀ b, K (P.cap b) = StatedTangle.empty (𝓡∂ 2) _ ℤˣ) →
        ∏ y, Λ y (StatedSkein.mk ModelTriangle.orientation R r (K y)) =
          if κ = P.stateOf s then 1 else 0 := by
  classical
  obtain ⟨Λe, hΛe⟩ := TriangleAlgebra.exists_earForm R r
  obtain ⟨Λc, hΛc⟩ := TriangleAlgebra.exists_linearMap_counit R r
  have hΛc1 : Λc 1 = 1 := by
    have h := hΛc 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    rw [QuantumGroup.OqSL2.signWord_zero, map_one, map_one, mul_one] at h
    rw [h, if_pos ⟨rfl, rfl⟩]
  refine ⟨fun y => if h : (y.2 : ℕ) < P.num y.1 then
      (Λe (s ⟨y.1, ⟨y.2, h⟩⟩)).comp ψ.symm.toLinearMap
    else Λc.comp ψ.symm.toLinearMap, fun κ K hear hcap => ?_⟩
  -- every factor is `1` or `0`
  have hfactor : ∀ y : P.Ear,
      (if h : (y.2 : ℕ) < P.num y.1 then (Λe (s ⟨y.1, ⟨y.2, h⟩⟩)).comp ψ.symm.toLinearMap
        else Λc.comp ψ.symm.toLinearMap) (StatedSkein.mk ModelTriangle.orientation R r (K y)) =
      if ∀ x : P.End, y = P.earOf x → (P.baseState κ x x.2 = s x ∧
        κ (Sum.inr (Sum.inr (P.pair x))) = 1 ∧ ∀ p ∈ P.earTail κ x, p.1 = p.2) then 1 else 0 := by
    intro y
    rcases P.ear_cases y with ⟨x, rfl⟩ | hy
    · have hx : ((P.earOf x).2 : ℕ) < P.num (P.earOf x).1 := x.2.2
      have hxx : (⟨(P.earOf x).1, ⟨(P.earOf x).2, hx⟩⟩ : P.End) = x := rfl
      rw [dif_pos hx, hxx, LinearMap.comp_apply, hear x]
      change Λe (s x) (ψ.symm (ψ _)) = _
      rw [AlgEquiv.symm_apply_apply, hΛe]
      refine if_congr ⟨fun h x' hx' => ?_, fun h => h x rfl⟩ rfl rfl
      have : x' = x := by
        obtain ⟨b, i⟩ := x
        obtain ⟨b', i'⟩ := x'
        have h1 := congrArg Sigma.fst hx'
        change b = b' at h1
        subst h1
        have h2 : i.castSucc = i'.castSucc := eq_of_heq (Sigma.mk.inj hx').2
        rw [Fin.castSucc_injective _ h2]
      rw [this]
      exact h
    · have hy' : ¬ ((y.2 : ℕ) < P.num y.1) := by
        rw [hy]
        simp
      have hK : K y = StatedTangle.empty (𝓡∂ 2) _ ℤˣ := by
        rw [hy]
        exact hcap y.1
      rw [dif_neg hy', LinearMap.comp_apply, hK, ← StatedSkein.one_def]
      change Λc (ψ.symm 1) = _
      rw [map_one, hΛc1, if_pos]
      intro x hx
      exfalso
      rw [hx] at hy'
      exact hy' x.2.2
  rw [Finset.prod_congr rfl fun y _ => hfactor y]
  by_cases hκ : κ = P.stateOf s
  · rw [if_pos hκ]
    refine Finset.prod_eq_one fun y _ => if_pos fun x _ => ?_
    exact (P.eq_stateOf_iff κ s).1 hκ x
  · rw [if_neg hκ]
    have hκ' : ¬ ∀ x : P.End, P.baseState κ x x.2 = s x ∧
        κ (Sum.inr (Sum.inr (P.pair x))) = 1 ∧ ∀ p ∈ P.earTail κ x, p.1 = p.2 :=
      fun h => hκ ((P.eq_stateOf_iff κ s).2 h)
    rw [not_forall] at hκ'
    obtain ⟨x, hx⟩ := hκ'
    exact Finset.prod_eq_zero (Finset.mem_univ (P.earOf x)) (if_neg fun h => hx (h x rfl))

variable [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {R : Type*} [CommRing R] {r : Rˣ}
  {r₀ : IdealRealization P.cutSide → IdealRealization side₀}
  {hincl : IsSummand (orientation (side := side₀)) (orientation (side := P.cutSide))
    P.cutIncl r₀}

open Classical in
/-- **The reopening map on a closed-up tangle.**  Let `θ` be the cut map of the closure along
the wall of the fans and `C` the contraction of the triangles of the fans by the linear forms
`Λ y`, which on the pieces of the cut tangles `Wt κ` of a closed-up tangle `U` select the states
`κ` on the wall that repeat the states `s` along the strands.  If the part in the surface of
`Wt κ` is the stated tangle `T κ`, then `C ∘ θ` sends the class of `U` to the class of `T κ`
for the states `κ` given by `s`. -/
theorem contract_cut_eq_mk [Fintype P.Ear]
    {rE : P.Ear → IdealRealization P.cutSide → ModelTriangle.{u}}
    {hear : ∀ y, IsSummand ModelTriangle.orientation.{u} (orientation (side := P.cutSide))
      (P.earMap y) (rE y)}
    {θ : StatedSkein (orientation (side := P.side)) R r →ₗ[R]
      StatedSkein (orientation (side := P.cutSide)) R r}
    {Λ : P.Ear → StatedSkein ModelTriangle.orientation.{u} R r →ₗ[R] R}
    {C : StatedSkein (orientation (side := P.cutSide)) R r →ₗ[R]
      StatedSkein (orientation (side := side₀)) R r}
    (hC : ∀ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.cutSide),
      C (StatedSkein.mk _ R r T) =
        (∏ y, Λ y (StatedSkein.mk _ R r (T.boundaryPart (hear y)))) •
          StatedSkein.mk _ R r (T.boundaryPart hincl))
    (s : P.End → ℤˣ) {U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)}
    {Wt : (P.Crossing → ℤˣ) → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.cutSide)}
    (hΛ : ∀ κ, ∏ y, Λ y (StatedSkein.mk _ R r ((Wt κ).boundaryPart (hear y))) =
      if κ = P.stateOf s then 1 else 0)
    (hsum : θ (StatedSkein.mk _ R r U) = ∑ᶠ κ, StatedSkein.mk _ R r (Wt κ)) :
    C (θ (StatedSkein.mk _ R r U)) =
      StatedSkein.mk _ R r ((Wt (P.stateOf s)).boundaryPart hincl) := by
  classical
  have : Fintype (P.Crossing → ℤˣ) := Fintype.ofFinite _
  rw [hsum, finsum_eq_sum_of_fintype, map_sum, Finset.sum_eq_single (P.stateOf s)]
  · rw [hC, hΛ, if_pos rfl, one_smul]
  · intro κ _ hκ
    rw [hC, hΛ, if_neg hκ, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ClosurePattern

end Surface
