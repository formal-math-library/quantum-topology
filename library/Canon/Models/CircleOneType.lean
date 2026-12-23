import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section

namespace CircleOneType

open CategoryTheory ContinuousMap unitInterval
open scoped Topology

/-- The cube `I^N` is contractible (scale every coordinate down to `0`). -/
theorem contractibleSpace_cube (N : Type*) : ContractibleSpace (I^N) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨0, ⟨{
    toFun := fun p j => σ p.1 * p.2 j
    continuous_toFun := by fun_prop
    map_zero_left := fun y => by ext j; simp
    map_one_left := fun y => by ext j; simp }⟩⟩

/-- The unit interval is locally path connected (a convex subset of `ℝ`). -/
theorem locallyPathConnectedSpace_unitInterval : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

attribute [local instance] contractibleSpace_cube locallyPathConnectedSpace_unitInterval

/-- A lift to `ℝ` of a generalized loop in the circle is constant along any path in the
boundary of the cube. -/
theorem lift_const_on_boundary {N : Type} {x : Circle} (p : GenLoop N Circle x) (F : C(I^N, ℝ))
    (hF : Circle.exp ∘ F = p) (c : C(I, I^N)) (hc : ∀ t, c t ∈ Cube.boundary N) :
    F (c 1) = F (c 0) :=
  Circle.isCoveringMap_exp.const_of_comp (F.comp c).continuous (fun a a' => by
    simp only [ContinuousMap.comp_apply]
    rw [← Function.comp_apply (f := Circle.exp), hF, ← Function.comp_apply (f := Circle.exp), hF,
      GenLoop.boundary p _ (hc a), GenLoop.boundary p _ (hc a')]) 1 0

/-- For `i ≥ 2`, every generalized `i`-loop in the circle is homotopic rel boundary to the
constant loop. -/
theorem circle_genLoop_homotopic_const (i : ℕ) (hi : 1 < i) (x : Circle)
    (p : GenLoop (Fin i) Circle x) : GenLoop.Homotopic p GenLoop.const := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective x
  have h0 : (0 : I^Fin i) ∈ Cube.boundary (Fin i) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    p.1 0 e₀ (by rw [he₀]; exact (GenLoop.boundary p 0 h0).symm)
  have hb : ∀ y ∈ Cube.boundary (Fin i), F y = e₀ := by
    rintro y ⟨j, hj⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin i, k ≠ j := by
      by_cases h : j = ⟨0, by omega⟩
      · exact ⟨⟨1, hi⟩, by rw [h]; exact fun h' => by simp [Fin.ext_iff] at h'⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
    let c₁ : C(I, I^Fin i) :=
      ⟨fun t m => if m = j then y j else σ t * y m, by
        refine continuous_pi fun m => ?_
        split_ifs
        · exact continuous_const
        · fun_prop⟩
    let c₂ : C(I, I^Fin i) :=
      ⟨fun t m => if m = j then σ t * y j else 0, by
        refine continuous_pi fun m => ?_
        split_ifs
        · fun_prop
        · exact continuous_const⟩
    have e₁ := lift_const_on_boundary p F hFp c₁ fun t => ⟨j, by simpa [c₁] using hj⟩
    have e₂ := lift_const_on_boundary p F hFp c₂ fun t => ⟨k, Or.inl (by simp [c₂, hk])⟩
    have hc₁0 : c₁ 0 = y := by ext m; by_cases hm : m = j <;> simp [c₁, hm]
    have hc₁1 : c₁ 1 = c₂ 0 := by ext m; by_cases hm : m = j <;> simp [c₁, c₂, hm]
    have hc₂1 : c₂ 1 = 0 := by ext m; by_cases hm : m = j <;> simp [c₂, hm]
    rw [← hc₁0, ← e₁, hc₁1, ← e₂, hc₂1, hF0]
  have hrel : F.HomotopicRel (ContinuousMap.const _ e₀) (Cube.boundary (Fin i)) :=
    ⟨{ Homotopy.affine F (ContinuousMap.const _ e₀) with
      prop' := fun t y hy => by simp [hb y hy] }⟩
  have := hrel.comp_continuousMap ⟨Circle.exp, Circle.exp.continuous⟩
  unfold GenLoop.Homotopic
  convert this using 1
  · ext y; exact congrArg Subtype.val (congr_fun hFp y).symm
  · ext y; simp [he₀]

/-- For `i ≥ 2`, the homotopy group `πᵢ(S¹, x)` is trivial. -/
theorem subsingleton_homotopyGroup_circle (i : ℕ) (hi : 1 < i) (x : Circle) :
    Subsingleton (π_ i Circle x) := by
  show Subsingleton (Quotient (GenLoop.Homotopic.setoid (Fin i) x))
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound
    ((circle_genLoop_homotopic_const i hi x p).trans
      (circle_genLoop_homotopic_const i hi x q).symm)⟩

/-- The deck group `2πℤ` of the covering `exp : ℝ → S¹` is infinite. -/
theorem infinite_zmultiples_two_pi : Infinite (AddSubgroup.zmultiples (2 * Real.pi)) :=
  Infinite.of_injective (fun n : ℤ => (⟨n • (2 * Real.pi), n, rfl⟩ :
    AddSubgroup.zmultiples (2 * Real.pi))) fun m n h => by
      have h' := congrArg Subtype.val h
      simp only [zsmul_eq_mul] at h'
      exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h'

/-- The fundamental group `π₁(S¹, 1)` is infinite: it maps onto the deck group `2πℤ`. -/
theorem infinite_pi_one_circle : Infinite (π_ 1 Circle 1) := by
  have := infinite_zmultiples_two_pi
  have : Infinite (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
    Infinite.of_injective (fun g => MulOpposite.op (Multiplicative.ofAdd g))
      fun a b h => Multiplicative.ofAdd.injective (MulOpposite.op_injective h)
  let e : (Circle.exp ⁻¹' {1}) := ⟨0, by simp⟩
  have hF : Infinite (FundamentalGroup Circle 1) :=
    Infinite.of_surjective _
      (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_surjective e)
  exact Infinite.of_injective _
    (HomotopyGroup.pi1MulEquivFundamentalGroup (X := Circle) (x := 1)).symm.injective

end CircleOneType
