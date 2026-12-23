/-
The normalisation of the twist at infinity, and monodromy limits of any representative.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RMatrix
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TwistEquation

/-!
# The twist at infinity

The twists at `s + N` and `s' + N` differ by a factor that tends to `1`: this normalises the
solution of the difference equation as `Re s → ∞`.

A function known off a discrete set is known at all translates by integers of a point off a
countable set.

## Main results

* `QuantumGroup.GTL.eventually_tendsto_twistOp_ratio`
* `QuantumGroup.GTL.exists_countable_forall_add_intCast`
-/

noncomputable section

open Filter Topology Finset
open scoped Matrix.Norms.Operator TensorProduct

namespace QuantumGroup.GTL

open Yangian

universe u v w

/-- **A property that holds outside a discrete set holds, at a point and at all its translates by
integers, outside a countable set.** -/
theorem exists_countable_forall_add_intCast {p q : ℂ → Prop} (hp : ∀ᶠ s in codiscrete ℂ, p s)
    (hq : ∀ᶠ s in codiscrete ℂ, q s) :
    ∃ S : Set ℂ, S.Countable ∧ ∀ s ∉ S, p s ∧ ∀ m : ℤ, q (s + m) := by
  have hcount : ∀ {T : Set ℂ}, T ∈ codiscrete ℂ → Tᶜ.Countable := fun {T} hT => by
    have := (mem_codiscrete'.1 hT).2.to_subtype
    exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine ⟨{s | p s}ᶜ ∪ ⋃ m : ℤ, (fun s : ℂ => s + m) ⁻¹' {s | q s}ᶜ,
    (hcount hp).union (Set.countable_iUnion fun m =>
      (hcount hq).preimage (add_left_injective (m : ℂ))), fun s hs => ?_⟩
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq,
    not_or, not_exists, not_not] at hs
  exact hs

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {σ : Bool}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]

/-- **The twist at infinity does not depend on the point.** -/
theorem eventually_tendsto_twistOp_ratio (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, ∀ᶠ s' in codiscrete ℂ,
      ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (x : V ⊗[ℂ] W), Tendsto
        (fun N : ℕ => φ ((twistOp C ħ V W l c σ (s + N) *
          Ring.inverse (twistOp C ħ V W l c σ (s' + N))) x)) atTop (𝓝 (φ x)) := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  set π := RepPair.ofModules C ħ V W
  filter_upwards [regStepSet_mem_codiscrete hω F] with s hs
  filter_upwards [regStepSet_mem_codiscrete hω F] with s' hs' φ x
  have hlim := hF.tendsto_regStepSolution_ratio hω hs hs'
  rw [RepPair.neg_inv_smul_stepLog] at hlim
  have h1 := RepPair.tendsto_linearMap (π := π)
    ((φ ∘ₗ LinearMap.applyₗ x) ∘ₗ (tensorMatrix V W).symm.toLinearMap) hlim
  simp only [LinearMap.comp_apply, OneMemClass.coe_one, LinearMap.applyₗ_apply_apply,
    AlgEquiv.toLinearMap_apply, map_one, Module.End.one_apply] at h1
  refine h1.congr fun N => ?_
  have hu := hF.isUnit_regStepSolution hω (hF.regStepSolution_eq_prod_mul hω hs' N).1
  rw [RepPair.neg_inv_smul_stepLog] at hu
  obtain ⟨u, hu⟩ := hu
  have e := congrArg (fun T : Module.End ℂ (V ⊗[ℂ] W) => φ (T x))
    (map_mul ((tensorMatrix V W).symm.toAlgHom.comp π.cartan.val) (π.twistElt l c σ (s + N))
      (Ring.inverse (π.twistElt l c σ (s' + N))))
  refine e.trans ?_
  simp only [RepPair.twistElt] at hu ⊢
  rw [← hu, Ring.inverse_unit, twistOp, twistOp, RepPair.twistElt, RepPair.twistElt, ← hu,
    show (tensorMatrix V W).symm (u : π.cartan) =
      ((Units.map ((tensorMatrix V W).symm.toAlgHom.comp π.cartan.val).toMonoidHom u : _) :
        Module.End ℂ (V ⊗[ℂ] W)) from rfl, Ring.inverse_unit]
  rfl

end QuantumGroup.GTL

end
