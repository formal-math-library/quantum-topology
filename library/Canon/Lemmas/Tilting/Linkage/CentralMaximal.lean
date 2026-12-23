/-
The value of the central operators on vectors of maximal weight.
-/
import Canon.Lemmas.Tilting.Linkage.CentralValue
import Canon.Lemmas.Tilting.Linkage.Triangular
import Canon.Lemmas.Tilting.Linkage.WeightShift
import Canon.Lemmas.Tilting.Representation
import Canon.Lemmas.RootSystem.FiniteType

/-!
# Central operators on vectors of maximal weight

Let `W` and `M` be finite-dimensional representations of type 1 of the restricted quantum
group at `q = s ^ D`, of a Cartan datum of finite type, and `w` a reduced word of the longest
element of the Weyl group.  If `m` is a vector of weight `x` of `M` and no weight of `M` lies
above `x`, then the central operator `z_W(M)` multiplies `m` by
`∑_μ dim W_μ · s ^ (2 D (μ, x + ρ))` (`Tilting.centralOperator_apply_of_maximal`).

The root vectors `E_r^(t)` of `w` raise the weights by `t` times the root of the position `r`
(`Canon.Lemmas.Tilting.Linkage.WeightShift`), so the product formula for the R-matrix is
triangular (`Canon.Lemmas.Tilting.Linkage.Triangular`): on `m ⊗ u` only its diagonal factor
acts, and on `u ⊗ m` it is the diagonal factor up to tensors whose factor in `W` has another
weight, which the partial trace does not see (`Tilting.centralOperator_apply_of_triangular`).
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (s : kˣ)

omit [DecidableEq I] in
variable {C} in
/-- If no weight of a module lies above `x`, no tensor has its first factor strictly above
`x`. -/
theorem higherPart_eq_bot_of_maximal (hC : C.IsFiniteType) {ζ : kˣ} {U : Type*}
    [AddCommGroup U] [Module k U]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U}
    (V : Type*) [AddCommGroup V] [Module k V] {x : I → ℤ}
    (hmax : ∀ y : I → ℤ, RestrictedUq.weightSpace ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x) :
    RestrictedUq.higherPart ρ V x = ⊥ := by
  rw [RestrictedUq.higherPart, Submodule.span_eq_bot]
  rintro _ ⟨β, u, v, hβ, hβ0, hu, rfl⟩
  have hbot : RestrictedUq.weightSpace ρ (x + C.toWeight β) = ⊥ := by
    by_contra hne
    have h1 := hmax _ hne (by
      rw [add_sub_cancel_left]
      exact C.mem_closure_range_simpleRoot_iff.2 ⟨β, hβ, rfl⟩)
    refine hβ0 (hC.toWeight_injective ?_)
    rw [C.toWeight_zero]
    exact add_eq_left.1 h1
  rw [hbot, Submodule.mem_bot] at hu
  rw [hu, TensorProduct.zero_tmul]

variable [Algebra ℚ k]

/-- **The central operators on vectors of maximal weight.**  Let `W`, `M` be
finite-dimensional representations of type 1 of the restricted quantum group of finite type,
over a field of characteristic zero and at every unit `s`, and `w` a reduced word of the
longest element.  If `m` has weight `x` in `M` and no weight of `M` lies above `x`, the central
operator `z_W(M)` multiplies `m` by `∑_μ dim W_μ · s ^ (2 D (μ, x + ρ))`. -/
theorem centralOperator_apply_of_maximal (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w)
    {W M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hW : RestrictedUq.IsTypeOne W.ρ) (hM : RestrictedUq.IsTypeOne M.ρ)
    {x : I → ℤ} {m : M.V} (hm : m ∈ RestrictedUq.weightSpace M.ρ x)
    (hmax : ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x) :
    (centralOperator C s hC w W M).1 m =
      (∑ᶠ μ : I → ℤ, (Module.finrank k (RestrictedUq.weightSpace W.ρ μ) : k) *
        ((s ^ (2 * C.scaledWeightForm μ (x + C.rho)) : kˣ) : k)) • m := by
  refine centralOperator_apply_of_triangular C s hC hw hW hM (x := x) (fun μ u hu => ?_)
    (fun μ u hu => ?_)
  · -- on `m ⊗ u` only the diagonal factor acts
    have h := RestrictedUq.endTensorEnd_rMatrixAlong_apply_tmul_sub_mem_higherPart hC hM hW
      hw.1 (fun r t _ _ hu' => RestrictedUq.braidConjugate_E_apply_mem_weightSpace w r t hu')
      hm hu
    rw [higherPart_eq_bot_of_maximal hC W.V hmax, Submodule.mem_bot, sub_eq_zero] at h
    rw [RestrictedUq.braiding, LinearMap.comp_apply,
      RestrictedUq.rMatrix_eq_rMatrixAlong s M.ρ W.ρ hw, h, map_smul]
    rfl
  · -- on `u ⊗ m` the other terms have their factor in `W` of another weight
    have h := RestrictedUq.endTensorEnd_rMatrixAlong_apply_tmul_sub_mem_higherPart hC hW hM
      hw.1 (fun r t _ _ hu' => RestrictedUq.braidConjugate_E_apply_mem_weightSpace w r t hu')
      hu hm
    have hle : RestrictedUq.higherPart W.ρ M.V μ ≤
        (Submodule.span k {t : M.V ⊗[k] W.V | ∃ (m' : M.V) (μ' : I → ℤ) (u' : W.V),
          μ' ≠ μ ∧ u' ∈ RestrictedUq.weightSpace W.ρ μ' ∧ t = m' ⊗ₜ[k] u'}).comap
          (TensorProduct.comm k W.V M.V).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨β, u', v, -, hβ0, hu', rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.subset_span ⟨v, μ + C.toWeight β, u', fun h0 => ?_, hu', rfl⟩
      refine hβ0 (hC.toWeight_injective ?_)
      rw [C.toWeight_zero]
      exact add_eq_left.1 h0
    have h' := hle h
    rw [Submodule.mem_comap, map_sub, map_smul] at h'
    rw [RestrictedUq.braiding, LinearMap.comp_apply,
      RestrictedUq.rMatrix_eq_rMatrixAlong s W.ρ M.ρ hw]
    exact h'

end Tilting
