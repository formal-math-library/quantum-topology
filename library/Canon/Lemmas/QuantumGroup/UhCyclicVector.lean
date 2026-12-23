/-
Submodules of a representation of the h-adic quantum group that are stable under the generators.
-/
import Mathlib.RingTheory.Nakayama
import Canon.QuantumGroup.UhLift

/-!
# Stable submodules and cyclic vectors

Let `ρ` be a representation of the `h`-adic quantum group `QuantumGroup.UhB k C t` on a module
`V` over `k⟦X⟧`, and `W` a submodule of `V` stable under the generators `E_i`, `F_i`, `H_i`.
Every element of the algebra is, modulo `h`, a noncommutative polynomial in the generators, so
it maps `W` into `W + h V` (`QuantumGroup.UhB.map_apply_mem_sup_smul_top`).  If `V` is finitely
generated and `W` contains a vector generating `V` under the algebra, then `W = V` by
Nakayama's lemma (`QuantumGroup.UhB.eq_top_of_generator_mem`).
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {C : CartanDatum I} {t : k⟦X⟧}
  {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V)

/-- The class of a constant series of the ambient ring maps a submodule stable under the
generators `E_i`, `F_i`, `H_i` into itself. -/
theorem map_mk_C_apply_mem {W : Submodule k⟦X⟧ V} (hE : ∀ i, ∀ w ∈ W, ρ (E k C t i) w ∈ W)
    (hF : ∀ i, ∀ w ∈ W, ρ (F k C t i) w ∈ W) (hH : ∀ i, ∀ w ∈ W, ρ (H k C t i) w ∈ W)
    (a : FreeAlgebra k (I ⊕ I ⊕ I)) {w : V} (hw : w ∈ W) :
    ρ (mk k C t (PowerSeries.C a)) w ∈ W := by
  induction a using FreeAlgebra.induction generalizing w with
  | grade0 c =>
    have h1 : mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
        algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c) := by
      change _ = mk k C t (preScalar k (PowerSeries.C c))
      rw [preScalar, PowerSeries.map_C]
    rw [h1, AlgHom.commutes, Module.algebraMap_end_apply]
    exact W.smul_mem _ hw
  | grade1 x =>
    rcases x with i | i | i
    · exact hE i w hw
    · exact hF i w hw
    · exact hH i w hw
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply]
    exact ha (hb hw)
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply]
    exact W.add_mem (ha hw) (hb hw)

/-- Every element of `U_h(𝔤)` maps a submodule stable under the generators `E_i`, `F_i`, `H_i`
into the sum of that submodule and `h V`. -/
theorem map_apply_mem_sup_smul_top {W : Submodule k⟦X⟧ V}
    (hE : ∀ i, ∀ w ∈ W, ρ (E k C t i) w ∈ W) (hF : ∀ i, ∀ w ∈ W, ρ (F k C t i) w ∈ W)
    (hH : ∀ i, ∀ w ∈ W, ρ (H k C t i) w ∈ W) (x : UhB k C t) {w : V} (hw : w ∈ W) :
    ρ x w ∈ W ⊔ Ideal.span {(X : k⟦X⟧)} • (⊤ : Submodule k⟦X⟧ V) := by
  obtain ⟨p, rfl⟩ := mk_surjective k C t x
  rw [PowerSeries.eq_X_mul_shift_add_const p, map_add, map_mul, mk_X, smul_mul_assoc, one_mul,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_comm]
  exact Submodule.add_mem_sup (map_mk_C_apply_mem ρ hE hF hH _ hw)
    (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)

/-- **A cyclic vector in a stable submodule.**  Let `V` be a finitely generated module over
`k⟦X⟧` with a representation of `U_h(𝔤)`, and `W` a submodule stable under the generators
`E_i`, `F_i`, `H_i`.  If `W` contains a vector `v₀` generating `V` under the algebra, then
`W = V`. -/
theorem eq_top_of_generator_mem [Module.Finite k⟦X⟧ V] {W : Submodule k⟦X⟧ V}
    (hE : ∀ i, ∀ w ∈ W, ρ (E k C t i) w ∈ W) (hF : ∀ i, ∀ w ∈ W, ρ (F k C t i) w ∈ W)
    (hH : ∀ i, ∀ w ∈ W, ρ (H k C t i) w ∈ W) {v₀ : V} (hv₀ : v₀ ∈ W)
    (hgen : ∀ w : V, ∃ x : UhB k C t, ρ x v₀ = w) : W = ⊤ := by
  refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot
    (I := Ideal.span {(X : k⟦X⟧)}) Module.Finite.fg_top ?_ fun w _ => ?_)
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
    intro y
    refine isUnit_iff_constantCoeff.2 ?_
    simp
  · obtain ⟨x, rfl⟩ := hgen w
    exact map_apply_mem_sup_smul_top ρ hE hF hH x hv₀

end UhB

end QuantumGroup
