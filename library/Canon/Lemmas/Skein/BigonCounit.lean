/-
The counit property of the coproduct of the bigon on parallel arcs.
-/
import Canon.Lemmas.Skein.BigonBasis
import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra

/-!
# The counit of the bigon and parallel arcs

An algebra isomorphism `φ` of the stated skein algebra of the bigon onto `O_{q²}(SL(2))` that
sends the four single arcs to the four generators transports the counit of `O_{q²}(SL(2))` to
the stated skein algebra.  The transported counit is a left counit for every coproduct of the
bigon: both sides are algebra maps, and they agree on the four single arcs, which generate the
algebra.  Applied to parallel arcs, cut along the middle line, this writes their class as a
combination of the classes of the right halves, with the counits of the left halves as
coefficients.

## Main results

* `Skein.Bigon.algEquiv_mk_arcs_single`: the image of a single arc in `O_{q²}(SL(2))`.
* `Skein.Bigon.counit_mk_arcs_single`: the counit of a single arc.
* `Skein.Bigon.mk_levelTangle_eq_sum_counit`: the counit property of the coproduct on parallel
  arcs.
-/

open scoped Manifold TensorProduct
open Set QuantumGroup

noncomputable section

namespace Skein

namespace Bigon

variable {n : ℕ} (R : Type*) [CommRing R] (r : Rˣ)
  (φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4))
  (hφ : φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])) = OqSL2.a ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])) = OqSL2.b ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![1])) = OqSL2.c ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1])) = OqSL2.d)

include hφ in
/-- The image of a single arc is the generator with its two states. -/
theorem algEquiv_mk_arcs_single (s t : ℤˣ) :
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t])) = OqSL2.signGen s t := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · exact hφ.1
  · exact hφ.2.1
  · exact hφ.2.2.1
  · exact hφ.2.2.2

include hφ in
/-- The counit of a single arc: `1` if its two states are equal, `0` otherwise. -/
theorem counit_mk_arcs_single (s t : ℤˣ) :
    OqSL2.counit (φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t]))) =
      if s = t then 1 else 0 := by
  rw [algEquiv_mk_arcs_single R r φ hφ]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · rw [OqSL2.signGen_one_one, OqSL2.counit_a, if_pos rfl]
  · rw [OqSL2.signGen_one_neg_one, OqSL2.counit_b, if_neg (by decide)]
  · rw [OqSL2.signGen_neg_one_one, OqSL2.counit_c, if_neg (by decide)]
  · rw [OqSL2.signGen_neg_one_neg_one, OqSL2.counit_d, if_pos rfl]

variable (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
  (hΔ : IsCoproduct R r Δ)

include hφ hΔ in
/-- **The counit property of the coproduct of the bigon, on parallel arcs.**  The class of
parallel arcs is the sum, over the states `ν` on the middle line, of the classes of the right
halves with the states `ν`, `μ`, with the counits of the left halves with the states `η`, `ν` as
coefficients. -/
theorem mk_levelTangle_eq_sum_counit {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|)
    (η μ : Fin n → ℤˣ) :
    StatedSkein.mk orientation R r (levelTangle y hl hr hy hL hR (endLabels η μ)) =
      ∑ ν : Fin n → ℤˣ,
        OqSL2.counit (φ (StatedSkein.mk orientation R r
          (levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν)))) •
        StatedSkein.mk orientation R r
          (levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)) := by
  classical
  -- the counit transported to the stated skein algebra
  let ε' : StatedSkein orientation R r →ₐ[R] R :=
    OqSL2.counit.comp (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4))
  -- the algebra map `x ⊗ y ↦ ε' x • y`
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (⨂[R] _ : Fin 2, StatedSkein orientation R r) →ₐ[R]
      StatedSkein orientation R r,
      ∀ x y, Λ (PiTensorProduct.tprod R ![x, y]) = ε' x • y := by
    let m : MultilinearMap R (fun _ : Fin 2 => StatedSkein orientation R r)
        (StatedSkein orientation R r) :=
      { toFun := fun f => ε' (f 0) • f 1
        map_update_add' := fun f i x y => by
          revert i
          refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
          · simp [add_smul]
          · simp [smul_add]
        map_update_smul' := fun f i c x => by
          revert i
          refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
          · simp [mul_smul]
          · simp [smul_comm c] }
    refine ⟨PiTensorProduct.liftAlgHom m ?_ ?_, fun x y => ?_⟩
    · show ε' 1 • (1 : StatedSkein orientation R r) = 1
      rw [map_one, one_smul]
    · intro f g
      show ε' (f 0 * g 0) • (f 1 * g 1) = ε' (f 0) • f 1 * ε' (g 0) • g 1
      rw [map_mul, smul_mul_smul_comm]
    · rw [PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod]
      rfl
  -- the transported counit is a left counit: on the four single arcs, hence everywhere
  have hone : ∀ s t : ℤˣ, Λ (Δ (StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t]))) =
      StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t]) := by
    intro s t
    have hε : ∀ u v : ℤˣ, ε' (StatedSkein.mk orientation R r (arcs.tangle 1 ![u] ![v])) =
        if u = v then 1 else 0 := counit_mk_arcs_single R r φ hφ
    rw [triangularDecomposition_mk_arcs_single R r Δ hΔ, map_add, hΛ, hΛ, hε, hε]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [if_pos rfl, if_neg (by decide), one_smul, zero_smul, add_zero]
    · rw [if_neg (by decide), if_pos rfl, one_smul, zero_smul, zero_add]
  have key : (Λ.comp Δ).comp (φ.symm : OqSL2 R (r ^ 4) →ₐ[R] StatedSkein orientation R r) =
      (φ.symm : OqSL2 R (r ^ 4) →ₐ[R] StatedSkein orientation R r) := by
    apply OqSL2.algHom_ext
    · change Λ (Δ (φ.symm _)) = φ.symm _
      rw [← hφ.1, φ.symm_apply_apply]
      exact hone 1 1
    · change Λ (Δ (φ.symm _)) = φ.symm _
      rw [← hφ.2.1, φ.symm_apply_apply]
      exact hone 1 (-1)
    · change Λ (Δ (φ.symm _)) = φ.symm _
      rw [← hφ.2.2.1, φ.symm_apply_apply]
      exact hone (-1) 1
    · change Λ (Δ (φ.symm _)) = φ.symm _
      rw [← hφ.2.2.2, φ.symm_apply_apply]
      exact hone (-1) (-1)
  have hid : ∀ x : StatedSkein orientation R r, Λ (Δ x) = x := by
    intro x
    have h := congrArg
      (fun f : OqSL2 R (r ^ 4) →ₐ[R] StatedSkein orientation R r => f (φ x)) key
    simpa using h
  -- apply it to the parallel arcs, cut along the middle line
  conv_lhs => rw [← hid (StatedSkein.mk orientation R r _)]
  rw [triangularDecomposition_mk_levelTangle orientation R r Δ hΔ half_fst_snd hy hL hR hM η μ,
    map_sum]
  exact Finset.sum_congr rfl fun ν _ => hΛ _ _

end Bigon

end Skein
