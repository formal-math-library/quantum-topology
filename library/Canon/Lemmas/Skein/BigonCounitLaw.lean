/-
The counit laws of the coproduct of the bigon, and the counit of parallel arcs.
-/
import Canon.Lemmas.Skein.BigonCounitWord
import Canon.Lemmas.Skein.BigonCounit
import Canon.Lemmas.Skein.BigonCoproduct

/-!
# The counit laws of the coproduct of the bigon

An algebra isomorphism `φ` of the stated skein algebra of the bigon onto `O_{q²}(SL(2))` that
sends the four single arcs to the four generators transports the counit `ε` of `O_{q²}(SL(2))`
to the stated skein algebra.  For every coproduct `Δ` of the bigon the transported counit
satisfies both counit laws, `(ε ⊗ id) ∘ Δ = 1 ⊗ id` and `(id ⊗ ε) ∘ Δ = id ⊗ 1`: the two sides
are algebra maps, and they agree on the four single arcs, which generate the algebra.  On
parallel arcs the transported counit is `1` if every arc has the same state at its two ends, and
`0` otherwise.

## Main results

* `Skein.Bigon.counit_arcs`: the counit of parallel arcs.
* `Skein.Bigon.triangularDecomposition_counit_left`,
  `Skein.Bigon.triangularDecomposition_counit_right`: the two counit laws.
-/

open scoped Manifold TensorProduct
open Set QuantumGroup

noncomputable section

namespace QuantumGroup

namespace OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

end OqSL2

end QuantumGroup

namespace Skein

namespace Bigon

variable {n : ℕ} (R : Type*) [CommRing R] (r : Rˣ)
  (φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4))
  (hφ : φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])) = OqSL2.a ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])) = OqSL2.b ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![1])) = OqSL2.c ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1])) = OqSL2.d)

include hφ in
/-- **The counit of parallel arcs.**  An algebra isomorphism onto `O_{q²}(SL(2))` that sends the
four single arcs to the four generators sends the element `α_{η, μ}` of `n` parallel arcs to an
element whose counit is `1` if every arc has the same state at its two ends, and `0`
otherwise. -/
theorem counit_arcs (η μ : Fin n → ℤˣ) :
    OqSL2.counit (φ (arcs R r η μ)) = if η = μ then 1 else 0 := by
  rw [arcs, algEquiv_mk_arcs_one R r φ hφ, ← OqSL2.signWord_eq_prod_ite, OqSL2.counit_signWord]

variable (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
  (hΔ : IsCoproduct R r Δ)

include hφ hΔ in
/-- **The left counit law of the coproduct of the bigon.**  Let `e` be the algebra homomorphism
from the tensor square indexed by the two halves to the tensor square of two factors, with
`e (x ⊗ y) = x ⊗ y`, and let `ε` be the counit of `O_{q²}(SL(2))` transported by `φ`.  Then
`(ε ⊗ id) (e (Δ x)) = 1 ⊗ x`. -/
theorem triangularDecomposition_counit_left
    (e : (⨂[R] _ : Fin 2, StatedSkein orientation R r) →ₐ[R]
      StatedSkein orientation R r ⊗[R] StatedSkein orientation R r)
    (he : ∀ x y, e (PiTensorProduct.tprod R ![x, y]) = x ⊗ₜ[R] y)
    (x : StatedSkein orientation R r) :
    Algebra.TensorProduct.map
        (OqSL2.counit.comp (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)))
        (AlgHom.id R (StatedSkein orientation R r)) (e (Δ x)) = 1 ⊗ₜ[R] x := by
  have key : (Algebra.TensorProduct.map
      (OqSL2.counit.comp (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)))
      (AlgHom.id R (StatedSkein orientation R r))).comp (e.comp Δ) =
      Algebra.TensorProduct.includeRight := by
    refine AlgHom.ext_of_adjoin_eq_top (adjoin_mk_arcs_single_eq_top R r φ hφ) ?_
    rintro _ ⟨⟨s, t⟩, rfl⟩
    change Algebra.TensorProduct.map _ _
        (e (Δ (StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t])))) =
      1 ⊗ₜ[R] StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t])
    rw [triangularDecomposition_mk_arcs_single R r Δ hΔ, map_add, he, he, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply,
      counit_mk_arcs_single R r φ hφ]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [if_pos rfl, if_neg (by decide), TensorProduct.zero_tmul, add_zero]
    · rw [if_neg (by decide), if_pos rfl, TensorProduct.zero_tmul, zero_add]
  exact DFunLike.congr_fun key x

include hφ hΔ in
/-- **The right counit law of the coproduct of the bigon.**  Let `e` be the algebra homomorphism
from the tensor square indexed by the two halves to the tensor square of two factors, with
`e (x ⊗ y) = x ⊗ y`, and let `ε` be the counit of `O_{q²}(SL(2))` transported by `φ`.  Then
`(id ⊗ ε) (e (Δ x)) = x ⊗ 1`. -/
theorem triangularDecomposition_counit_right
    (e : (⨂[R] _ : Fin 2, StatedSkein orientation R r) →ₐ[R]
      StatedSkein orientation R r ⊗[R] StatedSkein orientation R r)
    (he : ∀ x y, e (PiTensorProduct.tprod R ![x, y]) = x ⊗ₜ[R] y)
    (x : StatedSkein orientation R r) :
    Algebra.TensorProduct.map (AlgHom.id R (StatedSkein orientation R r))
        (OqSL2.counit.comp (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)))
        (e (Δ x)) = x ⊗ₜ[R] 1 := by
  have key : (Algebra.TensorProduct.map (AlgHom.id R (StatedSkein orientation R r))
      (OqSL2.counit.comp (φ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4)))).comp
      (e.comp Δ) = Algebra.TensorProduct.includeLeft := by
    refine AlgHom.ext_of_adjoin_eq_top (adjoin_mk_arcs_single_eq_top R r φ hφ) ?_
    rintro _ ⟨⟨s, t⟩, rfl⟩
    change Algebra.TensorProduct.map _ _
        (e (Δ (StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t])))) =
      StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t]) ⊗ₜ[R] 1
    rw [triangularDecomposition_mk_arcs_single R r Δ hΔ, map_add, he, he, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply,
      counit_mk_arcs_single R r φ hφ]
    rcases Int.units_eq_one_or t with rfl | rfl
    · rw [if_pos rfl, if_neg (by decide), TensorProduct.tmul_zero, add_zero]
    · rw [if_neg (by decide), if_pos rfl, TensorProduct.tmul_zero, zero_add]
  exact DFunLike.congr_fun key x

end Bigon

end Skein
