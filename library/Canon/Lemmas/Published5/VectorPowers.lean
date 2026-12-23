/-
The Hecke algebras on the tensor powers of the vector comodule of `O_q(SL_n)`.
-/
import Canon.Lemmas.KazhdanWenzl.VectorHecke
import Canon.Lemmas.Published5.JimboComodule
import Canon.Lemmas.Published5.RightPowers
import Canon.Lemmas.Published5.SeminormalSpecht
import Canon.Published5.TableauSummand

/-!
# The Hecke algebras on the tensor powers of the vector comodule

The Hecke algebras with the parameter `q ^ 2` act on the tensor powers of the vector comodule `V` of
`O_q(SL_n)` over a field. For `q ^ 2` generic:

* `Published5.OqSL.heckeAction_surjective`: every endomorphism of a tensor power comes from the
  Hecke algebra.
* `Published5.OqSL.heckeAction_eq_zero_iff`: an element acts by zero exactly when it acts by zero in
  the seminormal representations of the Young diagrams with at most `n` rows.
-/

universe u

namespace Published5

open CategoryTheory MonoidalCategory BraidRep _root_.KazhdanWenzl QuantumGroup QuantumGroup.OqSL
  HeckeAlgebraB.Seminormal

namespace OqSL

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- The automorphism of the square of the vector comodule by which the Hecke algebras act is the
exchange operator. -/
theorem heckeOperator_hom (q : kˣ) (n : ℕ) : (heckeOperator q n).hom = vectorExchange q n :=
  FDComod.hom_ext ((toLinearMap_heckeOperator_hom q n).trans (toLinearMap_vectorExchange q n).symm)

/-- The action of the Hecke algebra on a tensor power is the one on the left-bracketed power. -/
theorem heckeAction_eq (m : ℕ) (x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    heckeAction q n m x = toTensorPow (lpowHecke q n m x) := by
  have h : heckeAction q n m =
      (endConjAlgEquiv k (lpowTensorPowIso (vectorComodule q n) m)).toAlgHom.comp
        (lpowHecke q n m) := by
    refine HeckeAlgebraB.algHom_ext _ _ fun i => ?_
    cases m with
    | zero => exact i.elim0
    | succ m =>
      have hT : lpowHecke q n (m + 1) (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2)
          (n := m + 1) i) = ePlace (heckeOperator q n).hom (m + 1) i := by
        rw [lpowHecke_T q n (m + 1) i, heckeOperator_hom]
      exact (heckeAction_T q n m i).trans ((congrArg toTensorPow hT).trans
        (toTensorPow_ePlace_hom (heckeOperator q n) m i)).symm
  exact DFunLike.congr_fun h x

/-- **The Hecke algebras give all endomorphisms of the tensor powers of the vector comodule.** -/
theorem heckeAction_surjective (hq : IsGeneric ((q : k) ^ 2)) (m : ℕ) :
    Function.Surjective (heckeAction q n m) := fun f => by
  obtain ⟨g, rfl⟩ := toTensorPow_surjective f
  obtain ⟨x, rfl⟩ := lpowHecke_surjective q n ((isGeneric_iff_admissible (q ^ 2)).1 hq) m g
  exact ⟨x, heckeAction_eq m x⟩

/-- **The kernels of the actions on the tensor powers of the vector comodule.** For `q ^ 2` generic
an element of the Hecke algebra acts by zero on the `m`-th tensor power of the vector comodule of
`O_q(SL_n)` exactly when it acts by zero in the seminormal representations of the Young diagrams
with `m` cells and at most `n` rows. -/
theorem heckeAction_eq_zero_iff (hq : IsGeneric ((q : k) ^ 2)) (m : ℕ)
    (x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) : heckeAction q n m x = 0 ↔
      ∀ (μ : YoungDiagram) (hμ : μ.card = m), μ.colLen 0 ≤ n → seminormalRep hq hμ x = 0 := by
  rw [heckeAction_eq, toTensorPow_eq_zero_iff, lpowHecke_eq_zero_iff q n hq,
    forall_seminormalRep_eq_zero_iff_smul]

end OqSL

end Published5
