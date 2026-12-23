/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChainFactorization.QuiverLocalization

/-!
# `D_q(Mat(Q, d))°` is a localisation of `D_q(Mat(Q, d))`

The localised algebra of a quiver is presented by generators and relations. It is the localisation
at the quantum determinants of the factors at the ends of the arrows.

## Main results

* `QuantumGroup.DetLocalizedQuantumQuiverAlgebra.exists_isLocalisation`
-/

noncomputable section

universe u v w x

open SourceTargetQuiver

namespace QuantumGroup.DetLocalizedQuantumQuiverAlgebra

variable {k : Type w} [CommRing k] (q : kˣ) (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] (d : Q.I₀ → ℕ)

/-- **`D_q(Mat(Q, d))°` is the localisation of `D_q(Mat(Q, d))` at the quantum determinants**: a
homomorphism takes the generators to the generators and the determinants to units, and every
homomorphism that takes the determinants to units factors uniquely through it. -/
theorem exists_isLocalisation :
    ∃ ι : QuantumQuiverAlgebra q Q d →ₐ[k] DetLocalizedQuantumQuiverAlgebra q Q d,
      (∀ y, (QuantumQuiverAlgebra.gen q Q d y).map ι = gen q Q d y) ∧
      (∀ y, IsUnit (ι (factorQDet q (QuantumQuiverAlgebra.gen q Q d) y))) ∧
      ∀ (B : Type x) [Ring B] [Algebra k B] (f : QuantumQuiverAlgebra q Q d →ₐ[k] B),
        (∀ y, IsUnit (f (factorQDet q (QuantumQuiverAlgebra.gen q Q d) y))) →
          ∃! g : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B, g.comp ι = f := by
  have hι : ∀ y, (QuantumQuiverAlgebra.gen q Q d y).map
      (QuiverFrobenius.quiverLift (gen q Q d) isQuiverFamily_gen) = gen q Q d y := fun y =>
    Matrix.ext fun i j => QuiverFrobenius.quiverLift_gen _ _ y i j
  refine ⟨QuiverFrobenius.quiverLift (gen q Q d) isQuiverFamily_gen, hι, fun y => ?_,
    fun B _ _ f hf => ?_⟩
  · rw [map_factorQDet, funext hι]
    exact isUnit_factorQDet y
  · have hG := (QuiverFrobenius.isQuiverFamily_gen (q := q) (Q := Q) (d := d)).map f
    have hu : ∀ y, IsUnit (factorQDet q (fun z => (QuantumQuiverAlgebra.gen q Q d z).map f) y) :=
      fun y => by rw [← map_factorQDet]; exact hf y
    refine ⟨lift _ hG hu, RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun ⟨y, i, j⟩ => ?_)), fun g hg =>
      algHom_ext fun y i j => ?_⟩
    · change lift _ hG hu (QuiverFrobenius.quiverLift (gen q Q d) isQuiverFamily_gen
        (QuantumQuiverAlgebra.gen q Q d y i j)) = f (QuantumQuiverAlgebra.gen q Q d y i j)
      rw [QuiverFrobenius.quiverLift_gen, lift_gen, Matrix.map_apply]
    · rw [lift_gen, Matrix.map_apply, ← hg, AlgHom.comp_apply, QuiverFrobenius.quiverLift_gen]

end QuantumGroup.DetLocalizedQuantumQuiverAlgebra

end
