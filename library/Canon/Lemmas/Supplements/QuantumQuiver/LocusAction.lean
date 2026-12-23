/-
Quantum Frobenius on the functions of the open locus of a quiver respects the actions of GL_d.
-/
import Canon.Lemmas.Supplements.QuantumQuiver.FrobeniusAction
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartMoment

/-!
# Quantum Frobenius on `O(M_fr(Q, d)°)` and change of basis

The chart `momentChart` of `O(M_fr(Q, d)°)` followed by the quantum Frobenius embedding is
equivariant through quantum Frobenius of `GL_d`: at every vertex the divided powers `E_p^(n)` and
`F_p^(n)` act on its values as `e_p^(n/ℓ)` and `f_p^(n/ℓ)` on the functions if `ℓ` divides `n`, and
as zero otherwise, and the torus fixes them.

## Main results

* `Supplements.frobeniusComp_act_E`, `Supplements.frobeniusComp_act_F`,
  `Supplements.frobeniusComp_act_K`: the action of the generators.
-/

universe u v

namespace Supplements

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ}

omit [LinearOrder Q.I₁] in
private theorem momentChart_act (v : Q.I₀) (h : (gl (d v)).envelopingAlgebra ℂ)
    (z : FramedLocusRing ℂ Q d) : ((FramedCoordinateRing.action Q d).atVertex v).act h
      (momentChart Q d z) = momentChart Q d (((FramedLocusRing.action Q d).atVertex v).act h z) := by
  rw [momentChart, AlgHom.comp_apply, AlgHom.comp_apply, locusTwist_equivariant]
  exact (locusChart_equivariant v h _).symm

variable (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- **The divided powers `E_p^(n)`** act on the values as `e_p^(n/ℓ)` on the functions if `ℓ`
divides `n`, and as zero otherwise. -/
theorem frobeniusComp_act_E (v : Q.I₀) (p n z) :
    let φ := (frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d)
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act
        (RestrictedUq.E (gl (d v)).latticeDatum ℂ q p n) (φ z) =
      if ℓ ∣ n then φ (((FramedLocusRing.action Q d).atVertex v).act
        (envelopingAlgebra.E (gl (d v)) ℂ p (n / ℓ)) z) else 0 :=
  (act_E_frobeniusEmbedding hℓ hℓ1 hq v p n (momentChart Q d z)).trans (by
    rw [momentChart_act]
    rfl)

/-- **The divided powers `F_p^(n)`** act on the values as `f_p^(n/ℓ)` on the functions if `ℓ`
divides `n`, and as zero otherwise. -/
theorem frobeniusComp_act_F (v : Q.I₀) (p n z) :
    let φ := (frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d)
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act
        (RestrictedUq.F (gl (d v)).latticeDatum ℂ q p n) (φ z) =
      if ℓ ∣ n then φ (((FramedLocusRing.action Q d).atVertex v).act
        (envelopingAlgebra.F (gl (d v)) ℂ p (n / ℓ)) z) else 0 :=
  (act_F_frobeniusEmbedding hℓ hℓ1 hq v p n (momentChart Q d z)).trans (by
    rw [momentChart_act]
    rfl)

/-- **The torus** fixes the values. -/
theorem frobeniusComp_act_K (v : Q.I₀) (μ z) :
    let φ := (frobeniusEmbedding Q d hℓ hℓ1 hq).comp (momentChart Q d)
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex v).act
      (RestrictedUq.K (gl (d v)).latticeDatum ℂ q μ) (φ z) = φ z :=
  act_K_frobeniusEmbedding hℓ hℓ1 hq v μ (momentChart Q d z)

end Supplements
