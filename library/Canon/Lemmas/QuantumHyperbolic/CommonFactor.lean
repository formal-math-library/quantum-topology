import Canon.Lemmas.SpineCalculus.Dilogarithm.Roots

/-!
# A common factor of the roots of a charged tetrahedron

The symmetrised quantum dilogarithm of a charged tetrahedron is computed from roots of numerators
of its moduli. It is homogeneous of degree zero in them, so that a common factor does not matter.

## Main results

* `QuantumHyperbolic.symDilog_eq_of_turn_eq_mul`: a common factor of the roots does not matter.
-/

namespace QuantumHyperbolic

open SpineCalculus.Dilogarithm

/-- The symmetrised quantum dilogarithm stays the same when the roots of the numerators are
multiplied by a common factor. -/
theorem symDilog_eq_of_turn_eq_mul {N : ℕ} [NeZero N] (D : ChargedTetrahedron) (q q' : D.Roots N)
    (u u' : Fin 3 → rootsOfUnity N ℂ) {l : ℂ} (hl : l ≠ 0)
    (h : q'.turn u' = fun i => l * q.turn u i) (α β γ δ : ZMod N) :
    symDilog N D q' α β γ δ u' = symDilog N D q α β γ δ u := by
  classical
  rw [symDilog_eq, symDilog_eq, h, dilogEntry_smul _ hl]

end QuantumHyperbolic
