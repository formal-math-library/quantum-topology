/-
Centres of connected manifolds with torus ends differ by even classes, from the existence of data.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Centre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Counts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.RealClasses

/-!
# Centres differ by even classes

Where data exist for every class that is non-zero on the end tori and non-zero, a connected
manifold with torus ends has a datum unless its first homology modulo torsion is zero, so any two
of its centres differ by an even class.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_eq_add_two_nsmul_of_exists_data`: evenness.
-/

open Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

/-- **Centres differ by even classes** where every admissible real class has data. -/
theorem exists_eq_add_two_nsmul_of_exists_data
    (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
      ∀ x : Fin (finrank ℤ P.H) → ℝ,
        (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
          ∃ d : P.Data P.basisH, d.periods = x)
    (E : TorusManifold) (m m' : E.H) (hE : ConnectedSpace E.carrier) (hm : E.IsCentre m)
    (hm' : E.IsCentre m') : ∃ s : E.H, m' = m + 2 • s := by
  by_cases hn : finrank ℤ E.H = 0
  · exact ⟨0, E.basisH.ext_elem fun i => absurd i.isLt (by omega)⟩
  obtain ⟨x, hx⟩ := E.exists_periods E.basisH hn
  obtain ⟨d, -⟩ := hex E hE x hx
  exact hm.exists_eq_add_two_nsmul d hm'

end SeibergWitten.TorsionSide.TorusManifold

end
