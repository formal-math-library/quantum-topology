/-
The series of the signs of regular data persist to nearby classes.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Persistence
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.DatumExists

/-!
# Persistence of the series

On a connected piece data exist for all classes which do not vanish on the test classes, and with
ends the finitely many zeros below a level persist to nearby classes with their signs, so the
series of the signs against the chosen outward fields persist.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.eventually_exists_chosenSign_series_eq`:
  persistence as asked of the monopole counts.
-/

open scoped Topology
open Filter Module GroupRing

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

/-- **The series of a regular datum persist to nearby classes**: below a level they are those of
the datum below the next level. -/
theorem eventually_exists_chosenSign_series_eq {P : TorusManifold} [ConnectedSpace P.carrier]
    (m : P.H) (d : P.Data P.basisH) (k : ℝ) :
    ∀ᶠ x in 𝓝 d.periods, ∃ d' : P.Data P.basisH, d'.periods = x ∧
      ∀ h, P.basisH.constr ℤ x h ≤ k → mapSeries (d'.relClass m) d'.chosenSign h =
        if P.basisH.constr ℤ d.periods h ≤ k + 1 then
          mapSeries (d.relClass m) d.chosenSign h else 0 :=
  P.eventually_exists_chosenSign_series_eq_ite
    (fun Q _ _ hx => Q.exists_data_of_connectedSpace Q.basisH hx) m d k
    fun hE => d.eventually_exists_persisted hE m k

end SeibergWitten.TorsionSide.TorusManifold.Data

end
