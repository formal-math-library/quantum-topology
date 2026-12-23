import Canon.Lemmas.Manifold3.EightResolution.Stage
import Canon.Published3.Manifold3.BrieskornWeight

/-!
# The weights of the singularity `E₈`

## Main results

* `Published3.Links.weight_eq_brieskornWeight`
-/

namespace Published3.Links

/-- The weights `15`, `10`, `6` of the resolution of the singularity `E₈` are those of the Brieskorn
polynomial `x² + y³ + z⁵`. -/
theorem weight_eq_brieskornWeight :
    Manifold3.EightResolution.weight = brieskornWeight ![2, 3, 5] := by
  decide

end Published3.Links
