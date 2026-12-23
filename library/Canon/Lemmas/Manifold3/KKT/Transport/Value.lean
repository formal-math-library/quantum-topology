/-
The ingredients of a value of the configuration space invariant go along diffeomorphisms.
-/
import Canon.Lemmas.Manifold3.KKT.Assembly
import Canon.Lemmas.Manifold3.KKT.Transport.FramingNumber
import Canon.Lemmas.Manifold3.KKT.Transport.Integral

/-!
# Values under diffeomorphisms

An orientation-preserving diffeomorphism carries the Pontryagin number of a framing and the
series of a form on pairs of points, which is the transport asked by the assembly of the
invariance of the corrected series.

## Main results

* `Manifold3.KKT.hasTransport`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Pontryagin numbers at infinity and configuration series go along every orientation-preserving
diffeomorphism. -/
theorem hasTransport (M N : BordismB.ClosedOrientedManifold 3) : HasTransport M N :=
  fun Φ hΦ => ⟨fun _ _ _ _ hp => hp.image Φ hΦ,
    fun _ _ hZ => isConfigurationSeries_formImage Φ hΦ hZ⟩

end Manifold3.KKT

end
