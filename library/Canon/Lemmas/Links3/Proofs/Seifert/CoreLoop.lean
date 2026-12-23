import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.CableLevel
import Canon.Published3.Seifert.FibreClass

/-!
# The core of a fibred solid torus

Some proofs use their own closed curve `Manifold3.SeifertFibration.coreLoop V` along the core of a
fibred solid torus `V` in a Seifert fibred space.  It is the official one.
-/

namespace Published3.Links.Seifert

/-- **Core of a fibred solid torus.** The closed curve of the proofs along the core of a fibred
solid torus is the official one. -/
theorem coreLoop_eq {M : Type*} [TopologicalSpace M] {S : Manifold3.SeifertFibration M}
    (V : S.FibredTube) :
    Manifold3.SeifertFibration.coreLoop V = Published3.Seifert.coreLoop V :=
  rfl

end Published3.Links.Seifert
