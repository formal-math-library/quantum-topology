import Canon.AlgebraicTopology.StableHomotopy.Equivariant

/-!
# The action of a group element as a map of spectra

An element `g` of `G` acts on every space of a naive `G`-spectrum by a pointed map that commutes
with the structure maps: a map of the underlying spectra.
-/

universe u

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The action of an element `g` of `G` on a naive `G`-spectrum, as a map of the underlying
spectra. -/
def actMap (X : GSpectrum.{u} G) (g : G) : X.toSequentialSpectrum ⟶ X.toSequentialSpectrum where
  app n := ⟨X.act n g, (X.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩
  app_base n := X.act_base n g
  app_structMap n t x := X.act_structMap n g t x

end GSpectrum
