import Mathlib.Algebra.Algebra.Defs
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Zariski topology on points, and the rank over the centre

For a commutative algebra `Z` over a field, the algebra maps `Z → k` give maximal ideals, hence
carry a Zariski topology. For a ring `A`, the rank over the centre is the dimension of `A`
tensored with the fractions of the centre.
-/

namespace Canon

open TensorProduct

variable {k Z : Type*} [Field k] [CommRing Z] [Algebra k Z]

/-- The maximal ideal cut out by a `k`-valued point of `Z`: its kernel. -/
noncomputable def toMaximalSpectrum (τ : Z →ₐ[k] k) : MaximalSpectrum Z :=
  ⟨RingHom.ker τ.toRingHom,
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k Z c, τ.commutes c⟩⟩

variable (k Z)

/-- The Zariski topology on the `k`-valued points of `Z`, pulled back from the maximal spectrum
along the map that sends a point to its kernel.


-/
@[instance_reducible]
noncomputable def zariskiTopology : TopologicalSpace (Z →ₐ[k] k) :=
  TopologicalSpace.induced toMaximalSpectrum inferInstance

/-- The rank of a ring over its centre `C`: the dimension of `Q ⊗ A` over `Q`, where `Q` is the
ring of fractions of `C`.


-/
noncomputable def rankOverCenter (A : Type*) [Ring A] : Cardinal :=
  Module.rank (FractionRing (Subring.center A))
    (FractionRing (Subring.center A) ⊗[Subring.center A] A)

end Canon
