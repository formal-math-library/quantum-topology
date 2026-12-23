/-
The model space of tunnels and collars.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The model space of tunnels and collars

Charts of tunnels and collar coordinates of boundary tori take values in Euclidean three-space.
-/

namespace Manifold3.TunnelFilling

/-- Euclidean three-space, in which tunnels and collars of tori are read. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

end Manifold3.TunnelFilling
