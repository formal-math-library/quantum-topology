import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.HeegaardFloer.AngleTorus

/-!
# The torus of two angles is a Riemann surface

The instance that makes `HeegaardFloer.AngleTorus`, the product of two circles with the complex
coordinate `x + i y` of its two angles, a Riemann surface in the sense of `RiemannSurface`, and
its connectedness.
-/

/-- The torus of two angles is a Riemann surface. -/
instance HeegaardFloer.AngleTorus.riemannSurface : RiemannSurface HeegaardFloer.AngleTorus where

/-- The torus of two angles is connected. -/
instance HeegaardFloer.AngleTorus.connectedSpace : ConnectedSpace HeegaardFloer.AngleTorus :=
  inferInstanceAs (ConnectedSpace (Circle × Circle))
