import Canon.Lemmas.Port.Knot.StandardTube
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation
import Mathlib.Data.Setoid.Partition
import Mathlib.Topology.NhdsSet

/-!
# The Seifert fibrations of the three-sphere

For coprime positive `p` and `q` the orbits of `u • (z₁, z₂) = (u ^ q z₁, u ^ p z₂)` form a
Seifert fibration of the sphere, assembled from two fibred solid tori.
-/

noncomputable section

open Set Topology

namespace Port

namespace SphereThree

/-- The first complex coordinate of a point of the sphere. -/
def firstCoord (x : SphereThree) : ℂ := ⟨x.1 0, x.1 1⟩

/-- The second complex coordinate of a point of the sphere. -/
def secondCoord (x : SphereThree) : ℂ := ⟨x.1 2, x.1 3⟩

/-- The point with the given complex coordinates. -/
def ofCoords (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) : SphereThree :=
  mk' !₂[a.re, a.im, b.re, b.im] (by
    simp only [Matrix.cons_val]
    rw [Complex.normSq_apply, Complex.normSq_apply] at h
    linear_combination h)

@[simp] lemma firstCoord_ofCoords (a b : ℂ) (h) : firstCoord (ofCoords a b h) = a := by
  simp [firstCoord, ofCoords, mk']

@[simp] lemma secondCoord_ofCoords (a b : ℂ) (h) : secondCoord (ofCoords a b h) = b := by
  simp [secondCoord, ofCoords, mk']

/-- The solid torus laid along the first coordinate circle, with the disc scaled by two. -/
def wideTube (s : SolidTorus) : SphereThree := standardTubeMap (s.1, 2 * (s.2 : ℂ))

lemma firstCoord_standardTubeMap (s : Circle × ℂ) :
    firstCoord (standardTubeMap s) = (s.1 : ℂ) / (Real.sqrt (1 + Complex.normSq s.2) : ℂ) := by
  apply Complex.ext <;>
    simp [firstCoord, standardTubeMap, mk', Complex.div_ofReal_re, Complex.div_ofReal_im]

end SphereThree

end Port
