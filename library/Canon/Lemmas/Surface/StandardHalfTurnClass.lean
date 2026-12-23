/-
The half turn of the standard surface of genus `g` as an orientation-preserving diffeomorphism
whose mapping class has order two.
-/
import Canon.Lemmas.Surface.StandardHalfTurn
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.ClosedOriented
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.StandardSphereRotation
import Canon.Lemmas.Surface.TorusMappingClass

/-!
# The half turn of the standard surface as a mapping class

The standard surface `Surface.standard g` is a smooth surface in `ℝ³`, oriented by the gradient
of its equation.  The half turn `(x, y, z) ↦ (x, -y, -z)` about the first coordinate axis is a
linear isometry of `ℝ³` of determinant one that leaves the equation invariant, so its restriction
`Surface.Hyperelliptic.standardRot g` is an orientation-preserving diffeomorphism of the surface.
For `g ≥ 1` it reverses the direction of the boundary circle of a hole, so it is not homotopic to
the identity, and its mapping class has order two.  In genus zero the surface is the unit sphere
and the half turn is isotopic to the identity through rotations about the same axis: its mapping
class is trivial.  The mirror `(x, y, z) ↦ (x, y, -z)` is a diffeomorphism of the surface that
reverses the orientation.

## Main definitions and statements

* `Surface.Hyperelliptic.standardClosedOriented g`: the standard surface with the orientation by
  its outward normal, as a closed oriented surface of genus `g`.
* `Surface.Hyperelliptic.standardRotDiffeo g`: the half turn as a member of the group of
  orientation-preserving diffeomorphisms.
* `Surface.Hyperelliptic.not_homotopic_standardRot`: for `g ≥ 1` it is not homotopic to the
  identity.
* `Surface.Hyperelliptic.orderOf_mk_standardRot`: for `g ≥ 1` its mapping class has order two.
* `Surface.Hyperelliptic.mk_standardRot_zero`: in genus zero the mapping class of the half turn
  is trivial.
* `Surface.Hyperelliptic.standardMirror_notMem_diffeoGroup`: the mirror is not an
  orientation-preserving diffeomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace Hyperelliptic

/-! ### The half turn -/

/-- The half turn of the standard surface is the map `(x, y, z) ↦ (x, -y, -z)`. -/
theorem coe_standardRot (g : ℕ) (x : standard g) :
    (standardRot g x : EuclideanSpace ℝ (Fin 3)) = !₂[(x : EuclideanSpace ℝ (Fin 3)) 0,
      -(x : EuclideanSpace ℝ (Fin 3)) 1, -(x : EuclideanSpace ℝ (Fin 3)) 2] := rfl

/-- The half turn `standardRot g`, the restriction of the rotation of `ℝ³` written in
coordinates, is the half turn `Surface.standardHalfTurn g`, the restriction of a linear isometry
given by its signs. -/
theorem standardRot_eq_standardHalfTurn (g : ℕ) : standardRot g = standardHalfTurn g := by
  ext x : 1
  apply Subtype.ext
  rw [standardHalfTurn_val, coe_standardRot]

/-- **The half turn is an orientation-preserving diffeomorphism** of the standard surface of
genus `g`, smooth as a surface in `ℝ³` and oriented by the gradient of its equation. -/
theorem standardRot_mem_diffeoGroup (g : ℕ) :
    standardRot g ∈ diffeoGroup (standardOrientation g) (∅ : Set (standard g)) := by
  rw [standardRot_eq_standardHalfTurn]
  refine ⟨⟨⟨contMDiff_standardHalfTurn g, contMDiff_standardHalfTurn_symm g,
    preserves_standardHalfTurn g⟩, ?_⟩, Set.image_empty _⟩
  intro x hx
  rw [boundary_standard] at hx
  exact absurd hx (Set.notMem_empty x)

/-- The standard surface of genus `g` with the orientation by its outward normal, as a closed
oriented surface of genus `g`. -/
def standardClosedOriented (g : ℕ) : ClosedOriented (standard g) g :=
  ⟨standardOrientation g, isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩

/-- The orientation of `standardClosedOriented g` is the orientation by the outward normal. -/
theorem standardClosedOriented_orientation (g : ℕ) :
    (standardClosedOriented g).orientation = standardOrientation g := rfl

/-- The half turn `(x, y, z) ↦ (x, -y, -z)` of the standard surface of genus `g`, as a member of
its group of orientation-preserving diffeomorphisms. -/
def standardRotDiffeo (g : ℕ) :
    diffeoGroup (standardOrientation g) (∅ : Set (standard g)) :=
  ⟨standardRot g, standardRot_mem_diffeoGroup g⟩

/-- The member `standardRotDiffeo g` of the diffeomorphism group is the half turn. -/
theorem coe_standardRotDiffeo (g : ℕ) :
    ((standardRotDiffeo g : diffeoGroup (standardOrientation g) (∅ : Set (standard g))) :
      standard g ≃ₜ standard g) = standardRot g := rfl

/-- For positive genus the half turn of the standard surface is not homotopic to the identity:
it reverses the direction of the boundary circle of a hole, on which the angle around the centre
of the hole has degree one. -/
theorem not_homotopic_standardRot {g : ℕ} (hg : 1 ≤ g) :
    ¬ (standardRot g : C(standard g, standard g)).Homotopic (ContinuousMap.id (standard g)) := by
  rw [standardRot_eq_standardHalfTurn]
  exact not_homotopic_standardHalfTurn hg

/-- **The mapping class of the half turn has order two** for every genus `g ≥ 1`: the half turn
is its own inverse, and it is not isotopic to the identity because it is not homotopic to it. -/
theorem orderOf_mk_standardRot {g : ℕ} (hg : 1 ≤ g) :
    orderOf (QuotientGroup.mk ⟨standardRot g, standardRot_mem_diffeoGroup g⟩ :
      Mod (standardOrientation g) (∅ : Set (standard g))) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime ?_ ?_
  · rw [← QuotientGroup.mk_pow]
    refine (QuotientGroup.eq_one_iff _).2 ?_
    have h : (⟨standardRot g, standardRot_mem_diffeoGroup g⟩ :
        diffeoGroup (standardOrientation g) (∅ : Set (standard g))) ^ 2 = 1 := by
      apply Subtype.ext
      ext x : 1
      exact standardRot_standardRot g x
    rw [h]
    exact one_mem _
  · intro h
    have h1 : SmoothIsotopicThrough (𝓡 2) (diffeoGroup (standardOrientation g) ∅)
        (standardRot g) 1 := (QuotientGroup.eq_one_iff _).1 h
    exact not_homotopic_standardRot hg h1.homotopic

/-! ### Genus zero: the half turn of the sphere is isotopic to the identity -/

/-- The rotations of the sphere `standard 0` about the first axis are orientation-preserving
diffeomorphisms. -/
theorem sphereRot_mem_diffeoGroup (θ : ℝ) :
    sphereRot θ ∈ diffeoGroup (standardOrientation 0) (∅ : Set (standard 0)) := by
  refine ⟨⟨⟨contMDiff_sphereRot θ, contMDiff_sphereRot_symm θ, preserves_sphereRot θ⟩, ?_⟩,
    Set.image_empty _⟩
  intro x hx
  rw [boundary_standard] at hx
  exact absurd hx (Set.notMem_empty x)

/-- **On the sphere the half turn is isotopic to the identity**: the rotations by the angles
`π (1 - t)` about the same axis form a smooth isotopy from the half turn to the identity through
orientation-preserving diffeomorphisms. -/
theorem smoothIsotopicThrough_standardRot_zero :
    SmoothIsotopicThrough (𝓡 2) (diffeoGroup (standardOrientation 0) (∅ : Set (standard 0)))
      (standardRot 0) 1 := by
  refine ⟨fun t => sphereRot (Real.pi * (1 - t)), fun t => sphereRot_mem_diffeoGroup _,
    contMDiff_sphereRot_prod, ?_, ?_⟩
  · show sphereRot (Real.pi * (1 - 0)) = standardRot 0
    rw [sub_zero, mul_one, sphereRot_pi, standardRot_eq_standardHalfTurn]
  · show sphereRot (Real.pi * (1 - 1)) = 1
    rw [sub_self, mul_zero, sphereRot_zero]
    rfl

/-- **In genus zero the mapping class of the half turn is trivial**, in contrast with every
genus `g ≥ 1`. -/
theorem mk_standardRot_zero :
    (QuotientGroup.mk ⟨standardRot 0, standardRot_mem_diffeoGroup 0⟩ :
      Mod (standardOrientation 0) (∅ : Set (standard 0))) = 1 :=
  (QuotientGroup.eq_one_iff _).2 smoothIsotopicThrough_standardRot_zero

/-! ### The mirror -/

/-- **The mirror is not an orientation-preserving diffeomorphism**: the map
`(x, y, z) ↦ (x, y, -z)` is a diffeomorphism of the standard surface that reverses the
orientation, so it does not belong to `Surface.diffeoGroup`, whatever the set of marked
points. -/
theorem standardMirror_notMem_diffeoGroup (g : ℕ) (P : Set (standard g)) :
    standardMirror g ∉ diffeoGroup (standardOrientation g) P :=
  fun h => not_preserves_standardMirror g h.1.1.2.2

end Hyperelliptic

end Surface
