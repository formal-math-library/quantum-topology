/-
The Poincaré homology sphere as a quotient of the unit quaternions.
-/
import Canon.Lemmas.Quaternion.BinaryIcosahedral
import Canon.Lemmas.Manifold3.SphereQuotient

/-!
# The Poincaré homology sphere

The Poincaré homology sphere is the orbit space of the three-sphere of unit quaternions under
left multiplication by the binary icosahedral group, a perfect group of order `120`. It is a
closed connected three-manifold whose fundamental group is isomorphic to that group; so its
first homology (the abelianised fundamental group) vanishes, while the manifold is neither
simply connected nor homeomorphic to the three-sphere.

## Main definitions

* `Manifold3.PoincareSphere`: the orbit space, with its quotient topology and its charted space
  structure over `EuclideanSpace ℝ (Fin 3)`.
* `Manifold3.PoincareSphere.mk`: the orbit projection from the unit quaternions.

## Main results

* `Manifold3.PoincareSphere.nonempty_fundamentalGroup_mulEquiv`: the fundamental group at every
  base point is isomorphic to the binary icosahedral group.
* `Manifold3.PoincareSphere.card_fundamentalGroup`: the fundamental group has order `120`.
* `Manifold3.PoincareSphere.subsingleton_abelianization_fundamentalGroup`: the abelianised
  fundamental group is trivial.
* `Manifold3.PoincareSphere.not_simplyConnectedSpace`,
  `Manifold3.PoincareSphere.not_nonempty_homeomorph_sphere`: the Poincaré sphere is not simply
  connected, and not homeomorphic to the three-sphere.
-/

open Metric Set
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The Poincaré homology sphere: the orbit space of the unit quaternions under left
multiplication by the binary icosahedral group. -/
def PoincareSphere : Type :=
  SphereQuotient Quaternion.binaryIcosahedral

namespace PoincareSphere

/-- The quotient topology of the Poincaré sphere. -/
instance instTopologicalSpace : TopologicalSpace PoincareSphere :=
  inferInstanceAs (TopologicalSpace (SphereQuotient Quaternion.binaryIcosahedral))

/-- The charted space structure of the Poincaré sphere, modelled on three-dimensional Euclidean
space. -/
instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) PoincareSphere :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3))
    (SphereQuotient Quaternion.binaryIcosahedral))

/-- The Poincaré sphere is Hausdorff. -/
instance instT2Space : T2Space PoincareSphere :=
  inferInstanceAs (T2Space (SphereQuotient Quaternion.binaryIcosahedral))

/-- The Poincaré sphere is compact. -/
instance instCompactSpace : CompactSpace PoincareSphere :=
  inferInstanceAs (CompactSpace (SphereQuotient Quaternion.binaryIcosahedral))

/-- The Poincaré sphere is connected. -/
instance instConnectedSpace : ConnectedSpace PoincareSphere :=
  inferInstanceAs (ConnectedSpace (SphereQuotient Quaternion.binaryIcosahedral))

/-- The Poincaré sphere is path connected. -/
instance instPathConnectedSpace : PathConnectedSpace PoincareSphere :=
  inferInstanceAs (PathConnectedSpace (SphereQuotient Quaternion.binaryIcosahedral))

/-- The Poincaré sphere is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology PoincareSphere :=
  inferInstanceAs (SecondCountableTopology (SphereQuotient Quaternion.binaryIcosahedral))

/-- The Poincaré sphere is an analytic manifold. -/
instance isManifold : IsManifold (𝓡 3) ω PoincareSphere :=
  inferInstanceAs (IsManifold (𝓡 3) ω (SphereQuotient Quaternion.binaryIcosahedral))

/-- The Poincaré sphere is a manifold without boundary. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡 3) PoincareSphere :=
  inferInstance

/-- The orbit projection from the unit quaternions to the Poincaré sphere. -/
def mk (x : sphere (0 : ℍ[ℝ]) 1) : PoincareSphere :=
  SphereQuotient.mk Quaternion.binaryIcosahedral x

/-- The orbit projection onto the Poincaré sphere is surjective. -/
theorem mk_surjective : Function.Surjective mk :=
  SphereQuotient.mk_surjective Quaternion.binaryIcosahedral

/-- Two unit quaternions have the same image in the Poincaré sphere if and only if the second
is the first multiplied on the left by an element of the binary icosahedral group. -/
theorem mk_eq_mk_iff {x y : sphere (0 : ℍ[ℝ]) 1} :
    mk x = mk y ↔ ∃ g ∈ Quaternion.binaryIcosahedral, y = g * x :=
  SphereQuotient.mk_eq_mk_iff Quaternion.binaryIcosahedral

/-- The orbit projection onto the Poincaré sphere is a covering map. -/
theorem isCoveringMap_mk : IsCoveringMap mk :=
  SphereQuotient.isCoveringMap_mk Quaternion.binaryIcosahedral

/-- Every fibre of the orbit projection onto the Poincaré sphere has `120` points. -/
theorem card_fiber_mk (P : PoincareSphere) : Nat.card (mk ⁻¹' {P}) = 120 :=
  (SphereQuotient.card_fiber_mk Quaternion.binaryIcosahedral P).trans
    Quaternion.card_binaryIcosahedral

/-- The fundamental group of the Poincaré sphere, at every base point, is isomorphic to the
binary icosahedral group. -/
theorem nonempty_fundamentalGroup_mulEquiv (P : PoincareSphere) :
    Nonempty (FundamentalGroup PoincareSphere P ≃* Quaternion.binaryIcosahedral) :=
  SphereQuotient.nonempty_fundamentalGroup_mulEquiv Quaternion.binaryIcosahedral P

/-- The fundamental group of the Poincaré sphere has order `120`. -/
theorem card_fundamentalGroup (P : PoincareSphere) :
    Nat.card (FundamentalGroup PoincareSphere P) = 120 :=
  (SphereQuotient.card_fundamentalGroup Quaternion.binaryIcosahedral P).trans
    Quaternion.card_binaryIcosahedral

/-- The fundamental group of the Poincaré sphere is not trivial. -/
instance nontrivial_fundamentalGroup (P : PoincareSphere) :
    Nontrivial (FundamentalGroup PoincareSphere P) := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv P
  exact e.toEquiv.nontrivial

/-- The abelianised fundamental group of the Poincaré sphere is trivial: the Poincaré sphere
has vanishing first homology. -/
instance subsingleton_abelianization_fundamentalGroup (P : PoincareSphere) :
    Subsingleton (Abelianization (FundamentalGroup PoincareSphere P)) := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv P
  exact (MulEquiv.abelianizationCongr e).toEquiv.subsingleton

/-- The Poincaré sphere is not simply connected. -/
theorem not_simplyConnectedSpace : ¬ SimplyConnectedSpace PoincareSphere := by
  intro h
  have h1 : Quaternion.binaryIcosahedral = ⊥ :=
    (SphereQuotient.simplyConnectedSpace_iff Quaternion.binaryIcosahedral).1 h
  have h2 := Quaternion.card_binaryIcosahedral
  rw [h1] at h2
  simp at h2

/-- The Poincaré sphere is not homeomorphic to the three-sphere. -/
theorem not_nonempty_homeomorph_sphere :
    ¬ Nonempty (PoincareSphere ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  intro h
  have h1 : Quaternion.binaryIcosahedral = ⊥ :=
    (SphereQuotient.nonempty_homeomorph_sphere_iff Quaternion.binaryIcosahedral).1 h
  have h2 := Quaternion.card_binaryIcosahedral
  rw [h1] at h2
  simp at h2

end PoincareSphere

end Manifold3

end
