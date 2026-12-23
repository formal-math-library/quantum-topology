import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# The setting of the proof of Property R

A sphere in zero surgery on a smooth knot, given with a collar, that meets the open solid torus of
the surgery in meridian discs; it is reducing when it bounds no ball. Its trace in the complement
of the knot is the union of finitely many half open annuli near the knot and of a compact planar
piece.

## Main definitions

* `Canon.PropertyR.SurgerySphere`, `Canon.PropertyR.SurgerySphere.planar`
* `Canon.PropertyR.SurgerySphere.IsReducing`, `Canon.PropertyR.SurgerySphere.IsMinimal`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR

/-- A collared sphere in zero surgery on a knot, meeting the new solid torus in the meridian discs
over finitely many points of its core. -/
structure SurgerySphere (K : Knot) where
  /-- The manifold given by zero surgery. -/
  surgered : ClosedOrientedManifold 3
  /-- The Seifert framed tube about the knot. -/
  tube : Circle × ℂ → SphereThree
  /-- The new solid torus. -/
  newTube : Circle × ℂ → surgered.carrier
  /-- The identification of the complements of the two cores. -/
  map : SphereThree → surgered.carrier
  seifert : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage tube
  gluing : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) surgered.orientation
    (fun _ : Unit => tube) (fun _ => newTube) map
  /-- The sphere, with a collar. -/
  collar : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → surgered.carrier
  collar_isOpenEmbedding : IsOpenEmbedding collar
  collar_isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar
  /-- The points of the new core at which the sphere meets it. -/
  marks : Finset Circle
  newTube_mem_iff : ∀ z w, newTube (z, w) ∈ range (fun x => collar (x, 0)) ↔ z ∈ marks

namespace SurgerySphere

variable {K : Knot} (S : SurgerySphere K)

/-- The sphere. -/
def carrier : Set S.surgered.carrier := range fun x => S.collar (x, 0)

/-- The trace of the sphere in the complement of the knot. -/
def planar : Set SphereThree := (coreCircle S.tube)ᶜ ∩ S.map ⁻¹' S.carrier

/-- The complement of the knot is open. -/
theorem isOpen_compl_core : IsOpen (coreCircle S.tube)ᶜ :=
  (isCompact_range (S.seifert.1.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl

/-- The sphere bounds no ball. -/
def IsReducing : Prop := ¬ BoundsBall S.carrier

/-- A reducing sphere, and no reducing sphere for the knot meets the new solid torus in fewer
discs. -/
def IsMinimal : Prop :=
  S.IsReducing ∧ ∀ S' : SurgerySphere K, S'.IsReducing → S.marks.card ≤ S'.marks.card

/-- About the knot the trace is the union of the half open annuli over the marks. -/
theorem tube_mem_planar_iff (z u : Circle) {r : ℝ} (hr : 0 < r) :
    S.tube (z, (r : ℂ) * u) ∈ S.planar ↔ u ∈ S.marks := by
  have hne : (r : ℂ) * u ≠ 0 := mul_ne_zero (mod_cast hr.ne') (Circle.coe_ne_zero u)
  have hcore : S.tube (z, (r : ℂ) * u) ∉ coreCircle S.tube := by
    rintro ⟨w, hw⟩
    exact hne (congrArg Prod.snd (S.seifert.1.isOpenEmbedding.injective hw)).symm
  have hmap : S.map (S.tube (z, (r : ℂ) * u)) = S.newTube (u, (r : ℂ) * z) :=
    (S.gluing.gluing () z _ hne).trans (congrArg S.newTube (by
      simp [exchangeCircles, Complex.arg_real_mul _ hr, Circle.exp_arg, abs_of_pos hr,
        Circle.norm_coe]))
  rw [← S.newTube_mem_iff u ((r : ℂ) * z)]
  simp only [planar, mem_inter_iff, mem_compl_iff, mem_preimage, hcore, not_false_eq_true,
    true_and, hmap, carrier]

/-- A reducing sphere gives a minimal one. -/
theorem IsReducing.exists_isMinimal {S : SurgerySphere K} (hS : S.IsReducing) :
    ∃ S' : SurgerySphere K, S'.IsMinimal := by
  classical
  have h : ∃ n, ∃ S' : SurgerySphere K, S'.IsReducing ∧ S'.marks.card = n := ⟨_, S, hS, rfl⟩
  obtain ⟨S', hred, hS'⟩ := Nat.find_spec h
  exact ⟨S', hred, fun T hT => hS' ▸ Nat.find_le ⟨T, hT, rfl⟩⟩

end SurgerySphere

end Canon.PropertyR
