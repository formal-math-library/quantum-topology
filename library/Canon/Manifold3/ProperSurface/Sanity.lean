/-
Tests for properly embedded surfaces.
-/
import Canon.Manifold3.ProperSurface
import Canon.Lemmas.Manifold3.ProperSurface
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Knot.UnknotSpanningDisc
import Canon.Lemmas.Topology.DoubledPoint
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic

namespace Manifold3

namespace ProperSurfaceSanity

open Topology Set Metric
open scoped Manifold

variable {X : Type*} [TopologicalSpace X]

/-! ### Discs -/

/-- A properly embedded disc is a properly embedded surface. -/
theorem isProperSurface_of_isProperDisc {D : Set X} (h : IsProperDisc D) : IsProperSurface D :=
  Manifold3.isProperSurface_of_isProperDisc h

/-- The properly embedded discs are the properly embedded surfaces that are closed discs. -/
theorem isProperDisc_iff_isProperSurface {D : Set X} :
    IsProperDisc D ↔ IsProperSurface D ∧ Nonempty (↥{z : ℂ | ‖z‖ ≤ 1} ≃ₜ ↥D) := by
  have h : closedBall (0 : ℂ) 1 = {z : ℂ | ‖z‖ ≤ 1} := by ext z; simp
  rw [Manifold3.isProperDisc_iff_isProperSurface]
  exact and_congr_right fun _ =>
    ⟨fun ⟨e⟩ => ⟨(Homeomorph.setCongr h).symm.trans e⟩,
      fun ⟨e⟩ => ⟨(Homeomorph.setCongr h).trans e⟩⟩

/-- The meridian disc `D² × {1}` of the solid torus `D² × S¹` is a properly embedded surface. -/
theorem isProperSurface_solidTorus_meridianDisc :
    IsProperSurface {p : ↥{z : ℂ | ‖z‖ ≤ 1} × Circle | p.2 = 1} := by
  have h : closedBall (0 : ℂ) 1 = {z : ℂ | ‖z‖ ≤ 1} := by ext z; simp
  exact h ▸ isProperSurface_of_isProperDisc SolidTorus.isProperDisc_spanningDisc

/-- The spanning disc of the unknot: in the exterior of the standard tube around the great circle
of the 3-sphere, the points with `x₃ = 0` and `x₂ > 0` form a properly embedded surface. -/
theorem isProperSurface_unknot_spanningDisc :
    IsProperSurface {y : (Knot.SphereTube.tube 0).exterior | y.1.1 3 = 0 ∧ 0 < y.1.1 2} :=
  isProperSurface_of_isProperDisc Knot.SphereTube.isEssentialDisc_spanningDisc.1

/-! ### Closed surfaces -/

/-- The unit sphere of `ℝ³` is a properly embedded surface: a closed surface in a manifold
without boundary. -/
theorem isProperSurface_sphere :
    IsProperSurface {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = {x | ‖x‖ = 1} := by ext x; simp
  rw [← h]
  refine isProperSurface_of_forall_exists_chart (isCompact_sphere 0 1)
    (fun p => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) p, mem_chart_source _ p⟩) ?_
  rw [TopManifold.boundary_euclideanSpace]
  exact disjoint_empty _

/-- A level torus `T² × {t}` with `0 < t < 1` of the thickened torus `T² × [0, 1]` is a properly
embedded surface: a closed surface in the interior of a manifold with boundary. -/
theorem isProperSurface_torus_level {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    IsProperSurface {p : (Circle × Circle) × unitInterval | p.2 = t} := by
  let e : ↥{p : (Circle × Circle) × unitInterval | p.2 = t} ≃ₜ Circle × Circle :=
    { toFun := fun q => q.1.1
      invFun := fun x => ⟨(x, t), rfl⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl q.2.symm)
      right_inv := fun x => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  have hc : IsCompact {p : (Circle × Circle) × unitInterval | p.2 = t} :=
    (isClosed_eq continuous_snd continuous_const).isCompact
  refine isProperSurface_of_forall_exists_chart hc (fun p => ?_) ?_
  · obtain ⟨ψ, hψ⟩ := TopManifold.exists_chart_circle_prod_circle (e p)
    exact ⟨e.transOpenPartialHomeomorph ψ, hψ⟩
  · rw [TopManifold.boundary_torus_prod_unitInterval, disjoint_left]
    rintro p hp (h | h)
    · exact h0 (hp ▸ h)
    · exact h1 (hp ▸ h)

/-- The empty set is a properly embedded surface. -/
theorem isProperSurface_empty : IsProperSurface (∅ : Set X) :=
  Manifold3.isProperSurface_empty

/-- The surface need not be connected: the union of two disjoint properly embedded surfaces of a
Hausdorff space is a properly embedded surface. -/
theorem isProperSurface_union [T2Space X] {S₁ S₂ : Set X} (h₁ : IsProperSurface S₁)
    (h₂ : IsProperSurface S₂) (hd : Disjoint S₁ S₂) : IsProperSurface (S₁ ∪ S₂) :=
  h₁.union h₂ hd

/-! ### Change of the ambient space -/

/-- The image of a set under a homeomorphism of the ambient space is a properly embedded surface
if and only if the set is. -/
theorem isProperSurface_image_iff {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) {S : Set X} :
    IsProperSurface (e '' S) ↔ IsProperSurface S :=
  Manifold3.isProperSurface_image_iff e

/-! ### Surfaces that are not properly embedded -/

/-- A nonempty properly embedded surface does not lie in the boundary of the ambient space. -/
theorem not_isProperSurface_of_subset_boundary {S : Set X} (hS : S.Nonempty)
    (hSB : S ⊆ TopManifold.boundary 3 X) : ¬ IsProperSurface S :=
  Manifold3.not_isProperSurface_of_subset_boundary hS hSB

/-- The unit disc of the bounding plane of the closed half-space is a compact surface, but it is
not properly embedded: all of it lies in the boundary, not only its boundary circle. -/
theorem not_isProperSurface_halfSpace_disc :
    ¬ IsProperSurface {x : EuclideanHalfSpace 3 | x.1 0 = 0 ∧ x.1 1 ^ 2 + x.1 2 ^ 2 ≤ 1} := by
  refine not_isProperSurface_of_subset_boundary ⟨⟨0, by simp⟩, by simp⟩ fun x hx => ?_
  rw [TopManifold.boundary_halfSpace]
  exact hx.1

/-- An end `T² × {0}` of the thickened torus `T² × [0, 1]` is not properly embedded: it lies in
the boundary. -/
theorem not_isProperSurface_torus_end :
    ¬ IsProperSurface {p : (Circle × Circle) × unitInterval | p.2 = 0} := by
  refine not_isProperSurface_of_subset_boundary ⟨((1, 1), 0), rfl⟩ fun p hp => ?_
  rw [TopManifold.boundary_torus_prod_unitInterval]
  exact Or.inl hp

/-- The flat unit disc `x₂ = 0`, `x₀² + x₁² ≤ 1` of `ℝ³` is a compact surface, but it is not
properly embedded: its boundary circle does not lie on the boundary of `ℝ³`, which is empty. -/
theorem not_isProperSurface_flatDisc :
    ¬ IsProperSurface {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  obtain ⟨f, hf, hr⟩ := exists_isEmbedding_range_eq_flatDisc
  rw [← hr, isProperSurface_range_iff hf, TopManifold.boundary_euclideanSpace, preimage_empty]
  intro h
  have h1 : (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) ∈
      ({z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) := by simp
  rw [← h] at h1
  exact h1

/-! ### Sets that are not compact surfaces -/

/-- The plane `x₂ = 0` of `ℝ³` is a surface without boundary in a manifold without boundary, but
it is not compact. -/
theorem not_isProperSurface_plane :
    ¬ IsProperSurface {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} := by
  rintro ⟨hc, -⟩
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  have h1 : EuclideanSpace.single (0 : Fin 3) (|r| + 1) ∈
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} := by
    simp [EuclideanSpace.single]
  have h2 := hr h1
  rw [mem_closedBall_zero_iff, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h2
  linarith [le_abs_self r]

/-- A point is not a surface. -/
theorem not_isProperSurface_singleton (p : X) : ¬ IsProperSurface ({p} : Set X) := by
  rintro ⟨-, -, hch, -⟩
  obtain ⟨Φ, hΦ⟩ := hch ⟨p, rfl⟩
  obtain ⟨y, hy, hlt⟩ := EuclideanHalfSpace.exists_lt_of_isOpen Φ.open_target (Φ.map_source hΦ)
  have h1 : Φ.symm y = ⟨p, rfl⟩ := Subtype.ext (Φ.symm y).2
  have h2 : y = Φ ⟨p, rfl⟩ := by rw [← h1, Φ.right_inv hy]
  rw [h2] at hlt
  exact lt_irrefl _ hlt

/-- The closed unit ball of `ℝ³` is compact and Hausdorff, but it is not a surface: its dimension
is `3`. -/
theorem not_isProperSurface_closedBall :
    ¬ IsProperSurface {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1} := by
  have h : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = {x | ‖x‖ ≤ 1} := by ext x; simp
  rw [← h]
  rintro ⟨-, -, hch, -⟩
  obtain ⟨Φ, hΦ⟩ := hch ⟨0, by simp⟩
  have h0 : (⟨0, by simp⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈
      (TopManifold.closedBallInteriorChart 3).source := by
    rw [TopManifold.closedBallInteriorChart_source]
    simp
  have h := Brouwer.finrank_eq_of_mem_source (𝓡 3) (𝓡∂ 2)
    (TopManifold.closedBallInteriorChart 3) Φ h0 hΦ
  simp at h

/-- The sphere with a doubled point is not a surface in itself.  It is the quotient of two copies
of the unit sphere of `ℝ³` in which every point other than `N` is identified with its twin; it is
compact and locally homeomorphic to the plane, but it is not Hausdorff. -/
theorem not_isProperSurface_doubledPoint (N : ↥{x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1})
    (s : Setoid (↥{x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} × Bool))
    (hs : ∀ p q, s p q ↔ p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ≠ N)) :
    ¬ IsProperSurface {_p : Quotient s | True} := by
  obtain rfl : s = doubledPointSetoid _ N := Setoid.ext hs
  rintro ⟨-, ht, -⟩
  have hS : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} = sphere 0 1 := by ext x; simp
  have hconn : ConnectedSpace ↥{x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} :=
    isConnected_iff_connectedSpace.mp (by
      rw [hS]
      exact isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one)
  have ht' : T2Space ↥(univ : Set (DoubledPoint ↥{x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} N)) :=
    ht
  refine DoubledPoint.not_t2Space (N := N) (fun hN => ?_) (Homeomorph.Set.univ _).t2Space
  have h1 : ({N} : Set ↥{x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1}) = univ :=
    IsClopen.eq_univ ⟨isClosed_singleton, hN⟩ (singleton_nonempty N)
  have hN1 : ‖(N : EuclideanSpace ℝ (Fin 3))‖ = 1 := N.2
  have h2 : (⟨-(N : EuclideanSpace ℝ (Fin 3)), by simpa using hN1⟩ :
      ↥{x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1}) ∈ ({N} : Set _) := h1 ▸ mem_univ _
  have h3 := congrArg Subtype.val (mem_singleton_iff.mp h2)
  have h4 : (N : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have h5 : (2 : ℝ) • (N : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h3]
      simp
    simpa using h5
  rw [h4, norm_zero] at hN1
  exact zero_ne_one hN1

/-! ### The surface and its boundary -/

/-- A properly embedded surface meets the boundary of the ambient space in a closed subset of the
surface that contains no chart domain: in a chart, it is the part on the bounding line. -/
theorem mem_boundary_iff_of_isProperSurface {S : Set X} (h : IsProperSurface S)
    (Φ : OpenPartialHomeomorph ↥S (EuclideanHalfSpace 2)) {p : ↥S} (hp : p ∈ Φ.source) :
    (p : X) ∈ TopManifold.boundary 3 X ↔ (Φ p).1 0 = 0 := by
  rw [← TopManifold.mem_boundary_iff_of_mem_source Φ hp, ← h.2.2.2]
  rfl

/-- In an ambient manifold without boundary a properly embedded surface is a closed surface: each
of its points has a neighbourhood homeomorphic to an open subset of the plane. -/
theorem exists_chart_of_boundary_eq_empty {S : Set X} (h : IsProperSurface S)
    (hX : TopManifold.boundary 3 X = ∅) (p : ↥S) :
    ∃ ψ : OpenPartialHomeomorph ↥S (EuclideanSpace ℝ (Fin 2)), p ∈ ψ.source := by
  obtain ⟨Φ, hΦ⟩ := h.2.2.1 p
  have hpos : ∀ q ∈ Φ.source, 0 < (Φ q).1 0 := fun q hq => by
    refine lt_of_le_of_ne (Φ q).2 fun h0 => ?_
    have := (mem_boundary_iff_of_isProperSurface h Φ hq).mpr h0.symm
    rw [hX] at this
    exact this
  refine ⟨Φ.trans (EuclideanHalfSpace.expChart 2).symm, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hΦ, hpos p hΦ⟩

end ProperSurfaceSanity

end Manifold3
