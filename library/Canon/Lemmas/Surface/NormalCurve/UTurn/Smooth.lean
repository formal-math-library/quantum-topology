/-
A smooth regular path of the open triangle is a smooth regular path of the surface.
-/
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Canon.Lemmas.QuantumTrace.TriangleCurve
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Paths of the open triangle, pushed to the surface

The U-turn move replaces an arc of a curve of a triangulated surface by a new arc which is
written down in barycentric coordinates in the triangle of a face.  This file shows that such an
arc is a smooth regular arc of the surface: the face maps of a smooth ideal triangulation
(`Surface.IdealTriangulation.IsSmooth`) are smooth immersions of the open triangle.

A path `N` in barycentric coordinates is read in the plane through `Surface.triangleToPlane`;
near a point of the open triangle the face map is the plane face map given by the smoothness of
the triangulation, which is smooth there with an injective differential, and the plane path has
a nonzero velocity where `N` has one, because the barycentric coordinates of `N` add up to one.

## Main statements

* `Surface.deriv_triangleToPlane_ne_zero`: the plane path of a regular path of the plane of
  barycentric coordinates is regular.
* `Surface.IdealTriangulation.IsSmooth.contMDiffAt_of_eq_faceMap`: a smooth path of the open
  triangle, pushed to the surface by a face map, is smooth, and regular where the path is.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace Surface

/-- The plane coordinates of a smooth path in barycentric coordinates form a smooth path of the
plane. -/
theorem contDiffAt_triangleToPlane_comp {N : ℝ → Fin 3 → ℝ} {s : ℝ} (hN : ContDiffAt ℝ ∞ N s) :
    ContDiffAt ℝ ∞ (fun s' => triangleToPlane (N s')) s := by
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact contDiffAt_pi.1 hN 1
  · exact contDiffAt_pi.1 hN 2

/-- The velocity of the plane coordinates of a path in barycentric coordinates: its two
coordinates are the derivatives of the barycentric coordinates `1` and `2`. -/
theorem deriv_triangleToPlane_comp {N : ℝ → Fin 3 → ℝ} {s : ℝ} (hN : DifferentiableAt ℝ N s) :
    deriv (fun s' => triangleToPlane (N s')) s = triangleToPlane (deriv N s) := by
  have hP : DifferentiableAt ℝ (fun s' => triangleToPlane (N s')) s := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact differentiableAt_pi.1 hN 1
    · exact differentiableAt_pi.1 hN 2
  have key : ∀ i : Fin 2, HasDerivAt (fun s' => triangleToPlane (N s') i)
      (deriv (fun s' => triangleToPlane (N s')) s i) s := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      hP.hasDerivAt
  have hNi : ∀ i : Fin 3, HasDerivAt (fun s' => N s' i) (deriv N s i) s :=
    hasDerivAt_pi.1 hN.hasDerivAt
  ext i
  fin_cases i
  · exact (key 0).unique (hNi 1)
  · exact (key 1).unique (hNi 2)

/-- A path in barycentric coordinates whose coordinates add up to one near a time at which its
velocity is not zero has plane coordinates with nonzero velocity at that time. -/
theorem deriv_triangleToPlane_ne_zero {N : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hN : DifferentiableAt ℝ N s) (hsum : ∀ᶠ s' in 𝓝 s, N s' 0 + N s' 1 + N s' 2 = 1)
    (hd : deriv N s ≠ 0) : deriv (fun s' => triangleToPlane (N s')) s ≠ 0 := by
  intro h0
  rw [deriv_triangleToPlane_comp hN] at h0
  have hNi : ∀ i : Fin 3, HasDerivAt (fun s' => N s' i) (deriv N s i) s :=
    hasDerivAt_pi.1 hN.hasDerivAt
  have h1 : deriv N s 1 = 0 := congrFun (congrArg (WithLp.ofLp) h0) 0
  have h2 : deriv N s 2 = 0 := congrFun (congrArg (WithLp.ofLp) h0) 1
  have hs : HasDerivAt (fun s' => N s' 0 + N s' 1 + N s' 2)
      (deriv N s 0 + deriv N s 1 + deriv N s 2) s := ((hNi 0).add (hNi 1)).add (hNi 2)
  have hs' : HasDerivAt (fun s' => N s' 0 + N s' 1 + N s' 2) 0 s :=
    (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hsum
  have h3 := hs.unique hs'
  apply hd
  funext i
  fin_cases i
  · change deriv N s 0 = 0
    linarith
  · exact h1
  · exact h2

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **The face maps of a smooth ideal triangulation are immersions of the open triangle.**  Let
`N` be a path in barycentric coordinates which is smooth at the time `s`, where it is a point of
the open triangle, and let `ν` be a path of the surface which near `s` is the image of `N` under
the face map of the face `g`.  Then `ν` is smooth at `s`, and its velocity at `s` is not zero if
that of `N` is not zero. -/
theorem IsSmooth.contMDiffAt_of_eq_faceMap {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) (g : F) {N : ℝ → Fin 3 → ℝ} {ν : ℝ → S} {s : ℝ}
    (hN : ContDiffAt ℝ ∞ N s) (hpos : ∀ i, 0 < N s i)
    (hν : ∀ᶠ s' in 𝓝 s, ∃ h : N s' ∈ idealTriangle, ν s' = lam.faceMap g ⟨N s', h⟩) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ν s ∧
      (deriv N s ≠ 0 → mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ν s ≠ 0) := by
  obtain ⟨_, hG⟩ := h
  obtain ⟨G, hG1, hG2, hG3⟩ := hG g
  set T : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle with hT
  -- the path, read in the plane
  set P : ℝ → EuclideanSpace ℝ (Fin 2) := fun s' => triangleToPlane (N s') with hP
  have hPd : ContDiffAt ℝ ∞ P s := contDiffAt_triangleToPlane_comp hN
  obtain ⟨hNs, -⟩ := hν.self_of_nhds
  have hPs : planeToTriangle (P s) = N s := planeToTriangle_triangleToPlane hNs
  have hPpos : ∀ i, 0 < planeToTriangle (P s) i := by
    rw [hPs]
    exact hpos
  have hnhds : T ∈ 𝓝 (P s) :=
    Filter.mem_of_superset (isOpen_planeToTriangle_pos.mem_nhds hPpos)
      fun _ hp => planeToTriangle_mem_of_pos hp
  -- near `s` the path of the surface is the plane face map along the plane path
  have hev : ν =ᶠ[𝓝 s] G ∘ P := by
    filter_upwards [hν] with s' hs'
    obtain ⟨hs', hνs'⟩ := hs'
    have hpl : planeToTriangle (P s') = N s' := planeToTriangle_triangleToPlane hs'
    have hmem : planeToTriangle (P s') ∈ idealTriangle := by
      rw [hpl]
      exact hs'
    rw [hνs', Function.comp_apply, hG1 _ hmem]
    exact congrArg (lam.faceMap g) (Subtype.ext hpl.symm)
  have hGat : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ G (P s) :=
    (hG2 _ (mem_of_mem_nhds hnhds)).contMDiffAt hnhds
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (G ∘ P) s := hGat.comp s hPd.contMDiffAt
  refine ⟨hcomp.congr_of_eventuallyEq hev, fun hd h0 => ?_⟩
  -- the chain rule
  have hPdiff : DifferentiableAt ℝ P s := hPd.differentiableAt (by simp)
  rw [hev.mfderiv_eq, mfderiv_comp s (hGat.mdifferentiableAt (by simp))
    hPdiff.mdifferentiableAt] at h0
  have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G (P s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) P s (1 : ℝ)) = 0 :=
    DFunLike.congr_fun h0 (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h1
  -- the differential of the plane face map is injective
  obtain ⟨b, hb, -⟩ := hG3 (P s) (mem_of_mem_nhds hnhds)
  rw [mfderivWithin_of_mem_nhds hnhds] at hb
  have hinj := injective_of_single_eq_basis
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G (P s) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap b hb
  -- so the plane path has velocity zero, and so has the path in barycentric coordinates
  have hsumN : ∀ᶠ s' in 𝓝 s, N s' 0 + N s' 1 + N s' 2 = 1 := by
    filter_upwards [hν] with s' hs'
    obtain ⟨hs', -⟩ := hs'
    have := hs'.1.2
    rwa [Fin.sum_univ_three] at this
  exact deriv_triangleToPlane_ne_zero (hN.differentiableAt (by simp)) hsumN hd
    (hinj (h1.trans (map_zero _).symm))

end IdealTriangulation

end Surface
