import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.QuantumTrace.Unique.TrianglePlane
import Canon.Lemmas.Surface.IdealTriangulation.CongrDiffeomorph
import Canon.Lemmas.Surface.ModelTriangle

/-!
# Triangle coordinates and ideal triangles

`Skein.IsTrianglePlane par pl` says that the maps `par` and `pl` identify a surface with the plane
triangle without its vertices, smoothly up to the sides, so that the three sides are the connected
components of the boundary.  The official notion is an ideal triangle (`Surface.IsIdealTriangle`): a
smooth oriented surface with a parametrisation `τ` by one triangle none of whose sides are glued.

The two agree for every smooth surface: `par` and `pl` are triangle coordinates exactly when, for
some orientation, the surface is an ideal triangle whose parametrisation is `par` in barycentric
coordinates, and `pl` is its inverse.
-/

open scoped Manifold ContDiff
open Surface IdealTriangulation

namespace Published3.Links.TrianglePlane

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {par : EuclideanSpace ℝ (Fin 2) → S}
  {pl : S → EuclideanSpace ℝ (Fin 2)}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Plane coordinates on the same part of the plane of two surfaces give a diffeomorphism, which
sends the points with the same coordinates to each other. -/
theorem exists_diffeomorph {K K' D : Set (EuclideanSpace ℝ (Fin 2))} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {par' : EuclideanSpace ℝ (Fin 2) → X} {pl' : X → EuclideanSpace ℝ (Fin 2)}
    (h : Skein.IsPlaneCoordinates K D par pl) (h' : Skein.IsPlaneCoordinates K' D par' pl') :
    ∃ Φ : X ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S, ∀ x, Φ x = par (pl' x) :=
  ⟨{ toFun := fun x => par (pl' x)
     invFun := fun y => par' (pl y)
     left_inv := fun x => by
      show par' (pl (par (pl' x))) = x
      rw [h.pl_par _ (h'.pl_mem x), h'.par_pl]
     right_inv := fun y => by
      show par (pl' (par' (pl y))) = y
      rw [h'.pl_par _ (h.pl_mem y), h.par_pl]
     contMDiff_toFun := h.contMDiffOn_par.comp_contMDiff h'.contMDiff_pl h'.pl_mem
     contMDiff_invFun := h'.contMDiffOn_par.comp_contMDiff h.contMDiff_pl h.pl_mem }, fun _ => rfl⟩

/-- **Triangle coordinates and ideal triangles.**  The maps `par` and `pl` are triangle coordinates
of the surface exactly when the surface, with some orientation, is an ideal triangle parametrised by
`par` read in barycentric coordinates, and `pl` is the inverse of this parametrisation. -/
theorem isTrianglePlane_iff : Skein.IsTrianglePlane par pl ↔
    ∃ (o : Manifold.Orientation (𝓡∂ 2) S) (τ : IdealTriangulation S Unit (Fin 3)),
      IsIdealTriangle o τ ∧ (∀ x : idealTriangle, par (triangleToPlane x) = τ.faceMap () x) ∧
        ∀ y, planeToTriangle (pl y) ∈ idealTriangle ∧ par (pl y) = y := by
  constructor
  · intro h
    have hτ := ModelTriangle.isIdealTriangle.{0}
    obtain ⟨par', pl', h', hpar'⟩ := hτ.2.2.exists_isTrianglePlane () Function.injective_id
    obtain ⟨Φ, hΦ⟩ := exists_diffeomorph h.coords h'.coords
    obtain ⟨o', ho', -⟩ :=
      ModelTriangle.orientation.existsUnique_preserves_diffeomorph (by simp) Φ
    refine ⟨o', ModelTriangle.triangulation.congr Φ.toHomeomorph, ⟨hτ.1, hτ.2.1, hτ.2.2.congr_diffeomorph Φ ho'⟩,
      fun x => ?_, fun y => ⟨h.coords.pl_mem y, h.coords.par_pl y⟩⟩
    rw [congr_faceMap]
    show _ = Φ (ModelTriangle.triangulation.faceMap () x)
    rw [hΦ, ← hpar' x x.2, h'.coords.pl_par]
    rw [Set.mem_preimage, planeToTriangle_triangleToPlane x.2]
    exact x.2
  · rintro ⟨o, τ, hτ, hpar, hpl⟩
    obtain ⟨par', pl', h', hpar'⟩ := hτ.2.2.exists_isTrianglePlane () fun k l hkl =>
      congrArg Prod.snd (hτ.2.1 (a₁ := ((), k)) (a₂ := ((), l)) hkl)
    have hD : ∀ p, planeToTriangle p ∈ idealTriangle → par p = par' p := fun p hp => by
      have h1 := hpar ⟨_, hp⟩
      rwa [← hpar' _ hp, triangleToPlane_planeToTriangle] at h1
    obtain rfl : pl' = pl := funext fun y => by
      rw [← h'.coords.pl_par _ (hpl y).1, ← hD _ (hpl y).1, (hpl y).2]
    exact ⟨⟨h'.coords.isOpen, h'.coords.subset, h'.coords.contMDiffOn_par.congr hD,
      h'.coords.contMDiff_pl, fun p hp => by rw [hD p hp, h'.coords.pl_par p hp],
      fun y => (hpl y).2, h'.coords.pl_mem, h'.coords.mem_boundary_iff⟩, h'.component_eq_iff⟩

end Published3.Links.TrianglePlane
