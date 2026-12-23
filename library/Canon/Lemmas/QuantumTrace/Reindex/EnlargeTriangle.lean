/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.Enlarge

/-!
# The re-parametrised model triangle

A homeomorphism `β` of the ideal triangle induces a homeomorphism of the model triangle, and a
second parametrisation of the model triangle, by `β`.  When `β` is a smooth re-parametrisation
of the triangle, the induced homeomorphism is an orientation preserving diffeomorphism and the
second parametrisation is a smooth triangulation.

With the re-parametrised model triangle as second piece, the enlarged second triangulation of a
surface with one more triangle (`Surface.IdealTriangulation.enlarge`) is a gluing by the same two
maps as the enlarged first triangulation.

## Main definitions and results

* `Surface.ModelTriangle.reparam`: the homeomorphism of the model triangle induced by a
  homeomorphism of the ideal triangle.
* `Surface.ModelTriangle.reparamTriangulation`: the model triangle parametrised through `β`.
* `Surface.ModelTriangle.isSmooth_reparamTriangulation`,
  `Surface.ModelTriangle.contMDiff_reparam`, `Surface.ModelTriangle.preserves_reparam`,
  `Surface.ModelTriangle.contMDiff_reparam_symm`, `Surface.ModelTriangle.preserves_reparam_symm`:
  smoothness, for a smooth re-parametrisation of the triangle.
* `Surface.IdealTriangulation.enlargeTriangleGluing`: the enlarged second triangulation as a
  gluing of the second triangulation and the re-parametrised model triangle, by the inclusion of
  the surface and the inclusion of the new triangle.
-/

open Set Topology Module
open scoped Manifold ContDiff

universe u v t v' t'

noncomputable section

namespace Surface

namespace ModelTriangle

/-- The map of the model triangle induced by a homeomorphism `β` of the ideal triangle: the
point with barycentric coordinates `x` goes to the point with barycentric coordinates `β x`. -/
def reparamMap (β : idealTriangle ≃ₜ idealTriangle) : ModelTriangle.{u} → ModelTriangle.{u} :=
  IdealRealization.lift
    (fun _ x => IdealRealization.mk modelTriangleSide.{u} PUnit.unit (β x)) fun p q h => by
      obtain ⟨k, l, hne, hs, -⟩ := h
      exact absurd (Prod.ext (Subsingleton.elim _ _) hs) hne

/-- The map of the model triangle induced by `β`, in barycentric coordinates. -/
theorem reparamMap_mk (β : idealTriangle ≃ₜ idealTriangle) (x : idealTriangle) :
    reparamMap.{u} β (IdealRealization.mk modelTriangleSide PUnit.unit x) =
      IdealRealization.mk modelTriangleSide PUnit.unit (β x) :=
  rfl

/-- The map of the model triangle induced by a homeomorphism of the ideal triangle is
continuous. -/
theorem continuous_reparamMap (β : idealTriangle ≃ₜ idealTriangle) :
    Continuous (reparamMap.{u} β) :=
  IdealRealization.continuous_lift _ fun _ =>
    (IdealRealization.continuous_mk _ _).comp β.continuous

/-- **The homeomorphism of the model triangle induced by a homeomorphism of the ideal
triangle**: the point with barycentric coordinates `x` goes to the point with barycentric
coordinates `β x`. -/
def reparam (β : idealTriangle ≃ₜ idealTriangle) : ModelTriangle.{u} ≃ₜ ModelTriangle.{u} where
  toFun := reparamMap β
  invFun := reparamMap β.symm
  left_inv z := by
    obtain ⟨i, x, rfl⟩ := IdealRealization.exists_rep z
    cases i
    rw [reparamMap_mk, reparamMap_mk, Homeomorph.symm_apply_apply]
  right_inv z := by
    obtain ⟨i, x, rfl⟩ := IdealRealization.exists_rep z
    cases i
    rw [reparamMap_mk, reparamMap_mk, Homeomorph.apply_symm_apply]
  continuous_toFun := continuous_reparamMap β
  continuous_invFun := continuous_reparamMap β.symm

/-- **The model triangle parametrised through `β`.**  The ideal triangulation of the model
triangle whose one face is parametrised by the barycentric coordinates after the homeomorphism
`β` of the ideal triangle; its face and its edges are those of
`Surface.ModelTriangle.triangulationULift`. -/
def reparamTriangulation (β : idealTriangle ≃ₜ idealTriangle) :
    IdealTriangulation ModelTriangle.{u} PUnit.{v + 1} (ULift.{t} (Fin 3)) :=
  triangulationULift.congr (reparam β)

/-- The face of the model triangle parametrised through `β`, in barycentric coordinates. -/
theorem reparamTriangulation_faceMap_eq_mk (β : idealTriangle ≃ₜ idealTriangle)
    (f : PUnit.{v + 1}) (x : idealTriangle) :
    (reparamTriangulation.{u, v, t} β).faceMap f x =
      IdealRealization.mk modelTriangleSide PUnit.unit (β x) :=
  rfl

/-- **The model triangle parametrised through a smooth re-parametrisation is smoothly
triangulated.** -/
theorem isSmooth_reparamTriangulation {β : idealTriangle ≃ₜ idealTriangle}
    (hβs : IsTriangleReparam β) :
    (reparamTriangulation.{u, v, t} β).IsSmooth (𝓡∂ 2) orientation := by
  refine ⟨finrank_euclideanSpace_fin, fun f => ?_⟩
  obtain ⟨g, U, hU, hAU, hg, hdet, hβg⟩ := hβs
  have hgβ : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      g p = triangleToPlane (β ⟨planeToTriangle p, hp⟩ : Fin 3 → ℝ) := fun p hp =>
    ((hβg ⟨planeToTriangle p, hp⟩).trans
      (congrArg g (triangleToPlane_planeToTriangle p))).symm
  have hmem : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      planeToTriangle (g p) = (β ⟨planeToTriangle p, hp⟩ : Fin 3 → ℝ) := fun p hp => by
    rw [hgβ p hp, planeToTriangle_triangleToPlane (β _).2]
  have hmaps : MapsTo g (planeToTriangle ⁻¹' idealTriangle)
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp => by
    change planeToTriangle (g p) ∈ idealTriangle
    rw [hmem p hp]
    exact (β _).2
  refine ⟨IdealRealization.planeFace modelTriangleSide PUnit.unit ∘ g, fun p hp => ?_, ?_,
    fun p hp => ?_⟩
  · rw [Function.comp_apply, IdealRealization.planeFace_of_mem PUnit.unit (hmaps hp),
      reparamTriangulation_faceMap_eq_mk]
    congr 1
    exact Subtype.ext (hmem p hp)
  · exact (IdealRealization.contMDiffOn_planeFace PUnit.unit).comp (hg.mono hAU).contMDiffOn
      hmaps
  · exact IdealRealization.exists_basis_mfderivWithin_planeFace_comp PUnit.unit hU hAU hg hdet
      hmaps hp

/-- No two sides of the model triangle carry the same label. -/
theorem injective_side_triangulationULift :
    Function.Injective fun p : PUnit.{v + 1} × Fin 3 =>
      triangulationULift.{u, v, t}.side p.1 p.2 :=
  fun _ _ h => Prod.ext (Subsingleton.elim _ _) (ULift.up_injective h)

/-- The homeomorphism of the model triangle induced by a smooth re-parametrisation of the
triangle is smooth. -/
theorem contMDiff_reparam {β : idealTriangle ≃ₜ idealTriangle} (hβs : IsTriangleReparam β) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (reparam.{u} β) :=
  isSmooth_triangulationULift.{u, 0, 0}.contMDiff_of_forall_faceMap
    (isSmooth_reparamTriangulation.{u, 0, 0} hβs) injective_side_triangulationULift.{u, 0, 0} id
    fun _ _ => rfl

/-- The homeomorphism of the model triangle induced by a smooth re-parametrisation of the
triangle preserves the orientation. -/
theorem preserves_reparam {β : idealTriangle ≃ₜ idealTriangle} (hβs : IsTriangleReparam β) :
    orientation.{u}.Preserves orientation.{u} (reparam.{u} β) :=
  isSmooth_triangulationULift.{u, 0, 0}.preserves_of_forall_faceMap
    (isSmooth_reparamTriangulation.{u, 0, 0} hβs) injective_side_triangulationULift.{u, 0, 0} id
    fun _ _ => rfl

/-- The inverse of the homeomorphism of the model triangle induced by a smooth
re-parametrisation of the triangle is smooth. -/
theorem contMDiff_reparam_symm {β : idealTriangle ≃ₜ idealTriangle}
    (hβs : IsTriangleReparam β) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (reparam.{u} β).symm :=
  (isSmooth_reparamTriangulation.{u, 0, 0} hβs).contMDiff_of_forall_faceMap
    isSmooth_triangulationULift.{u, 0, 0} injective_side_triangulationULift.{u, 0, 0} id
    fun f x => (reparam β).symm_apply_apply (triangulationULift.{u, 0, 0}.faceMap f x)

/-- The inverse of the homeomorphism of the model triangle induced by a smooth
re-parametrisation of the triangle preserves the orientation. -/
theorem preserves_reparam_symm {β : idealTriangle ≃ₜ idealTriangle}
    (hβs : IsTriangleReparam β) :
    orientation.{u}.Preserves orientation.{u} (reparam.{u} β).symm :=
  (isSmooth_reparamTriangulation.{u, 0, 0} hβs).preserves_of_forall_faceMap
    isSmooth_triangulationULift.{u, 0, 0} injective_side_triangulationULift.{u, 0, 0} id
    fun f x => (reparam β).symm_apply_apply (triangulationULift.{u, 0, 0}.faceMap f x)

end ModelTriangle

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t} {F' : Type v'}
  {E' : Type t'} {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
  {f₀ : F} {k₀ : Fin 3} {f₀' : F'} {k₀' : Fin 3} {β : idealTriangle ≃ₜ idealTriangle}
  [Small.{u} F] [Small.{u} F']
  (hb : lam.IsBoundaryEdge (lam.side f₀ k₀)) (hb' : lam'.IsBoundaryEdge (lam'.side f₀' k₀'))
  (hβ : IsSideMatch lam lam' f₀ k₀ f₀' k₀' β)

variable (lam lam' β) in
/-- **The enlarged second triangulation, as a gluing by the maps of the first.**  The surface
with one more triangle, triangulated by the faces of the second triangulation and the new
triangle re-parametrised by `β`, is the gluing of the second triangulation and of the model
triangle parametrised through `β`, along the common edge and the side `0`.  The two maps of the
gluing are the inclusion of the surface and the inclusion of the new triangle: the same maps as
for the first triangulation with one more triangle. -/
def enlargeTriangleGluing :
    Gluing lam' (ModelTriangle.reparamTriangulation.{u, v', t'} β)
      (enlarge lam lam' β hb hb' hβ) where
  edge₁ := lam'.side f₀' k₀'
  edge₂ := ULift.up 0
  faceMap₁ := some
  faceMap₂ := fun _ => none
  edgeMap₁ := Sum.inl
  edgeMap₂ := fun b => newTriangleSide (lam'.side f₀' k₀') b.down
  map₁ := lam.addTriangleMap (lam.side f₀ k₀)
  map₂ := lam.newTriangleMap (lam.side f₀ k₀)
  faceMap_bijective := (addTriangleGluing (lam'.side f₀' k₀') hb').faceMap_bijective
  side_faceMap₁ := (addTriangleGluing (lam'.side f₀' k₀') hb').side_faceMap₁
  side_faceMap₂ := (addTriangleGluing (lam'.side f₀' k₀') hb').side_faceMap₂
  edgeMap₁_injective := (addTriangleGluing (lam'.side f₀' k₀') hb').edgeMap₁_injective
  edgeMap₂_injective := (addTriangleGluing (lam'.side f₀' k₀') hb').edgeMap₂_injective
  edgeMap_eq_iff := (addTriangleGluing (lam'.side f₀' k₀') hb').edgeMap_eq_iff
  isBoundaryEdge₁ := hb'
  isBoundaryEdge₂ := (addTriangleGluing (lam'.side f₀' k₀') hb').isBoundaryEdge₂
  map₁_faceMap := fun f' x => (enlarge_faceMap_some hb hb' hβ f' x).symm
  map₂_faceMap := fun _ _ => rfl

end IdealTriangulation

end Surface
