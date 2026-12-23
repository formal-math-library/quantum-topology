import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation

/-!
# Isomorphisms of gluings of tetrahedra

A bijection of the tetrahedra of two gluings which keeps the numbers of the vertices and respects
gluings and truncated corners gives bijections of the simplices and a homeomorphism of the glued
spaces, so it carries triangulations to triangulations.

## Main definitions

* `Canon.TetrahedralGluing.Iso`, with `vertexEquiv`, `interiorVertexEquiv`, `edgeEquiv`,
  `faceEquiv` and `gluedHomeomorph`;
* `Canon.GluedTriangulation.congr`: the triangulation carried along an isomorphism.
-/

noncomputable section

open Set

namespace Canon

namespace TetrahedralGluing

/-- A bijection of the tetrahedra of two gluings which keeps the numbers of the vertices and
respects gluings and truncated corners. -/
structure Iso (T T' : TetrahedralGluing) where
  /-- The bijection of the tetrahedra. -/
  tetrahedron : T.Tetrahedron ≃ T'.Tetrahedron
  /-- Partners go to partners. -/
  partner_apply : ∀ t i, T'.partner (tetrahedron t, i) =
    (tetrahedron (T.partner (t, i)).1, (T.partner (t, i)).2)
  /-- The maps of the vertices are the same. -/
  vertexMap_apply : ∀ t i, T'.vertexMap (tetrahedron t, i) = T.vertexMap (t, i)
  /-- The same corners are truncated. -/
  isIdealCorner_apply : ∀ t v, T'.IsIdealCorner (tetrahedron t) v ↔ T.IsIdealCorner t v

namespace Iso

variable {T T' : TetrahedralGluing} (f : T.Iso T')

/-- The bijection of the vertices. -/
def vertexEquiv : T.Vertex ≃ T'.Vertex :=
  Quot.congr (f.tetrahedron.prodCongr (Equiv.refl _)) fun a b => by
    simp [VertexRel, f.partner_apply, f.vertexMap_apply, Prod.ext_iff]

/-- The bijection of the interior vertices. -/
def interiorVertexEquiv : T.InteriorVertex ≃ T'.InteriorVertex :=
  f.vertexEquiv.subtypeEquiv fun x => by
    induction x using Quot.ind with
    | mk a =>
      exact not_congr (((T.isIdeal_vertex_iff a.1 a.2).trans (f.isIdealCorner_apply _ _).symm).trans
        (T'.isIdeal_vertex_iff (f.tetrahedron a.1) a.2).symm)

/-- The bijection of the edges. -/
def edgeEquiv : T.Edge ≃ T'.Edge :=
  Quot.congr (f.tetrahedron.prodCongr (Equiv.refl _)) fun a b => by
    simp [EdgeRel, f.partner_apply, f.vertexMap_apply]

/-- The bijection of the faces. -/
def faceEquiv : T.Face ≃ T'.Face :=
  Quot.congr (f.tetrahedron.prodCongr (Equiv.refl _)) fun a b => by
    obtain ⟨t, i⟩ := a
    simp [f.partner_apply, Prod.ext_iff]

/-- The homeomorphism of the truncated tetrahedra. -/
def piecesHomeomorph : T.TruncatedPieces ≃ₜ T'.TruncatedPieces where
  toFun p := ⟨⟨f.tetrahedron p.1.1, p.1.2⟩, fun v hv => p.2 v ((f.isIdealCorner_apply _ _).1 hv)⟩
  invFun p := ⟨⟨f.tetrahedron.symm p.1.1, p.1.2⟩, fun v hv => p.2 v <| by
    rwa [← f.isIdealCorner_apply, f.tetrahedron.apply_symm_apply] at hv⟩
  left_inv p := by
    obtain ⟨⟨t, x⟩, hp⟩ := p
    simp
  right_inv p := by
    obtain ⟨⟨t, x⟩, hp⟩ := p
    simp
  continuous_toFun := Continuous.subtype_mk
    ((continuous_sigma (f := fun z : Σ _ : T.Tetrahedron, stdSimplex ℝ (Fin 4) =>
      (⟨f.tetrahedron z.1, z.2⟩ : Σ _ : T'.Tetrahedron, stdSimplex ℝ (Fin 4)))
      fun i => by
        exact continuous_sigmaMk (σ := fun _ => stdSimplex ℝ (Fin 4))
          (i := f.tetrahedron i)).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_sigma (f := fun z : Σ _ : T'.Tetrahedron, stdSimplex ℝ (Fin 4) =>
      (⟨f.tetrahedron.symm z.1, z.2⟩ : Σ _ : T.Tetrahedron, stdSimplex ℝ (Fin 4)))
      fun i => by
        exact continuous_sigmaMk (σ := fun _ => stdSimplex ℝ (Fin 4))
          (i := f.tetrahedron.symm i)).comp continuous_subtype_val) _

theorem pointRel_iff (p q : T.TruncatedPieces) :
    T.PointRel p q ↔ T'.PointRel (f.piecesHomeomorph p) (f.piecesHomeomorph q) := by
  refine exists_congr fun i => and_congr_right fun _ => ?_
  simp [piecesHomeomorph, f.partner_apply, f.vertexMap_apply]

/-- The homeomorphism of the glued spaces. -/
def gluedHomeomorph : T.GluedSpace ≃ₜ T'.GluedSpace where
  toEquiv := Quot.congr f.piecesHomeomorph.toEquiv f.pointRel_iff
  continuous_toFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp f.piecesHomeomorph.continuous)
  continuous_invFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp f.piecesHomeomorph.symm.continuous)

theorem gluedHomeomorph_image_truncationTriangles :
    f.gluedHomeomorph '' T.truncationTriangles = T'.truncationTriangles := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, rfl, v, hv, h⟩, rfl⟩
    exact ⟨f.piecesHomeomorph p, rfl, v, (f.isIdealCorner_apply _ _).2 hv, h⟩
  · rintro ⟨p, rfl, v, hv, h⟩
    obtain ⟨p, rfl⟩ := f.piecesHomeomorph.surjective p
    exact ⟨Quot.mk _ p, ⟨p, rfl, v, (f.isIdealCorner_apply _ _).1 hv, h⟩, rfl⟩

end Iso

end TetrahedralGluing

namespace GluedTriangulation

variable {M : Type*} [TopologicalSpace M]

/-- The triangulation carried along an isomorphism of gluings. -/
def congr (T : GluedTriangulation M) {G : TetrahedralGluing}
    (f : T.toTetrahedralGluing.Iso G) : GluedTriangulation M where
  toTetrahedralGluing := G
  boundaryHomeomorph := ⟨f.gluedHomeomorph.symm.trans T.homeomorph, T.boundaryHomeomorph.2.1, by
    rw [show ⇑(f.gluedHomeomorph.symm.trans T.homeomorph) = T.homeomorph ∘ f.gluedHomeomorph.symm from rfl, image_comp, ← f.gluedHomeomorph_image_truncationTriangles,
      image_image f.gluedHomeomorph.symm f.gluedHomeomorph]
    simpa using T.image_truncationTriangles⟩

end GluedTriangulation

end Canon

end
