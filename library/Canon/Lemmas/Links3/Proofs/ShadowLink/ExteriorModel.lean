/-
The model of the exterior of a fundamental shadow link made of cells is the exterior.
-/
import Canon.Published3.ShadowLink.Exterior
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.CellHomeomorph
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorInterior

/-!
# The model of the exterior of a fundamental shadow link

`FundamentalShadowLink.CellSpace` is a quotient of cells `FundamentalShadowLink.OctCell` by the
identifications `FundamentalShadowLink.CellGlued`.  The cells are the truncated octahedra, the
identifications are those of the exterior, with equality added, and the homeomorphism from the
interior of the model to the complement of the link is an octahedral decomposition.  The proofs also
glue the exterior from the tetrahedra into which they cut the octahedra.

## Main results

* `Published3.Links.ShadowLinkExterior.isEmbedding_octCell_and_range_eq`
* `Published3.Links.ShadowLinkExterior.mk_eq_mk_iff_eqvGen_cellGlued`
* `Published3.Links.ShadowLinkExterior.exists_quot_cellGlued_homeomorph`
* `Published3.Links.ShadowLinkExterior.tetrahedraHomeomorph`
* `Published3.Links.ShadowLinkExterior.isOctahedralDecomposition_interiorHomeomorph`
-/

noncomputable section

open Set Topology FundamentalShadowLink

namespace Published3.Links.ShadowLinkExterior

open ShadowLink

/-- **The cells** are the truncated octahedra. -/
theorem isEmbedding_octCell_and_range_eq :
    IsEmbedding (fun q : OctCell => q.1) ∧ range (fun q : OctCell => q.1) = truncatedOctahedron :=
  ⟨IsEmbedding.subtypeVal, Subtype.range_val⟩

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The cells are glued like the truncated octahedra, but every point is also glued to itself. -/
theorem cellGlued_iff {x y : Fin g × truncatedOctahedron × Bool} :
    D.CellGlued x y ↔ x = y ∨ IsGlued D x y := by
  constructor
  · rintro (⟨h1, h2, h3 | h3⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl (Prod.ext h1 (Prod.ext h2 h3))
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨i, hi, rfl, permCell_symm_apply _ _, rfl⟩)
  · rintro (rfl | ⟨h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩)
    · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
    · exact Or.inl ⟨h1, h2, Or.inr h3⟩
    · refine Or.inr ⟨i, hi, Prod.ext h1 (Prod.ext (Subtype.ext (funext fun j => ?_)) h3)⟩
      have h := h2 ((D.gluing (x.1, i)).symm j)
      rwa [Equiv.apply_symm_apply] at h

/-- **The identifications of the cells** generate those of the exterior. -/
theorem mk_eq_mk_iff_eqvGen_cellGlued {x y : Fin g × truncatedOctahedron × Bool} :
    (Quot.mk _ x : Exterior D) = Quot.mk _ y ↔ Relation.EqvGen D.CellGlued x y := by
  refine Quot.eq.trans ⟨fun h => h.mono fun _ _ h => (cellGlued_iff D).2 (Or.inr h), fun h => ?_⟩
  induction h with
  | rel a b h =>
    rcases (cellGlued_iff D).1 h with rfl | h
    · exact .refl _
    · exact .rel _ _ h
  | refl a => exact .refl _
  | symm a b _ h => exact .symm _ _ h
  | trans a b c _ _ h h' => exact .trans _ _ _ h h'

/-- The exterior is the model. -/
def exteriorHomeomorph : Exterior D ≃ₜ D.CellSpace where
  toFun := Quot.lift (fun x => D.cellMk x) fun x y h => Quot.sound ((cellGlued_iff D).2 (Or.inr h))
  invFun := Quot.lift (fun x => Quot.mk _ x) fun x y h => by
    rcases (cellGlued_iff D).1 h with rfl | h
    · rfl
    · exact Quot.sound h
  left_inv := by rintro ⟨x⟩; rfl
  right_inv := by rintro ⟨x⟩; rfl
  continuous_toFun := continuous_quot_lift _ D.continuous_cellMk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

/-- **The quotient of the cells by their identifications** is the exterior: points have the same
classes. -/
theorem exists_quot_cellGlued_homeomorph :
    ∃ e : Quot D.CellGlued ≃ₜ Exterior D, ∀ x, e (Quot.mk _ x) = Quot.mk _ x :=
  ⟨(exteriorHomeomorph D).symm, fun _ => rfl⟩

/-- **The exterior made of tetrahedra** is the exterior: every tetrahedron goes to its place in a
truncated octahedron. -/
def tetrahedraHomeomorph : TuraevViro.ShadowLink.Exterior D ≃ₜ Exterior D :=
  (TuraevViro.ShadowLink.exteriorHomeomorph D).trans (exteriorHomeomorph D).symm

/-- The boundary of the exterior is that of the model. -/
theorem exteriorHomeomorph_mem_iff (x : Exterior D) :
    x ∈ (boundary D)ᶜ ↔ exteriorHomeomorph D x ∈ D.cellBoundaryᶜ := by
  have h : boundary D = (exteriorHomeomorph D) ⁻¹' D.cellBoundary := by
    rw [← (exteriorHomeomorph D).image_symm, cellBoundary, image_image]
    rfl
  rw [h]
  rfl

/-- **The homeomorphism from the interior of the model** to the complement of the link is an
octahedral decomposition. -/
theorem isOctahedralDecomposition_interiorHomeomorph :
    IsOctahedralDecomposition D
      (((exteriorHomeomorph D).subtype (exteriorHomeomorph_mem_iff D)).trans
        D.interiorHomeomorph) := by
  intro v p b hp
  let q : ↥(octBelow (5 / 6)) := ⟨p.1, ⟨p.2.1.1, p.2.2⟩, fun i j h =>
    lt_of_le_of_ne (p.2.1.2 i j h) fun e => hp ⟨(v, p, b), ⟨i, j, h, e⟩, rfl⟩⟩
  have h : D.interiorHomeomorph (D.openCellMk (v, q, b)) = D.openCellPiece (v, q, b) :=
    D.openCellMk_eq_iff.1 (Function.surjInv_eq D.openCellMk_surjective _)
  exact ⟨(pieceHomeomorph q).block, congrArg Subtype.val h, fun i =>
    ⟨pieceHomeomorph_apply_eq_zero_iff q i, pieceHomeomorph_apply_eq_two_thirds_iff q i⟩⟩

end Published3.Links.ShadowLinkExterior
