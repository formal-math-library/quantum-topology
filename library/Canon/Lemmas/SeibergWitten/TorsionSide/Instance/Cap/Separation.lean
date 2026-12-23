/-
Tuples of monopoles of the pieces of a cut are separated on long necks.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedModuli.Separation
import Canon.Lemmas.SeibergWitten.FrameRotation.Conjugation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Form
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.PieceOperator

/-!
# Separation of tuples

Monopoles on the pieces of a cut give a smooth configuration on the manifold with cylindrical
ends, read in the rotated frames.  Two of these configurations are conjugate only when the
monopoles of each piece are.  So tuples of zeros with conjugate configurations are equal, which is
what separates the configurations glued from different tuples on long necks.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.isConjugate_of_isConjugate_endPiece`: conjugate pieces.
* `SeibergWitten.TorsionSide.TorusCut.Neck.eq_of_isConjugate_tuples`: equal tuples.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Filter Function Module Manifold Quaternion MeasureTheory TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d) (h : C.IsMatched d r) {u₀ : M.Field}
  (hU : IsCollar N.isFrame u₀ (C.seamRegion d 1) (C.seamHeight d))

section

variable {v : ∀ a, (P a).Field} {f : ∀ a, (P a).carrier → C₇} {F : endPiece hU → C₇}
  (hF : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), F ⟨C.pushed d a z, hz⟩ =
    rotatedConfiguration (d a).isFrame (N.pieceFrame a) (v a) (fun w => (f a w).1)
      (fun w => (f a w).2) z)

include h hF in
/-- The configuration read on a piece is the rotated one. -/
theorem pieceConfiguration_comp {a : ι} {j : OpenPartialHomeomorph (P a).carrier (endPiece hU)}
    (hj : ∀ z, (j z : M.carrier) = C.pushed d a z) :
    F ∘ j = rotatedConfiguration (d a).isFrame (N.pieceFrame a) (v a) (fun w => (f a w).1)
      (fun w => (f a w).2) := funext fun z => by
  rw [comp_apply, show j z = ⟨C.pushed d a z, N.pushed_mem_endPiece h hU a z⟩ from
    Subtype.ext (hj z), hF]

end

variable {v v' : ∀ a, (P a).Field} {f f' : ∀ a, (P a).carrier → C₇} {F F' : endPiece hU → C₇}
  (hF : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), F ⟨C.pushed d a z, hz⟩ =
    rotatedConfiguration (d a).isFrame (N.pieceFrame a) (v a) (fun w => (f a w).1)
      (fun w => (f a w).2) z)
  (hF' : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), F' ⟨C.pushed d a z, hz⟩ =
    rotatedConfiguration (d a).isFrame (N.pieceFrame a) (v' a) (fun w => (f' a w).1)
      (fun w => (f' a w).2) z)
  {u u' : M.Field}
  (hud : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x)
  (hud' : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u' x = direction N.isFrame N.field x)
  (hvu : ∀ a z, direction N.isFrame u (C.pushed d a z) = direction (N.isFrame_piece a) (v a) z)
  (hvu' : ∀ a z, direction N.isFrame u' (C.pushed d a z) = direction (N.isFrame_piece a) (v' a) z)

include h hF hF' hud hud' hvu hvu' in
/-- **Conjugate configurations of the pieces come from conjugate monopoles of each piece.** -/
theorem isConjugate_of_isConjugate_endPiece (a : ι)
    (hv : IsEndField (d a).isFrame (d a).endField (v a))
    (hc : IsConjugate hU.isLocalFrameOn_endFrame (fun y : endPiece hU =>
      (u (y : M.carrier) : E₃), F)
      (fun y : endPiece hU => (u' (y : M.carrier) : E₃), F')) :
    IsConjugate (d a).isFrame (v a, f a) (v' a, f' a) := by
  rcases isEmpty_or_nonempty (P a).carrier with hP | hP
  · exact ⟨fun _ => 1, contMDiff_const, fun x => hP.elim x, fun x => hP.elim x, fun x => hP.elim x⟩
  obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
  refine (isConjugate_rotatedConfiguration_iff (d a).isFrame (N.isFrame_piece a)
    (N.frameMatrix_mul_transpose a) (N.det_frameMatrix a) hv.contMDiff hv.ne_zero).1 ?_
  rw [← N.pieceConfiguration_comp h hU hF hj, ← N.pieceConfiguration_comp h hU hF' hj]
  obtain ⟨g, hg, hg1, hgc, hgf⟩ := hc
  have hdir : ∀ {w : M.Field} {x : ∀ a, (P a).Field},
      (∀ y ∈ C.seamRegion d 1, direction N.isFrame w y = direction N.isFrame N.field y) →
      (∀ a z, direction N.isFrame w (C.pushed d a z) = direction (N.isFrame_piece a) (x a) z) →
      ∀ z, direction (N.isFrame_piece a) (x a) z = direction hU.isLocalFrameOn_endFrame
        (fun y : endPiece hU => (w (y : M.carrier) : E₃)) (j z) := fun hwd hw z => by
    refine (hw a z).symm.trans ?_
    rw [← hj z]
    exact ((N.isCollar_of_direction_eq h hwd).direction_endFrame (j z)).symm
  refine ⟨g ∘ j, contMDiffOn_univ.1 ?_, fun z => hg1 _, fun z => ?_, fun z => ?_⟩
  · simpa [hsrc] using hg.comp_contMDiffOn hid.contMDiffOn
  · rw [hdir hud hvu z, hdir hud' hvu' z]
    exact hgc _
  · simp only [comp_apply]
    rw [conjugationForm_comp hid (hsrc ▸ mem_univ z) (hdir hud hvu z) hg]
    exact hgf _

omit hF hF' hud hud' hvu hvu' in
/-- **Tuples with conjugate configurations are equal**: representatives of the zeros, read on the
manifold with the middle tori removed, are conjugate only for one tuple. -/
theorem eq_of_isConjugate_tuples
    {p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference}
    (hp : ∀ a z, Quot.mk _ (p a z) = z) {w : (∀ a, (d a).Zero) → M.Field}
    (hwd : ∀ z, ∀ x ∈ C.seamRegion d 1,
      direction N.isFrame (w z) x = direction N.isFrame N.field x)
    (hwp : ∀ z a x, direction N.isFrame (w z) (C.pushed d a x) =
      direction (N.isFrame_piece a) (p a (z a)).1.1 x)
    {G : (∀ a, (d a).Zero) → endPiece (N.isCollar h) → C₇}
    (hG : ∀ z a x (hx : C.pushed d a x ∈ endPiece (N.isCollar h)), G z ⟨C.pushed d a x, hx⟩ =
      rotatedConfiguration (d a).isFrame (N.pieceFrame a) (p a (z a)).1.1
        (fun y => ((p a (z a)).1.2 y).1) (fun y => ((p a (z a)).1.2 y).2) x)
    (z z' : ∀ a, (d a).Zero)
    (hzz : IsConjugate (N.isCollar h).isLocalFrameOn_endFrame
      (fun y : endPiece (N.isCollar h) => (w z (y : M.carrier) : E₃), G z)
      (fun y : endPiece (N.isCollar h) => (w z' (y : M.carrier) : E₃), G z')) : z = z' :=
  funext fun a => by
    rw [← hp a (z a), ← hp a (z' a)]
    exact (endZero_mk_eq_iff _ _).2 (N.isConjugate_of_isConjugate_endPiece h (N.isCollar h)
      (hG z) (hG z') (hwd z) (hwd z') (hwp z) (hwp z') a (p a (z a)).2.1 hzz)

end SeibergWitten.TorsionSide.TorusCut.Neck

end
