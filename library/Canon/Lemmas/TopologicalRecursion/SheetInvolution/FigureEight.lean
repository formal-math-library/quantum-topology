/-
The involutions of the curve of the figure-eight knot on its holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Root
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Basic
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.GenusOne

/-!
# The exchange of the sheets on the curve of the figure-eight knot

## Main results

* `FurtherTheory.FigureEightCurve.mem_ramification_iff`: its fixed points are the ramification
  points.
* `FurtherTheory.FigureEightCurve.isSheetInvolution`: it exchanges the points over each value of
  `m ^ 2`.
* `FurtherTheory.FigureEightCurve.actsAsNeg_sheetSwap`,
  `FurtherTheory.FigureEightCurve.actsAsNeg_inversion`: it changes the sign of the holomorphic
  forms, and so does the inversion of both eigenvalues.
-/

noncomputable section

open Set Topology Filter TopologicalRecursion EynardOrantin
open FurtherNotions.FigureEightInversion Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint ContDiff

namespace FurtherTheory.FigureEightCurve

/-- The coordinates of a piece separate its points. -/
theorem eq_of_coords_eq {k : Bool} {r r' : Surface} (h : r ∈ piece k) (h' : r' ∈ piece k)
    (e : coords k r = coords k r') : r = r' := by
  obtain ⟨c, hc, hr⟩ := exists_point (r := pieceMap k r) h
  obtain ⟨c', hc', hr'⟩ := exists_point (r := pieceMap k r') h'
  rw [coords, coords, ← hr, ← hr', affine_point, affine_point] at e
  subst e
  have h1 : pieceMap k r = pieceMap k r' := hr.symm.trans hr'
  cases k
  · exact h1
  · exact flip.injective h1

/-- The exchange of the sheets fixes a point if and only if its second coordinate is zero. -/
theorem sheetSwap_eq_self_iff {k : Bool} {r : Surface} (h : r ∈ piece k) :
    sheetSwap r = r ↔ (coords k r).2 = 0 := by
  have h1 := coords_sheetSwap k r
  refine ⟨fun e => ?_, fun e => eq_of_coords_eq (k := k) ?_ h ?_⟩
  · rw [e] at h1
    exact self_eq_neg.1 (congrArg Prod.snd h1)
  · cases k <;> exact h
  · rw [h1, e, neg_zero, ← e]

/-- The ramification points are the fixed points of the exchange of the sheets. -/
theorem mem_ramification_iff {g : ℕ} {A B : Fin g → ℝ → Surface}
    (S : SpectralCurve meridianSq longitude A B) {r : Surface} :
    r ∈ S.ramification ↔ sheetSwap r = r := by
  obtain ⟨k, h⟩ := exists_mem_piece r
  rw [S.mem_ramification, sheetSwap_eq_self_iff h]
  exact meromorphicOrderAt_du_pos_iff h

/-- The exchange of the sheets is not the identity. -/
theorem sheetSwap_ne_id : sheetSwap ≠ id := fun h => by
  have h0 : ((0, 1) : ℂ × ℂ).2 ^ 2 = poly ((0, 1) : ℂ × ℂ).1 := by simp [poly]
  have h1 := (sheetSwap_eq_self_iff (k := false) (r := point (0, 1) h0)
    (OnePoint.coe_ne_infty _)).1 (congrFun h _)
  rw [show coords false (point (0, 1) h0) = (0, 1) from affine_point _ h0] at h1
  exact one_ne_zero h1

/-- It has a fixed point. -/
theorem exists_sheetSwap_eq : ∃ r, sheetSwap r = r := by
  obtain ⟨s, hs⟩ := exists_branchPoint
  have h0 : ((s, 0) : ℂ × ℂ).2 ^ 2 = poly ((s, 0) : ℂ × ℂ).1 := by simp [hs]
  exact ⟨point (s, 0) h0, (sheetSwap_eq_self_iff (k := false) (OnePoint.coe_ne_infty _)).2
    (congrArg Prod.snd (affine_point _ h0))⟩

/-- The inversion has a fixed point, over `x = 1`. -/
theorem exists_inversion_eq : ∃ r, inversion r = r := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) (poly 1) two_pos
  have h0 : ((1, w) : ℂ × ℂ).2 ^ 2 = poly ((1, w) : ℂ × ℂ).1 := hw
  have h1 : coords false (inversion (point (1, w) h0)) = (1, w) := by
    rw [inversion, flip_point one_ne_zero h0, coords_sheetSwap]
    refine (congrArg (fun c : ℂ × ℂ => (c.1, -c.2)) (affine_point _ (sq_glue one_ne_zero h0))).trans
      ?_
    simp [glue]
  refine ⟨point (1, w) h0, eq_of_coords_eq (k := false) ?_ (OnePoint.coe_ne_infty _)
    (h1.trans (affine_point _ h0).symm)⟩
  rw [inversion, flip_point one_ne_zero h0]
  exact OnePoint.coe_ne_infty _

/-- The inversion is not the identity. -/
theorem inversion_ne_id : inversion ≠ id := fun h => by
  have h0 : ((0, 1) : ℂ × ℂ).2 ^ 2 = poly ((0, 1) : ℂ × ℂ).1 := by simp [poly]
  have h1 : sphereInv ((0 : ℂ) : OnePoint ℂ) = (0 : ℂ) :=
    congrArg proj (congrFun h (point (0, 1) h0))
  rw [sphereInv_zero] at h1
  exact OnePoint.infty_ne_coe _ h1

/-- The exchange of the sheets exchanges the points over each value of `m ^ 2`. -/
theorem isSheetInvolution : IsSheetInvolution meridianSq sheetSwap where
  contMDiff := contMDiff_sheetSwap
  involutive := sheetSwap_sheetSwap
  ne_id := sheetSwap_ne_id
  map_x := meridianSq_sheetSwap

variable {g : ℕ} {A B : Fin g → ℝ → Surface} {η : Fin g → Surface → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ}

/-- It changes the sign of the holomorphic forms. -/
theorem actsAsNeg_sheetSwap (hη : IsPeriodData A B η τ) : ActsAsNeg η sheetSwap :=
  actsAsNeg_of_genus_eq_one genus_eq_one contMDiff_sheetSwap sheetSwap_sheetSwap sheetSwap_ne_id
    exists_sheetSwap_eq hη.holomorphic

/-- The inversion of both eigenvalues changes the sign of the holomorphic forms. -/
theorem actsAsNeg_inversion (hη : IsPeriodData A B η τ) : ActsAsNeg η inversion :=
  actsAsNeg_of_genus_eq_one genus_eq_one contMDiff_inversion inversion_inversion inversion_ne_id
    exists_inversion_eq hη.holomorphic

end FurtherTheory.FigureEightCurve

end
