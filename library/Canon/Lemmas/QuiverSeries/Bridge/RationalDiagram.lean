/-
The zero-framed diagram of a rational link is, up to curls, a plat on four strands.
-/
import Canon.Lemmas.QuiverSeries.Bridge.PlatReduction
import Canon.Lemmas.QuiverSeries.Bridge.TwoCapWord
import Canon.Lemmas.Tangle.BoardInvariance

/-!
# Zero-framed diagrams of rational links

* `QuiverSeries.exists_zeroFramed_plat`: a rational link has a diagram with marks whose framings
  vanish and whose word is, up to curls, the word of a plat on four strands.
-/

open Autonomous.WordCat TangleB Kontsevich Kontsevich.Plat
open scoped Manifold

namespace QuiverSeries

variable {k : ℕ}

/-- **Zero-framed diagrams of rational links.** A rational link has a closed tangle and marks
with which the framing of every component vanishes, such that the word read with these marks is,
up to curls, the word of a plat on four strands. -/
theorem exists_zeroFramed_plat
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : Knot.IsRationalLink L) :
    ∃ (T : TangleB 0 k) (M : List (Mark 0 k)) (Wz : List (Slab RibbonCat.sig))
      (W : List (Fin (2 * 2 - 1) × Bool)) (e : ℤ),
      M.Nodup ∧ T.IsWordIn 0 T.width 0 T.height M Wz ∧
      (∀ j, boardNumber T (Sum.inr j) + (markSum M (Sum.inr j) : ℝ) = 0) ∧
      L.IsotopicB (circleLink3 T) ∧ IsPlatWord W ∧
      CurlEq Wz (platSlabs W) e := by
  obtain ⟨T, w, hw, hiso, hcaps⟩ := exists_isMorseWord_of_isRationalLink hL
  have hk : 0 < k := by rcases hL.1 with rfl | rfl <;> norm_num
  choose b hb using fun j => T.exists_int_boardNumber (Sum.inr j)
  obtain ⟨M, Wz, hM, -, hsum, hWz⟩ := hw.exists_marks (Sum.elim (fun i => i.elim0) fun j => -b j)
  have hp : IsPath [] w [] := by
    have h := hw.isPath_botWord_topWord
    rwa [show T.botWord = [] from T.faceWord_of_no_arcs false,
      show T.topWord = [] from T.faceWord_of_no_arcs true] at h
  obtain ⟨W, e, hW, he⟩ :=
    exists_curlEq_platSlabs hp (ne_nil_of_isMorseWord hw ⟨0, hk⟩) hcaps
  refine ⟨T, M, Wz, W, _, hM, hWz, fun j => ?_, hiso, hW,
    (curlEq_of_isWordIn hM hWz hw).trans he⟩
  rw [hb, hsum]
  simp

end QuiverSeries
