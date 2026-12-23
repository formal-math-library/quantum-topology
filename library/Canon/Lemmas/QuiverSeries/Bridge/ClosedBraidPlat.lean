/-
The plat of a rational link and the plat of a closed braid isotopic to it.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.PlatMorseWord
import Canon.Lemmas.Kontsevich.Plat.Exists
import Canon.Lemmas.Kontsevich.Plat.PlatWordBase
import Canon.Lemmas.QuiverSeries.Bridge.FramedTransport
import Canon.Lemmas.QuiverSeries.Bridge.RationalDiagram

/-!
# Rational links as plats and as closed braids

* `QuiverSeries.exists_platSlabs_curlEq`: a rational link has a plat on four strands whose word
  agrees up to curls with that of the plat of any closed braid isotopic to the link.
-/

open Autonomous.WordCat TangleB Kontsevich Kontsevich.Plat
open scoped Manifold ContDiff

namespace QuiverSeries

variable {k : ℕ}

/-- Closed tangles with isotopic links in space have isotopic links in the coordinates. -/
theorem isotopicB_circleLink_of_circleLink3 {T T' : TangleB 0 k}
    (h : (circleLink3 T).IsotopicB (circleLink3 T')) :
    T.circleLink.IsotopicB T'.circleLink := by
  have e : ∀ x : ℝ × ℝ × ℝ, toBoxSpace (ofBoxSpace x) = x := fun x => by
    rw [ofBoxSpace_apply, toBoxSpace_apply]
    simp
  have hd : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × ℝ × ℝ) (toBoxSpace : _ → _) x) :=
    fun x => by
      rw [mfderiv_eq_fderiv, toBoxSpace.fderiv]
      exact toBoxSpace_injective
  have hc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (toBoxSpace : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ) := toBoxSpace.contDiff.contMDiff
  have hm := h.map _ hc toBoxSpace_injective hd
  convert hm using 1 <;> exact Knot.Link.ext fun j t => (e _).symm

/-- **A rational link and its closed braids.** A rational link has a plat word on four strands
whose word agrees, up to curls, with the word of the plat of every closed braid isotopic to the
link. -/
theorem exists_platSlabs_curlEq
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : Knot.IsRationalLink L) :
    ∃ W : List (Fin (2 * 2 - 1) × Bool), IsPlatWord W ∧
      ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin k → Fin n}
        {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k},
        Braid.IsClosedBraidFrom w f C → L.IsotopicB C →
          ∃ e : ℤ, CurlEq (platSlabs (platWord w.reverse)) (platSlabs W) e := by
  obtain ⟨T, M, Wz, W, e, hM, hWz, hfr, hiso, hW, hcurl⟩ := exists_zeroFramed_plat hL
  refine ⟨W, hW, fun {n w f C} hC hLC => ?_⟩
  obtain ⟨g, ε₀, hg, hε₀, hε⟩ := exists_hierDatum_of_isClosedBraidFrom hC
  have hmem : min (ε₀ / 2) (1 / 4) ∈ Set.Ioo 0 ε₀ :=
    ⟨lt_min (by linarith) (by norm_num), (min_le_left _ _).trans_lt (by linarith)⟩
  obtain ⟨L', hCL', hMorse, hP, -⟩ := hε _ hmem
  obtain ⟨T', A, B, c, hc, hcirc, hT'⟩ := exists_boxTangle L'
  have hW' := isPlatWord_platWord w.reverse
  have hadm := isAdmissible_hier (n := 2 * n) hmem.1
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hw : T'.IsMorseWord (platSlabs (platWord w.reverse)) :=
    picture_isMorseWord hadm hW' ⟨hP, hMorse, hc, hcirc, continuous_wordDatum_pos hadm hW'⟩
  choose b hb using fun j => T'.exists_int_boardNumber (Sum.inr j)
  obtain ⟨M', Wz', hM', -, hsum, hWz'⟩ := hw.exists_marks (Sum.elim (fun i => i.elim0) fun j => -b j)
  have hiso' : (T.circleLink.reindex (1 : Equiv.Perm (Fin k)).symm).IsotopicB T'.circleLink := by
    have h := isotopicB_circleLink_of_circleLink3
      (hiso.symm.trans ((hLC.trans hCL').trans hT'.symm))
    convert h using 1
    exact Knot.Link.ext fun j t => rfl
  have hp : IsPath (S := RibbonCat.sig) [] Wz [] := by
    have h := hWz.isPath_botWord_topWord
    rwa [show T.botWord = [] from T.faceWord_of_no_arcs false,
      show T.topWord = [] from T.faceWord_of_no_arcs true] at h
  have hp' : IsPath (S := RibbonCat.sig) [] Wz' [] := by
    have h := hWz'.isPath_botWord_topWord
    rwa [show T'.botWord = [] from T'.faceWord_of_no_arcs false,
      show T'.topWord = [] from T'.faceWord_of_no_arcs true] at h
  have heq := ofWord_eq_of_isotopicB hM hM' hWz hWz' hp hp' 1 hiso' fun j => by
    rw [hfr, hb, hsum]
    simp
  exact ⟨_, (curlEq_of_isWordIn hM' hWz' hw).symm.trans
    ((CurlEq.of_wordEq ⟨hp, hp', heq⟩).symm.trans hcurl)⟩

end QuiverSeries
