/-
Rational links are the two-bridge links.
-/
import Canon.Bridge.Proofs.Montesinos.DrawnBridge
import Canon.Lemmas.Links3.Proofs.TwoBridge.Closure
import Canon.Lemmas.Links3.Proofs.TwoBridge.PlatForm
import Canon.Lemmas.QuiverSeries.Bridge.TwoCapWord
import Canon.Lyubashenko.Proofs.Contraction.CutDiagram

/-!
# Rational links and closures of rational tangles

The library calls a link in `ℝ³` rational (`Knot.IsRationalLink`) if it has one or two components
and a position with at most two maxima of the height.  The proofs call a link two-bridge
(`Canon.Link.IsTwoBridge`) if the denominator closure of a rational tangle is a diagram of it.
The two notions agree for every link in `ℝ³`, read in period one.

## Main results

* `Published3.Links.TwoBridge.isRationalLink_iff_isTwoBridge`
-/

open scoped Manifold

namespace Published3.Links.TwoBridge

open Canon Canon.SlicedTangle Canon.UnorientedWord Autonomous.WordCat
open Lyubashenko.Contraction (padCups sliceOfSlab isPath_padCups isPath_sliceOfSlab
  wordClass_padCups cupsReachCrossings_padCups slabOfSlice_sliceOfSlab)

variable {n : ℕ}

/-- The word of a closed tangle, opposite crossings put above its minima, is a diagram of the link
of its circles. -/
theorem represents_padCups {T : TangleB 0 n} {w : List (Slab TangleB.RibbonCat.sig)}
    (hw : T.IsMorseWord w) (hp : IsPath [] w []) :
    (⟨(padCups w).map sliceOfSlab, isPath_sliceOfSlab (isPath_padCups hp)⟩ :
      SlicedTangle Unit (NoCoupon Unit) [] []).linkDiagram.Represents
        (Kontsevich.circleLink3 T).toPeriodOne := by
  set d : SlicedTangle Unit (NoCoupon Unit) [] [] :=
    ⟨(padCups w).map sliceOfSlab, isPath_sliceOfSlab (isPath_padCups hp)⟩
  obtain ⟨F, rfl, hF⟩ := FramedTangleB.exists_isBlackboard (T₀ := T) fun q hq => by
    rcases hq with ⟨i, -⟩ | ⟨i, t, k, hk, rfl⟩
    · exact i.elim0
    · have := (TangleB.proj_ne_zero_iff _).1 (hw.proj_ne_zero (j := (T.circle i t,
        deriv (T.circle i) t)) (Or.inr ⟨i, t, rfl⟩))
      simpa [hk.ne'] using this
  have hd : d.slices.map slabOfSlice = padCups w := by simp [d, Function.comp_def]
  have hclass : (TangleB.FramedHom.stacking.wordClass w hp).IsClassOf F := by
    have key : ∀ {v w' : List Bool} (h : IsPath v w w'), F.HasEnds v w' →
        (TangleB.FramedHom.stacking.wordClass w h).IsClassOf F := by
      rintro v w' h ⟨rfl, rfl⟩
      exact TangleB.FramedHom.stacking.isClassOf_wordClass_of_isBlackboard hF
        (fun i => i.elim0) hw
    exact key hp ⟨F.faceWord_of_no_arcs false, F.faceWord_of_no_arcs true⟩
  have h := (Lyubashenko.representsFramed_of_isClassOf d (cupsReachCrossings_padCups w)
    (hd.symm ▸ isPath_padCups hp : IsPath [] (d.slices.map slabOfSlice) []) (P := F) (by
      rwa [TangleB.FramedHom.stacking.wordClass_congr hd _ (isPath_padCups hp),
        wordClass_padCups hp]) (K := F.circleFramedLink) (.refl _)).represents
  have e : (F.circleFramedLink.mapLinear TangleB.tripleOfEuclid.symm).toLink =
      Kontsevich.circleLink3 F.toTangleB := Knot.Link.ext fun i t => by
    refine TangleB.tripleOfEuclid.symm_apply_eq.2 ?_
    rfl
  rw [← e]
  exact h

/-- Crossings above the minima add no maxima. -/
theorem countP_padCups : ∀ w : List (Slab TangleB.RibbonCat.sig),
    ((padCups w).map sliceOfSlab).countP isCapSlice = Kontsevich.Plat.numCaps w
  | [] => rfl
  | ⟨_, .cup _, _⟩ :: w | ⟨_, .cap _, _⟩ :: w | ⟨_, .box _, _⟩ :: w => by
    simp only [padCups, List.map_cons, List.countP_cons, countP_padCups w]
    rfl

/-- A rational link is drawn by a closed braid on two minima. -/
theorem exists_draws_of_isRationalLink {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : Knot.IsRationalLink L) :
    ∃ u : BraidWord 4, Draws (closeWord (platOf u)) L.toPeriodOne := by
  obtain ⟨T, w, hw, hiso, hcaps⟩ := QuiverSeries.exists_isMorseWord_of_isRationalLink hL
  have hp : IsPath [] w [] := by
    have h := hw.isPath_botWord_topWord
    rwa [show T.botWord = [] from T.faceWord_of_no_arcs false,
      show T.topWord = [] from T.faceWord_of_no_arcs true] at h
  have hne : (padCups w).map sliceOfSlab ≠ [] := by
    obtain _ | ⟨⟨l, g, r⟩, w⟩ := w
    · have := Kontsevich.ParenthesizedDiagram.eq_zero_of_isMorseWord_nil hw
      rcases hL.1 with rfl | rfl <;> simp at this
    · cases g <;> simp [padCups]
  obtain ⟨u, v, hv, i⟩ := exists_plainIsotopic_closeWord
    (isPath_sliceOfSlab (isPath_padCups hp)) hne ((countP_padCups _).trans_le hcaps)
  have hr := represents_padCups hw hp
  obtain ⟨M, hM⟩ :=
    LinkDiagram.IsPlanar.exists_represents (isPlanar_linkDiagram ⟨v, i.2.1⟩)
  obtain ⟨a, ha, j⟩ := exists_hasValue_linkDiagram
    ⟨(padCups w).map sliceOfSlab, isPath_sliceOfSlab (isPath_padCups hp)⟩
  obtain ⟨b, hb, k⟩ := exists_hasValue_linkDiagram ⟨v, i.2.1⟩
  exact ⟨u, ⟨v, i.2.1⟩, M, hv, hM,
    (Knot.Link.isIsotopic_toPeriodOne hiso).isIsotopicUnoriented.trans
      (hr.isIsotopic_of_plainIsotopic hM ha hb (j.trans (i.trans k.symm))).isIsotopicUnoriented⟩

/-- The slices of a braid word are crossings. -/
theorem gen_letters : ∀ {u : BraidWord 4}, ∀ x ∈ letters u, ∃ o, x.gen = .crossing o
  | [], x, h => by simp [letters] at h
  | _ :: u, x, h => by
    rcases List.mem_append.1 h with h | h
    · exact gen_letters x h
    · exact ⟨_, by rw [List.mem_singleton.1 h]⟩

/-- A link drawn by a closed braid on two minima is rational. -/
theorem isRationalLink_of_draws {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {u : BraidWord 4} (h : Draws (closeWord (platOf u)) L.toPeriodOne) : Knot.IsRationalLink L := by
  have hs : Same 4 (platOf u) (platOf (u ++ [(1, true), (1, false)])) :=
    same_platOf (by simp [BraidGroup.ofWord])
  have e : closeWord (platOf (u ++ [(1, true), (1, false)])) = ⟨0, .cup, 0⟩ :: ⟨2, .cup, 0⟩ ::
      ⟨1, .crossing false, 1⟩ :: ⟨1, .crossing true, 1⟩ :: (letters u ++ closeCaps) := by
    rw [closeWord, platOf, letters_append u [(1, true), (1, false)]]
    rfl
  have hreach : CupsReachCrossings (closeWord (platOf (u ++ [(1, true), (1, false)]))) := by
    rw [e]
    refine ((cupsReachCrossings_of_forall fun x hx => ?_).cons_cup
      (Or.inl (by simp [Reaches]))).cons_cup (Or.inr (by simp [Reaches]))
    simp only [List.mem_cons, List.mem_append, closeCaps, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | hx | rfl | rfl
    · simp
    · simp
    · obtain ⟨o, ho⟩ := gen_letters x hx
      simp [ho]
    · simp
    · simp
  have hcount : (closeWord (platOf (u ++ [(1, true), (1, false)]))).countP isMaximum = 2 := by
    have h0 : (letters u).countP isMaximum = 0 := List.countP_eq_zero.2 fun x hx => by
      obtain ⟨o, ho⟩ := gen_letters x hx
      simp [isMaximum, ho]
    rw [e]
    simp [List.countP_cons, h0, closeCaps, isMaximum]
  obtain ⟨L', hiso, hM, hmax⟩ := Knot.exists_isMorse_of_draws L hreach ((hs.closeWord.draws _).1 h)
  rw [hcount] at hmax
  choose p hp using fun i => Knot.heightMaxima_nonempty (L'.component i)
  have hinj : Function.Injective p := fun i j hij => by
    obtain ⟨s, hs, -⟩ := hp i
    obtain ⟨t, ht, -⟩ := hp j
    exact (L'.injective (hs.trans (hij.trans ht.symm))).1
  have hsub : Set.range p ⊆ ⋃ i, Knot.heightMaxima (L'.component i) := by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_iUnion.2 ⟨i, hp i⟩
  have hle := Set.encard_le_encard hsub
  rw [hmax, ← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin] at hle
  have hn : n ≤ 2 := by exact_mod_cast hle
  have h0 : n ≠ 0 := by
    rintro rfl
    simp at hmax
  refine ⟨by omega, L', hiso, hM, (congrArg Set.encard ?_).trans_le hmax.le⟩
  ext q
  simp only [Set.mem_iUnion]
  rfl

/-- **Rational links are the two-bridge links.** -/
theorem isRationalLink_iff_isTwoBridge {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    Knot.IsRationalLink L ↔ L.toPeriodOne.IsTwoBridge :=
  ⟨fun h => isTwoBridge_iff_exists_draws.2 (exists_draws_of_isRationalLink h), fun h =>
    let ⟨_, hu⟩ := isTwoBridge_iff_exists_draws.1 h
    isRationalLink_of_draws hu⟩

end Published3.Links.TwoBridge
