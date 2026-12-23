import Canon.Lemmas.WFoam.SKTG.StickBinary

/-!
# The stick-on at a closed component as a bilinear map

With the closed components cut open, the place of a stick-on at a closed component is one of
the pairs of ends of the first diagram. An arrow end slides across it when the second input is
the image of a chord diagram under `α` or when the first input has no arrows, so on those
inputs the wiring diagrams of the stick-on give a bilinear map.

## Main results

* `WFoamB.StickShape.exists_openedStickLoop`: the bilinear map.
-/

namespace WFoamB.StickShape

open Diagram ChordRel ArrowFlow ArrowSpace
open IsFoamOf (toFoam)

variable {K : Type*} [Field K] (S : StickShape)

/-- **The bilinear map of a stick-on at a pair.** -/
theorem exists_openedStickLoop (hn : 0 < S.bd.length) {G F : Diagram Unit} (hG : G.HasSkeleton)
    (hF : F.HasSkeleton) (hGb : G.boundary = S.bdA) (hFb : F.boundary = S.bdB) :
    ∃ (B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K)
      (J : Raw K true →ₗ[K] Opened K →ₗ[K] Opened K),
      (∀ A E : Diagram Unit, A.WenFree → E.WenFree → SameEdges G A → SameEdges F E →
        J (of K true A) (toOpened K (of K true E)) =
          S.stickMap K (ArrowSpace.juxt K true (of K true A) (of K true E))) ∧
      ∀ A : Diagram Unit, A.WenFree → SameEdges G A → ∀ y : Opened K,
        (y ∈ LinearMap.range (openedAlpha K) ∨ A.chords = []) →
          B (toOpened K (of K true A)) y = J (of K true A) y := by
  classical
  have hq : ∀ X : Diagram Unit, ∀ d d' : Diagram Unit, SameEdges d d' →
      (SameEdges X d' ↔ SameEdges X d) :=
    fun X d d' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  obtain ⟨PF, hPF⟩ := exists_keep (K := K) _ (hq F)
  obtain ⟨PG, hPG⟩ := exists_keep (K := K) _ (hq G)
  obtain ⟨P₀, hP₀⟩ := exists_keepDegree (K := K) 0
  let J₀ : Raw K true →ₗ[K] Raw K true →ₗ[K] Opened K :=
    ((ArrowSpace.juxt K true).compr₂ (S.stickMap K)).compl₁₂ PG PF
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hGe : G.ends = S.endsA := by rw [← Diagram.length_boundary, hGb, length_bdA]
  have hFe : F.ends = 1 + 2 * S.inner := by rw [← Diagram.length_boundary, hFb, length_bdB]
  -- slides of the second input
  obtain ⟨J', hJ'⟩ := exists_opened_desc (M := Raw K true →ₗ[K] Opened K) (fun _ => True)
    (fun _ _ _ => Iff.rfl) J₀.flip fun D hD hw _ k h0 hk hev h1 h2 m hm => by
    refine hom_ext_of fun A => ?_
    show S.stickMap K (ArrowSpace.juxt K true (PG _) (PF _)) =
      S.stickMap K (ArrowSpace.juxt K true (PG _) (PF _))
    by_cases hAq : A.WenFree ∧ SameEdges G A
    swap
    · rw [(hPG A).2 hAq, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    by_cases hDq : SameEdges F D
    · have h3 := hDq.appendAt_bindMarks (End.tangle k) m
      have hwa := wenFree_appendAt_bindMarks hw hm (End.tangle k)
      have hwp := wenFree_prependAt_of_appendAt hwa
        ((sameEdges_bindMarks (rmF m) D).isOut_eq (End.tangle k) ▸ h1) (End.tangle (k + 1))
      rw [(hPG A).1 hAq, (hPF _).1 ⟨hwa, h3.2⟩,
        (hPF _).1 ⟨hwp, h3.1.trans (sameEdges_prependAt _ m _)⟩]
      by_cases hA : A.Valid
      swap
      · rw [juxt_of_not_valid fun h => hA h.1, juxt_of_not_valid fun h => hA h.1]
      have hE := hasSkeleton_of_sameEdges h3.1 hF
      have hbE : (D.bindMarks (rmF m)).boundary = S.bdB := h3.1.boundary_eq.trans hFb
      refine S.stickMap_slide_snd hn hA hAq.1 (hAq.2.boundary_eq.trans hGb) hE hbE h0 ?_ ?_ ?_ ?_
        (valid_appendAt_bindMarks hD hw hm h1) hwa
      · rw [← hFe, ← hDq.1]; exact hk
      · rw [← hFe, ← hDq.1]; exact hev
      · rw [(sameEdges_bindMarks (rmF m) D).isOut_eq]; exact h1
      · rw [(sameEdges_bindMarks (rmF m) D).isOut_eq]; exact h2
    · have hnF : ∀ X : Diagram Unit, SameEdges (D.bindMarks (rmF m)) X →
          ¬(X.WenFree ∧ SameEdges F X) :=
        fun X hX h => hDq (h.2.trans (hX.symm.trans (sameEdges_bindMarks _ D).symm))
      rw [(hPF _).2 (hnF _ (sameEdges_appendAt _ m _)),
        (hPF _).2 (hnF _ (sameEdges_prependAt _ m _))]
  let J : Raw K true →ₗ[K] Opened K →ₗ[K] Opened K := J'.flip
  have hJ : ∀ A E : Diagram Unit, E.WenFree →
      J (of K true A) (toOpened K (of K true E)) = J₀ (of K true A) (of K true E) :=
    fun A E hE => LinearMap.congr_fun (hJ' E hE trivial) (of K true A)
  have hJm : ∀ (A : Diagram Unit) (b : ChordRel.Diag),
      J (of K true A) (toOpened K (ArrowSpace.mk K true
        (Orientation.orientSum K (openLoops (toFoam b.1))))) =
      if SameEdges F (openLoops (toFoam b.1)) then S.stickMap K (ArrowSpace.juxt K true
        (PG (of K true A))
        (ArrowSpace.mk K true (Orientation.orientSum K (openLoops (toFoam b.1))))) else 0 := by
    intro A b
    have hbw := wenFree_openLoops (SKTG.wenFree_toFoam fun h => b.2.ne_wen h rfl)
    have hflip : ∀ T, ((openLoops (toFoam b.1)).mapMarks (SKTG.flipMark T)).WenFree :=
      fun T h => by
      rw [marks_mapMarks] at h
      obtain ⟨z, hz, e⟩ := List.mem_map.1 h
      exact Orientation.flipMark_ne_wen T (fun e' : z = Mark.wen => hbw (e' ▸ hz)) e
    simp only [Orientation.mk_orientSum, map_sum]
    split_ifs with hbF
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [hJ A _ (hflip T)]
      show S.stickMap K (ArrowSpace.juxt K true (PG _) (PF _)) = _
      rw [(hPF _).1 ⟨hflip T, hbF.trans (sameEdges_mapMarks _ _)⟩]
    · refine Finset.sum_eq_zero fun T _ => ?_
      rw [hJ A _ (hflip T)]
      show S.stickMap K (ArrowSpace.juxt K true (PG _) (PF _)) = _
      rw [(hPF _).2 fun h => hbF (h.2.trans (sameEdges_mapMarks _ _).symm)]
      simp only [map_zero]
  let R : Submodule K (Opened K) := LinearMap.range (openedAlpha K)
  -- slides of the first input
  obtain ⟨U₁, hU₁⟩ := exists_opened_desc (M := R →ₗ[K] Opened K) _ (hq G) (J.compl₂ R.subtype)
    fun D hD hw hDG k h0 hk hev h1 h2 m hm => by
    refine LinearMap.ext fun y => ?_
    have h3 := hDG.appendAt_bindMarks (End.tangle k) m
    have hwa := wenFree_appendAt_bindMarks hw hm (End.tangle k)
    have hwp := wenFree_prependAt_of_appendAt hwa
      ((sameEdges_bindMarks (rmF m) D).isOut_eq (End.tangle k) ▸ h1) (End.tangle (k + 1))
    obtain ⟨_, c, rfl⟩ := y
    show J _ (openedAlpha K c) = J _ (openedAlpha K c)
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single b r =>
      simp only [openedAlpha, Finsupp.linearCombination_single, map_smul, hJm]
      refine congrArg (r • ·) ?_
      split_ifs with hbF
      · rw [(hPG _).1 ⟨hwa, h3.2⟩, (hPG _).1 ⟨hwp, h3.1.trans (sameEdges_prependAt _ m _)⟩]
        have hE := hasSkeleton_of_sameEdges h3.1 hG
        have hEb := h3.1.boundary_eq.trans hGb
        have hbv := SKTG.valid_openLoops_toFoam b.2.1
        have hbw := wenFree_openLoops (SKTG.wenFree_toFoam fun h => b.2.ne_wen h rfl)
        have hbb := hbF.boundary_eq.trans hFb
        have hva := valid_appendAt_bindMarks hD hw hm h1
        by_cases hne : k = S.place
        · subst hne
          exact S.stickMap_slide_place hn hE hEb hbv (show b.1.caps = 0 from b.2.2.1) hbw hbb
            hva hwa
        · simp only [Orientation.mk_orientSum, map_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          refine S.stickMap_slide_fst hn hE hEb (Orientation.valid_flip hbv T) (fun h => ?_)
            ((sameEdges_mapMarks _ _).boundary_eq.trans hbb) h0 ?_ ?_ ?_ ?_ hne hva hwa
          · rw [marks_mapMarks] at h
            obtain ⟨z, hz, e⟩ := List.mem_map.1 h
            exact Orientation.flipMark_ne_wen T (fun e' : z = Mark.wen => hbw (e' ▸ hz)) e
          · rw [← hGe, ← hDG.1]; exact hk
          · rw [← hGe, ← hDG.1]; exact hev
          · rw [(sameEdges_bindMarks (rmF m) D).isOut_eq]; exact h1
          · rw [(sameEdges_bindMarks (rmF m) D).isOut_eq]; exact h2
      · rfl
  obtain ⟨U₀, hU₀⟩ := exists_opened_desc (M := Opened K →ₗ[K] Opened K) _ (hq G) (J ∘ₗ P₀)
    fun D hD hw hDG k h0 hk hev h1 h2 m hm => by
    have hc : D.chords.length ≠ 0 := fun h => by
      rcases hD.mark_lt hm with rfl | ⟨j, hj, -⟩
      · exact hw hm
      · omega
    show J (P₀ _) = J (P₀ _)
    rw [(hP₀ _).2
        (show (appendAt (End.tangle k) m (D.bindMarks (rmF m))).chords.length ≠ 0 from hc),
      (hP₀ _).2 (show (prependAt (End.tangle (k + 1)) m (D.bindMarks (rmF m))).chords.length ≠ 0
        from hc)]
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl R
  let π : Opened K →ₗ[K] R := R.projectionOnto T hT
  have hπ : ∀ y ∈ R, (π y : Opened K) = y := fun y hy =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hT ⟨y, hy⟩)
  refine ⟨U₁.compl₂ π + U₀.compl₂ (LinearMap.id - R.subtype ∘ₗ π), J,
    fun A E hAw hEw hAG hEF => ?_, fun A hAw hAG y hy => ?_⟩
  · rw [hJ A E hEw]
    show S.stickMap K (ArrowSpace.juxt K true (PG _) (PF _)) = _
    rw [(hPG A).1 ⟨hAw, hAG⟩, (hPF E).1 ⟨hEw, hEF⟩]
  · show U₁ _ (π y) + U₀ _ (y - (π y : Opened K)) = _
    rw [hU₁ A hAw hAG, hU₀ A hAw hAG]
    show J _ (π y : Opened K) + J (P₀ _) (y - (π y : Opened K)) = _
    rcases hy with hy | hy
    · rw [hπ y hy, sub_self, map_zero, add_zero]
    · rw [(hP₀ _).1 (show A.chords.length = 0 by rw [hy]; rfl), ← map_add, add_sub_cancel]

end WFoamB.StickShape
