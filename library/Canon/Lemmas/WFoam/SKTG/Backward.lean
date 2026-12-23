import Canon.Lemmas.WFoam.SKTG.Compatibility
import Canon.Lemmas.WFoam.SKTG.GeneratorsAgree
import Canon.Lemmas.WFoam.SKTG.OpenedGlueMaps
import Canon.Lemmas.WFoam.SKTG.BalloonActs
import Canon.Lemmas.WFoam.SKTG.Generation
import Canon.Lemmas.WFoam.SKTG.InsertLoopBinary
import Canon.Lemmas.WFoam.SKTG.OpenedUnzipActs
import Canon.Lemmas.WFoam.SKTG.StickActs
import Canon.Lemmas.WFoam.SKTG.UnionBinary
import Canon.Lemmas.WFoam.SKTG.StrandBubbleAgree
import Canon.Lemmas.WFoam.SKTG.TwistAgree
import Canon.Lemmas.WFoam.SKTG.TwistOpened
import Canon.Lemmas.WFoam.SKTG.VertexDelete
import Canon.Lemmas.WFoam.Classify.Correspondence

/-!
# A normalised solution of both equations gives a compatible expansion

The opened values of the foams of knotted graphs and `α` of their values intertwine one family
of operations and agree on the twisted bubbles and on the six graphs that generate the
skeleta, so they agree everywhere and the expansion is compatible (Bar-Natan–Dancso II, proof
of Theorem 4.27).

## Main results

* `WFoamB.SKTG.isCompatible_of_isSolution`.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open WFoamB.Diagram

namespace SKTG

open ArrowSpace ArrowAlgebra IsFoamOf

variable {K : Type*} [Field K] [CharZero K]

/-- The graphs from which the skeleta are generated. -/
def generators : List (Diagram Bool) :=
  [strandDiagram, bubbleDiagram, twistDiagram true, associatorDiagram, nooseDiagram,
    balloonDiagram]

/-- The skeleton keeps the wens. -/
theorem mem_marks_skeleton_of_wen {d : Diagram Bool} (h : Mark.wen ∈ d.marks) :
    Mark.wen ∈ (d.skeleton : Diagram Unit).marks := by
  rcases Diagram.mem_marks.1 h with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
  · exact Diagram.mem_marks.2 (Or.inl ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩,
      List.mem_filter.2 ⟨hx, by simp⟩⟩)
  · exact Diagram.mem_marks.2 (Or.inr ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩,
      List.mem_filter.2 ⟨hx, by simp⟩⟩)

/-- A property of the skeleta of generators holds at their skeleta. -/
theorem skeletonOf_mem {P : Skeleton → Prop}
    (h : ∀ g ∈ generators.map fun d => (d.skeleton : Diagram Unit), P (Quot.mk _ g))
    {d : Diagram Bool} (hd : d.Valid) (hm : d ∈ generators) : P (skeletonOf d) := by
  have h' := h _ (List.mem_map.2 ⟨d, hm, rfl⟩)
  unfold skeletonOf
  rwa [proper_eq hd]

omit [CharZero K] in
/-- Agreement on a planar diagram. -/
theorem agreeOn_skeleton_of_eq {F : ∀ α, sKTG.Obj α → ℕ → Opened K}
    {Ψ : Diagram Bool → ℕ → Opened K} {k : ℕ} {d : Diagram Bool} (hd : IsDiagram d)
    (hspec : classFamily Ψ _ (ofDiagram d hd).2 k = Ψ d k)
    (h : F _ (ofDiagram d hd).2 k = Ψ d k) :
    AgreeOn F (classFamily Ψ) k (Quot.mk _ (d.skeleton : Diagram Unit)) := by
  have h' := AgreeOn.of_isDiagram (F := F) (G := classFamily Ψ) hd (h.trans hspec.symm)
  unfold skeletonOf at h'
  rwa [proper_eq hd.1] at h'

/-- **A normalised solution of the twist and associator equations gives a compatible
expansion.** -/
theorem isCompatible_of_isSolution
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m} {Φ : Ass K (Fin 3)}
    (hZu : IsHomomorphicExpansionU K Zu) (hA : IsHorizontalChordAssociator Φ)
    (hΦ : IsHorizontalSeries K (Zu _ sKTG.rightAssociator.2) Φ) (hn : IsNooseValue K Zu)
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Zw)
    (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Zw α x)) {b : tr K (Fin 2)} {D : tder K 2}
    (hV : IsVertexValue K true Zw (exp (wheelsOfTr b + upper D 0))) {u : tder K 2}
    (hu : IsSolution u) (hVu : IsVertexTangentialAut (exp (wheelsOfTr b + upper D 0)) u)
    (htw : IsTwistSolution u) (hass : IsAssociatorSolution Φ u)
    (h1 : component (FreeAlgebra.gradedPart K (Fin 2)) 1
      ((u : Fin 2 → Ass K (Fin 2)) 1) = 0) :
    IsCompatible K Zu Zw := by
  set V : Series K 2 := exp (wheelsOfTr b + upper D 0) with hVdef
  obtain ⟨g₀, hC⟩ := IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum
    isOnSkeleton_capGen (hg (capGen true).1 (capGen true).2)
  set C : Series K 1 := exp (wheelsOfTr (tr.mk g₀)) with hCdef
  have hVs : IsVertexSeries V := hZ.isVertexSeries_of_isVertexValue hg hV
  have hC0 : component (degreePart K 1) 0 C = 1 := GradedCompletion.component_zero_exp _
  have hD : (D : Fin 2 → Ass K (Fin 2)) = ins ![some 1, some 0] (u : Fin 2 → Ass K (Fin 2)) := by
    rw [tanExp_injOn_tder u.2 (ins_mem_tder _ D.2) (eq_ins_swap_of_isVertexTangentialAut hVu),
      ins_ins]
    refine (StrandWords.ins_some _).symm.trans ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  set X : BoxValues K := BoxValues.standard (fun _ => V) C with hX
  obtain ⟨U, hUα, hUv, hUr⟩ := exists_openedUnary (fun _ => V) C
    (fun ε g hg' _ => exists_actsAs_unzip hVs C ε hg')
  obtain ⟨B, hBα, hBv, hBr⟩ := exists_openedGlue (fun _ => V) C
    (fun j g f hg' hf' hgc hfc hfit => by
      have hdel := StrandWords.cableSeries_single_eq_one hVu hVs.unitary
      rcases j with (ε | k) | ⟨⟨⟩⟩ | ⟨ε | k, sg⟩
      · exact exists_actsAs₂_insert V C hg' hf' hfit
      · exact exists_actsAs₂_insertLoop V C hg' hf' hfit
      · exact exists_actsAs₂_union V C hfit
      · exact exists_actsAs₂_stick V C hVs.component_zero hC0 hdel hg' hf' hfit
      · exact exists_actsAs₂_stickLoop V C hVs.component_zero hC0 hdel hg' hf' hfit)
  have hiso : ∀ a b, Isotopic a b → openedValue K X a = openedValue K X b :=
    fun a b h => openedValue_eq_of_isotopic hZ hg hV hC h
  refine isCompatible_of_openedValue_eq hZ hg hV hC fun _ _ x hx m =>
    openedValue_eq_alphaFamily hZu hUα hBα hZ hg hV hC hVs.component_zero hC0 rfl hUv hBv
      (gens := generators.map fun d => (d.skeleton : Diagram Unit))
      (fun P hgen h₁ h₂ g hg hc hw he => skeleton_induction h₁ h₂
        (skeletonOf_mem hgen (d := strandDiagram) (by decide) (by simp [generators]))
        (skeletonOf_mem hgen (by decide) (by simp [generators]))
        ⟨true, skeletonOf_mem hgen (by decide) (by simp [generators])⟩
        (skeletonOf_mem hgen (by decide) (by simp [generators]))
        (skeletonOf_mem hgen (by decide) (by simp [generators]))
        (skeletonOf_mem hgen (by decide) (by simp [generators])) hg hc hw he)
      (fun k hk hG => ?_) x hx m
  have hspec : ∀ {d : Diagram Bool} (hd : IsDiagram d),
      classFamily (openedValue K X) _ (ofDiagram d hd).2 k = openedValue K X d k := fun _ =>
    congrFun (classFamily_spec hiso _ rfl) k
  have htwist : ∀ (α : sKTGSig.Kind) (x : sKTG.Obj α) (up : Bool),
      x.1 = Quot.mk _ (twistDiagram up) →
        alphaFamily Zu α x k = openedValue K X (twistDiagram up) k := fun α x up hx => by
    obtain ⟨c, hc, -⟩ := exists_representative (Zu α x k).2
    have hs : (Quot.mk _ ((twistDiagram up).skeleton : Diagram Unit) : Skeleton) = α.1 := by
      have h := (congrArg Class.skeleton hx).symm.trans x.2.2
      change skeletonOf (twistDiagram up) = α.1 at h
      unfold skeletonOf at h
      rwa [proper_eq (show (twistDiagram up).Valid by cases up <;> decide)] at h
    rw [openedValue_twistDiagram hVs hVu htw C up k,
      alphaFamily_eq_toOpened Zu x (g := ((twistDiagram up).skeleton : Diagram Unit)) rfl hs hc]
    exact congrArg (toOpened K) (mk_alphaLin_twistDiagram hZu hA hΦ hx hc)
  have hF := intertwines_alphaFamily hZu hUα hBα k
  have hgap : ∀ {d : Diagram Bool} (hd : IsDiagram d),
      alphaFamily Zu _ (ofDiagram d hd).2 k = openedValue K X d k →
        gap (alphaFamily Zu) (classFamily (openedValue K X)) k d hd = 0 := fun hd h => by
    rw [gap, hspec hd, h, sub_self]
  have hstrand : alphaFamily Zu _ (ofDiagram _ isDiagram_strandDiagram).2 k =
      openedValue K X strandDiagram k := alphaFamily_strandDiagram hZu V C k
  have hbubble : alphaFamily Zu _ (ofDiagram _ isDiagram_bubbleDiagram).2 k =
      openedValue K X bubbleDiagram k := alphaFamily_bubbleDiagram hZu hVs C k
  have hnoose : alphaFamily Zu _ (ofDiagram _ isDiagram_nooseDiagram).2 k =
      openedValue K X nooseDiagram k := alphaFamily_noose hVs C hn hu h1 hD k
  have hassoc : alphaFamily Zu _ (ofDiagram _ isDiagram_associatorDiagram).2 k =
      openedValue K X associatorDiagram k := alphaFamily_rightAssociator hVs C hA hΦ hVu hass k
  have hballoon : alphaFamily Zu _ (ofDiagram _ isDiagram_balloonDiagram).2 k =
      openedValue K X balloonDiagram k := by
    refine (eq_balloon hF hG hk (hgap _ hstrand) (hgap _ hbubble) (hgap _ hnoose) (hgap _ hassoc)
      (actsAlongZigzag hBr
        (fun i => by obtain ⟨g, e, h⟩ := hUr i; exact ⟨g, e, h.2.2⟩)
        fun d hd hm => ?_) ?_ ?_).trans (hspec _)
    · have hsk : (d.skeleton : Diagram Unit).Valid := (isGraph_skeleton hd.1).1
      rw [classFamily_spec hiso _ rfl]
      exact openedValue_zero_skeleton (fun _ => hVs.component_zero) hC0 hd.1
        (fun hw => List.not_mem_nil (hm ▸ mem_marks_skeleton_of_wen hw)) hsk hm
    · obtain ⟨c, hc, -⟩ := exists_representative
        (Zu _ (ofDiagram _ isDiagram_balloonDiagram).2 k).2
      rw [alphaFamily, ← hc, openedAlphaMap_mk]
      exact openedAlpha_mem_range_of_mem_chordSpace (hc ▸ SetLike.coe_mem _)
    · rw [hspec]
      exact openedValue_balloon_mem_range V C k
  have hspec' : ∀ (α : sKTGSig.Kind) (x : sKTG.Obj α) (up : Bool),
      x.1 = Quot.mk _ (twistDiagram up) →
        alphaFamily Zu α x k = classFamily (openedValue K X) α x k := fun α x up hx => by
    rw [htwist α x up hx, classFamily_spec hiso x hx]
  refine ⟨hspec', fun g hg' => ?_⟩
  obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hg'
  simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hd'
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact agreeOn_skeleton_of_eq _ (hspec isDiagram_strandDiagram) hstrand
  · exact agreeOn_skeleton_of_eq _ (hspec isDiagram_bubbleDiagram) hbubble
  · exact agreeOn_skeleton_of_eq (by decide) (hspec _) (htwist _ _ true rfl)
  · exact agreeOn_skeleton_of_eq _ (hspec isDiagram_associatorDiagram) hassoc
  · exact agreeOn_skeleton_of_eq _ (hspec isDiagram_nooseDiagram) hnoose
  · exact agreeOn_skeleton_of_eq _ (hspec isDiagram_balloonDiagram) hballoon

end SKTG

end WFoamB
