import Canon.Lemmas.WFoam.SKTG.StickVertex
import Canon.Lemmas.WFoam.SKTG.StickAlpha
import Canon.Lemmas.WFoam.SKTG.OpenedGlueMaps
import Canon.Lemmas.WFoam.SKTG.OpenedDegreeZero
import Canon.Lemmas.WFoam.SKTG.OpenedClose
import Canon.Lemmas.WFoam.Eval.Standard

/-!
# The stick-ons on the diagrams with the closed components cut open

The value of a stick-on is the wiring diagrams of the stick-on applied to the values of the two
diagrams: below a degree the values of the diagram that is stuck on are images of chord
diagrams, and then the box at the new vertex leaves no trace. So the stick-ons act by the
bilinear maps of their wiring diagrams.

## Main results

* `WFoamB.SKTG.exists_actsAs₂_stick`, `WFoamB.SKTG.exists_actsAs₂_stickLoop`: the bilinear maps.
-/

namespace WFoamB

open Diagram ArrowFlow ArrowSpace ArrowAlgebra ChordRel
open IsFoamOf (toFoam foamType)

namespace SKTG

/-- A diagram is valid when it is so read with other legs at the vertices. -/
theorem valid_of_relabel {σ : Type} (T : ℕ → Bool) {d : Diagram σ}
    (h : (SKTG.relabel T d).Valid) : d.Valid := by
  have h2 := valid_relabel T h
  have e1 : (SKTG.relabel T (SKTG.relabel T d)).strandEnds = d.strandEnds := by
    simp [SKTG.relabel, Diagram.mapEnds, setVertices, setStrands, strandEnds, List.map_map,
      List.flatMap_map, flipEnd_flipEnd]
  have e2 : (SKTG.relabel T (SKTG.relabel T d)).skeletonEnds = d.skeletonEnds := by
    simp [SKTG.relabel, Diagram.mapEnds, setVertices, setStrands, skeletonEnds]
  refine ⟨?_, ?_⟩
  · show d.strandEnds.Perm d.skeletonEnds
    rw [← e1, ← e2]
    exact h2.1
  · simpa [SKTG.relabel, Diagram.mapEnds, setVertices, setStrands, Diagram.marks, Diagram.words,
      List.map_map, Function.comp_def] using h.2

end SKTG

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- The sum over the directions of a diagram without arrows is the diagram. -/
theorem mk_orientSum_of_chords {d : Diagram Unit} (hc : d.chords = []) :
    mk K true (Orientation.orientSum K d) = of K true d := by
  have hid : SKTG.flipMark ∅ = id := funext fun z => by
    rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl <;> rfl
  rw [Orientation.mk_orientSum, hc, List.length_nil, Finset.range_zero, Finset.powerset_empty,
    Finset.sum_singleton]
  congr 1
  conv_rhs => rw [← mk_eta d]
  simp [Diagram.mapMarks, hid, setStrands, setLoops]

/-- The image of a chord diagram without chords. -/
theorem toOpened_toFoam_mem_range {b : Diagram Unit} (hb : ChordRel.IsChordDiagram b)
    (hc : b.chords = []) :
    toOpened K (of K true (openLoops (toFoam b))) ∈ LinearMap.range (openedAlpha K) :=
  ⟨Finsupp.single ⟨b, hb⟩ 1, by
    rw [openedAlpha, Finsupp.linearCombination_single, one_smul]
    exact congrArg (toOpened K) (mk_orientSum_of_chords (d := openLoops (toFoam b)) hc)⟩

end ArrowSpace

namespace StickShape

variable {K : Type*} [Field K] [CharZero K] (S : StickShape) (V : Series K 2) (C : Series K 1)

/-- The value of degree zero of the bare vertex. -/
theorem value_bareVertex_zero (hV : GradedCompletion.component (degreePart K 2) 0 V = 1) :
    value K true (BoxValues.standard (fun _ => V) C)
        (S.vertexDiagram [] [] [] ([] : List Bool)) 0 =
      ArrowSpace.of K true (S.vertexDiagram [] [] [] []) := by
  obtain ⟨hF, hval⟩ := S.value_bareVertex (fun _ => V) C 0
  rw [hval, show GradedCompletion.component (degreePart K 2) 0 (vertexSeries K V S.tv _ _) = 1 by
      refine component_zero_switchSeries _ ?_
      split_ifs
      · exact hV
      · rw [component_tailSignSeries, hV, map_one],
    show (1 : ArrowAlgebra K 2) = ArrowAlgebra.of K (1 : StrandDiagram 2) by
      rw [ArrowAlgebra.of, ← MonoidAlgebra.one_def, map_one],
    fill_of K true hF, fillIn_vertexSlots]
  have hw : ∀ l, legWord (1 : StrandDiagram 2) l = [] := fun l => by
    unfold legWord
    split_ifs <;> rfl
  rw [hw, hw, hw, show (1 : StrandDiagram 2).degree = 0 from StrandDiagram.degree_empty 2]
  rfl

variable {V C} {A F : Diagram Unit} {E : Diagram Bool}

/-- **The box at the new vertex leaves no trace on values** that are images of chord
diagrams. -/
theorem toOpened_stickRewire_value (hn : 0 < S.bd.length) (hstub : S.lS ≠ 0)
    (hV0 : GradedCompletion.component (degreePart K 2) 0 V = 1)
    (hdel : ∀ j : Fin 2, cableSeries K ![j] V = 1)
    (hA : A.Valid) (hAw : A.WenFree) (hAb : A.boundary = S.bdA) (hE : E.Valid) (hEw : E.WenFree)
    (hFE : SameEdges F E) (hF : F.HasSkeleton) (hFb : F.boundary = S.bdB) {q r : ℕ}
    (hq : r ≠ 0 → toOpened K (value K true (BoxValues.standard (fun _ => V) C) E q) ∈
      LinearMap.range (openedAlpha K)) :
    toOpened K (S.stickRewire K (ArrowSpace.juxt K true
        (ArrowSpace.juxt K true (ArrowSpace.of K true A)
          (value K true (BoxValues.standard (fun _ => V) C) E q))
        (value K true (BoxValues.standard (fun _ => V) C)
          (S.vertexDiagram [] [] [] ([] : List Bool)) r))) =
      if r = 0 then S.stickMap K (ArrowSpace.juxt K true (ArrowSpace.of K true A)
        (value K true (BoxValues.standard (fun _ => V) C) E q)) else 0 := by
  classical
  set X := BoxValues.standard (fun _ => V) C
  split_ifs with hr
  · subst hr
    rw [S.value_bareVertex_zero V C hV0]
    rfl
  obtain ⟨PF, hPF⟩ := exists_keep (K := K) (fun d => SameEdges F d)
    fun d d' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  set v := value K true X (S.vertexDiagram [] [] [] ([] : List Bool)) r with hv
  set Φ : ArrowSpace.Raw K true →ₗ[K] Opened K := toOpened K ∘ₗ S.stickRewire K ∘ₗ
    (ArrowSpace.juxt K true).flip v ∘ₗ ArrowSpace.juxt K true (ArrowSpace.of K true A) with hΦ
  show Φ (value K true X E q) = 0
  have hFe : F.ends = 1 + 2 * S.inner := by rw [← Diagram.length_boundary, hFb, length_bdB]
  obtain ⟨U, hU⟩ := exists_opened_desc (M := Opened K) (fun _ => True) (fun _ _ _ => Iff.rfl)
    (Φ ∘ₗ PF) fun D hD hw _ k h0 hk hev h1 h2 m hm => by
    show Φ (PF _) = Φ (PF _)
    by_cases hDq : SameEdges F D
    swap
    · have hnF : ∀ Y : Diagram Unit, SameEdges (D.bindMarks (rmF m)) Y →
          ¬(Y.WenFree ∧ SameEdges F Y) :=
        fun Y hY h => hDq (h.2.trans (hY.symm.trans (sameEdges_bindMarks _ D).symm))
      rw [(hPF _).2 (hnF _ (sameEdges_appendAt _ m _)),
        (hPF _).2 (hnF _ (sameEdges_prependAt _ m _))]
    have h3 := hDq.appendAt_bindMarks (End.tangle k) m
    have hwa := wenFree_appendAt_bindMarks hw hm (End.tangle k)
    have hwp := wenFree_prependAt_of_appendAt hwa
      ((sameEdges_bindMarks (rmF m) D).isOut_eq (End.tangle k) ▸ h1) (End.tangle (k + 1))
    rw [(hPF _).1 ⟨hwa, h3.2⟩, (hPF _).1 ⟨hwp, h3.1.trans (sameEdges_prependAt _ m _)⟩]
    obtain ⟨hFr, hval⟩ := S.value_bareVertex (fun _ => V) C r
    simp only [hΦ, hv, LinearMap.comp_apply, LinearMap.flip_apply]
    rw [hval]
    generalize GradedCompletion.component (degreePart K 2) r _ = x
    induction x using ArrowAlgebra.induction_of with
    | h0 => simp
    | hadd u w hu hw' => simp only [map_add, hu, hw']
    | hof c T =>
      simp only [map_smul, fill_of K true hFr]
      refine congrArg (c • ·) ?_
      have hV := StrandDiagram.valid_fillIn hFr T
      have hFw : S.vertexSlots.WenFree := by
        intro hm
        have : ∀ l, Mark.wen ∉ legSlot l := fun l => by
          unfold legSlot
          split_ifs <;> simp [(over_ne_wen _).symm]
        cases hb : S.β <;>
          simp [vertexSlots, vertexDiagram, hb, Diagram.marks, Diagram.words, this] at hm
      have hVw := StrandDiagram.wenFree_fillIn hFw T
      rw [fillIn_vertexSlots] at hV hVw ⊢
      refine S.toOpened_stickRewire_slide_snd hn hV hVw hA hAw hAb
        (hasSkeleton_of_sameEdges h3.1 hF) (h3.1.boundary_eq.trans hFb) h0 ?_ ?_ ?_ ?_
        (valid_appendAt_bindMarks hD hw hm h1) hwa
      · rw [← hFe, ← hDq.1]; exact hk
      · rw [← hFe, ← hDq.1]; exact hev
      · rw [(sameEdges_bindMarks (rmF m) D).isOut_eq]; exact h1
      · rw [(sameEdges_bindMarks (rmF m) D).isOut_eq]; exact h2
  have e : Φ (value K true X E q) = U (toOpened K (value K true X E q)) :=
    map_value_eq X hE hEw q (f := Φ) (g := U ∘ₗ toOpened K) fun D _ hDw hED => by
      refine Eq.trans ?_ (hU D hDw trivial).symm
      exact congrArg Φ ((hPF D).1 ⟨hDw, hFE.trans hED⟩).symm
  obtain ⟨c, hc⟩ := hq hr
  rw [e, ← hc]
  clear hc
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => rw [map_add, map_add, hu, hw, add_zero]
  | single b s =>
    rw [openedAlpha, Finsupp.linearCombination_single, map_smul]
    have hbv := SKTG.valid_openLoops_toFoam b.2.1
    have hbw := wenFree_openLoops (SKTG.wenFree_toFoam fun h => b.2.ne_wen h rfl)
    suffices U (toOpened K (ArrowSpace.mk K true
        (Orientation.orientSum K (openLoops (toFoam b.1))))) = 0 by rw [this, smul_zero]
    by_cases hbF : SameEdges F (openLoops (toFoam b.1))
    · have h0 := S.toOpened_stickRewire_vertex (K := K) hn hstub hA hAw hAb hbv
        (show b.1.caps = 0 from b.2.2.1) hbw (hbF.boundary_eq.trans hFb) (W := fun _ => V) hdel C r
      rw [if_neg hr] at h0
      refine (map_orientSum_eq hbv hbw (f := U ∘ₗ toOpened K) (g := Φ) fun D _ hDw hbD => ?_).trans
        h0
      exact (hU D hDw trivial).trans (congrArg Φ ((hPF D).1 ⟨hDw, hbF.trans hbD⟩))
    · refine (map_orientSum_eq hbv hbw (f := U ∘ₗ toOpened K) (g := 0) fun D _ hDw hbD => ?_).trans
        (LinearMap.zero_apply _)
      exact ((hU D hDw trivial).trans (congrArg Φ ((hPF D).2 fun h =>
        hbF (h.2.trans hbD.symm)))).trans (map_zero Φ)

/-- **The value of the stick-on of two diagrams**, read modulo slides. -/
theorem toOpened_value_finish (hn : 0 < S.bd.length) (hstub : S.lS ≠ 0)
    (hV0 : GradedCompletion.component (degreePart K 2) 0 V = 1)
    (hdel : ∀ j : Fin 2, cableSeries K ![j] V = 1) {A : Diagram Bool}
    (hA : A.Valid) (hAw : A.WenFree) (hAb : A.boundary = S.bdA) (hE : E.Valid) (hEw : E.WenFree)
    (hFE : SameEdges F E) (hF : F.HasSkeleton) (hFb : F.boundary = S.bdB) {m : ℕ}
    (hq : ∀ q < m, toOpened K (value K true (BoxValues.standard (fun _ => V) C) E q) ∈
      LinearMap.range (openedAlpha K)) :
    ((S.closing (Diagram.juxt A E).vertices).finish (Diagram.juxt A E)).Valid ∧
    toOpened K (value K true (BoxValues.standard (fun _ => V) C)
        ((S.closing (Diagram.juxt A E).vertices).finish (Diagram.juxt A E)) m) =
      ∑ t ∈ Finset.antidiagonal m, S.stickMap K (ArrowSpace.juxt K true
        (value K true (BoxValues.standard (fun _ => V) C) A t.1)
        (value K true (BoxValues.standard (fun _ => V) C) E t.2)) := by
  classical
  set X := BoxValues.standard (fun _ => V) C
  have hEb : E.boundary = S.bdB := hFE.boundary_eq.trans hFb
  obtain ⟨d₁, d₂, d₃, v₁, v₂, v₃, v₄, e₁, e₂, e₃, e₄⟩ :=
    S.exists_stick_steps hA hAb hE hEb (S.valid_bareVertex (σ := Bool))
  rw [S.marked_nil] at v₄ e₄
  refine ⟨v₄, ?_⟩
  set bare : Diagram Bool := S.vertexDiagram [] [] [] [] with hbare
  have hJ := hA.juxt hE
  have hD := hJ.juxt (S.valid_bareVertex (σ := Bool))
  have hval : value K true X ((S.closing (Diagram.juxt A E).vertices).finish (Diagram.juxt A E)) m =
      ∑ t ∈ Finset.antidiagonal m, ∑ u ∈ Finset.antidiagonal t.1, S.stickRewire K
        (ArrowSpace.juxt K true (ArrowSpace.juxt K true (value K true X A u.1)
          (value K true X E u.2)) (value K true X bare t.2)) := by
    rw [value_same K true X v₄ (v₃.rewire _) e₄, value_rewire K true X v₃,
      value_same K true X v₃ (v₂.rewire _) e₃, value_rewire K true X v₂,
      value_same K true X v₂ (v₁.rewire _) e₂, value_rewire K true X v₁,
      value_same K true X v₁ (hD.rewire _) e₁, value_rewire K true X hD,
      value_juxt K true X hJ (S.valid_bareVertex (σ := Bool)), value_juxt K true X hA hE,
      BoxValues.shift_standard, BoxValues.shift_standard]
    simp only [juxtSeries, stickRewire, map_sum, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  simp only [hval, map_sum]
  rw [Finset.sum_eq_single_of_mem ((m, 0) : ℕ × ℕ) (by simp)]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hsum := Finset.mem_antidiagonal.1 hu
    refine map_value_eq X hA hAw u.1
      (f := toOpened K ∘ₗ S.stickRewire K ∘ₗ (ArrowSpace.juxt K true).flip (value K true X bare 0)
        ∘ₗ (ArrowSpace.juxt K true).flip (value K true X E u.2))
      (g := S.stickMap K ∘ₗ (ArrowSpace.juxt K true).flip (value K true X E u.2))
      fun D hD hDw hAD => ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, hbare]
    rw [S.toOpened_stickRewire_value hn hstub hV0 hdel hD hDw (hAD.boundary_eq.trans hAb) hE hEw
      hFE hF hFb fun h => absurd rfl h, if_pos rfl]
  · intro t ht hne
    have hsum := Finset.mem_antidiagonal.1 ht
    have ht2 : t.2 ≠ 0 := fun h => hne (Prod.ext (by omega) h)
    refine Finset.sum_eq_zero fun u hu => ?_
    have husum := Finset.mem_antidiagonal.1 hu
    refine (map_value_eq X hA hAw u.1
      (f := toOpened K ∘ₗ S.stickRewire K ∘ₗ (ArrowSpace.juxt K true).flip (value K true X bare t.2)
        ∘ₗ (ArrowSpace.juxt K true).flip (value K true X E u.2))
      (g := (0 : ArrowSpace.Raw K true →ₗ[K] Opened K))
      fun D hD hDw hAD => ?_).trans (LinearMap.zero_apply _)
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.zero_apply, hbare]
    rw [S.toOpened_stickRewire_value hn hstub hV0 hdel hD hDw (hAD.boundary_eq.trans hAb) hE hEw
      hFE hF hFb fun _ => hq _ (by omega), if_neg ht2]

omit [CharZero K] in
/-- The stick-on of a diagram and the sum over the directions of another, by a bilinear map
that is the stick-on on single diagrams. -/
theorem map_orientSum_stickMap {J : ArrowSpace.Raw K true →ₗ[K] Opened K →ₗ[K] Opened K}
    {G A b : Diagram Unit}
    (hJ : ∀ A E : Diagram Unit, A.Valid → E.Valid → A.WenFree → E.WenFree → SameEdges G A →
      SameEdges F E → J (ArrowSpace.of K true A) (toOpened K (ArrowSpace.of K true E)) =
        S.stickMap K (ArrowSpace.juxt K true (ArrowSpace.of K true A) (ArrowSpace.of K true E)))
    (hA : A.Valid) (hAw : A.WenFree) (hGA : SameEdges G A) (hb : b.Valid) (hbw : b.WenFree)
    (hFb : SameEdges F b) :
    J (ArrowSpace.of K true A) (toOpened K (ArrowSpace.mk K true (Orientation.orientSum K b))) =
      S.stickMap K (ArrowSpace.juxt K true (ArrowSpace.of K true A)
        (ArrowSpace.mk K true (Orientation.orientSum K b))) :=
  map_orientSum_eq hb hbw (f := J (ArrowSpace.of K true A) ∘ₗ toOpened K)
    (g := S.stickMap K ∘ₗ ArrowSpace.juxt K true (ArrowSpace.of K true A))
    fun D hD hDw hbD => hJ A D hA hD hAw hDw hGA (hFb.trans hbD)

end StickShape

namespace SKTG

open ChordSpace

variable {K : Type*} [Field K] [CharZero K]

/-- The edge that is stuck on has one of the two legs with a slot. -/
theorem _root_.WFoamB.StickShape.foamLeg_stuck_ne_zero (β sg : Bool) :
    StickShape.foamLeg β (if sg then 2 else 1) ≠ 0 := by
  cases β <;> cases sg <;> decide

/-- The edges of a diagram are edges of its foam with the closed components cut open. -/
theorem isSome_strandAt_openLoops_toFoam {σ : Type} {d : Diagram σ} {ε : End}
    (h : (d.strandAt ε).isSome) :
    ((openLoops (toFoam d)).strandAt (flipEnd (foamType d) ε)).isSome := by
  unfold strandAt at h ⊢
  simp only [List.find?_isSome, decide_eq_true_eq] at h ⊢
  obtain ⟨t, ht, hte⟩ := h
  exact ⟨(flipEnd (foamType d) t.1, t.2.1, flipEnd (foamType d) t.2.2),
    List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩),
    hte.imp (congrArg (flipEnd (foamType d))) (congrArg (flipEnd (foamType d)))⟩

/-- The foam of a diagram with one end, cut open, starts or stops there as the diagram. -/
theorem boundary_openLoops_toFoam_one {σ : Type} {f : Diagram σ} (hf : f.Valid) (h1 : f.ends = 1) :
    (openLoops (toFoam f)).boundary = f.isOut (End.tangle 0) :: Diagram.pairs f.loops.length := by
  rw [boundary_openLoops (d := toFoam f) (toFoam_eq_relabel f ▸ valid_relabel _ hf).1,
    boundary_toFoam]
  simp [Diagram.boundary, h1, toFoam_eq_relabel, relabel, setVertices, Diagram.mapEnds, setStrands]

/-- The foam of a diagram cut open has the ends of the diagram and the pairs of its closed
components. -/
theorem boundary_openLoops_toFoam {σ : Type} {g : Diagram σ} (hg : g.Valid) :
    (openLoops (toFoam g)).boundary = g.boundary ++ Diagram.pairs g.loops.length := by
  rw [boundary_openLoops (d := toFoam g) (toFoam_eq_relabel g ▸ valid_relabel _ hg).1,
    boundary_toFoam]
  simp [toFoam_eq_relabel, relabel, setVertices, Diagram.mapEnds, setStrands]

/-- **The stick-on at an edge acts** on the diagrams on two graphs. -/
theorem exists_actsAs₂_stick (V : Series K 2) (C : Series K 1)
    (hV0 : GradedCompletion.component (degreePart K 2) 0 V = 1)
    (hC0 : GradedCompletion.component (degreePart K 1) 0 C = 1)
    (hdel : ∀ j : Fin 2, cableSeries K ![j] V = 1) {ε : End} {sg : Bool} {g f : Diagram Unit}
    (hg : IsChordDiagram g) (hf : IsChordDiagram f)
    (h : Fits (Sum.inr (Sum.inr (Sum.inl ε, sg))) g f) :
    ∃ B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K,
      ActsAs₂ (BoxValues.standard (fun _ => V) C) B (Sum.inr (Sum.inr (Sum.inl ε, sg))) g f := by
  obtain ⟨hε, hfe⟩ : (g.strandAt ε).isSome ∧ f.ends = 1 := h
  set G := openLoops (toFoam g) with hGd
  set F := openLoops (toFoam f) with hFd
  set δ := flipEnd (foamType g) ε
  set S := StickShape.ofStick g.boundary g.loops.length 0 f.loops.length
    (f.isOut (End.tangle 0)) sg with hS
  have hn : 0 < S.bd.length := by
    show 0 < g.boundary.length
    rw [length_boundary]
    rcases hg.2.2.2 with h | h <;> omega
  have hG : G.Valid := valid_openLoops_toFoam hg.1
  have hF : F.Valid := valid_openLoops_toFoam hf.1
  have hGb : G.boundary = S.bd ++ Diagram.pairs S.below := boundary_openLoops_toFoam hg.1
  have hFb : F.boundary = S.bdB := boundary_openLoops_toFoam_one hf.1 hfe
  have hδ : (G.strandAt δ).isSome := isSome_strandAt_openLoops_toFoam hε
  have hstub : S.lS ≠ 0 := StickShape.foamLeg_stuck_ne_zero _ sg
  obtain ⟨B, J, hJ, hBJ, hBglue⟩ := S.exists_openedStick (K := K) hn hG hF.1 hδ rfl hGb hFb
  have hOb : (openEdge δ G).boundary = S.bdA := by
    rw [(hG.openEdge hδ).2, hGb, List.append_assoc, StickShape.bdA]
    simp [hS, StickShape.ofStick, Diagram.pairs, List.replicate_succ']
  -- the diagrams on the two graphs, cut open
  have hcut : ∀ {σ : Type} {a : Diagram σ}, a.Valid → a.WenFree → SameEdges g a →
      (openLoops (toFoam a)).Valid ∧ (openLoops (toFoam a)).WenFree ∧
        ((openLoops (toFoam a)).strandAt δ).isSome ∧ SameEdges G (openLoops (toFoam a)) ∧
        (openEdge δ (openLoops (toFoam a))).Valid ∧ (openEdge δ (openLoops (toFoam a))).WenFree ∧
        SameEdges (openEdge δ G) (openEdge δ (openLoops (toFoam a))) ∧
        (openEdge δ (openLoops (toFoam a))).boundary = S.bdA := by
    intro σ a ha haw hga
    have h1 := valid_openLoops_toFoam ha
    have h2 : SameEdges G (openLoops (toFoam a)) := hga.toFoam.openLoops
    have h3 := (h2.isSome_strandAt δ).trans hδ
    have h4 := h2.openEdge h1.1 δ
    exact ⟨h1, wenFree_openLoops (wenFree_toFoam haw), h3, h2, (h1.openEdge h3).1,
      fun hm => wenFree_openLoops (wenFree_toFoam haw) ((marks_openEdge_perm δ _).subset hm),
      h4, h4.boundary_eq.trans hOb⟩
  have hshape : ∀ {σ : Type} {a b : Diagram σ}, a.Valid → b.Valid → SameEdges g a →
      SameEdges f b → Same (openLoops (toFoam (SKTG.stick ε sg a b)))
        ((S.closing (Diagram.juxt (openEdge δ (openLoops (toFoam a)))
          (openLoops (toFoam b))).vertices).finish
          (Diagram.juxt (openEdge δ (openLoops (toFoam a))) (openLoops (toFoam b)))) := by
    intro σ a b ha hb hga hfb
    have := same_openLoops_toFoam_stick ha.1 hb.1 (hfb.1.trans hfe)
      ((hga.isSome_strandAt ε).trans hε) sg rfl
    rwa [hga.foamType_eq, hga.boundary_eq, hga.2.2.2.2, hfb.2.2.2.2, hfb.isOut_eq] at this
  refine ⟨B, fun a b ha hb hga hfb => ?_, fun a b ha hb haw hbw hga hfb m hm => ?_,
    fun a b ha hb hga hfb hgl hfl hab => ?_⟩
  · -- chord diagrams
    have hjd := ChordRel.isChordDiagram_glue (Sum.inr (Sum.inr (Sum.inl ε, sg))) ha hb
      ⟨(hga.isSome_strandAt ε).trans hε, hfb.1.trans hfe⟩
    rw [openedAlphaMap_of ha, openedAlphaMap_of hb, openedAlphaMap_of hjd]
    obtain ⟨hA, hAw, -, hGA, hA', hA'w, hGA', hA'b⟩ := hcut ha.1 ha.2.2.1 hga
    have hE : (openLoops (toFoam b)).Valid := valid_openLoops_toFoam hb.1
    have hEw : (openLoops (toFoam b)).WenFree := wenFree_openLoops (wenFree_toFoam hb.2.2.1)
    have hFE : SameEdges F (openLoops (toFoam b)) := hfb.toFoam.openLoops
    have hy : toOpened K (ArrowSpace.mk K true (Orientation.orientSum K (openLoops (toFoam b)))) ∈
        LinearMap.range (openedAlpha K) := ⟨Finsupp.single ⟨b, hb⟩ 1, by
      rw [openedAlpha, Finsupp.linearCombination_single, one_smul]⟩
    rw [show glue (Sum.inr (Sum.inr (Sum.inl ε, sg))) a b = SKTG.stick ε sg a b from rfl]
      at hjd ⊢
    have hfin := (S.stickMap_of (K := K) hA' hA'b hE (hFE.boundary_eq.trans hFb)).1
    rw [Orientation.mk_orientSum_same (valid_openLoops_toFoam hjd.1) hfin
        (hshape ha.1 hb.1 hga hfb),
      ← S.stickMap_juxt_orientSum hA' hA'b hE (hFE.boundary_eq.trans hFb)]
    have key : ∀ T : Finset ℕ, B (toOpened K (ArrowSpace.of K true
          ((openLoops (toFoam a)).mapMarks (flipMark T))))
        (toOpened K (ArrowSpace.mk K true (Orientation.orientSum K (openLoops (toFoam b))))) =
        S.stickMap K (ArrowSpace.juxt K true (ArrowSpace.of K true
          ((openEdge δ (openLoops (toFoam a))).mapMarks (flipMark T)))
        (ArrowSpace.mk K true (Orientation.orientSum K (openLoops (toFoam b))))) := fun T => by
      have hflip : ∀ {d : Diagram Unit}, d.WenFree → (d.mapMarks (flipMark T)).WenFree :=
        fun {d} hw h => by
        rw [marks_mapMarks] at h
        obtain ⟨z, hz, e⟩ := List.mem_map.1 h
        exact Orientation.flipMark_ne_wen T (fun e' : z = Mark.wen => hw (e' ▸ hz)) e
      rw [hBJ _ (Orientation.valid_flip hA T) (hflip hAw) (hGA.trans (sameEdges_mapMarks _ _)) _
          (Or.inl hy),
        show openEdge δ ((openLoops (toFoam a)).mapMarks (flipMark T)) =
          (openEdge δ (openLoops (toFoam a))).mapMarks (flipMark T) by
          rw [ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks, openEdge_bindMarks],
        S.map_orientSum_stickMap hJ (Orientation.valid_flip hA' T) (hflip hA'w)
          (hGA'.trans (sameEdges_mapMarks _ _)) hE hEw hFE]
    revert key
    generalize ArrowSpace.mk K true (Orientation.orientSum K (openLoops (toFoam b))) = z
    intro key
    rw [Orientation.mk_orientSum, Orientation.mk_orientSum]
    simp only [map_sum, LinearMap.sum_apply, chords_openEdge]
    exact Finset.sum_congr rfl fun T _ => key T
  · -- values
    set X := BoxValues.standard (fun _ => V) C
    obtain ⟨hA, hAw, hεA, hGA, hA', hA'w, hGA', hA'b⟩ := hcut ha haw hga
    set A := openLoops (toFoam a)
    set A' := openEdge δ A
    set E := openLoops (toFoam b)
    have hE : E.Valid := valid_openLoops_toFoam hb
    have hEw : E.WenFree := wenFree_openLoops (wenFree_toFoam hbw)
    have hFE : SameEdges F E := hfb.toFoam.openLoops
    have hq : ∀ q < m, toOpened K (value K true X E q) ∈ LinearMap.range (openedAlpha K) :=
      fun q hq => by
        have h2 := (hm q hq).2
        rwa [openedAlphaMap, Submodule.range_liftQ] at h2
    obtain ⟨hfin, hval⟩ := S.toOpened_value_finish hn hstub hV0 hdel hA' hA'w hA'b hE hEw hFE hF.1
      hFb hq
    have hst : (SKTG.stick ε sg a b).Valid := valid_of_relabel (foamType _) (by
      rw [← toFoam_eq_relabel]
      exact valid_of_openLoops ((hshape ha hb hga hfb).symm.valid hfin))
    show toOpened K (value K true X (openLoops (toFoam (SKTG.stick ε sg a b))) m) = _
    rw [value_same K true X (valid_openLoops_toFoam hst) hfin (hshape ha hb hga hfb), hval]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hsum := Finset.mem_antidiagonal.1 ht
    show _ = B (toOpened K (value K true X A t.1)) (toOpened K (value K true X E t.2))
    have hglue : value K true X A t.1 = ArrowSpace.rewire K true
        (glueLastWiring _ _ (isGlueLast_append G.boundary)) (value K true X A' t.1) := by
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hεA
      have hAb : A.boundary = G.boundary := hGA.boundary_eq
      have hlen : G.boundary.length = A.ends := by rw [← hAb, length_boundary]
      have hp : A'.strands.Perm ((s.1, [], End.tangle A.ends) ::
          (End.tangle (A.ends + 1), s.2.1, s.2.2) :: A.strands.erase s) := by
        show (Diagram.openEdge δ A).strands.Perm _
        unfold Diagram.openEdge
        rw [hs]
        rfl
      have hR := strandPerm_rewire_glueLastWiring (isGlueLast_append G.boundary) hA'
        (by simp [A', (hA.openEdge hεA).2, hAb]) hp (by rw [hlen]) (by rw [hlen])
      have hbase : Same A (Diagram.mk G.boundary.length A'.vertices A'.caps
          ((s.1, [] ++ s.2.1, s.2.2) :: A.strands.erase s) A'.loops A'.chords) := by
        show Same A (Diagram.mk _ (Diagram.openEdge δ A).vertices (Diagram.openEdge δ A).caps _
          (Diagram.openEdge δ A).loops (Diagram.openEdge δ A).chords)
        unfold Diagram.openEdge
        rw [hs]
        exact ⟨hlen, rfl, rfl, rfl, (List.perm_cons_erase (ArrowFlow.strandAt_some hs).1).symm,
          List.Perm.refl _⟩
      exact (congrFun (value_same K true X hA (hA'.rewire _) (hbase.trans hR.same)) t.1).trans
        (congrFun (value_rewire K true X hA' _) t.1)
    rw [hglue]
    have hyJ : ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges A' D →
        J (ArrowSpace.of K true D) (toOpened K (value K true X E t.2)) =
          S.stickMap K (ArrowSpace.juxt K true (ArrowSpace.of K true D) (value K true X E t.2)) :=
      fun D hD hDw hD' => map_value_eq X hE hEw t.2
        (f := J (ArrowSpace.of K true D) ∘ₗ toOpened K)
        (g := S.stickMap K ∘ₗ ArrowSpace.juxt K true (ArrowSpace.of K true D))
        fun D' h1 h2 h3 => hJ D D' hD h1 hDw h2 (hGA'.trans hD') (hFE.trans h3)
    by_cases hlt : t.2 < m
    · refine map_value_eq X hA' hA'w t.1
        (f := S.stickMap K ∘ₗ (ArrowSpace.juxt K true).flip (value K true X E t.2))
        (g := (B.flip (toOpened K (value K true X E t.2))) ∘ₗ toOpened K ∘ₗ
          ArrowSpace.rewire K true (glueLastWiring _ _ (isGlueLast_append G.boundary)))
        fun D hD hDw hD' => ?_
      simp only [LinearMap.comp_apply, LinearMap.flip_apply]
      rw [hBglue D hD hDw (hGA'.trans hD') _ (Or.inl (hq _ hlt)), hyJ D hD hDw hD']
    · obtain ⟨D, hD, hDw, hD', hDc, e⟩ :=
        exists_value_standard_zero (W := fun _ => V) (C := C) (fun _ => hV0) hC0 hA' hA'w
      rw [show t.1 = 0 by omega, e, hBglue D hD hDw (hGA'.trans hD') _ (Or.inr hDc),
        hyJ D hD hDw hD']
  · -- without closed components
    have hal : (toFoam a).loops = [] := List.length_eq_zero_iff.1 (by
      rw [show (toFoam a).loops.length = g.loops.length from hga.2.2.2.2, hgl]; rfl)
    have hbl : (toFoam b).loops = [] := List.length_eq_zero_iff.1 (by
      rw [show (toFoam b).loops.length = f.loops.length from hfb.2.2.2.2, hfl]; rfl)
    obtain ⟨hA, hAw, -, hGA, hA', hA'w, hGA', hA'b⟩ := hcut ha.1 ha.2.2.1 hga
    have hE : (openLoops (toFoam b)).Valid := valid_openLoops_toFoam hb.1
    have hEw : (openLoops (toFoam b)).WenFree := wenFree_openLoops (wenFree_toFoam hb.2.2.1)
    have hFE : SameEdges F (openLoops (toFoam b)) := hfb.toFoam.openLoops
    have hjd := ChordRel.isChordDiagram_glue (Sum.inr (Sum.inr (Sum.inl ε, sg))) ha hb
      ⟨(hga.isSome_strandAt ε).trans hε, hfb.1.trans hfe⟩
    have hfin := S.stickMap_of (K := K) hA' hA'b hE (hFE.boundary_eq.trans hFb)
    rw [← openLoops_of_loops_eq_nil hal, ← openLoops_of_loops_eq_nil hbl,
      hBJ _ hA hAw hGA _ (hab.symm.imp (toOpened_toFoam_mem_range hb) id),
      hJ _ _ hA' hE hA'w hEw hGA' hFE, hfin.2]
    exact congrArg _ (of_eq_of_same K true hfin.1 (valid_openLoops_toFoam hjd.1)
      (hshape ha.1 hb.1 hga hfb).symm)

/-- **The stick-on at a closed component acts** on the diagrams on two graphs. -/
theorem exists_actsAs₂_stickLoop (V : Series K 2) (C : Series K 1)
    (hV0 : GradedCompletion.component (degreePart K 2) 0 V = 1)
    (hC0 : GradedCompletion.component (degreePart K 1) 0 C = 1)
    (hdel : ∀ j : Fin 2, cableSeries K ![j] V = 1) {k : ℕ} {sg : Bool} {g f : Diagram Unit}
    (hg : IsChordDiagram g) (hf : IsChordDiagram f)
    (h : Fits (Sum.inr (Sum.inr (Sum.inr k, sg))) g f) :
    ∃ B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K,
      ActsAs₂ (BoxValues.standard (fun _ => V) C) B (Sum.inr (Sum.inr (Sum.inr k, sg))) g f := by
  obtain ⟨hk, hfe⟩ : k < g.loops.length ∧ f.ends = 1 := h
  set G := openLoops (toFoam g) with hGd
  set F := openLoops (toFoam f) with hFd
  set S := StickShape.ofStick g.boundary (g.loops.length - 1 - k) k f.loops.length
    (f.isOut (End.tangle 0)) sg with hS
  have hn : 0 < S.bd.length := by
    show 0 < g.boundary.length
    rw [length_boundary]
    rcases hg.2.2.2 with h | h <;> omega
  have hG : G.Valid := valid_openLoops_toFoam hg.1
  have hF : F.Valid := valid_openLoops_toFoam hf.1
  have hGb : G.boundary = S.bdA := by
    rw [hGd, boundary_openLoops_toFoam hg.1]
    show _ = g.boundary ++ Diagram.pairs (g.loops.length - 1 - k + 1 + k)
    rw [show g.loops.length - 1 - k + 1 + k = g.loops.length by omega]
  have hFb : F.boundary = S.bdB := boundary_openLoops_toFoam_one hf.1 hfe
  have hstub : S.lS ≠ 0 := StickShape.foamLeg_stuck_ne_zero _ sg
  obtain ⟨B, J, hJ, hBJ⟩ := S.exists_openedStickLoop (K := K) hn hG.1 hF.1 hGb hFb
  have hJ' : ∀ A E : Diagram Unit, A.Valid → E.Valid → A.WenFree → E.WenFree → SameEdges G A →
      SameEdges F E → J (ArrowSpace.of K true A) (toOpened K (ArrowSpace.of K true E)) =
        S.stickMap K (ArrowSpace.juxt K true (ArrowSpace.of K true A) (ArrowSpace.of K true E)) :=
    fun A E _ _ hA hE => hJ A E hA hE
  have hshape : ∀ {σ : Type} {a b : Diagram σ}, a.Valid → b.Valid → SameEdges g a →
      SameEdges f b → Same (openLoops (toFoam (SKTG.stickLoop k sg a b)))
        ((S.closing (Diagram.juxt (openLoops (toFoam a)) (openLoops (toFoam b))).vertices).finish
          (Diagram.juxt (openLoops (toFoam a)) (openLoops (toFoam b)))) := by
    intro σ a b ha hb hga hfb
    have := same_openLoops_toFoam_stickLoop ha.1 hb.1 (hfb.1.trans hfe)
      (k := k) (by rw [hga.2.2.2.2]; exact hk) sg rfl
    rwa [hga.boundary_eq, hga.2.2.2.2, hfb.2.2.2.2, hfb.isOut_eq] at this
  refine ⟨B, fun a b ha hb hga hfb => ?_, fun a b ha hb haw hbw hga hfb m hm => ?_,
    fun a b ha hb hga hfb hgl hfl hab => absurd (hgl ▸ hk) (Nat.not_lt_zero _)⟩
  · -- chord diagrams
    have hjd := ChordRel.isChordDiagram_glue (Sum.inr (Sum.inr (Sum.inr k, sg))) ha hb
      ⟨by rw [hga.2.2.2.2]; exact hk, hfb.1.trans hfe⟩
    rw [openedAlphaMap_of ha, openedAlphaMap_of hb, openedAlphaMap_of hjd]
    have hA : (openLoops (toFoam a)).Valid := valid_openLoops_toFoam ha.1
    have hAw : (openLoops (toFoam a)).WenFree := wenFree_openLoops (wenFree_toFoam ha.2.2.1)
    have hGA : SameEdges G (openLoops (toFoam a)) := hga.toFoam.openLoops
    have hAb := hGA.boundary_eq.trans hGb
    have hE : (openLoops (toFoam b)).Valid := valid_openLoops_toFoam hb.1
    have hEw : (openLoops (toFoam b)).WenFree := wenFree_openLoops (wenFree_toFoam hb.2.2.1)
    have hFE : SameEdges F (openLoops (toFoam b)) := hfb.toFoam.openLoops
    have hy : toOpened K (ArrowSpace.mk K true (Orientation.orientSum K (openLoops (toFoam b)))) ∈
        LinearMap.range (openedAlpha K) := ⟨Finsupp.single ⟨b, hb⟩ 1, by
      rw [openedAlpha, Finsupp.linearCombination_single, one_smul]⟩
    rw [show glue (Sum.inr (Sum.inr (Sum.inr k, sg))) a b = SKTG.stickLoop k sg a b from rfl]
      at hjd ⊢
    have hfin := (S.stickMap_of (K := K) hA hAb hE (hFE.boundary_eq.trans hFb)).1
    rw [Orientation.mk_orientSum_same (valid_openLoops_toFoam hjd.1) hfin
        (hshape ha.1 hb.1 hga hfb),
      ← S.stickMap_juxt_orientSum hA hAb hE (hFE.boundary_eq.trans hFb)]
    refine map_orientSum_eq hA hAw
      (f := B.flip (toOpened K (ArrowSpace.mk K true (Orientation.orientSum K
        (openLoops (toFoam b))))) ∘ₗ toOpened K)
      (g := S.stickMap K ∘ₗ (ArrowSpace.juxt K true).flip (ArrowSpace.mk K true
        (Orientation.orientSum K (openLoops (toFoam b))))) fun D hD hDw hAD => ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    rw [hBJ D hDw (hGA.trans hAD) _ (Or.inl hy),
      S.map_orientSum_stickMap hJ' hD hDw (hGA.trans hAD) hE hEw hFE]
  · -- values
    set X := BoxValues.standard (fun _ => V) C
    set A := openLoops (toFoam a)
    set E := openLoops (toFoam b)
    have hA : A.Valid := valid_openLoops_toFoam ha
    have hAw : A.WenFree := wenFree_openLoops (wenFree_toFoam haw)
    have hGA : SameEdges G A := hga.toFoam.openLoops
    have hE : E.Valid := valid_openLoops_toFoam hb
    have hEw : E.WenFree := wenFree_openLoops (wenFree_toFoam hbw)
    have hFE : SameEdges F E := hfb.toFoam.openLoops
    have hq : ∀ q < m, toOpened K (value K true X E q) ∈ LinearMap.range (openedAlpha K) :=
      fun q hq => by
        have h2 := (hm q hq).2
        rwa [openedAlphaMap, Submodule.range_liftQ] at h2
    obtain ⟨hfin, hval⟩ := S.toOpened_value_finish hn hstub hV0 hdel hA hAw
      (hGA.boundary_eq.trans hGb) hE hEw hFE hF.1 hFb hq
    have hst : (SKTG.stickLoop k sg a b).Valid := valid_of_relabel (foamType _) (by
      rw [← toFoam_eq_relabel]
      exact valid_of_openLoops ((hshape ha hb hga hfb).symm.valid hfin))
    show toOpened K (value K true X (openLoops (toFoam (SKTG.stickLoop k sg a b))) m) = _
    rw [value_same K true X (valid_openLoops_toFoam hst) hfin (hshape ha hb hga hfb), hval]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hsum := Finset.mem_antidiagonal.1 ht
    show _ = B (toOpened K (value K true X A t.1)) (toOpened K (value K true X E t.2))
    have hyJ : ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges A D →
        J (ArrowSpace.of K true D) (toOpened K (value K true X E t.2)) =
          S.stickMap K (ArrowSpace.juxt K true (ArrowSpace.of K true D) (value K true X E t.2)) :=
      fun D hD hDw hD' => map_value_eq X hE hEw t.2
        (f := J (ArrowSpace.of K true D) ∘ₗ toOpened K)
        (g := S.stickMap K ∘ₗ ArrowSpace.juxt K true (ArrowSpace.of K true D))
        fun D' _ h2 h3 => hJ D D' hDw h2 (hGA.trans hD') (hFE.trans h3)
    by_cases hlt : t.2 < m
    · refine map_value_eq X hA hAw t.1
        (f := S.stickMap K ∘ₗ (ArrowSpace.juxt K true).flip (value K true X E t.2))
        (g := (B.flip (toOpened K (value K true X E t.2))) ∘ₗ toOpened K)
        fun D hD hDw hD' => ?_
      simp only [LinearMap.comp_apply, LinearMap.flip_apply]
      rw [hBJ D hDw (hGA.trans hD') _ (Or.inl (hq _ hlt)), hyJ D hD hDw hD']
    · obtain ⟨D, hD, hDw, hD', hDc, e⟩ :=
        exists_value_standard_zero (W := fun _ => V) (C := C) (fun _ => hV0) hC0 hA hAw
      rw [show t.1 = 0 by omega, e, hBJ D hDw (hGA.trans hD') _ (Or.inr hDc), hyJ D hD hDw hD']

end SKTG

end WFoamB
