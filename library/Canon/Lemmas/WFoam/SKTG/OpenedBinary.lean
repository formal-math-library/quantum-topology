import Canon.Lemmas.WFoam.SKTG.OpenedSkeleton
import Canon.Lemmas.WFoam.SKTG.OpenedGlue
import Canon.Lemmas.WFoam.SKTG.OpenedCut
import Canon.Lemmas.WFoam.SKTG.KeepDegree
import Canon.Lemmas.WFoam.RelSpan.EdgeGlue
import Canon.Lemmas.WFoam.ArrowCoproductJuxt

/-!
# Bilinear operations on the diagrams with the closed components cut open

An insertion cuts an edge of the first input open, places the second one beside it and rewires.
The cut respects the relations when an arrow end slides across the second input, which it does
when that is in the image of `α`, or when the first input has no arrows. So the operation is a
bilinear map of the diagrams with the components cut open that is given by the rewiring on these
two kinds of inputs.

## Main results

* `WFoamB.ArrowSpace.exists_openedBinary`: the bilinear map.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG
open IsFoamOf (toFoam)

namespace Diagram

variable {σ τ : Type}

/-- Diagrams on one skeleton have the same boundary. -/
theorem SameEdges.boundary_eq {d : Diagram σ} {d' : Diagram τ} (h : SameEdges d d') :
    d'.boundary = d.boundary := by
  unfold boundary
  rw [h.1]
  exact List.map_congr_left fun i _ => h.isOut_eq _

/-- A mark taken out and put next to the two sides of an end leaves the skeleton. -/
theorem SameEdges.appendAt_bindMarks {d : Diagram σ} {D : Diagram Unit} (h : SameEdges d D)
    (e : End) (m : Mark) :
    SameEdges d (D.bindMarks (rmF m)) ∧
      SameEdges d ((D.bindMarks (rmF m)).appendAt e m) :=
  ⟨h.trans (sameEdges_bindMarks _ D),
    h.trans ((sameEdges_bindMarks _ D).trans (sameEdges_appendAt e m _))⟩

/-- The marks of a diagram stay when a mark is put last at an end. -/
theorem mem_marks_appendAt {E : Diagram σ} {z : Mark} (h : z ∈ E.marks) (e : End) (m : Mark) :
    z ∈ (E.appendAt e m).marks := by
  rcases Diagram.mem_marks.1 h with ⟨t, ht, hz⟩ | hz
  · refine Diagram.mem_marks.2 (Or.inl ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩)
    split_ifs
    · exact List.mem_append_left _ hz
    · exact hz
  · exact Diagram.mem_marks.2 (Or.inr hz)

/-- A mark put first at an end, where it may be put last at another, makes no wen. -/
theorem wenFree_prependAt_of_appendAt {E : Diagram σ} {e : End} {m : Mark}
    (hw : (E.appendAt e m).WenFree) (he : E.isOut e = true) (e' : End) :
    (E.prependAt e' m).WenFree := by
  intro h
  obtain ⟨s, hs, hse⟩ := List.mem_map.1 (isOut_iff.1 he)
  have hm : m ∈ (E.appendAt e m).marks := by
    refine Diagram.mem_marks.2 (Or.inl ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩)
    rw [if_pos hse]
    simp
  rcases Diagram.mem_marks.1 h with ⟨u, hu, hz⟩ | hz
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    split_ifs at hz
    · rcases List.mem_cons.1 hz with h' | h'
      · exact hw (h' ▸ hm)
      · exact hw (mem_marks_appendAt (Diagram.mem_marks.2 (Or.inl ⟨t, ht, h'⟩)) e m)
    · exact hw (mem_marks_appendAt (Diagram.mem_marks.2 (Or.inl ⟨t, ht, hz⟩)) e m)
  · exact hw (mem_marks_appendAt (E := E) (Diagram.mem_marks.2 (Or.inr hz)) e m)

/-- The old ends keep their directions in a diagram cut open. -/
theorem isOut_openEdge_tangle {d : Diagram σ} (hd : d.Valid) {ε : End}
    (hε : (d.strandAt ε).isSome) {k : ℕ} (hk : k < d.ends) :
    (Diagram.openEdge ε d).isOut (End.tangle k) = d.isOut (End.tangle k) := by
  obtain ⟨-, hb⟩ := hd.openEdge hε
  have he : (Diagram.openEdge ε d).ends = d.ends + 2 := by
    rw [← length_boundary, hb, List.length_append, length_boundary]
    rfl
  rw [← getD_boundary (d := Diagram.openEdge ε d) (by omega), hb,
    List.getD_append _ _ _ _ (by rw [length_boundary]; exact hk), getD_boundary hk]

/-- An arrow end taken out and put last at a stop gives a valid diagram. -/
theorem valid_appendAt_bindMarks {D : Diagram Unit} (hD : D.Valid) (hw : D.WenFree) {m : Mark}
    (hm : m ∈ D.marks) {e : End} (he : D.isOut e = true) :
    ((D.bindMarks (rmF m)).appendAt e m).Valid := by
  obtain ⟨s, hs, hse⟩ := List.mem_map.1 (isOut_iff.1 he)
  rw [← insertAt_eq_appendAt fun h => HasSkeleton.not_mem_stops hD.1
    ((sameEdges_bindMarks _ _).starts_perm.mem_iff.1 h) (isOut_iff.1 he)]
  exact valid_insertAt_rmF hD (fun h => hw (h ▸ hm)) hm ⟨s, hs, Or.inr hse⟩

/-- A mark taken out and put back next to an end keeps diagrams free of wens. -/
theorem wenFree_appendAt_bindMarks {D : Diagram Unit} (hw : D.WenFree) {m : Mark}
    (hm : m ∈ D.marks) (e : End) : ((D.bindMarks (rmF m)).appendAt e m).WenFree := by
  have hmw : m ≠ Mark.wen := fun h => hw (h ▸ hm)
  intro h
  have hb : (D.bindMarks (rmF m)).WenFree := (wenFree_bindMarks_iff _ D fun z => by
    unfold rmF
    split_ifs with h
    · simp [h, hmw]
    · simp [eq_comm]).2 hw
  rcases Diagram.mem_marks.1 h with ⟨s, hs, hz⟩ | hz
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    split_ifs at hz
    · rcases List.mem_append.1 hz with h' | h'
      · exact hb (Diagram.mem_marks.2 (Or.inl ⟨t, ht, h'⟩))
      · exact hmw (List.mem_singleton.1 h').symm
    · exact hb (Diagram.mem_marks.2 (Or.inl ⟨t, ht, hz⟩))
  · exact hb (Diagram.mem_marks.2 (Or.inr hz))

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- A diagram that is not valid has no disjoint union with the others. -/
theorem juxt_of_not_valid {a b : Diagram Unit} (h : ¬(a.Valid ∧ b.Valid)) :
    juxt K true (of K true a) (of K true b) = 0 := by
  unfold of
  rw [juxt_mk]
  by_cases ha : a.Valid
  · rw [juxtLin_single_of_not_valid_right K (fun hb => h ⟨ha, hb⟩), map_zero]
  · rw [juxtLin_single_of_not_valid_left K ha, map_zero]

/-- Linear maps that agree on all diagrams are equal. -/
theorem hom_ext_of {M : Type*} [AddCommGroup M] [Module K M] {f g : Raw K true →ₗ[K] M}
    (h : ∀ d : Diagram Unit, f (of K true d) = g (of K true d)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun d => LinearMap.ext_ring (h d))

/-- Gluing the cut of a diagram on a skeleton cut open gives a diagram on the skeleton. -/
theorem exists_glue_openEdge {G D : Diagram Unit} (hG : G.Valid) {ε : End}
    (hε : (G.strandAt ε).isSome) (hD : D.Valid) (hw : D.WenFree)
    (h : SameEdges (openEdge ε G) D) :
    ∃ (U V : Strand) (A : List Strand) (d : Diagram Unit), D.strands.Perm (U :: V :: A) ∧
      U.2.2 = End.tangle G.boundary.length ∧ V.1 = End.tangle (G.boundary.length + 1) ∧
      (U.1 = ε ∨ V.2.2 = ε) ∧ D.boundary = G.boundary ++ [true, false] ∧
      d.Valid ∧ d.WenFree ∧ SameEdges G d ∧
      rewire K true (glueLastWiring _ _ (isGlueLast_append G.boundary)) (of K true D) =
        of K true d := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hε
  obtain ⟨-, hGb⟩ := hG.openEdge hε
  have hb : D.boundary = G.boundary ++ [true, false] := h.boundary_eq.trans hGb
  have hlen : G.boundary.length = G.ends := length_boundary G
  have hp : (openEdge ε G).strands.Perm ((s.1, [], End.tangle G.ends) ::
      (End.tangle (G.ends + 1), s.2.1, s.2.2) :: G.strands.erase s) := by
    unfold Diagram.openEdge
    rw [hs]
    rfl
  have hpair := fun {a b : End} {w : List Mark}
      (h' : (a, w, b) ∈ (openEdge ε G).strands) =>
    List.mem_map.1 (h.2.2.2.1.mem_iff.2 (List.mem_map.2 ⟨_, h', rfl⟩ :
      (a, b) ∈ (openEdge ε G).strands.map fun x => (x.1, x.2.2)))
  obtain ⟨u, hu, hue⟩ := hpair (hp.mem_iff.2 List.mem_cons_self)
  obtain ⟨v, hv, hve⟩ := hpair (hp.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [Prod.mk.injEq] at hue hve
  have huv : u ≠ v := fun e => (HasSkeleton.tangle_not_mem hG.1 (Nat.le_succ _)).1
    (List.mem_map.2 ⟨s, (strandAt_some hs).1, by rw [← hue.1, e, hve.1]⟩)
  have hA : D.strands.Perm (u :: v :: (D.strands.erase u).erase v) :=
    (List.perm_cons_erase hu).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne huv.symm).2 hv)).cons _)
  set A := (D.strands.erase u).erase v
  have hU : u.2.2 = End.tangle G.boundary.length := by rw [hue.2, hlen]
  have hV : v.1 = End.tangle (G.boundary.length + 1) := by rw [hve.1, hlen]
  have hR := strandPerm_rewire_glueLastWiring (isGlueLast_append G.boundary) hD
    (by simpa using hb) hA hU hV
  set d := Diagram.mk G.boundary.length D.vertices D.caps ((u.1, u.2.1 ++ v.2.1, v.2.2) :: A)
    D.loops D.chords with hd
  have hGr := hD.rewire (glueLastWiring _ _ (isGlueLast_append G.boundary))
  refine ⟨u, v, A, d, hA, hU, hV,
    (strandAt_some hs).2.imp (fun h' => hue.1.trans h') fun h' => hve.2.trans h', hb,
    hR.same.symm.valid hGr, fun hm => ?_, ⟨hlen, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases Diagram.mem_marks.1 hm with ⟨t, ht, hmt⟩ | hm
    · rw [hd, strands_mk, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rcases List.mem_append.1 hmt with hmt | hmt
        · exact hw (Diagram.mem_marks.2 (Or.inl ⟨u, hu, hmt⟩))
        · exact hw (Diagram.mem_marks.2 (Or.inl ⟨v, hv, hmt⟩))
      · exact hw (Diagram.mem_marks.2 (Or.inl ⟨t, hA.mem_iff.2
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)), hmt⟩))
    · exact hw (Diagram.mem_marks.2 (Or.inr hm))
  · exact h.2.1.trans (vertices_openEdge ε G)
  · exact h.2.2.1.trans (caps_openEdge ε G)
  · have h' := h.2.2.2.1.trans (hp.map fun x => (x.1, x.2.2))
    have h'' := (hA.map fun x : Strand => (x.1, x.2.2)).symm.trans h'
    simp only [List.map_cons, hue.1, hue.2, hve.1, hve.2] at h''
    have h3 := ((List.perm_cons_erase (strandAt_some hs).1).map fun x : Strand => (x.1, x.2.2))
    simp only [hd, strands_mk, List.map_cons, hue.1, hve.2]
    rw [List.map_cons] at h3
    exact ((List.Perm.cons_inv (List.Perm.cons_inv h'')).cons _).trans h3.symm
  · exact h.2.2.2.2.trans (by unfold Diagram.openEdge; rw [hs]; rfl)
  · rw [rewire_of K true _ hD]
    exact (of_eq_of_same K true (hR.same.symm.valid hGr) hGr hR.same).symm

/-- **An operation with two inputs on the diagrams cut open.** `Q` rewires a diagram on the
skeleton of `G` cut at `ε` placed beside one on the skeleton of `F`. When it does not see the
slides across the pairs of the two inputs, nor across the cut when the second input is the
image of a chord diagram under `α`, there is a bilinear map that cuts and rewires, on the
image of `α` in the second input and on first inputs without arrows. -/
theorem exists_openedBinary {G F : Diagram Unit} (hG : G.Valid) {ε : End}
    (hε : (G.strandAt ε).isSome) (Q : Raw K true →ₗ[K] Opened K)
    (hfst : ∀ E b : Diagram Unit, b.Valid → b.WenFree → SameEdges F b →
      SameEdges (openEdge ε G) E → ∀ k, 0 < k → k + 2 ≤ G.ends → Even (G.ends - k) →
      G.isOut (End.tangle k) = true → G.isOut (End.tangle (k + 1)) = false → ∀ m,
      (appendAt (End.tangle k) m E).Valid → (appendAt (End.tangle k) m E).WenFree →
        Q (juxt K true (of K true (appendAt (End.tangle k) m E)) (of K true b)) =
          Q (juxt K true (of K true (prependAt (End.tangle (k + 1)) m E)) (of K true b)))
    (hsnd : ∀ A E : Diagram Unit, A.Valid → A.WenFree → SameEdges (openEdge ε G) A →
      SameEdges F E → ∀ k, 0 < k → k + 2 ≤ F.ends → Even (F.ends - k) →
      F.isOut (End.tangle k) = true → F.isOut (End.tangle (k + 1)) = false → ∀ m,
      (appendAt (End.tangle k) m E).Valid → (appendAt (End.tangle k) m E).WenFree →
        Q (juxt K true (of K true A) (of K true (appendAt (End.tangle k) m E))) =
          Q (juxt K true (of K true A) (of K true (prependAt (End.tangle (k + 1)) m E))))
    (hnew : ∀ (E : Diagram Unit) (b : ChordRel.Diag),
      SameEdges F (openLoops (toFoam b.1)) → SameEdges (openEdge ε G) E → ∀ m,
      (appendAt (End.tangle G.ends) m E).Valid → (appendAt (End.tangle G.ends) m E).WenFree →
        Q (juxt K true (of K true (appendAt (End.tangle G.ends) m E))
            (mk K true (Orientation.orientSum K (openLoops (toFoam b.1))))) =
          Q (juxt K true (of K true (prependAt (End.tangle (G.ends + 1)) m E))
            (mk K true (Orientation.orientSum K (openLoops (toFoam b.1)))))) :
    ∃ (B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K)
      (J : Raw K true →ₗ[K] Opened K →ₗ[K] Opened K),
      (∀ A E : Diagram Unit, A.Valid → E.Valid → A.WenFree → E.WenFree →
        SameEdges (openEdge ε G) A → SameEdges F E →
        J (of K true A) (toOpened K (of K true E)) =
          Q (juxt K true (of K true A) (of K true E))) ∧
      (∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges G D → ∀ y : Opened K,
        (y ∈ LinearMap.range (openedAlpha K) ∨ D.chords = []) →
          B (toOpened K (of K true D)) y = J (of K true (openEdge ε D)) y) ∧
      ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges (openEdge ε G) D → ∀ y : Opened K,
        (y ∈ LinearMap.range (openedAlpha K) ∨ D.chords = []) →
          B (toOpened K (rewire K true (glueLastWiring _ _ (isGlueLast_append G.boundary))
            (of K true D))) y = J (of K true D) y := by
  classical
  obtain ⟨PF, hPF⟩ := exists_keep (K := K) (fun E => SameEdges F E)
    fun d d' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  obtain ⟨PG, hPG⟩ := exists_keep (K := K) (fun A => SameEdges (openEdge ε G) A)
    fun d d' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  let J₀ : Raw K true →ₗ[K] Raw K true →ₗ[K] Opened K :=
    ((juxt K true).compr₂ Q).compl₁₂ PG PF
  have hJ₀ : ∀ A E : Diagram Unit, A.WenFree → E.WenFree → SameEdges (openEdge ε G) A →
      SameEdges F E → J₀ (of K true A) (of K true E) = Q (juxt K true (of K true A)
        (of K true E)) := fun A E hA hE h h' => by
    show Q (juxt K true (PG _) (PF _)) = _
    rw [(hPG A).1 ⟨hA, h⟩, (hPF E).1 ⟨hE, h'⟩]
  have hkill : slides K ≤ LinearMap.ker J₀.flip := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, k, m, hD, hw, h0, hk, hev, h1, h2, hm, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    refine hom_ext_of fun A => ?_
    show Q (juxt K true (PG (of K true A)) (PF _)) = Q (juxt K true (PG (of K true A)) (PF _))
    by_cases hAq : A.WenFree ∧ SameEdges (openEdge ε G) A
    swap
    · rw [(hPG A).2 hAq, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    by_cases hDq : SameEdges F D
    · have h3 := hDq.appendAt_bindMarks (End.tangle k) m
      have hwa := wenFree_appendAt_bindMarks hw hm (End.tangle k)
      have hva := valid_appendAt_bindMarks hD hw hm h1
      have hwp := wenFree_prependAt_of_appendAt hwa
        ((sameEdges_bindMarks (rmF m) D).isOut_eq (End.tangle k) ▸ h1) (End.tangle (k + 1))
      rw [(hPG A).1 hAq, (hPF _).1 ⟨hwa, h3.2⟩,
        (hPF _).1 ⟨hwp, h3.1.trans (sameEdges_prependAt _ m _)⟩]
      by_cases hA : A.Valid
      swap
      · rw [juxt_of_not_valid fun h => hA h.1, juxt_of_not_valid fun h => hA h.1]
      refine hsnd A _ hA hAq.1 hAq.2 h3.1 k h0 ?_ ?_ ?_ ?_ m hva hwa
      · rw [← hDq.1]; exact hk
      · rw [← hDq.1]; exact hev
      · rw [← hDq.isOut_eq]; exact h1
      · rw [← hDq.isOut_eq]; exact h2
    · have hn : ∀ X : Diagram Unit, SameEdges (D.bindMarks (rmF m)) X →
          ¬(X.WenFree ∧ SameEdges F X) :=
        fun X hX h => hDq (h.2.trans (hX.symm.trans (sameEdges_bindMarks _ D).symm))
      rw [(hPF _).2 (hn _ (sameEdges_appendAt _ m _)),
        (hPF _).2 (hn _ (sameEdges_prependAt _ m _))]
  let J : Raw K true →ₗ[K] Opened K →ₗ[K] Opened K := ((slides K).liftQ J₀.flip hkill).flip
  have hJ : ∀ x z, J x (toOpened K z) = J₀ x z := fun x z => rfl
  let S : Submodule K (Opened K) := LinearMap.range (openedAlpha K)
  obtain ⟨P₀, hP₀⟩ := exists_keepDegree (K := K) 0
  let ψ₁ : Raw K true →ₗ[K] (S →ₗ[K] Opened K) := J.compl₂ S.subtype
  let ψ₀ : Raw K true →ₗ[K] (Opened K →ₗ[K] Opened K) := J ∘ₗ P₀
  obtain ⟨hb1, hb2⟩ := hG.openEdge hε
  have hlen : G.boundary.length = G.ends := length_boundary G
  have hshape : ∀ {D : Diagram Unit}, D.boundary = G.boundary ++ [true, false] →
      D.ends = G.ends + 2 := fun {D} h => by
    rw [← length_boundary D, h, List.length_append, hlen]
    rfl
  have hs₀ : SlidesAt ψ₀ G.boundary := fun D hD hw hDb m hm => by
    have hc : D.chords.length ≠ 0 := fun h => by
      have hmw : m ≠ Mark.wen := fun e => hw (e ▸ hm)
      rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · have := hD.chord_lt hm (rfl : Mark.chord (Mark.over c) = some c)
        omega
      · have := hD.chord_lt hm (rfl : Mark.chord (Mark.under c) = some c)
        omega
      · exact hmw rfl
    show J (P₀ _) = J (P₀ _)
    rw [(hP₀ _).2 (show (appendAt (End.tangle G.boundary.length) m
          (D.bindMarks (rmF m))).chords.length ≠ 0 from hc),
      (hP₀ _).2 (show (prependAt (End.tangle (G.boundary.length + 1)) m
          (D.bindMarks (rmF m))).chords.length ≠ 0 from hc)]
  have hs₁ : SlidesAt ψ₁ G.boundary := fun D hD hw hDb m hm => by
    rw [hlen]
    have h1 : D.isOut (End.tangle G.ends) = true := by
      have := getD_boundary (d := D) (k := G.ends) (by rw [hshape hDb]; omega)
      rw [hDb, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self] at this
      exact this.symm
    have hwa := wenFree_appendAt_bindMarks hw hm (End.tangle G.ends)
    have hva := valid_appendAt_bindMarks hD hw hm h1
    have hwp := wenFree_prependAt_of_appendAt hwa
      ((sameEdges_bindMarks (rmF m) D).isOut_eq (End.tangle G.ends) ▸ h1)
      (End.tangle (G.ends + 1))
    refine LinearMap.ext fun y => ?_
    obtain ⟨_, c, rfl⟩ := y
    show J _ (openedAlpha K c) = J _ (openedAlpha K c)
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single b r =>
      simp only [openedAlpha, Finsupp.linearCombination_single, map_smul, hJ]
      refine congrArg (r • ·) ?_
      show Q (juxt K true (PG _) (PF _)) = Q (juxt K true (PG _) (PF _))
      by_cases hAq : SameEdges (openEdge ε G) D
      swap
      · have hn : ∀ X : Diagram Unit, SameEdges (D.bindMarks (rmF m)) X →
            ¬(X.WenFree ∧ SameEdges (openEdge ε G) X) :=
          fun X hX h => hAq (h.2.trans (hX.symm.trans (sameEdges_bindMarks _ D).symm))
        rw [(hPG _).2 (hn _ (sameEdges_appendAt _ m _)),
          (hPG _).2 (hn _ (sameEdges_prependAt _ m _))]
      have h3 := hAq.appendAt_bindMarks (End.tangle G.ends) m
      rw [(hPG _).1 ⟨hwa, h3.2⟩, (hPG _).1 ⟨hwp, h3.1.trans (sameEdges_prependAt _ m _)⟩]
      have hbw := wenFree_openLoops (SKTG.wenFree_toFoam fun h => b.2.ne_wen h rfl)
      have hflip : ∀ T, ((openLoops (toFoam b.1)).mapMarks (flipMark T)).WenFree := fun T h => by
        rw [marks_mapMarks] at h
        obtain ⟨z, hz, e⟩ := List.mem_map.1 h
        exact Orientation.flipMark_ne_wen T (fun e' : z = Mark.wen => hbw (e' ▸ hz)) e
      have hP : PF (mk K true (Orientation.orientSum K (openLoops (toFoam b.1)))) =
          if SameEdges F (openLoops (toFoam b.1)) then
            mk K true (Orientation.orientSum K (openLoops (toFoam b.1))) else 0 := by
        rw [Orientation.mk_orientSum, map_sum]
        split_ifs with hbF
        · exact Finset.sum_congr rfl fun T _ =>
            (hPF _).1 ⟨hflip T, hbF.trans (sameEdges_mapMarks _ _)⟩
        · exact Finset.sum_eq_zero fun T _ => (hPF _).2 fun h =>
            hbF (h.2.trans (sameEdges_mapMarks _ _).symm)
      rw [hP]
      split_ifs with hbF
      · exact hnew _ b hbF h3.1 m hva hwa
      · simp only [map_zero]
  obtain ⟨Φ₁, hΦ₁, -⟩ := exists_openEdge_desc hs₁ ε
  obtain ⟨Φ₀, hΦ₀, -⟩ := exists_openEdge_desc hs₀ ε
  -- the descent of either map to the first input cut open
  have hdesc : ∀ {M : Type _} [AddCommGroup M] [Module K M] (ψ : Raw K true →ₗ[K] M)
      (Φ : Raw K true →ₗ[K] M), SlidesAt ψ G.boundary →
      (∀ d : Diagram Unit, d.Valid → d.WenFree → d.boundary = G.boundary →
        (d.strandAt ε).isSome → Φ (of K true d) = ψ (of K true (openEdge ε d))) →
      (∀ E : Diagram Unit, SameEdges (openEdge ε G) E → ∀ k, 0 < k → k + 2 ≤ G.ends →
        Even (G.ends - k) → G.isOut (End.tangle k) = true →
        G.isOut (End.tangle (k + 1)) = false → ∀ m,
        (appendAt (End.tangle k) m E).Valid → (appendAt (End.tangle k) m E).WenFree →
          ψ (of K true (appendAt (End.tangle k) m E)) =
            ψ (of K true (prependAt (End.tangle (k + 1)) m E))) →
      ∃ U : Opened K →ₗ[K] M, ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges G D →
        U (toOpened K (of K true D)) = ψ (of K true (openEdge ε D)) := by
    intro M _ _ ψ Φ hsl hΦ hψ
    obtain ⟨U, hU⟩ := exists_opened_desc (fun D => SameEdges G D)
      (fun d d' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩) Φ
      fun D hD hw hDG k h0 hk hev h1 h2 m hm => by
        have hne : ∀ j, j < D.ends → ∀ i, D.ends ≤ i → End.tangle j ≠ End.tangle i :=
          fun j hj i hi h => by have := ChordRel.tangle_inj.1 h; omega
        have hεD : (D.strandAt ε).isSome := (hDG.isSome_strandAt ε).trans hε
        obtain ⟨hO, hOb⟩ := hD.openEdge hεD
        have hfO : (openEdge ε D).WenFree := fun h => hw ((marks_openEdge_perm ε D).subset h)
        have hmO : m ∈ (openEdge ε D).marks := (marks_openEdge_perm ε D).symm.subset hm
        have hO1 : (openEdge ε D).isOut (End.tangle k) = true :=
          (isOut_openEdge_tangle hD hεD (by omega)).trans h1
        have hO2 : (openEdge ε D).isOut (End.tangle (k + 1)) = false :=
          (isOut_openEdge_tangle hD hεD (by omega)).trans h2
        have hmw : m ≠ Mark.wen := fun e => hw (e ▸ hm)
        have eq1 : ∀ {X : Diagram Unit}, X.Valid → X.isOut (End.tangle k) = true →
            appendAt (End.tangle k) m (X.bindMarks (rmF m)) =
              insertAt (End.tangle k) m (X.bindMarks (rmF m)) := fun hX h =>
          (insertAt_eq_appendAt (fun h' => HasSkeleton.not_mem_stops hX.1
            ((sameEdges_bindMarks _ _).starts_perm.mem_iff.1 h') (isOut_iff.1 h)) _).symm
        have eq2 : ∀ {X : Diagram Unit}, X.isOut (End.tangle (k + 1)) = false →
            prependAt (End.tangle (k + 1)) m (X.bindMarks (rmF m)) =
              insertAt (End.tangle (k + 1)) m (X.bindMarks (rmF m)) := fun {X} h =>
          (insertAt_eq_prependAt (fun h' => Bool.eq_false_iff.1 h
            (isOut_iff.2 ((sameEdges_bindMarks _ X).stops_perm.mem_iff.1 h'))) _).symm
        have h3 := hDG.appendAt_bindMarks (End.tangle k) m
        have hwa := wenFree_appendAt_bindMarks hw hm (End.tangle k)
        have hva := valid_appendAt_bindMarks hD hw hm h1
        have hvp : (insertAt (End.tangle (k + 1)) m (D.bindMarks (rmF m))).Valid :=
          valid_insertAt_rmF hD hmw hm (exists_strand_tangle hD (by omega))
        have hwp : (insertAt (End.tangle (k + 1)) m (D.bindMarks (rmF m))).WenFree :=
          (wenFree_insertAt_iff hmw _).2 ((wenFree_bindMarks_iff _ D fun z => by
            unfold rmF
            split_ifs with h
            · simp [h, hmw]
            · simp [eq_comm]).2 hw)
        have hvp' : ((insertAt (End.tangle (k + 1)) m (D.bindMarks (rmF m))).strandAt ε).isSome :=
          ((h3.1.trans (sameEdges_insertAt _ m _)).isSome_strandAt ε).trans hε
        rw [hΦ _ hva hwa h3.2.boundary_eq ((h3.2.isSome_strandAt ε).trans hε), eq1 hD h1, eq2 h2,
          hΦ _ hvp hwp (h3.1.trans (sameEdges_insertAt _ m _)).boundary_eq hvp',
          openEdge_insertAt_slide hsl hD hw hDG.boundary_eq hεD hm (hne k (by omega)),
          openEdge_insertAt_slide hsl hD hw hDG.boundary_eq hεD hm (hne (k + 1) (by omega)),
          ← eq1 hO hO1, ← eq2 hO2]
        refine hψ _ ((hDG.openEdge hD.1 ε).trans (sameEdges_bindMarks _ _)) k h0
          (by rw [← hDG.1]; exact hk) (by rw [← hDG.1]; exact hev)
          (by rw [← hDG.isOut_eq]; exact h1)
          (by rw [← hDG.isOut_eq]; exact h2) m (valid_appendAt_bindMarks hO hfO hmO hO1)
          (wenFree_appendAt_bindMarks hfO hmO _)
    exact ⟨U, fun D hD hw hDG => (hU D hw hDG).trans
      (hΦ D hD hw hDG.boundary_eq ((hDG.isSome_strandAt ε).trans hε))⟩
  -- slides across the pairs of the first input, seen by `J`
  have hJfst : ∀ E : Diagram Unit, SameEdges (openEdge ε G) E → ∀ k, 0 < k → k + 2 ≤ G.ends →
      Even (G.ends - k) → G.isOut (End.tangle k) = true →
      G.isOut (End.tangle (k + 1)) = false → ∀ m,
      (appendAt (End.tangle k) m E).Valid → (appendAt (End.tangle k) m E).WenFree →
        J (of K true (appendAt (End.tangle k) m E)) =
          J (of K true (prependAt (End.tangle (k + 1)) m E)) := by
    intro E hE k h0 hk hev h1 h2 m hv hw
    have hwp := wenFree_prependAt_of_appendAt hw
      (by rw [hE.isOut_eq, isOut_openEdge_tangle hG hε (by omega)]; exact h1)
      (End.tangle (k + 1))
    refine LinearMap.ext fun y => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    show J₀ _ z = J₀ _ z
    refine LinearMap.congr_fun (hom_ext_of fun b => ?_) z
    show Q (juxt K true (PG _) (PF (of K true b))) = Q (juxt K true (PG _) (PF (of K true b)))
    by_cases hbq : b.WenFree ∧ SameEdges F b
    · rw [(hPG _).1 ⟨hw, hE.trans (sameEdges_appendAt _ m _)⟩,
        (hPG _).1 ⟨hwp, hE.trans (sameEdges_prependAt _ m _)⟩, (hPF b).1 hbq]
      by_cases hb : b.Valid
      swap
      · rw [juxt_of_not_valid fun h => hb h.2, juxt_of_not_valid fun h => hb h.2]
      exact hfst E b hb hbq.1 hbq.2 hE k h0 hk hev h1 h2 m hv hw
    · rw [(hPF b).2 hbq]
      simp only [map_zero]
  obtain ⟨U₁, hU₁⟩ := hdesc ψ₁ Φ₁ hs₁ hΦ₁ fun E hE k h0 hk hev h1 h2 m hv hw =>
    LinearMap.ext fun y => LinearMap.congr_fun (hJfst E hE k h0 hk hev h1 h2 m hv hw) y
  obtain ⟨U₀, hU₀⟩ := hdesc ψ₀ Φ₀ hs₀ hΦ₀ fun E hE k h0 hk hev h1 h2 m hv hw => by
    show J (P₀ _) = J (P₀ _)
    by_cases hc : E.chords.length = 0
    · rw [(hP₀ _).1 (show (appendAt (End.tangle k) m E).chords.length = 0 from hc),
        (hP₀ _).1 (show (prependAt (End.tangle (k + 1)) m E).chords.length = 0 from hc)]
      exact hJfst E hE k h0 hk hev h1 h2 m hv hw
    · rw [(hP₀ _).2 (show (appendAt (End.tangle k) m E).chords.length ≠ 0 from hc),
        (hP₀ _).2 (show (prependAt (End.tangle (k + 1)) m E).chords.length ≠ 0 from hc)]
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  let π : Opened K →ₗ[K] S := S.projectionOnto T hT
  let B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K :=
    U₁.compl₂ π + U₀.compl₂ (LinearMap.id - S.subtype ∘ₗ π)
  have hB : ∀ (x : Opened K) (A : Diagram Unit), U₁ x = ψ₁ (of K true A) →
      U₀ x = ψ₀ (of K true A) → ∀ y, (y ∈ S ∨ A.chords = []) → B x y = J (of K true A) y := by
    intro x A h1 h0 y hy
    show U₁ x (π y) + U₀ x (y - (π y : Opened K)) = _
    rw [h1, h0]
    show J _ (π y : Opened K) + J (P₀ _) (y - (π y : Opened K)) = _
    rcases hy with hy | hy
    · rw [show (π y : Opened K) = y from
        congrArg Subtype.val (Submodule.projectionOnto_apply_left hT ⟨y, hy⟩), sub_self,
        map_zero, add_zero]
    · rw [(hP₀ _).1 (by rw [hy]; rfl), ← map_add, add_sub_cancel]
  refine ⟨B, J, fun A E _ _ hA hE h h' => (hJ _ _).trans (hJ₀ A E hA hE h h'),
    fun D hD hw hDG y hy => hB _ _ (hU₁ D hD hw hDG) (hU₀ D hD hw hDG) y
      (hy.imp_right fun h => (chords_openEdge ε D).trans h),
    fun D hD hw hDG y hy => ?_⟩
  obtain ⟨U, V, A, d, hp, hU, hV, hUV, hb, hdv, hdw, hdG, hd⟩ :=
    exists_glue_openEdge (K := K) hG hε hD hw hDG
  have hεd : (d.strandAt ε).isSome := (hdG.isSome_strandAt ε).trans hε
  refine hB _ D ?_ ?_ y hy
  · rw [hd, hU₁ d hdv hdw hdG, ← hΦ₁ d hdv hdw hdG.boundary_eq hεd, ← hd]
    exact desc_rewire_glueLast hs₁ hΦ₁ hD hw hb hp hU hV hUV
  · rw [hd, hU₀ d hdv hdw hdG, ← hΦ₀ d hdv hdw hdG.boundary_eq hεd, ← hd]
    exact desc_rewire_glueLast hs₀ hΦ₀ hD hw hb hp hU hV hUV

end ArrowSpace

end WFoamB
