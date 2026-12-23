import Canon.Lemmas.WFoam.SKTG.InsertClosing
import Canon.Lemmas.WFoam.SKTG.ClosingValue
import Canon.Lemmas.WFoam.SKTG.UnionShape

/-!
# An insertion at a cut on values and images of chord diagrams

The bilinear map of an insertion at a cut edge sends two images of chord diagrams under `α` to
the image of the spliced diagram, the values of two Gauss diagrams to the value of the spliced
one, and two diagrams of which one has no arrows to the spliced diagram.

## Main definitions

* `WFoamB.Diagram.splice`: the first diagram cut at an end and joined to the second.

## Main results

* `WFoamB.ArrowSpace.exists_openedSplicing`: the bilinear map.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG ChordRel
open IsFoamOf (toFoam)

namespace Diagram

variable {σ : Type}

/-- The edge of `A` at `ε` cut open and joined to the first two ends of `E`, of which `i` is the
one at which an edge starts, with the pairs of `L` closed components after them. -/
def splice (ε : End) (L i : ℕ) (A E : Diagram σ) : Diagram σ :=
  (spliceClosing A.ends L (A.vertices ++ E.vertices) i).finish
    ((juxt (openEdge ε A) E).mapEnds (spliceEnd A.ends i))

/-- The renaming of a splice moves tangle ends only. -/
theorem movesTangles_spliceEnd (n i : ℕ) : MovesTangles (spliceEnd n i) := by
  refine ⟨fun k => ?_, fun e he => ?_⟩
  · unfold spliceEnd
    split_ifs <;> exact ⟨_, rfl⟩
  · unfold spliceEnd
    rw [if_neg (he n), if_neg (he (n + 1))]

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- **The insertion at a cut on the diagrams cut open.** -/
theorem exists_openedSplicing {G F : Diagram Unit} (hG : G.Valid) (hGc : G.caps = 0)
    (hn : 0 < G.ends) {ε : End} (hε : (G.strandAt ε).isSome) (hF : F.Valid) (hFc : F.caps = 0)
    {L i : ℕ} (hi : i < 2) (hFe : F.ends = 2 + 2 * L) (hFi : F.isOut (End.tangle i) = false)
    (hFj : F.isOut (End.tangle (1 - i)) = true)
    (hFp : ∀ j < L, F.isOut (End.tangle (2 + 2 * j)) = true ∧
      F.isOut (End.tangle (2 + 2 * j + 1)) = false) :
    ∃ B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K,
      (∀ A : Diagram Unit, A.Valid → A.WenFree → SameEdges G A → ∀ b : ChordRel.Diag,
        SameEdges F (openLoops (toFoam b.1)) →
        (Diagram.splice ε L i A (openLoops (toFoam b.1))).Valid ∧
        B (toOpened K (mk K true (Orientation.orientSum K A)))
            (toOpened K (mk K true (Orientation.orientSum K (openLoops (toFoam b.1))))) =
          toOpened K (mk K true (Orientation.orientSum K
            (Diagram.splice ε L i A (openLoops (toFoam b.1)))))) ∧
      (∀ A E : Diagram Bool, A.Valid → A.WenFree → SameEdges G A → E.Valid → E.WenFree →
        SameEdges F E →
        (Diagram.splice ε L i A E).Valid ∧ ∀ X : BoxValues K, (∀ k, X.shift k = X) → ∀ m,
          (∀ l < m, toOpened K (value K true X E l) ∈ LinearMap.range (openedAlpha K)) →
          toOpened K (value K true X (Diagram.splice ε L i A E) m) =
            ∑ t ∈ Finset.antidiagonal m, B (toOpened K (value K true X A t.1))
              (toOpened K (value K true X E t.2))) ∧
      ∀ A E : Diagram Unit, A.Valid → A.WenFree → SameEdges G A → E.Valid → E.WenFree →
        SameEdges F E →
        (A.chords = [] ∨ toOpened K (of K true E) ∈ LinearMap.range (openedAlpha K)) →
        B (toOpened K (of K true A)) (toOpened K (of K true E)) =
          toOpened K (of K true (Diagram.splice ε L i A E)) := by
  classical
  obtain ⟨B, J, hJ, hB, hBc⟩ := exists_openedSplice (K := K) hG hGc hn hε hF hFc hi hFe hFi hFj hFp
  set n := G.ends with hndef
  obtain ⟨hA₀, hA₀b⟩ := hG.openEdge hε
  set A₀ := openEdge ε G with hA₀def
  have hA₀e : A₀.ends = n + 2 := by
    rw [← length_boundary, hA₀b, List.length_append, length_boundary]
    rfl
  have hA₀o : ∀ k < n + 2, A₀.isOut (End.tangle k) =
      (G.boundary ++ [true, false]).getD k false :=
    fun k hk => by rw [← getD_boundary (hA₀e ▸ hk), hA₀b]
  have h₀ : Spliceable n L i A₀ F := by
    refine ⟨hi, hA₀.1, (caps_openEdge ε G).trans hGc, hA₀e, ?_, ?_, hF.1, hFc, hFe, hFi, hFj⟩
    · rw [hA₀o n (by omega), List.getD_append_right _ _ _ _ (by rw [length_boundary]),
        length_boundary, ← hndef, Nat.sub_self]
      rfl
    · rw [hA₀o _ (by omega), List.getD_append_right _ _ _ _ (by rw [length_boundary]; omega),
        length_boundary, ← hndef, Nat.add_sub_cancel_left]
      rfl
  set P := spliceClosing n L (A₀.vertices ++ F.vertices) i with hP
  set μ := spliceEnd n i with hμ
  obtain ⟨Φ, hΦ⟩ := exists_spliceMap (K := K) h₀
  have hGv : A₀.vertices = G.vertices := vertices_openEdge ε G
  -- the spliced diagram is the closing step of the two cut open
  have hsplice : ∀ {σ : Type} {A E : Diagram σ}, SameEdges G A → SameEdges F E →
      Diagram.splice ε L i A E = P.finish ((Diagram.juxt (openEdge ε A) E).mapEnds μ) :=
    fun {σ A E} hA hE => by
    unfold Diagram.splice
    rw [hA.1, hP, hGv, hA.2.1, hE.2.1]
  have hQ : ∀ A E : Diagram Unit, A.Valid → E.Valid → A.WenFree → E.WenFree →
      SameEdges A₀ A → SameEdges F E →
      J (of K true A) (toOpened K (of K true E)) =
        toOpened K (Φ (juxt K true (of K true A) (of K true E))) :=
      fun A E hA hE hAw hEw hAs hEs => by
    rw [hJ A E hA hE hAw hEw hAs hEs, juxt_of K true hA hE, (hΦ _ (hA.juxt hE) (hAs.juxt hEs)).1,
      hGv]
  -- sums over directions are flipped diagrams
  have hflip : ∀ {D : Diagram Unit}, D.WenFree → ∀ T, (D.mapMarks (flipMark T)).WenFree :=
    fun {D} hD T h => by
    rw [marks_mapMarks] at h
    obtain ⟨z, hz, e⟩ := List.mem_map.1 h
    exact Orientation.flipMark_ne_wen T (fun e' : z = Mark.wen => hD (e' ▸ hz)) e
  refine ⟨B, fun A hA hAw hAG b hbF => ?_, fun A E hA hAw hAG hE hEw hEF => ?_,
    fun A E hA hAw hAG hE hEw hEF hy => ?_⟩
  · set E := openLoops (toFoam b.1)
    have hE : E.Valid := valid_openLoops_toFoam b.2.1
    have hEw : E.WenFree := wenFree_openLoops (wenFree_toFoam fun h => b.2.ne_wen h rfl)
    have hAc := (hA.openEdge ((hAG.isSome_strandAt ε).trans hε)).1
    have hAcw : (openEdge ε A).WenFree := fun h => hAw ((marks_openEdge_perm ε A).subset h)
    have hAs : SameEdges A₀ (openEdge ε A) := hAG.openEdge hA.1 ε
    set y := toOpened K (mk K true (Orientation.orientSum K E))
    have hy : y ∈ LinearMap.range (openedAlpha K) :=
      ⟨Finsupp.single b 1, by rw [openedAlpha, Finsupp.linearCombination_single, one_smul]⟩
    have e1 : B (toOpened K (mk K true (Orientation.orientSum K A))) y =
        J (mk K true (Orientation.orientSum K (openEdge ε A))) y := by
      simp only [Orientation.mk_orientSum, map_sum, LinearMap.sum_apply, chords_openEdge]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [hB _ (Orientation.valid_flip hA T) (hflip hAw T) (hAG.trans (sameEdges_mapMarks _ A)) y
        (Or.inl hy), ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks,
        openEdge_bindMarks]
    have e2 : J (mk K true (Orientation.orientSum K (openEdge ε A))) y =
        toOpened K (Φ (juxt K true (mk K true (Orientation.orientSum K (openEdge ε A)))
          (mk K true (Orientation.orientSum K E)))) := by
      refine map_orientSum_eq hE hEw (f := (J _) ∘ₗ toOpened K)
        (g := toOpened K ∘ₗ Φ ∘ₗ juxt K true (mk K true (Orientation.orientSum K (openEdge ε A))))
        fun Y hY hYw hYE => ?_
      exact map_orientSum_eq hAc hAcw (f := J.flip (toOpened K (of K true Y)))
        (g := toOpened K ∘ₗ Φ ∘ₗ (juxt K true).flip (of K true Y))
        fun Z hZ hZw hZA => hQ Z Y hZ hY hZw hYw (hAs.trans hZA) (hbF.trans hYE)
    rw [hsplice hAG hbF]
    refine ⟨(hΦ _ (hAc.juxt hE) (hAs.juxt hbF)).2, ?_⟩
    rw [e1, e2, mk_orientSum_juxt hAc hE,
      map_orientSum_closing hΦ (hAc.juxt hE) (hAs.juxt hbF)]
  · have hεA : (A.strandAt ε).isSome := (hAG.isSome_strandAt ε).trans hε
    have hAc := (hA.openEdge hεA).1
    have hAcw : (openEdge ε A).WenFree := fun h => hAw ((marks_openEdge_perm ε A).subset h)
    have hAs : SameEdges A₀ (openEdge ε A) := hAG.openEdge hA.1 ε
    have hjs : SameEdges (Diagram.juxt A₀ F) (Diagram.juxt (openEdge ε A) E) := by
      exact hAs.juxt hEF
    have hP₁ : P.Ready ((Diagram.juxt A₀ F).mapEnds μ) := by
      rw [← juxt_mapEnds_spliceEnd A₀ F hA₀e]
      exact h₀.joinsAt.ready
    have hv := fun X => map_value_closing hΦ (movesTangles_spliceEnd n i) (movesTangles_map _)
      (fun e he => by
        simp only [spliceClosing, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact ⟨_, rfl⟩)
      hP₁ (by simp [spliceClosing, Diagram.juxt]) X (hAc.juxt hE) hjs
    rw [hsplice hAG hEF]
    refine ⟨(hv ⟨fun _ => 1, fun _ _ _ _ => 1, fun _ => 1⟩).1, fun X hX m hm => ?_⟩
    rw [← (hv X).2 m, value_juxt K true X hAc hE, hX]
    show toOpened K (Φ (∑ t ∈ Finset.antidiagonal m, _)) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ht
    set y := toOpened K (value K true X E t.2)
    have hbd : A.boundary = G.boundary := hAG.boundary_eq
    have e1 : B (toOpened K (value K true X A t.1)) y =
        J (value K true X (openEdge ε A) t.1) y := by
      rw [value_openEdge X hA hεA hbd]
      refine map_value_eq_degree X hAc hAcw t.1
        (f := (B ∘ₗ toOpened K ∘ₗ
          rewire K true (glueLastWiring _ _ (isGlueLast_append G.boundary))).flip y)
        (g := J.flip y) fun D hD hDw hDs hDc => ?_
      refine hBc D hD hDw (hAs.trans hDs) y ?_
      by_cases h : t.1 = 0
      · exact Or.inr (List.eq_nil_of_length_eq_zero (hDc.trans h))
      · exact Or.inl (hm t.2 (by omega))
    rw [e1]
    refine (map_value_eq X hE hEw t.2 (f := (J _) ∘ₗ toOpened K)
      (g := toOpened K ∘ₗ Φ ∘ₗ juxt K true (value K true X (openEdge ε A) t.1))
      fun Y hY hYw hYE => ?_).symm
    exact map_value_eq X hAc hAcw t.1 (f := J.flip (toOpened K (of K true Y)))
      (g := toOpened K ∘ₗ Φ ∘ₗ (juxt K true).flip (of K true Y))
      fun Z hZ hZw hZA => hQ Z Y hZ hY hZw hYw (hAs.trans hZA) (hEF.trans hYE)
  · have hAc := (hA.openEdge ((hAG.isSome_strandAt ε).trans hε)).1
    have hAcw : (openEdge ε A).WenFree := fun h => hAw ((marks_openEdge_perm ε A).subset h)
    have hAs : SameEdges A₀ (openEdge ε A) := hAG.openEdge hA.1 ε
    rw [hB A hA hAw hAG _ hy.symm, hQ _ _ hAc hE hAcw hEw hAs hEF, juxt_of K true hAc hE,
      (hΦ _ (hAc.juxt hE) (hAs.juxt hEF)).1, hsplice hAG hEF]

end ArrowSpace

end WFoamB
