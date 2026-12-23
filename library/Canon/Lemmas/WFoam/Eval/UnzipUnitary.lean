import Canon.Lemmas.WFoam.Eval.UnzipFrames
import Canon.Lemmas.WFoam.Eval.CableFrame
import Canon.Lemmas.WFoam.Eval.Symmetry
import Canon.Lemmas.WFoam.Eval.Restrict

/-!
# The unzip of an edge without slots cancels two inverse boxes

When the edge between the stems of two vertices is unzipped, the slots next to the legs of the
vertices meet in pairs on the two fused edges. Boxes there whose series are inverse to each other
disappear.

## Main results

* `WFoamB.ArrowAlgebra.IsVertexSeries.vertexSeries_mul`: unitarity for both types of vertices.
* `WFoamB.ArrowSpace.aux_unzip_of_mul_eq_one`: the unzip cancels inverse boxes at the vertices.
-/

namespace WFoamB

open Diagram

namespace ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-- The series of a vertex of type `t` with merging edges and that of a vertex of the other type
with splitting edges are inverse. -/
theorem IsVertexSeries.vertexSeries_mul {V : Series K 2} (hV : IsVertexSeries V) (t : Bool) :
    vertexSeries K V t false false * vertexSeries K V (!t) true true = 1 := by
  have e0 : (![false, false] : Fin 2 → Bool) = fun _ => false := funext fun i => by
    fin_cases i <;> rfl
  have e1 : (![true, true] : Fin 2 → Bool) = fun _ => true := funext fun i => by
    fin_cases i <;> rfl
  unfold vertexSeries
  rw [e0, e1, switchSeries_false]
  cases t
  · have h := congrArg (tailSignSeries K fun _ => true) hV.unitary
    rw [map_mul, map_one, switchSeries_tailSignSeries, tailSignSeries_tailSignSeries] at h
    exact h
  · exact hV.unitary

end ArrowAlgebra

namespace Diagram

variable {σ : Type} {n : ℕ}

theorem stops_frameWith (ψ : Site → List (Fin n)) (d : Diagram σ) :
    (d.frameWith ψ).stops = d.stops := by
  unfold stops frameWith
  simp [Function.comp_def]

/-- A frame in which an edge with wens only is unzipped is again a frame. -/
theorem IsFrame.edgeUnzipWith {F : Diagram Unit} (hF : F.IsFrame n) {v v' : ℕ} {w : List Mark}
    (hw : ∀ x ∈ w, x = Mark.wen)
    (hs : F.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : EdgeUnzippable v v' F) : (Diagram.edgeUnzipWith v v' w w F).IsFrame n := by
  refine ⟨HasSkeleton.edgeUnzipWith hF.1 hu w w, ?_, ?_⟩
  · rw [chords_edgeUnzipWith]
    exact hF.2.1
  · have h := (marks_edgeUnzipWith_perm hs v' w w).filter fun x => decide (x ≠ Mark.wen)
    rw [List.filter_append, List.filter_append, List.filter_append,
      show w.filter (fun x => decide (x ≠ Mark.wen)) = [] from
        List.filter_eq_nil_iff.2 fun x hx => by simp [hw x hx],
      List.append_nil, List.nil_append, List.nil_append] at h
    exact h.trans hF.2.2

/-- An unzippable edge of a diagram is one of its frames of sites, if it has wens only and no
slots. -/
theorem edgeUnzippable_frameWith {d : Diagram σ} {ψ : Site → List (Fin n)} {v v' : ℕ}
    (hu : EdgeUnzippable v v' d) {w : List Mark} (hwens : ∀ x ∈ w, x = Mark.wen)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (h0 : ψ (Sum.inr (End.leg v 0)) = []) (h0' : ψ (Sum.inr (End.leg v' 0)) = []) :
    (d.frameWith ψ).strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) ∧
      EdgeUnzippable v v' (d.frameWith ψ) := by
  obtain ⟨hvv, h1, h2, h3, h4, w', hw, hpar⟩ := hu
  obtain rfl : w = w' := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (hs.symm.trans hw))).2).1
  have hword : (w.map Sum.inl).flatMap (siteWord ψ) = w := by
    conv_rhs => rw [← List.flatMap_singleton' w]
    rw [List.flatMap_map]
    exact List.flatMap_congr fun x hx => by simp [siteWord, hwens x hx]
  have hs' : (d.frameWith ψ).strandFrom (End.leg v 0) =
      some (End.leg v 0, w, End.leg v' 0) := by
    unfold strandFrom frameWith at *
    simp only [strands_mk, List.find?_map]
    rw [show d.strands.find? ((fun s : Strand => decide (s.1 = End.leg v 0)) ∘
        fun s : Strand => (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2)) =
      some (End.leg v 0, w, End.leg v' 0) from hs]
    simp [strandSites, siteWord, h0, h0', hword]
  refine ⟨hs', hvv, ?_, ?_, ?_, ?_, w, hs', hpar⟩
  · rw [isOut_iff, stops_frameWith]
    exact isOut_iff.1 h1
  · rw [isOut_iff, stops_frameWith]
    exact isOut_iff.1 h2
  · rw [isSome_strandFrom_frameWith]
    exact h3
  · rw [isSome_strandFrom_frameWith]
    exact h4

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] (o : Bool) {σ : Type}

/-- The slots of `χ`, moved behind `k` new ones. -/
private def behind {k r : ℕ} (χ : Site → List (Fin r)) (x : Site) : List (Fin (k + r)) :=
  (χ x).map (Fin.natAdd k)

/-- **Inverse boxes at the two vertices of an unzipped edge disappear.** The slots `0`, `1` stand
at the outer and inner leg of `v`, the slots `2`, `3` at those of `v'`, the others at the sites
given by `χ`. -/
theorem aux_unzip_of_mul_eq_one {d : Diagram σ} (hd : d.HasSkeleton) {v v' : ℕ}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, [], End.leg v' 0))
    (hu : EdgeUnzippable v v' d) {r : ℕ} {φ : Site → List (Fin (2 + 2 + r))}
    {χ : Site → List (Fin r)}
    (hv2 : φ (Sum.inr (End.leg v 2)) = [Fin.castAdd r 0])
    (hv1 : φ (Sum.inr (End.leg v 1)) = [Fin.castAdd r 1])
    (hv2' : φ (Sum.inr (End.leg v' 2)) = [Fin.castAdd r 2])
    (hv1' : φ (Sum.inr (End.leg v' 1)) = [Fin.castAdd r 3])
    (hφ : ∀ x, x ≠ Sum.inr (End.leg v 2) → x ≠ Sum.inr (End.leg v 1) →
      x ≠ Sum.inr (End.leg v' 2) → x ≠ Sum.inr (End.leg v' 1) →
      φ x = (χ x).map (Fin.natAdd (2 + 2)))
    (hχ : ∀ l : Leg, χ (Sum.inr (End.leg v l)) = [] ∧ χ (Sum.inr (End.leg v' l)) = [])
    (hF : (d.frameWith φ).IsFrame (2 + 2 + r))
    (h₀ : (edgeUnzipWith v v' [] [] (d.frameWith χ)).IsFrame r)
    {A B : Series K 2} (hAB : A * B = 1) (X : Series K r) (m : ℕ) :
    aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (fillSeries K o (d.frameWith φ) (tensorSeries (tensorSeries A B) X) m) =
      fillSeries K o (edgeUnzipWith v v' [] [] (d.frameWith χ)) X m := by
  classical
  have hvv : v ≠ v' := hu.1
  have hne : ∀ {a b : ℕ} {l l' : Leg}, l ≠ l' ∨ a ≠ b →
      (Sum.inr (End.leg a l) : Site) ≠ Sum.inr (End.leg b l') := fun h e =>
    h.elim (fun h => h (leg_inj.1 (Sum.inr_injective e)).2)
      fun h => h (leg_inj.1 (Sum.inr_injective e)).1
  have h0 : φ (Sum.inr (End.leg v 0)) = [] ∧ φ (Sum.inr (End.leg v' 0)) = [] := by
    constructor <;>
      rw [hφ _ (hne (Or.inl (by decide))) (hne (Or.inl (by decide))) (hne (Or.inl (by decide)))
        (hne (Or.inl (by decide)))]
    · simp [(hχ 0).1]
    · simp [(hχ 0).2]
  obtain ⟨hFs, hFu⟩ := edgeUnzippable_frameWith hu (List.forall_mem_nil _) hs h0.1 h0.2
  -- the unzipped frame
  set G := edgeUnzipWith v v' [] [] (d.frameWith φ) with hGdef
  have hG : G.IsFrame (2 + 2 + r) := hF.edgeUnzipWith (List.forall_mem_nil _) hFs hFu
  have hid : (d.frameWith φ).reword (fun u => u.flatMap (StrandDiagram.renameSlots fun i : Fin (2 + 2 + r) => i))
      (List.replicate (2 + 2 + r) ()) = d.frameWith φ := by
    change (d.frameWith φ).regroup (fun q => [q]) = _
    rw [regroup_frameWith]
    exact congrArg (fun u => d.frameWith u) (funext fun x => List.flatMap_singleton' _)
  have hG' : (edgeUnzipWith v v' (([] : List Mark).flatMap (StrandDiagram.renameSlots fun i : Fin (2 + 2 + r) => i))
      (([] : List Mark).flatMap (StrandDiagram.renameSlots fun i : Fin (2 + 2 + r) => i))
      ((d.frameWith φ).reword (fun u => u.flatMap (StrandDiagram.renameSlots fun i : Fin (2 + 2 + r) => i))
        (List.replicate (2 + 2 + r) ()))).IsFrame (2 + 2 + r) := by
    rw [hid]
    exact hG
  unfold fillSeries
  rw [aux_unzip_fill K o hF hFs hFu (f := fun i => i) (c₀ := fun i => i) (c₁ := fun i => i)
    (fun i j => by simp) (fun i h => absurd h List.not_mem_nil) (fun i _ => rfl) hG', hid,
    cable_id]
  change fillSeries K o G _ m = fillSeries K o _ X m
  -- the frame with two slots for the two fused edges
  set G₂ := edgeUnzipWith v v' [Mark.over (Fin.castAdd r (1 : Fin 2)).1]
    [Mark.over (Fin.castAdd r (0 : Fin 2)).1] (d.frameWith (behind (k := 2) χ))
  obtain ⟨hs₂, hu₂⟩ := edgeUnzippable_frameWith (ψ := behind (k := 2) χ) hu (List.forall_mem_nil _) hs
    (by simp [behind, (hχ 0).1]) (by simp [behind, (hχ 0).2])
  have hG₂ : G₂.IsFrame (2 + r) := by
    refine ⟨HasSkeleton.edgeUnzipWith (by
      have := hd
      unfold HasSkeleton at this ⊢
      simpa [frameWith, strandEnds, skeletonEnds, List.flatMap_map] using this) hu₂ _ _, ?_, ?_⟩
    · rw [chords_edgeUnzipWith]
      simp [frameWith]
    · have h := marks_edgeUnzipWith_perm hs₂ v' [Mark.over (Fin.castAdd r (1 : Fin 2)).1]
        [Mark.over (Fin.castAdd r (0 : Fin 2)).1]
      obtain ⟨hsχ, -⟩ := edgeUnzippable_frameWith (ψ := χ) hu (List.forall_mem_nil _) hs (hχ 0).1 (hχ 0).2
      have hχm := marks_edgeUnzipWith_perm hsχ v' [] []
      simp only [List.append_nil, List.nil_append] at h hχm
      have e2 : d.frameWith (behind (k := 2) χ) =
          (d.frameWith χ).regroup fun q : Fin r => [Fin.natAdd 2 q] := by
        rw [regroup_frameWith]
        exact congrArg (fun u => d.frameWith u) (funext fun x => List.map_eq_flatMap ..)
      have h4 : (d.frameWith (behind (k := 2) χ)).marks = (d.frameWith χ).marks.flatMap
          (slotWord fun q : Fin r => [Mark.over (Fin.natAdd 2 q).1]) := by
        rw [e2, Diagram.regroup, marks_reword']
        rfl
      rw [h4] at h
      have h3 := h₀.filter_flatMap_perm (fun q : Fin r => [Mark.over (Fin.natAdd 2 q).1])
        fun i x hx e => by
          rw [List.mem_singleton.1 hx] at e
          cases e
      refine (h.filter _).trans ?_
      rw [List.filter_append]
      refine (((((hχm.flatMap_right _).filter _)).symm.trans h3).append_left _).trans ?_
      rw [← List.map_coe_finRange_eq_range, List.map_map, finRange_add_eq, List.map_append,
        List.map_map, List.map_map]
      refine List.Perm.append ?_ (List.Perm.of_eq ?_)
      · rw [List.finRange_succ, List.finRange_succ, List.finRange_zero]
        exact List.Perm.swap _ _ _
      · exact List.map_eq_flatMap.symm
  set g : Fin (2 + r) → List (Fin (2 + 2 + r)) := sumRewire (mergeRewire 2) fun i => [i]
  have hg : IsRewiring g := isRewiring_sumRewire (isRewiring_mergeRewire 2) (IsRewiring.refl r)
  have hcol : IsRewiring (collect (Fin.natAdd 2 : Fin r → Fin (2 + r))) := isRewiring_collect _
  have hφ₀ : ∀ x, (behind (k := 2) χ x).flatMap g = behind (k := 2 + 2) χ x := fun x => by
    simp [behind, g, sumRewire, List.flatMap_map, ← List.map_eq_flatMap]
  -- the slots slide to the new edges
  have hsame : Same G (G₂.regroup g) := by
    set Z := edgeRest v d with hZdef
    have hZ : EdgeCut v v' Z := EdgeCut.of_edgeUnzippable hd hu
    set φ₀ := behind (k := 2 + 2) χ
    set Z₀ := Z.frameWith φ₀ with hZ₀def
    have hZ₀ : EdgeCut v v' Z₀ := by
      have := hZ
      unfold EdgeCut at this ⊢
      rw [hZ₀def, starts_frameWith, stops_frameWith]
      exact this
    have hR : G₂.regroup g = edgeGlue v v' [Mark.over (Fin.castAdd r (1 : Fin (2 + 2))).1,
        Mark.over (Fin.castAdd r (3 : Fin (2 + 2))).1]
        [Mark.over (Fin.castAdd r (0 : Fin (2 + 2))).1,
          Mark.over (Fin.castAdd r (2 : Fin (2 + 2))).1] Z₀ := by
      rw [Diagram.regroup, ← edgeUnzipWith_reword _ _ (fun _ _ => List.flatMap_append),
        ← Diagram.regroup, regroup_frameWith,
        edgeUnzipWith_eq_edgeGlue (by rw [isSome_strandFrom_frameWith, hs]; rfl),
        edgeRest_frameWith, funext hφ₀]
      congr 1 <;>
        rw [List.flatMap_singleton, slotWord_over] <;>
        simp only [g, sumRewire, Fin.addCases_left, mergeRewire, List.map_cons, List.map_nil] <;>
        rfl
    have hGe : G = edgeGlue v v' [] [] (insertAt (End.leg v 1)
        (Mark.over (Fin.castAdd r (1 : Fin (2 + 2))).1)
        (insertAt (End.leg v' 1) (Mark.over (Fin.castAdd r (3 : Fin (2 + 2))).1)
          (insertAt (End.leg v 2) (Mark.over (Fin.castAdd r (0 : Fin (2 + 2))).1)
            (insertAt (End.leg v' 2) (Mark.over (Fin.castAdd r (2 : Fin (2 + 2))).1) Z₀)))) := by
      rw [hGdef, edgeUnzipWith_eq_edgeGlue (by rw [hFs]; rfl), edgeRest_frameWith, hZ₀def]
      refine congrArg _ ?_
      have hst : ∀ ε, ε ∈ Z.starts → Z.StartsAt ε true := fun ε h s hm =>
        ⟨fun _ => rfl, fun e => absurd (List.mem_map.2 ⟨s, hm, e⟩) (hZ.2.2.2.1 ε h)⟩
      have hsp : ∀ ε, ε ∈ Z.stops → Z.StartsAt ε false := fun ε h s hm =>
        ⟨fun e => absurd h (hZ.2.2.2.1 ε (List.mem_map.2 ⟨s, hm, e⟩)), fun _ => rfl⟩
      obtain ⟨-, -, -, -, a1, a2, b1, b2, -⟩ := id hZ
      rw [insertAt_frameWith (hst _ b2), insertAt_frameWith (hsp _ a2),
        insertAt_frameWith (hst _ b1), insertAt_frameWith (hsp _ a1)]
      refine congrArg (fun u => Z.frameWith u) (funext fun x => ?_)
      have hc : ∀ l, φ₀ (Sum.inr (End.leg v l)) = [] ∧ φ₀ (Sum.inr (End.leg v' l)) = [] :=
        fun l => by simp [φ₀, behind, (hχ l).1, (hχ l).2]
      by_cases e1 : x = Sum.inr (End.leg v 1)
      · subst e1
        simp [hv1, hc, hne (a := v) (b := v') (Or.inr hvv), leg_inj]
      by_cases e2 : x = Sum.inr (End.leg v' 1)
      · subst e2
        simp [hv1', hc, leg_inj, Ne.symm hvv]
      by_cases e3 : x = Sum.inr (End.leg v 2)
      · subst e3
        simp [hv2, hc, leg_inj, hvv]
      by_cases e4 : x = Sum.inr (End.leg v' 2)
      · subst e4
        simp [hv2', hc, leg_inj, Ne.symm hvv]
      simp only [e1, e2, e3, e4, if_false]
      exact hφ x e3 e1 e4 e2
    rw [hR, hGe]
    exact (((same_edgeGlue_insertAt_inner (((hZ₀.insertAt _ _).insertAt _ _).insertAt _ _) _ _ _).trans
      (same_edgeGlue_insertAt_inner' ((hZ₀.insertAt _ _).insertAt _ _) _ _ _).symm).trans
      (same_edgeGlue_insertAt_outer (hZ₀.insertAt _ _) _ _ _)).trans
      (same_edgeGlue_insertAt_outer' hZ₀ _ _ _).symm
  have hG₀ : G₂.regroup (collect (Fin.natAdd 2 : Fin r → Fin (2 + r))) =
      edgeUnzipWith v v' [] [] (d.frameWith χ) := by
    rw [Diagram.regroup, ← edgeUnzipWith_reword _ _ (fun _ _ => List.flatMap_append),
      ← Diagram.regroup, regroup_frameWith]
    congr 1
    iterate 2
      · rw [List.flatMap_singleton, slotWord_over]
        simp [collect, Fin.ext_iff]
        try omega
    · refine congrArg (fun u => d.frameWith u) (funext fun x => ?_)
      simp [behind, List.flatMap_map, collect_apply (Fin.natAdd_injective r 2)]
  have hone : tensorSeries (1 : Series K 2) X =
      rewordSeries K (collect (Fin.natAdd 2 : Fin r → Fin (2 + r))) hcol X := by
    rw [tensorSeries, map_one, one_mul]
    exact (rewordSeries_collect K ⟨Fin.natAdd 2, Fin.natAdd_injective r 2⟩ X).symm
  rw [fillSeries_same K o hG (hG₂.regroup hg) hsame, fillSeries_regroup K o hG₂ hg,
    rewordSeries_tensorSeries (isRewiring_mergeRewire 2) (IsRewiring.refl r), rewordSeries_id,
    ← mul_eq_rewordSeries_tensorSeries, hAB, hone, ← fillSeries_regroup K o hG₂ hcol, hG₀]

end ArrowSpace

end WFoamB
