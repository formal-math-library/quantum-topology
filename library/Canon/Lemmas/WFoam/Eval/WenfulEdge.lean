import Canon.Lemmas.WFoam.Eval.WenfulUnzip
import Canon.Lemmas.WFoam.Eval.UnzipValue

/-!
# The unzip of an edge with a wen, modulo wens next to arrow ends

When the edge between the stems of two vertices carries a wen, every box at these vertices meets
a wen on one of the fused edges, so modulo `WFoamB.ArrowSpace.wenfulSpan` the unzip of the value
is the value of the unzipped diagram, whatever the series at the two vertices with leading term
`1`.

## Main results

* `WFoamB.ArrowSpace.aux_unzip_sub_mem_wenfulSpan`: the step for an edge with wens only.
* `WFoamB.ArrowSpace.value_edgeUnzipFrom_sub_mem_wenfulSpan`.
-/

namespace WFoamB

open Diagram

namespace Diagram

/-- A diagram equal on a skeleton to a frame is a frame. -/
theorem IsFrame.of_same {n : ℕ} {F F' : Diagram Unit} (hF : F.IsFrame n) (h : Same F F') :
    F'.IsFrame n := by
  refine ⟨?_, h.2.2.2.1.symm ▸ hF.2.1, (h.marks_perm.filter _).trans hF.2.2⟩
  have e : F'.skeletonEnds = F.skeletonEnds := by
    unfold skeletonEnds
    rw [h.1, h.2.1, h.2.2.1]
  unfold HasSkeleton
  rw [e]
  exact (List.Perm.flatMap_right _ h.2.2.2.2.1).trans hF.1

/-- Joining slots leaves a word of wens. -/
theorem flatMap_slotWord_of_wens {n : ℕ} (g : Fin n → List Mark) {w : List Mark}
    (hw : ∀ x ∈ w, x = Mark.wen) : w.flatMap (slotWord g) = w := by
  conv_rhs => rw [← List.flatMap_singleton' w]
  exact List.flatMap_congr fun x hx => by rw [hw x hx]; rfl

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] {o : Bool} {σ : Type}

/-- **The step for an edge with wens only.** The slots `0`, `1` stand at the outer and inner leg of
`v`, the slots `2`, `3` at those of `v'`, the others at the sites given by `χ`. The boxes of
leading term `1` on the four slots may be left out modulo `wenfulSpan`. -/
theorem aux_unzip_sub_mem_wenfulSpan {d : Diagram σ} (hd : d.HasSkeleton) {v v' : ℕ}
    {w : List Mark} (hw : ∀ x ∈ w, x = Mark.wen) (hwen : Mark.wen ∈ w)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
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
    {A B : Series K 2} (hA : GradedCompletion.component (degreePart K 2) 0 A = 1)
    (hB : GradedCompletion.component (degreePart K 2) 0 B = 1) (R : Series K r) (m : ℕ) :
    aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (fillSeries K o (d.frameWith φ) (tensorSeries (tensorSeries A B) R) m) -
      fillSeries K o (edgeUnzipWith v v' w w (d.frameWith χ)) R m ∈ wenfulSpan K o := by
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
  obtain ⟨hFs, hFu⟩ := edgeUnzippable_frameWith hu hw hs h0.1 h0.2
  set G := edgeUnzipWith v v' w w (d.frameWith φ) with hGdef
  have hG : G.IsFrame (2 + 2 + r) := hF.edgeUnzipWith hw hFs hFu
  have hid : (d.frameWith φ).reword
      (fun u => u.flatMap (StrandDiagram.renameSlots fun i : Fin (2 + 2 + r) => i))
      (List.replicate (2 + 2 + r) ()) = d.frameWith φ := by
    change (d.frameWith φ).regroup (fun q => [q]) = _
    rw [regroup_frameWith]
    exact congrArg (fun u => d.frameWith u) (funext fun x => List.flatMap_singleton' _)
  have hwid : w.flatMap (StrandDiagram.renameSlots fun i : Fin (2 + 2 + r) => i) = w :=
    flatMap_slotWord_of_wens _ hw
  unfold fillSeries
  rw [aux_unzip_fill K o hF hFs hFu (f := fun i => i) (c₀ := fun i => i) (c₁ := fun i => i)
    (fun i j => by simp) (fun i h => absurd (hw _ h) (over_ne_wen _)) (fun i _ => rfl)
    (by rw [hid, hwid]; exact hG), hid, hwid, cable_id]
  change fillSeries K o G _ m - fillSeries K o _ R m ∈ _
  -- the slots slide to the new edges
  set Z := edgeRest v d with hZdef
  have hZ : EdgeCut v v' Z := EdgeCut.of_edgeUnzippable hd hu
  set φ₀ : Site → List (Fin (2 + 2 + r)) := fun x => (χ x).map (Fin.natAdd (2 + 2)) with hφ₀
  set Z₀ := Z.frameWith φ₀ with hZ₀def
  have hZ₀ : EdgeCut v v' Z₀ := by
    have := hZ
    unfold EdgeCut at this ⊢
    rw [hZ₀def, starts_frameWith, stops_frameWith]
    exact this
  let s : Fin 4 → Mark := fun i => Mark.over (Fin.castAdd r i).1
  set wi := s 1 :: w ++ [s 3]
  set wo := s 0 :: w ++ [s 2]
  set G' := edgeUnzipWith v v' wi wo (d.frameWith φ₀)
  obtain ⟨hs₀, -⟩ := edgeUnzippable_frameWith (ψ := φ₀) hu hw hs
    (by simp [φ₀, (hχ 0).1]) (by simp [φ₀, (hχ 0).2])
  have hsame : Same G G' := by
    have hR : G' = edgeGlue v v' wi wo Z₀ := by
      rw [show G' = edgeUnzipWith v v' wi wo (d.frameWith φ₀) from rfl,
        edgeUnzipWith_eq_edgeGlue (by rw [hs₀]; rfl), edgeRest_frameWith]
    have hGe : G = edgeGlue v v' w w (insertAt (End.leg v 1) (s 1)
        (insertAt (End.leg v' 1) (s 3) (insertAt (End.leg v 2) (s 0)
          (insertAt (End.leg v' 2) (s 2) Z₀)))) := by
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
        fun l => by simp [φ₀, (hχ l).1, (hχ l).2]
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
    exact (((same_edgeGlue_insertAt_inner
        (((hZ₀.insertAt _ _).insertAt _ _).insertAt _ _) _ _ _).trans
      (same_edgeGlue_insertAt_inner' ((hZ₀.insertAt _ _).insertAt _ _) _ _ _).symm).trans
      (same_edgeGlue_insertAt_outer (hZ₀.insertAt _ _) _ _ _)).trans
      (same_edgeGlue_insertAt_outer' hZ₀ _ _ _).symm
  have hG' : G'.IsFrame (2 + 2 + r) := hG.of_same hsame
  -- the other boxes alone
  have hG₀ : G'.regroup (collect (Fin.natAdd (2 + 2) : Fin r → Fin (2 + 2 + r))) =
      edgeUnzipWith v v' w w (d.frameWith χ) := by
    have hs' : ∀ i : Fin 4, slotWord (fun q => (collect (Fin.natAdd (2 + 2) :
        Fin r → Fin (2 + 2 + r)) q).map fun j => Mark.over j.1) (s i) = [] := fun i => by
      change slotWord _ (Mark.over (Fin.castAdd r (i : Fin (2 + 2))).1) = _
      rw [slotWord_over]
      simp [collect, Fin.ext_iff]
      omega
    rw [Diagram.regroup, ← edgeUnzipWith_reword _ _ (fun _ _ => List.flatMap_append),
      ← Diagram.regroup, regroup_frameWith]
    congr 1
    iterate 2
      · simp only [wi, wo, List.cons_append, List.flatMap_cons, List.flatMap_append,
          List.flatMap_nil, hs', List.nil_append, List.append_nil, flatMap_slotWord_of_wens _ hw]
    · refine congrArg (fun u => d.frameWith u) (funext fun x => ?_)
      simp [φ₀, List.flatMap_map, collect_apply (Fin.natAdd_injective r (2 + 2))]
  rw [fillSeries_same K o hG hG' hsame, ← hG₀]
  refine fillSeries_tensorSeries_sub_mem_wenfulSpan hG' ?_ (fun i => ?_) R m
  · rw [tensorSeries, GradedCompletion.component_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, component_placeSeries, component_placeSeries, hA, hB, map_one, map_one,
      one_mul]
  · obtain ⟨u, hu₁, hu₂⟩ := exists_subset_word_edgeUnzipWith hs₀ v' wi wo
      (if i = 1 ∨ i = 3 then wi else wo) (by split_ifs <;> simp)
    refine ⟨u, hu₁, hu₂ ?_, hu₂ ?_⟩
    · split_ifs <;> simp [wi, wo, hwen]
    · fin_cases i <;> simp [wi, wo, s]

variable [CharZero K]

/-- **The value commutes with the unzip of an edge with a wen, modulo `wenfulSpan`.** The series
at the two vertices have leading term `1` and the series of every other vertex follows its
number. -/
theorem value_edgeUnzipFrom_sub_mem_wenfulSpan {X X' : BoxValues K}
    (hXc : ∀ s, X.crossing s = crossingSeries K s) (hcr : X'.crossing = X.crossing)
    (hcap : X'.cap = X.cap) {d : Diagram Bool} (hd : d.Valid) {v v' : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : EdgeUnzippable v v' d) (hwen : Mark.wen ∈ w)
    (hv : ∀ t b c, GradedCompletion.component (degreePart K 2) 0 (X.vertex v t b c) = 1)
    (hv' : ∀ t b c, GradedCompletion.component (degreePart K 2) 0 (X.vertex v' t b c) = 1)
    (hvx : ∀ u, u ≠ v → u ≠ v' → X'.vertex (shiftDown [v, v'] u) = X.vertex u) (m : ℕ) :
    value K o X' (edgeUnzipFrom v d) m -
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (value K o X d m) ∈
        wenfulSpan K o := by
  obtain ⟨cs, hcs, hcsw⟩ := exists_removeChords_edgeUnzipFrom hd hs hu hwen
  set S := chordsOff d w
  have hd₀ : (d.kept S).Valid := hd.kept S
  have hs₀ : (d.kept S).strandFrom (End.leg v 0) =
      some (End.leg v 0, Mark.keep S w, End.leg v' 0) := by
    unfold Diagram.kept
    rw [strandFrom_reword, hs]
    rfl
  have hu₀ : EdgeUnzippable v v' (d.kept S) :=
    (edgeUnzippable_reword _ _ (Mark.wenCount_keep _) v v' d).2 hu
  have hwen₀ : Mark.wen ∈ Mark.keep S w :=
    List.mem_map.2 ⟨Mark.wen, List.mem_filter.2 ⟨hwen, rfl⟩, rfl⟩
  -- the crossings on the edge go away on both sides
  have h1 : value K o X' (edgeUnzipFrom v d) m - value K o X' (edgeUnzipFrom v (d.kept S)) m ∈
      wenfulSpan K o := by
    rw [hcs]
    exact value_sub_value_removeChords_mem_wenfulSpan X'
      (fun s => by rw [hcr]; exact hXc s) (valid_edgeUnzipFrom hd v) (fun c hc _ => hcsw c hc) m
  have h2 : value K o X d m - value K o X (d.kept S) m ∈ wenfulSpan K o := by
    rw [kept_chordsOff hd]
    refine value_sub_value_removeChords_mem_wenfulSpan X hXc hd (fun c hc _ => ?_) m
    obtain ⟨x, hx, hxc⟩ := List.mem_filterMap.1 hc
    exact ⟨w, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, rfl⟩),
      hwen, x, hx, hxc⟩
  -- an edge with wens only
  obtain ⟨r, φ, χ, R, e2, e1, e2', e1', hrest, hχ0, hF, -, hX, hX'⟩ :=
    exists_unzipFrames K o X X' hd₀ (keep_chordsOff d w) hs₀ hu₀ hcr hcap hvx
  have h3 := aux_unzip_sub_mem_wenfulSpan (K := K) (o := o) hd₀.1 (keep_chordsOff d w) hwen₀ hs₀
    hu₀ e2 e1 e2' e1' hrest hχ0 hF (hv ((d.kept S).vertices.getD v true) false false)
    (hv' ((d.kept S).vertices.getD v' true) true true) R m
  rw [← hX, ← hX'] at h3
  have h4 := aux_mem_wenfulSpan (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) h2
  rw [map_sub] at h4
  have h5 := Submodule.sub_mem _ (Submodule.sub_mem _ h1 h4) h3
  convert h5 using 1
  abel

end ArrowSpace

end WFoamB
