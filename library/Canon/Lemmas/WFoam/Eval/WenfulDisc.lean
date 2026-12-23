import Canon.Lemmas.WFoam.Eval.WenfulEdge
import Canon.Lemmas.WFoam.Eval.UnzipDiscValue

/-!
# The unzip of a capped edge with a wen, modulo wens next to arrow ends

When a capped edge at the stem of a vertex carries a wen, the box of its cap meets this wen, and
after the unzip so do the boxes of the two caps and of the vertex. So modulo
`WFoamB.ArrowSpace.wenfulSpan` the unzip of the value is the value of the unzipped diagram,
whatever the series of the vertex and of the caps with leading term `1`: no cap equation is
needed.

## Main results

* `WFoamB.ArrowSpace.aux_discUnzip_sub_mem_wenfulSpan`: the step for an edge with wens only.
* `WFoamB.ArrowSpace.value_discUnzipFrom_sub_mem_wenfulSpan`.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] {o : Bool} {σ : Type}

/-- **The step for a capped edge with wens only.** The slots `0`, `1` stand at the outer and inner
leg of `v` and `2` at the cap, or `0` at the new and `1` at the old cap; the others stand at the
same sites `χ` on both sides. The boxes of leading term `1` on the named slots may be left out
modulo `wenfulSpan`. -/
theorem aux_discUnzip_sub_mem_wenfulSpan {d : Diagram σ} (hd : d.HasSkeleton) {v c : ℕ}
    {w : List Mark} (hw : ∀ x ∈ w, x = Mark.wen) (hwen : Mark.wen ∈ w)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hu : DiscUnzippable v c d) {r : ℕ} {φ : Site → List (Fin (2 + 1 + r))}
    {ψ : Site → List (Fin (1 + 1 + r))} {χ : Site → List (Fin r)}
    (hv2 : φ (Sum.inr (End.leg v 2)) = [Fin.castAdd r 0])
    (hv1 : φ (Sum.inr (End.leg v 1)) = [Fin.castAdd r 1])
    (hvc : φ (Sum.inr (End.cap c)) = [Fin.castAdd r 2])
    (hv0 : φ (Sum.inr (End.leg v 0)) = [])
    (hn : ψ (Sum.inr (End.cap d.caps)) = [Fin.castAdd r 0])
    (hc : ψ (Sum.inr (End.cap c)) = [Fin.castAdd r 1])
    (he : ∀ e, Away v c d.caps e → φ (Sum.inr e) = (χ (Sum.inr e)).map (Fin.natAdd (2 + 1)) ∧
      ψ (Sum.inr (End.map id (shiftDown [v]) id e)) =
        (χ (Sum.inr e)).map (Fin.natAdd (1 + 1)))
    (hm : ∀ x, φ (Sum.inl x) = (χ (Sum.inl x)).map (Fin.natAdd (2 + 1)) ∧
      ψ (Sum.inl x) = (χ (Sum.inl x)).map (Fin.natAdd (1 + 1)))
    (hF : (d.frameWith φ).IsFrame (2 + 1 + r))
    (hG : ((discUnzipWith v c w w d).frameWith ψ).IsFrame (1 + 1 + r))
    {A : Series K 2} {C : Series K 1}
    (hA : GradedCompletion.component (degreePart K 2) 0 A = 1)
    (hC : GradedCompletion.component (degreePart K 1) 0 C = 1) (R : Series K r) (m : ℕ) :
    aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (fillSeries K o (d.frameWith φ) (tensorSeries (tensorSeries A C) R) m) -
      fillSeries K o ((discUnzipWith v c w w d).frameWith ψ)
        (tensorSeries (tensorSeries C C) R) m ∈ wenfulSpan K o := by
  classical
  obtain ⟨y1, y2, h⟩ := exists_discFrame hd hs hu
  -- the cap of the edge
  set i₂ : Fin (2 + 1 + r) := Fin.castAdd r (Fin.natAdd 2 (0 : Fin 1))
  have h1 : fillSeries K o (d.frameWith φ) (tensorSeries (tensorSeries A C) R) m -
      fillSeries K o (d.frameWith φ) (tensorSeries (tensorSeries A (1 : Series K 1)) R) m ∈
        wenfulSpan K o := by
    rw [fillSeries, fillSeries, ← map_sub, ← map_sub]
    refine fill_mem_wenfulSpan hF (S := {i₂}) ?_ ?_
    · intro i hi
      rw [Set.mem_singleton_iff.1 hi]
      refine OnWen.exists_word_frameWith
        ⟨strandSites (End.leg v 0, w, End.cap c),
          List.mem_append_left _ (List.mem_map_of_mem h.mem_stem), ?_, Sum.inr (End.cap c), ?_,
          Sum.inr_ne_inl, ?_⟩
      · simp [strandSites, hwen]
      · simp [strandSites]
      · rw [hvc]
        exact List.mem_singleton.2 (Fin.ext rfl)
    · exact component_tensorSeries_sub_mem_endsOn (S := {Fin.natAdd 2 (0 : Fin 1)}) (T := ∅)
        (fun i hi => Set.mem_singleton_iff.2
          (congrArg (Fin.castAdd r) (Set.mem_singleton_iff.1 hi)))
        (fun i hi => hi.elim)
        (component_tensorSeries_sub_mem_endsOn (S := ∅) (T := Set.univ) (fun i hi => hi.elim)
          (fun i _ => Set.mem_singleton_iff.2
            (congrArg (Fin.natAdd 2) (Subsingleton.elim i 0)))
          (fun k => by rw [sub_self, map_zero]; exact zero_mem _)
          (component_sub_one_mem_endsOn_univ hC))
        (fun k => by rw [sub_self, map_zero]; exact zero_mem _) m
  -- without the slot of the cap
  let f : Fin (2 + r) → Fin (2 + 1 + r) :=
    Fin.addCases (fun i => Fin.castAdd r (Fin.castAdd 1 i)) (Fin.natAdd (2 + 1))
  have hf : Function.Injective f := fun a b => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;>
      simp [f, Fin.ext_iff] <;> omega
  have hfl : ∀ i : Fin 2, collect f (Fin.castAdd r (Fin.castAdd 1 i)) = [Fin.castAdd r i] :=
    fun i => by
    rw [show Fin.castAdd r (Fin.castAdd 1 i) = f (Fin.castAdd r i) by simp [f],
      collect_apply hf]
  have hfr : ∀ i : Fin r, collect f (Fin.natAdd (2 + 1) i) = [Fin.natAdd 2 i] := fun i => by
    rw [show Fin.natAdd (2 + 1) i = f (Fin.natAdd 2 i) by simp [f], collect_apply hf]
  have hfc : collect f i₂ = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun j hj => ?_
    have h' := mem_collect.1 hj
    revert h'
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [f, i₂, Fin.ext_iff] <;> omega
  set φ' : Site → List (Fin (2 + r)) := fun x => (φ x).flatMap (collect f)
  have hF' : (d.frameWith φ').IsFrame (2 + r) := by
    rw [← regroup_frameWith]
    exact hF.regroup (isRewiring_collect f)
  have hreg : fillSeries K o (d.frameWith φ) (tensorSeries (tensorSeries A (1 : Series K 1)) R) =
      fillSeries K o (d.frameWith φ') (tensorSeries A R) := by
    rw [← regroup_frameWith, fillSeries_regroup K o hF (isRewiring_collect f)]
    refine congrArg _ ?_
    rw [show rewordSeries K (collect f) (isRewiring_collect f) (tensorSeries A R) =
      placeSeries K f hf (tensorSeries A R) from rewordSeries_collect K ⟨f, hf⟩ _]
    simp only [tensorSeries, map_mul, map_one, mul_one, placeSeries_placeSeries]
    exact congrArg₂ (· * ·) (placeSeries_congr _ (funext fun i => by simp [f]) _)
      (placeSeries_congr _ (funext fun i => by simp [f]) _)
  -- the frame of the unzip
  have e0 : φ' (Sum.inr (End.leg v 0)) = [] := by simp [φ', hv0]
  have ec : φ' (Sum.inr (End.cap c)) = [] := by
    simp [φ', hvc, show Fin.castAdd r (2 : Fin (2 + 1)) = i₂ from Fin.ext rfl, hfc]
  have hFs : (d.frameWith φ').strandFrom (End.leg v 0) =
      some (End.leg v 0, w, End.cap c) := by
    have hword : (w.map Sum.inl).flatMap (siteWord φ') = w := by
      conv_rhs => rw [← List.flatMap_singleton' w]
      rw [List.flatMap_map]
      exact List.flatMap_congr fun x hx => by simp [siteWord, hw x hx]
    unfold strandFrom frameWith at *
    simp only [strands_mk, List.find?_map]
    rw [show d.strands.find? ((fun s : Strand => decide (s.1 = End.leg v 0)) ∘
        fun s : Strand => (s.1, (strandSites s).flatMap (siteWord φ'), s.2.2)) =
      some (End.leg v 0, w, End.cap c) from hs]
    simp [strandSites, siteWord, e0, ec, hword]
  have hFu : DiscUnzippable v c (d.frameWith φ') := by
    refine ⟨?_, ?_, w, hFs⟩
    · rw [isOut_iff, stops_frameWith]
      exact isOut_iff.1 hu.1
    · rw [isOut_iff, stops_frameWith]
      exact isOut_iff.1 hu.2.1
  set G := discUnzipWith v c w w (d.frameWith φ') with hGdef
  have hGF : G.IsFrame (2 + r) := by
    refine ⟨hasSkeleton_discUnzipWith hF'.1 hFu.1 hFu.2.1 hFs w w, ?_, ?_⟩
    · rw [hGdef, chords_discUnzipWith]
      exact hF'.2.1
    · have hp := (marks_discUnzipWith_perm hFs c w w).filter fun x => decide (x ≠ Mark.wen)
      rw [List.filter_append, List.filter_append, List.filter_append,
        show w.filter (fun x => decide (x ≠ Mark.wen)) = [] from
          List.filter_eq_nil_iff.2 fun x hx => by simp [hw x hx],
        List.append_nil, List.nil_append, List.nil_append] at hp
      exact hp.trans hF'.2.2
  have hid : (d.frameWith φ').reword
      (fun u => u.flatMap (StrandDiagram.renameSlots fun i : Fin (2 + r) => i))
      (List.replicate (2 + r) ()) = d.frameWith φ' := by
    change (d.frameWith φ').regroup (fun q => [q]) = _
    rw [regroup_frameWith]
    exact congrArg (fun u => d.frameWith u) (funext fun x => List.flatMap_singleton' _)
  have hwid : w.flatMap (StrandDiagram.renameSlots fun i : Fin (2 + r) => i) = w :=
    flatMap_slotWord_of_wens _ hw
  have haux : aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
      (fillSeries K o (d.frameWith φ') (tensorSeries A R) m) =
      fillSeries K o G (tensorSeries A R) m := by
    unfold fillSeries
    rw [aux_discUnzip_fill K o hF' hFs hFu (f := fun i => i) (c₀ := fun i => i) (c₁ := fun i => i)
      (fun i j => by simp) (fun i h => absurd (hw _ h) (over_ne_wen _)) (fun i _ => rfl)
      (by rw [hid, hwid]; exact hGF), hid, hwid, cable_id]
  -- the slots of the vertex
  set G₀ := G.regroup (collect (Fin.natAdd 2 : Fin r → Fin (2 + r)))
  have h2 : fillSeries K o G (tensorSeries A R) m - fillSeries K o G₀ R m ∈ wenfulSpan K o := by
    refine fillSeries_tensorSeries_sub_mem_wenfulSpan hGF hA (fun i => ?_) R m
    have hg := (h.edit (fun u => (u.map Sum.inl).flatMap (siteWord φ'))
      (E := fun s => (s.1, (strandSites s).flatMap (siteWord φ'), s.2.2))
      fun _ => ⟨rfl, rfl⟩).setChords (List.replicate (2 + r) ())
    rw [hGdef, show d.frameWith φ' = (d.edit (fun s => (s.1, (strandSites s).flatMap (siteWord φ'),
      s.2.2)) fun u => (u.map Sum.inl).flatMap (siteWord φ')).setChords
        (List.replicate (2 + r) ()) from rfl, hg.discUnzipWith_eq]
    have hl : ∀ (l : Leg) (j : Fin 2),
        φ (Sum.inr (End.leg v l)) = [Fin.castAdd r (Fin.castAdd 1 j)] →
        Mark.over (Fin.castAdd r j).1 ∈ siteWord φ' (Sum.inr (End.leg v l)) := fun l j e => by
      simp [siteWord, φ', e, hfl]
    fin_cases i
    · refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem
        List.mem_cons_self)), List.mem_append_right _ hwen, List.mem_append_left _ ?_⟩
      simp only [strandSites, h.stop_outer, List.flatMap_append, List.mem_append,
        List.flatMap_singleton]
      exact Or.inr (hl 2 0 (hv2.trans (congrArg (fun x => [x]) (Fin.ext rfl))))
    · refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem
        (List.mem_cons_of_mem _ List.mem_cons_self))), List.mem_append_right _ hwen,
          List.mem_append_left _ ?_⟩
      simp only [strandSites, h.stop_inner, List.flatMap_append, List.mem_append,
        List.flatMap_singleton]
      exact Or.inr (hl 1 1 (hv1.trans (congrArg (fun x => [x]) (Fin.ext rfl))))
  -- the two new caps
  set H := (discUnzipWith v c w w d).frameWith ψ
  have h3 : fillSeries K o H (tensorSeries (tensorSeries C C) R) m -
      fillSeries K o (H.regroup (collect (Fin.natAdd (1 + 1) : Fin r → Fin (1 + 1 + r)))) R m ∈
        wenfulSpan K o := by
    refine fillSeries_tensorSeries_sub_mem_wenfulSpan hG ?_ (fun i => ?_) R m
    · rw [tensorSeries, GradedCompletion.component_mul, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, component_placeSeries, component_placeSeries, hC, map_one, map_one,
        one_mul]
    · refine OnWen.exists_word_frameWith ?_
      rw [h.discUnzipWith_eq]
      fin_cases i
      · refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem
          List.mem_cons_self)), ?_, Sum.inr (End.cap d.caps), ?_, Sum.inr_ne_inl, ?_⟩
        · simp [strandSites, hwen]
        · simp [strandSites, End.map]
        · rw [hn]
          exact List.mem_singleton.2 (Fin.ext rfl)
      · refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem
          (List.mem_cons_of_mem _ List.mem_cons_self))), ?_, Sum.inr (End.cap c), ?_,
            Sum.inr_ne_inl, ?_⟩
        · simp [strandSites, hwen]
        · simp [strandSites, End.map]
        · rw [hc]
          exact List.mem_singleton.2 (Fin.ext rfl)
  -- the same frame on both sides
  have hsame : G₀ = H.regroup (collect (Fin.natAdd (1 + 1) : Fin r → Fin (1 + 1 + r))) := by
    have hGr : G₀ = discUnzipWith v c w w (d.frameWith fun x =>
        (φ' x).flatMap (collect (Fin.natAdd 2 : Fin r → Fin (2 + r)))) := by
      rw [show G₀ = G.regroup _ from rfl, hGdef, Diagram.regroup,
        ← discUnzipWith_reword _ _ (fun _ _ => List.flatMap_append), ← Diagram.regroup,
        regroup_frameWith, flatMap_slotWord_of_wens _ hw]
    have hcap : ∀ i : Fin (1 + 1), collect (Fin.natAdd (1 + 1) : Fin r → Fin (1 + 1 + r))
        (Fin.castAdd r i) = [] := fun i => by
      simp [collect, Fin.ext_iff]
      omega
    have hword : ∀ φ'' : Site → List (Fin r), (w.map Sum.inl).flatMap (siteWord φ'') = w :=
      fun φ'' => by
        conv_rhs => rw [← List.flatMap_singleton' w]
        rw [List.flatMap_map]
        exact List.flatMap_congr fun x hx => by simp [siteWord, hw x hx]
    rw [hGr, regroup_frameWith]
    refine discUnzipWith_frameWith hd hs hu ?_ ?_ (fun e h => ?_) fun x => ?_
    · simp [siteWord, φ', hv1, hc, hcap, hword,
        show Fin.castAdd r (1 : Fin (2 + 1)) = Fin.castAdd r (Fin.castAdd 1 (1 : Fin 2)) from
          Fin.ext rfl, hfl]
    · simp [siteWord, φ', hv2, hn, hcap, hword,
        show Fin.castAdd r (0 : Fin (2 + 1)) = Fin.castAdd r (Fin.castAdd 1 (0 : Fin 2)) from
          Fin.ext rfl, hfl]
    · simp [φ', (he e h).1, (he e h).2, List.flatMap_map, List.flatMap_assoc, hfr,
        collect_apply (Fin.natAdd_injective r 2)]
    · simp [φ', (hm x).1, (hm x).2, List.flatMap_map, List.flatMap_assoc, hfr,
        collect_apply (Fin.natAdd_injective r 2)]
  have h4 := aux_mem_wenfulSpan (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) h1
  rw [map_sub, hreg, haux] at h4
  rw [← hsame] at h3
  have h5 := Submodule.add_mem _ h4 (Submodule.sub_mem _ h2 h3)
  convert h5 using 1
  abel

variable [CharZero K]

/-- **The value commutes with the unzip of a capped edge with a wen, modulo `wenfulSpan`.** The
series at the vertex and at the cap have leading term `1` and the series of every other vertex
follows its number. -/
theorem value_discUnzipFrom_sub_mem_wenfulSpan {X X' : BoxValues K}
    (hXc : ∀ s, X.crossing s = crossingSeries K s) (hcr : X'.crossing = X.crossing)
    (hcap : X'.cap = X.cap) {d : Diagram Bool} (hd : d.Valid) {v c : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hu : DiscUnzippable v c d) (hwen : Mark.wen ∈ w)
    (hv : ∀ t b c, GradedCompletion.component (degreePart K 2) 0 (X.vertex v t b c) = 1)
    (hC : GradedCompletion.component (degreePart K 1) 0 (X.cap true) = 1)
    (hvx : ∀ u, u ≠ v → X'.vertex (shiftDown [v] u) = X.vertex u) (m : ℕ) :
    value K o X' (discUnzipFrom v d) m -
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (value K o X d m) ∈
        wenfulSpan K o := by
  obtain ⟨cs, hcs, hcsw⟩ := exists_removeChords_discUnzipFrom hd hs hu hwen
  set S := chordsOff d w
  have hd₀ : (d.kept S).Valid := hd.kept S
  have hs₀ : (d.kept S).strandFrom (End.leg v 0) =
      some (End.leg v 0, Mark.keep S w, End.cap c) := by
    unfold Diagram.kept
    rw [strandFrom_reword, hs]
    rfl
  have hu₀ : DiscUnzippable v c (d.kept S) := (discUnzippable_reword _ _ v c d).2 hu
  have hwen₀ : Mark.wen ∈ Mark.keep S w :=
    List.mem_map.2 ⟨Mark.wen, List.mem_filter.2 ⟨hwen, rfl⟩, rfl⟩
  -- the crossings on the edge go away on both sides
  have h1 : value K o X' (discUnzipFrom v d) m - value K o X' (discUnzipFrom v (d.kept S)) m ∈
      wenfulSpan K o := by
    rw [hcs]
    exact value_sub_value_removeChords_mem_wenfulSpan X'
      (fun s => by rw [hcr]; exact hXc s) (valid_discUnzipFrom hd v) (fun k hk _ => hcsw k hk) m
  have h2 : value K o X d m - value K o X (d.kept S) m ∈ wenfulSpan K o := by
    rw [kept_chordsOff hd]
    refine value_sub_value_removeChords_mem_wenfulSpan X hXc hd (fun k hk _ => ?_) m
    obtain ⟨x, hx, hxc⟩ := List.mem_filterMap.1 hk
    exact ⟨w, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, rfl⟩),
      hwen, x, hx, hxc⟩
  -- an edge with wens only
  obtain ⟨r, φ, ψ, χ, R, e2, e1, ec, e0, en, eo, he, hm, hF, hG, hX, hX'⟩ :=
    exists_discFrames o X X' hd₀ (keep_chordsOff d w) hs₀ hu₀ hcr hcap hvx
  have h3 := aux_discUnzip_sub_mem_wenfulSpan (K := K) (o := o) hd₀.1 (keep_chordsOff d w) hwen₀
    hs₀ hu₀ e2 e1 ec e0 en eo he hm hF hG
    (hv ((d.kept S).vertices.getD v true) false false) hC R m
  rw [← hX, ← hX'] at h3
  have h4 := aux_mem_wenfulSpan (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) h2
  rw [map_sub] at h4
  have h5 := Submodule.sub_mem _ (Submodule.sub_mem _ h1 h4) h3
  convert h5 using 1
  abel

end ArrowSpace

end WFoamB
