import Canon.Lemmas.WFoam.SKTG.UnionShape
import Canon.Lemmas.WFoam.SKTG.StickBinary
import Canon.Lemmas.WFoam.SKTG.OpenedGlueMaps
import Canon.Lemmas.WFoam.Eval.Standard

/-!
# The disjoint union on the diagrams with the closed components cut open

Renumbering the ends of two diagrams cut open side by side respects the slides across the pairs
of both. So the disjoint union of two diagrams with one end each is a bilinear map of the
diagrams with the closed components cut open, on the images of chord diagrams under `α` and on
the values of foam diagrams.

## Main results

* `WFoamB.SKTG.exists_actsAs₂_union`: the bilinear map.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG ChordRel
open IsFoamOf (toFoam)

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- **A bilinear map renumbering the ends of two diagrams on two skeleta** side by side. -/
theorem exists_openedRenumber {G F : Diagram Unit} {out : List Bool} {π π' : ℕ → ℕ}
    (h : IsRenumbering [(Diagram.juxt G F).boundary] out π π')
    (hG : ∀ k, 0 < k → k + 2 ≤ G.ends → Even (G.ends - k) →
      π (k + 1) = π k + 1 ∧ 0 < π k ∧ π k + 2 ≤ out.length ∧ Even (out.length - π k))
    (hF : ∀ k, 0 < k → k + 2 ≤ F.ends → Even (F.ends - k) →
      π (k + G.ends + 1) = π (k + G.ends) + 1 ∧ 0 < π (k + G.ends) ∧
        π (k + G.ends) + 2 ≤ out.length ∧ Even (out.length - π (k + G.ends))) :
    ∃ B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K,
      ∀ A E : Diagram Unit, A.Valid → E.Valid → A.WenFree → E.WenFree → SameEdges G A →
        SameEdges F E →
        ((Diagram.juxt A E).mapEnds (End.map π id id)).Valid ∧
        B (toOpened K (of K true A)) (toOpened K (of K true E)) =
          toOpened K (of K true ((Diagram.juxt A E).mapEnds (End.map π id id))) := by
  classical
  set W := passWiring [(Diagram.juxt G F).boundary] out π π' h
  obtain ⟨PF, hPF⟩ := exists_keep (K := K) (fun E => SameEdges F E)
    fun d d' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  obtain ⟨PG, hPG⟩ := exists_keep (K := K) (fun A => SameEdges G A)
    fun d d' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  let Q : Raw K true →ₗ[K] Opened K := toOpened K ∘ₗ rewire K true W
  let J₀ : Raw K true →ₗ[K] Raw K true →ₗ[K] Opened K :=
    ((juxt K true).compr₂ Q).compl₁₂ PG PF
  have hQ : ∀ A E : Diagram Unit, A.Valid → E.Valid → SameEdges G A → SameEdges F E →
      (Diagram.juxt A E).Valid ∧
      (Diagram.juxt A E).boundary = [(Diagram.juxt G F).boundary].flatten ∧
      ((Diagram.juxt A E).mapEnds (End.map π id id)).Valid ∧
      Q (juxt K true (of K true A) (of K true E)) =
        toOpened K (of K true ((Diagram.juxt A E).mapEnds (End.map π id id))) := by
    intro A E hA hE hAG hEF
    have hv := hA.juxt hE
    have hb : (Diagram.juxt A E).boundary = [(Diagram.juxt G F).boundary].flatten :=
      (hAG.juxt hEF).boundary_eq.trans (by simp)
    have hsp := strandPerm_rewire_passWiring h hv hb
    have hv' := hsp.symm.valid (hv.rewire W)
    refine ⟨hv, hb, hv', congrArg (toOpened K) ?_⟩
    rw [juxt_of K true hA hE, rewire_of K true W hv]
    exact of_eq_of_same K true (hv.rewire W) hv' hsp.symm.same
  have hJ₀ : ∀ A E : Diagram Unit, A.Valid → E.Valid → A.WenFree → E.WenFree → SameEdges G A →
      SameEdges F E → J₀ (of K true A) (of K true E) =
        toOpened K (of K true ((Diagram.juxt A E).mapEnds (End.map π id id))) :=
    fun A E hA hE hAw hEw hAG hEF => by
      show Q (juxt K true (PG _) (PF _)) = _
      rw [(hPG A).1 ⟨hAw, hAG⟩, (hPF E).1 ⟨hEw, hEF⟩]
      exact (hQ A E hA hE hAG hEF).2.2.2
  -- a slide in the juxtaposition becomes a slide of the renumbered diagram
  have key : ∀ {C : Diagram Unit} {k : ℕ} {m : Mark}, C.HasSkeleton → k + 1 < C.ends →
      (appendAt (End.tangle k) m C).Valid → (appendAt (End.tangle k) m C).WenFree →
      C.boundary = [(Diagram.juxt G F).boundary].flatten → C.isOut (End.tangle k) = true →
      C.isOut (End.tangle (k + 1)) = false →
      π (k + 1) = π k + 1 → 0 < π k → π k + 2 ≤ out.length → Even (out.length - π k) →
      toOpened K (rewire K true W (of K true (appendAt (End.tangle k) m C))) =
        toOpened K (rewire K true W (of K true (prependAt (End.tangle (k + 1)) m C))) := by
    intro C k m hC hk hv hw hb h1 h2 hp h0 hle hev
    have hlen : C.ends = out.length := by rw [← length_boundary, hb, h.1]
    have hb1 : (appendAt (End.tangle k) m C).boundary = [(Diagram.juxt G F).boundary].flatten :=
      (sameEdges_appendAt _ m C).boundary_eq.trans hb
    have hb2 : (prependAt (End.tangle (k + 1)) m C).boundary =
        [(Diagram.juxt G F).boundary].flatten := (sameEdges_prependAt _ m C).boundary_eq.trans hb
    have hv2 := StickShape.valid_prependAt_of_appendAt hC h1 h2 hk hv
    have hs1 := strandPerm_pass_appendAt h hv hb1 (by omega)
    have hs2 := strandPerm_pass_prependAt h hv2 hb2 (k := k + 1) (by omega)
    rw [rewire_of K true W hv, rewire_of K true W hv2]
    rw [of_eq_of_same K true (hv.rewire W) (hs1.symm.valid (hv.rewire W)) hs1.symm.same,
      of_eq_of_same K true (hv2.rewire W) (hs2.symm.valid (hv2.rewire W)) hs2.symm.same, hp]
    have hiso : ∀ i < out.length, (C.mapEnds (End.map π id id)).isOut (End.tangle (π i)) =
        C.isOut (End.tangle i) := fun i hi => by
      rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, stops_mapEnds, List.mem_map]
      refine ⟨?_, fun hm => ⟨_, hm, rfl⟩⟩
      rintro ⟨(l | ⟨v, j⟩ | c), hm, he⟩
      · obtain ⟨s, hs, hse⟩ := List.mem_map.1 hm
        have hl : l < out.length := hlen ▸ hC.lt_ends_of_mem hs (Or.inr hse)
        have he' : π l = π i := Sum.inl.inj he
        rw [show i = l by rw [← h.2.2.2.1 l hl, he', h.2.2.2.1 i hi]]
        exact hm
      · cases he
      · cases he
    refine toOpened_slide_of_appendAt K (hs1.symm.valid (hv.rewire W)) ?_ h0 ?_ ?_
      ((hiso k (by omega)).trans h1) (by rw [← hp]; exact (hiso (k + 1) (by omega)).trans h2)
    · refine fun hm => hw ?_
      have e : (appendAt (End.tangle (π k)) m (C.mapEnds (End.map π id id))) =
          (appendAt (End.tangle k) m C).mapEnds (End.map π id id) := by
        refine (mapEnds_appendAt (f := End.map π id id) (ε := End.tangle k) (d := C) (x := m)
          (fun e hm hf => ?_)).symm
        rcases e with l | ⟨v, j⟩ | c
        · obtain ⟨s, hs, hse⟩ := List.mem_map.1 hm
          have hl : l < out.length := hlen ▸ hC.lt_ends_of_mem hs (Or.inr hse)
          have hl' : π l = π k := Sum.inl.inj hf
          exact congrArg End.tangle (by rw [← h.2.2.2.1 l hl, hl', h.2.2.2.1 k (by omega)])
        · cases hf
        · cases hf
      rw [e, marks_mapEnds'] at hm
      exact hm
    · show π k + 2 ≤ C.ends
      omega
    · show Even (C.ends - π k)
      rwa [hlen]
  have hsnd : slides K ≤ LinearMap.ker J₀.flip := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, k, m, hD, hw, h0, hk, hev, h1, h2, hm, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    refine hom_ext_of fun A => ?_
    show Q (juxt K true (PG (of K true A)) (PF _)) = Q (juxt K true (PG (of K true A)) (PF _))
    by_cases hAq : A.WenFree ∧ SameEdges G A
    swap
    · rw [(hPG A).2 hAq, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    by_cases hDq : SameEdges F D
    · have h3 := hDq.appendAt_bindMarks (End.tangle k) m
      have hwa := wenFree_appendAt_bindMarks hw hm (End.tangle k)
      have hva := valid_appendAt_bindMarks hD hw hm h1
      set E := D.bindMarks (rmF m)
      have hEs : E.HasSkeleton := StickShape.hasSkeleton_of_sameEdges (sameEdges_bindMarks _ D) hD.1
      have hEe : E.ends = F.ends := h3.1.1
      have e1 : E.isOut (End.tangle k) = true := (h3.1.isOut_eq _).trans
        ((hDq.isOut_eq _).symm.trans h1)
      have e2 : E.isOut (End.tangle (k + 1)) = false := (h3.1.isOut_eq _).trans
        ((hDq.isOut_eq _).symm.trans h2)
      have hwp := wenFree_prependAt_of_appendAt hwa e1 (End.tangle (k + 1))
      rw [(hPG A).1 hAq, (hPF _).1 ⟨hwa, h3.2⟩,
        (hPF _).1 ⟨hwp, h3.1.trans (sameEdges_prependAt _ m _)⟩]
      by_cases hA : A.Valid
      swap
      · rw [juxt_of_not_valid fun h => hA h.1, juxt_of_not_valid fun h => hA h.1]
      have hvp := StickShape.valid_prependAt_of_appendAt hEs e1 e2
        (by rw [hEe, ← hDq.1]; omega) hva
      simp only [Q, LinearMap.comp_apply]
      rw [juxt_of K true hA hva, juxt_of K true hA hvp]
      have hme : ∀ i, End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) (End.tangle i) =
          End.tangle (i + A.ends) := fun i => rfl
      have hnot : ∀ i, End.tangle (i + A.ends) ∉ A.stops ∧ End.tangle (i + A.ends) ∉ A.starts :=
        fun i => ⟨fun hi => by
          obtain ⟨s, hs, hse⟩ := List.mem_map.1 hi
          have := Diagram.HasSkeleton.lt_ends_of_mem hA.1 hs (Or.inr hse)
          omega, fun hi => by
          obtain ⟨s, hs, hse⟩ := List.mem_map.1 hi
          have := Diagram.HasSkeleton.lt_ends_of_mem hA.1 hs (Or.inl hse)
          omega⟩
      have hj := hA.juxt hva
      rw [juxt_appendAt_right (hme k ▸ (hnot k).1), hme] at hj
      rw [juxt_appendAt_right (hme k ▸ (hnot k).1),
        juxt_prependAt_right (hme (k + 1) ▸ (hnot (k + 1)).2), hme, hme, Nat.add_right_comm k 1]
      have hAe : A.ends = G.ends := hAq.2.1
      have hiso : ∀ i, (Diagram.juxt A E).isOut (End.tangle (i + A.ends)) =
          E.isOut (End.tangle i) := fun i => by
        rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, stops_juxt, List.mem_append,
          or_iff_right (hnot i).1, ← hme i,
          List.mem_map_of_injective (End.map_injective (add_left_injective _)
            (add_left_injective _) (add_left_injective _))]
      obtain ⟨hp, hp0, hple, hpev⟩ := hF k h0 (by rw [← hDq.1]; exact hk)
        (by rw [← hDq.1]; exact hev)
      rw [← hAe] at hp hp0 hple hpev
      refine key ((hasSkeleton_juxt_iff_right hA.1 E).2 hEs) ?_ hj ?_
        ((hAq.2.juxt h3.1).boundary_eq.trans (by simp)) ((hiso k).trans e1) ?_ hp hp0 hple hpev
      · show k + A.ends + 1 < A.ends + E.ends
        rw [hEe, ← hDq.1]
        omega
      · intro hm'
        rw [← hme k, ← juxt_appendAt_right (hme k ▸ (hnot k).1)] at hm'
        rcases List.mem_append.1 ((marks_juxt_perm A _).subset hm') with h' | h'
        · exact hAq.1 h'
        · obtain ⟨z, hz, hze⟩ := List.mem_map.1 h'
          exact hwa ((Mark.map_eq_wen _ z).1 hze ▸ hz)
      · rw [Nat.add_right_comm k A.ends 1]
        exact (hiso (k + 1)).trans e2
    · have hn : ∀ X : Diagram Unit, SameEdges (D.bindMarks (rmF m)) X →
          ¬(X.WenFree ∧ SameEdges F X) :=
        fun X hX h => hDq (h.2.trans (hX.symm.trans (sameEdges_bindMarks _ D).symm))
      rw [(hPF _).2 (hn _ (sameEdges_appendAt _ m _)),
        (hPF _).2 (hn _ (sameEdges_prependAt _ m _))]
  let J : Raw K true →ₗ[K] Opened K →ₗ[K] Opened K := ((slides K).liftQ J₀.flip hsnd).flip
  have hfst : slides K ≤ LinearMap.ker J := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, k, m, hD, hw, h0, hk, hev, h1, h2, hm, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    refine Submodule.linearMap_qext _ (hom_ext_of fun b => ?_)
    show J₀ _ (of K true b) = J₀ _ (of K true b)
    show Q (juxt K true (PG _) (PF (of K true b))) = Q (juxt K true (PG _) (PF (of K true b)))
    by_cases hbq : b.WenFree ∧ SameEdges F b
    swap
    · rw [(hPF b).2 hbq]
      simp only [map_zero]
    by_cases hDq : SameEdges G D
    · have h3 := hDq.appendAt_bindMarks (End.tangle k) m
      have hwa := wenFree_appendAt_bindMarks hw hm (End.tangle k)
      have hva := valid_appendAt_bindMarks hD hw hm h1
      set E := D.bindMarks (rmF m)
      have hEs : E.HasSkeleton := StickShape.hasSkeleton_of_sameEdges (sameEdges_bindMarks _ D) hD.1
      have hEe : E.ends = G.ends := h3.1.1
      have e1 : E.isOut (End.tangle k) = true := (h3.1.isOut_eq _).trans
        ((hDq.isOut_eq _).symm.trans h1)
      have e2 : E.isOut (End.tangle (k + 1)) = false := (h3.1.isOut_eq _).trans
        ((hDq.isOut_eq _).symm.trans h2)
      have hwp := wenFree_prependAt_of_appendAt hwa e1 (End.tangle (k + 1))
      rw [(hPF b).1 hbq, (hPG _).1 ⟨hwa, h3.2⟩,
        (hPG _).1 ⟨hwp, h3.1.trans (sameEdges_prependAt _ m _)⟩]
      by_cases hb : b.Valid
      swap
      · rw [juxt_of_not_valid fun h => hb h.2, juxt_of_not_valid fun h => hb h.2]
      have hk1 : k + 1 < E.ends := by rw [hEe, ← hDq.1]; omega
      have hvp := StickShape.valid_prependAt_of_appendAt hEs e1 e2 hk1 hva
      simp only [Q, LinearMap.comp_apply]
      rw [juxt_of K true hva hb, juxt_of K true hvp hb]
      have hnot : ∀ i, i < E.ends → ∀ L : List End,
          End.tangle i ∉ L.map (End.map (· + E.ends) (· + E.vertices.length) (· + E.caps)) :=
        fun i hi L hmem => by
          obtain ⟨z, -, hz⟩ := List.mem_map.1 hmem
          rcases z with j | ⟨v, l⟩ | c
          · have hj : j + E.ends = i := Sum.inl.inj hz
            omega
          · cases hz
          · cases hz
      have hj := hva.juxt hb
      rw [ChordRel.juxt_appendAt (hnot k (by omega) _)] at hj
      rw [ChordRel.juxt_appendAt (hnot k (by omega) _),
        ChordRel.juxt_prependAt (hnot (k + 1) hk1 _)]
      have hiso : ∀ i, i < E.ends →
          (Diagram.juxt E b).isOut (End.tangle i) = E.isOut (End.tangle i) := fun i hi => by
        rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, stops_juxt, List.mem_append,
          or_iff_left (hnot i hi _)]
      obtain ⟨hp, hp0, hple, hpev⟩ := hG k h0 (by rw [← hDq.1]; exact hk)
        (by rw [← hDq.1]; exact hev)
      refine key ((hasSkeleton_juxt_iff_right hEs b).2 hb.1) ?_ hj ?_
        ((h3.1.juxt hbq.2).boundary_eq.trans (by simp)) ((hiso k (by omega)).trans e1)
        ((hiso _ hk1).trans e2) hp hp0 hple hpev
      · show k + 1 < E.ends + b.ends
        omega
      · intro hm'
        rw [← ChordRel.juxt_appendAt (hnot k (by omega) _)] at hm'
        rcases List.mem_append.1 ((marks_juxt_perm _ b).subset hm') with h' | h'
        · exact hwa h'
        · obtain ⟨z, hz, hze⟩ := List.mem_map.1 h'
          exact hbq.1 ((Mark.map_eq_wen _ z).1 hze ▸ hz)
    · have hn : ∀ X : Diagram Unit, SameEdges (D.bindMarks (rmF m)) X →
          ¬(X.WenFree ∧ SameEdges G X) :=
        fun X hX h => hDq (h.2.trans (hX.symm.trans (sameEdges_bindMarks _ D).symm))
      rw [(hPG _).2 (hn _ (sameEdges_appendAt _ m _)),
        (hPG _).2 (hn _ (sameEdges_prependAt _ m _))]
  refine ⟨(slides K).liftQ J hfst, fun A E hA hE hAw hEw hAG hEF =>
    ⟨(hQ A E hA hE hAG hEF).2.2.1, ?_⟩⟩
  exact hJ₀ A E hA hE hAw hEw hAG hEF

end ArrowSpace

namespace SKTG

open ArrowSpace ArrowAlgebra IsFoamOf ChordRel ChordSpace

variable {K : Type*} [Field K] [CharZero K]

/-- **The disjoint union acts** on the diagrams on two graphs with one end each. -/
theorem exists_actsAs₂_union (V : Series K 2) (C : Series K 1) {g f : Diagram Unit}
    (h : Fits (Sum.inr (Sum.inl ())) g f) :
    ∃ B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K,
      ActsAs₂ (BoxValues.standard (fun _ => V) C) B (Sum.inr (Sum.inl ())) g f := by
  obtain ⟨hge, hfe⟩ : g.ends = 1 ∧ f.ends = 1 := h
  set G := openLoops (toFoam g) with hGd
  set F := openLoops (toFoam f) with hFd
  set L := g.loops.length
  set M := f.loops.length
  set π := unionPerm L M with hπ
  set bd := (Diagram.juxt G F).boundary with hbd
  have hn : bd.length = 2 + 2 * L + 2 * M := by
    rw [hbd, length_boundary]
    show (g.ends + 2 * g.loops.length) + (f.ends + 2 * f.loops.length) = _
    omega
  set out : List Bool :=
    (List.range bd.length).map fun p => bd.getD (unionPermInv L M p) false
  have hol : out.length = bd.length := by simp [out]
  have hren : IsRenumbering [bd] out π (unionPermInv L M) := by
    have hs : ∀ k < out.length, k < 2 + 2 * L + 2 * M := fun k hk => by omega
    refine ⟨by simp [out], fun k hk => ?_, fun k hk => ?_,
      fun k hk => (unionPerm_spec (hs k hk)).2.2.1, fun k hk => (unionPerm_spec (hs k hk)).2.2.2,
      fun k hk => ?_⟩
    · have := (unionPerm_spec (hs k hk)).1
      rw [hπ]
      omega
    · have := (unionPerm_spec (hs k hk)).2.1
      omega
    · have h1 := unionPerm_spec (L := L) (M := M) (hs k hk)
      simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_range (by rw [hπ]; omega)]
      simp [hπ, h1.2.2.1]
  have hGe : G.ends = 1 + 2 * L := by
    show g.ends + 2 * g.loops.length = _
    omega
  have hFe : F.ends = 1 + 2 * M := by
    show f.ends + 2 * f.loops.length = _
    omega
  obtain ⟨B, hB⟩ := exists_openedRenumber (K := K) (G := G) (F := F) hren
    (fun k h0 hk hev => by
      rw [hGe] at hk hev
      rw [hol, hn, hπ, Nat.even_iff]
      rw [Nat.even_iff] at hev
      unfold unionPerm
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega)
    fun k h0 hk hev => by
      rw [hFe] at hk hev
      rw [hol, hn, hπ, hGe, Nat.even_iff]
      rw [Nat.even_iff] at hev
      unfold unionPerm
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
  -- the union cut open is the renumbered juxtaposition
  have hshape : ∀ {σ : Type} {a b : Diagram σ}, a.Valid → b.Valid → SameEdges g a →
      SameEdges f b → StrandPerm
        ((Diagram.juxt (openLoops (toFoam a)) (openLoops (toFoam b))).mapEnds
          (End.map π id id)) (openLoops (toFoam (Diagram.juxt a b))) := by
    intro σ a b ha hb hga hfb
    rw [toFoam_juxt ha.1]
    have := strandPerm_openLoops_juxt (a := toFoam a) (b := toFoam b) (valid_relabel _ ha).1
      (valid_relabel _ hb).1 (hga.1.trans hge) (hfb.1.trans hfe)
    rwa [show (toFoam a).loops.length = L from hga.2.2.2.2,
      show (toFoam b).loops.length = M from hfb.2.2.2.2] at this
  set W := passWiring [bd] out π (unionPermInv L M) hren
  have hspec : ∀ X Y : Diagram Unit, X.Valid → Y.Valid → X.WenFree → Y.WenFree →
      SameEdges G X → SameEdges F Y →
      B (toOpened K (of K true X)) (toOpened K (of K true Y)) =
        toOpened K (ArrowSpace.rewire K true W (ArrowSpace.juxt K true (of K true X)
          (of K true Y))) := fun X Y hX hY hXw hYw hXG hYF => by
    have hv := hX.juxt hY
    have hb' : (Diagram.juxt X Y).boundary = [bd].flatten :=
      (hXG.juxt hYF).boundary_eq.trans (by simp [hbd])
    obtain ⟨hv', e⟩ := hB X Y hX hY hXw hYw hXG hYF
    rw [e, juxt_of K true hX hY, rewire_of K true W hv]
    exact congrArg _ (of_eq_of_same K true hv' (hv.rewire W)
      (strandPerm_rewire_passWiring hren hv hb').same)
  refine ⟨B, fun a b ha hb hga hfb => ?_, fun a b ha hb haw hbw hga hfb m _ => ?_,
    fun a b ha hb hga hfb hgl hfl _ => ?_⟩
  · -- chord diagrams
    have hjd : IsChordDiagram (glue (Sum.inr (Sum.inl ())) a b) := by
      show IsChordDiagram (SKTG.union a b)
      unfold SKTG.union
      rw [if_pos ⟨hga.1.trans hge, hfb.1.trans hfe⟩]
      refine ⟨ha.1.juxt hb.1, by show a.caps + b.caps = 0; rw [ha.2.1, hb.2.1], fun hm => ?_,
        Or.inr (by show a.ends + b.ends = 2; rw [hga.1, hfb.1, hge, hfe])⟩
      rcases List.mem_append.1 ((marks_juxt_perm a b).subset hm) with h' | h'
      · exact ha.2.2.1 h'
      · obtain ⟨z, hz, hze⟩ := List.mem_map.1 h'
        exact hb.2.2.1 ((Mark.map_eq_wen _ z).1 hze ▸ hz)
    rw [openedAlphaMap_of ha, openedAlphaMap_of hb, openedAlphaMap_of hjd]
    rw [show glue (Sum.inr (Sum.inl ())) a b = Diagram.juxt a b from
      if_pos ⟨hga.1.trans hge, hfb.1.trans hfe⟩]
    set A := openLoops (toFoam a)
    set E := openLoops (toFoam b)
    have hAv := valid_openLoops_toFoam ha.1
    have hEv := valid_openLoops_toFoam hb.1
    have hAw : A.WenFree := wenFree_openLoops (wenFree_toFoam ha.2.2.1)
    have hEw : E.WenFree := wenFree_openLoops (wenFree_toFoam hb.2.2.1)
    have hAG : SameEdges G A := hga.toFoam.openLoops
    have hEF : SameEdges F E := hfb.toFoam.openLoops
    have hsum : B (toOpened K (ArrowSpace.mk K true (Orientation.orientSum K A)))
        (toOpened K (ArrowSpace.mk K true (Orientation.orientSum K E))) =
        toOpened K (ArrowSpace.rewire K true W (ArrowSpace.mk K true
          (Orientation.orientSum K (Diagram.juxt A E)))) := by
      rw [← mk_orientSum_juxt hAv hEv]
      refine map_orientSum_eq hEv hEw (f := (B _) ∘ₗ toOpened K)
        (g := toOpened K ∘ₗ ArrowSpace.rewire K true W ∘ₗ ArrowSpace.juxt K true
          (ArrowSpace.mk K true (Orientation.orientSum K A))) fun Y hY hYw hYE => ?_
      exact map_orientSum_eq hAv hAw (f := (B ∘ₗ toOpened K).flip (toOpened K (of K true Y)))
        (g := toOpened K ∘ₗ ArrowSpace.rewire K true W ∘ₗ
          (ArrowSpace.juxt K true).flip (of K true Y))
        fun X hX hXw hXA => hspec X Y hX hY hXw hYw (hAG.trans hXA) (hEF.trans hYE)
    rw [hsum]
    refine congrArg _ ?_
    have hjv := hAv.juxt hEv
    have hjb : (Diagram.juxt A E).boundary = [bd].flatten :=
      (hAG.juxt hEF).boundary_eq.trans (by simp [hbd])
    have hCv : (openLoops (toFoam (Diagram.juxt a b))).Valid :=
      valid_openLoops_toFoam (ha.1.juxt hb.1)
    have hM := (hshape ha.1 hb.1 hga hfb).symm.valid hCv
    have hlen : ((Diagram.juxt A E).mapEnds (End.map π id id)).chords.length =
        (Diagram.juxt A E).chords.length := rfl
    rw [Orientation.mk_orientSum_same hCv hM (hshape ha.1 hb.1 hga hfb).symm.same,
      Orientation.mk_orientSum, Orientation.mk_orientSum, map_sum, hlen]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hTv := Orientation.valid_flip hjv T
    have hTb : ((Diagram.juxt A E).mapMarks (flipMark T)).boundary = [bd].flatten :=
      (sameEdges_mapMarks _ _).boundary_eq.trans hjb
    rw [rewire_of K true W hTv]
    refine of_eq_of_same K true (hTv.rewire W) (Orientation.valid_flip hM T) ?_
    have := (strandPerm_rewire_passWiring hren hTv hTb).symm.same
    rwa [show ((Diagram.juxt A E).mapMarks (flipMark T)).mapEnds (End.map π id id) =
      ((Diagram.juxt A E).mapEnds (End.map π id id)).mapMarks (flipMark T) by
        rw [ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks,
          ← bindMarks_mapEnds]] at this
  · -- values
    have hv := ha.juxt hb
    rw [show glue (Sum.inr (Sum.inl ())) a b = Diagram.juxt a b from
      if_pos ⟨hga.1.trans hge, hfb.1.trans hfe⟩]
    set A := openLoops (toFoam a)
    set E := openLoops (toFoam b)
    have hAv : A.Valid := valid_openLoops_toFoam ha
    have hEv : E.Valid := valid_openLoops_toFoam hb
    have hAG : SameEdges G A := hga.toFoam.openLoops
    have hEF : SameEdges F E := hfb.toFoam.openLoops
    set X := BoxValues.standard (fun _ => V) C
    have hjv := hAv.juxt hEv
    have hjb : (Diagram.juxt A E).boundary = [bd].flatten :=
      (hAG.juxt hEF).boundary_eq.trans (by simp [hbd])
    have hsp := strandPerm_rewire_passWiring hren hjv hjb
    have hval : value K true X (openLoops (toFoam (Diagram.juxt a b))) m =
        ∑ t ∈ Finset.antidiagonal m, ArrowSpace.rewire K true W
          (ArrowSpace.juxt K true (value K true X A t.1) (value K true X E t.2)) := by
      rw [value_same K true X (valid_openLoops_toFoam hv) (hjv.rewire W)
        ((hshape ha hb hga hfb).symm.trans hsp).same, value_rewire K true X hjv W,
        value_juxt K true X hAv hEv, BoxValues.shift_standard]
      exact map_sum (ArrowSpace.rewire K true W) _ _
    unfold openedValue
    rw [hval, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine (map_value_eq X hEv (wenFree_openLoops (wenFree_toFoam hbw)) t.2
      (f := (B (toOpened K (value K true X A t.1))) ∘ₗ toOpened K)
      (g := toOpened K ∘ₗ ArrowSpace.rewire K true W ∘ₗ
        ArrowSpace.juxt K true (value K true X A t.1)) fun Y hY hYw hYE => ?_).symm
    refine map_value_eq X hAv (wenFree_openLoops (wenFree_toFoam haw)) t.1
      (f := (B ∘ₗ toOpened K).flip (toOpened K (of K true Y)))
      (g := toOpened K ∘ₗ ArrowSpace.rewire K true W ∘ₗ
        (ArrowSpace.juxt K true).flip (of K true Y)) fun Z hZ hZw hZA => ?_
    simp only [LinearMap.flip_apply, LinearMap.comp_apply]
    exact hspec Z Y hZ hY hZw hYw (hAG.trans hZA) (hEF.trans hYE)
  · -- without closed components
    have hal : (toFoam a).loops = [] := List.length_eq_zero_iff.1 (by
      rw [show (toFoam a).loops.length = g.loops.length from hga.2.2.2.2, hgl]; rfl)
    have hbl : (toFoam b).loops = [] := List.length_eq_zero_iff.1 (by
      rw [show (toFoam b).loops.length = f.loops.length from hfb.2.2.2.2, hfl]; rfl)
    rw [show glue (Sum.inr (Sum.inl ())) a b = Diagram.juxt a b from
      if_pos ⟨hga.1.trans hge, hfb.1.trans hfe⟩, ← openLoops_of_loops_eq_nil hal,
      ← openLoops_of_loops_eq_nil hbl]
    obtain ⟨hv', e⟩ := hB _ _ (valid_openLoops_toFoam ha.1) (valid_openLoops_toFoam hb.1)
      (wenFree_openLoops (wenFree_toFoam ha.2.2.1)) (wenFree_openLoops (wenFree_toFoam hb.2.2.1))
      hga.toFoam.openLoops hfb.toFoam.openLoops
    rw [e]
    exact congrArg _ (of_eq_of_same K true hv' (valid_openLoops_toFoam (ha.1.juxt hb.1))
      (hshape ha.1 hb.1 hga hfb).same)

end SKTG

end WFoamB
