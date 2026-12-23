import Canon.Bridge.Proofs.Diagram.SlicedTrace
import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutExistence
import Canon.Lemmas.Links2.Proofs.Tangle.BottomClosure
import Canon.Lyubashenko.Proofs.Contraction.LinkValue
import Canon.Lyubashenko.Proofs.Contraction.NoClose

/-!
# A bottom tangle is cut out of a framed link

The slices of a bottom tangle diagram are a word of slabs. No minimum of the word closes an arc on
itself, and its strands join the two ends of each pair on the bottom line. So the class of the word
is a tangle cut out of a framed link.

## Main results

* `Lyubashenko.Contraction.exists_slabs`: the events of slices are those of a word of slabs.
* `Lyubashenko.Contraction.noClose_bottomTangle`
* `Lyubashenko.Contraction.fit_bottomTangle`
* `Lyubashenko.Contraction.exists_isCutTangle_bottomTangle`
-/

open CategoryTheory MonoidalCategory
open Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
open Canon Canon.SlicedTangle

namespace Lyubashenko.Contraction

universe u

/-- The events of a word of slices are those of a word of slabs. -/
theorem exists_slabs {κ : Type u} : ∀ {w : List (Slice κ (NoCoupon κ))} {s : List (TangleEnd κ)},
    SlicedTangle.IsPath s w [] →
      ∃ W : List (Slab sig), WordCat.IsPath (s.map Prod.snd) W [] ∧ W.map evOfSlab = evs w
  | [], s, h => ⟨[], by rw [show s = [] from h]; rfl, rfl⟩
  | ⟨l, g, r⟩ :: w, _, ⟨rfl, h⟩ => by
    obtain ⟨W, hW, e⟩ := exists_slabs h
    cases g with
    | crossing a b o =>
      refine ⟨⟨l.map Prod.snd, .box (o, a.2, b.2), r.map Prod.snd⟩ :: W, ⟨?_, ?_⟩, ?_⟩
      · simp [Slab.src, Gen.dom, Slice.src, Generator.src]
      · simpa [Slab.tgt, Gen.cod, Slice.tgt, Generator.tgt] using hW
      · simpa [evs, evOf, evOfSlab] using e
    | cup a =>
      refine ⟨⟨l.map Prod.snd, .cup a.2, r.map Prod.snd⟩ :: W, ⟨?_, ?_⟩, ?_⟩
      · simp [Slab.src, Gen.dom, Slice.src, Generator.src]
      · simpa [Slab.tgt, Gen.cod, Slice.tgt, Generator.tgt, TangleEnd.flip] using hW
      · simpa [evs, evOf, evOfSlab] using e
    | cap a =>
      refine ⟨⟨l.map Prod.snd, .cap (!a.2), r.map Prod.snd⟩ :: W, ⟨?_, ?_⟩, ?_⟩
      · simp [Slab.src, Gen.dom, Slice.src, Generator.src, TangleEnd.flip]
      · simpa [Slab.tgt, Gen.cod, Slice.tgt, Generator.tgt] using hW
      · simpa [evs, evOf, evOfSlab] using e
    | coupon box => exact nomatch box

/-- Colours of a bottom line that agree on partners are carried along the word. -/
theorem exists_traces_of_fit {κ α : Type u} [Nonempty α] :
    ∀ {w : List (Slice κ (NoCoupon κ))} {s : List (TangleEnd κ)}, SlicedTangle.IsPath s w [] →
      ∀ {L : List (TangleEnd α)}, L.map Prod.snd = s.map Prod.snd → Fit (mate (evs w)) L →
        ∃ C, Traces w (L.map Prod.fst) [] C
  | [], _, h, L, hL, _ => by
    obtain rfl := h
    obtain rfl := List.map_eq_nil_iff.1 hL
    exact ⟨[], rfl, rfl⟩
  | ⟨l, g, r⟩ :: w, _, ⟨rfl, h⟩, L, hL, hf => by
    have hV : Valid (evs (⟨l, g, r⟩ :: w)) (L.map Prod.snd) := hL ▸ valid_evs ⟨rfl, h⟩
    have hlen := congrArg List.length hL
    simp only [List.length_map, Slice.src, List.length_append] at hlen
    cases g with
    | crossing a b o =>
      simp only [Generator.src, List.length_cons, List.length_nil] at hlen
      obtain ⟨La, x, y, Lc, rfl, hla⟩ := exists_split_two (L := L) (i := l.length) (by omega)
      have hf' := Fit.swapAt (L := La ++ x :: y :: Lc) (i := l.length) o (by omega)
        (by simpa [evs, evOf] using hf)
      rw [← hla, swapAt_append] at hf'
      obtain ⟨C, hC⟩ := exists_traces_of_fit h (L := La ++ y :: x :: Lc) (by
        simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.map_append,
          List.map_cons, List.map_nil] at hL ⊢
        obtain ⟨e₁, e₂⟩ := List.append_inj hL (by simp [hla])
        simp at e₂
        simp [e₁, e₂]) hf'
      refine ⟨C, by simp at hlen ⊢; omega, ?_⟩
      simpa [← hla, List.drop_append, List.take_append, List.drop_of_length_le] using hC
    | cup a =>
      simp only [Generator.src, List.length_nil] at hlen
      obtain ⟨La, Lc, rfl, hla⟩ : ∃ La Lc, L = La ++ Lc ∧ La.length = l.length :=
        ⟨L.take l.length, L.drop l.length, by simp, by simp; omega⟩
      obtain ⟨x, hf'⟩ := Fit.exists_insert2 (L := La ++ Lc) (i := l.length) (d := a.2)
        (by simpa [evs, evOf] using hV) (by simpa [evs, evOf] using hf)
      rw [← hla, insert2_append] at hf'
      obtain ⟨C, hC⟩ := exists_traces_of_fit h (L := La ++ (x, a.2) :: (x, !a.2) :: Lc) (by
        simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.map_append,
          List.map_cons, List.map_nil, TangleEnd.flip] at hL ⊢
        obtain ⟨e₁, e₂⟩ := List.append_inj hL (by simp [hla])
        simp at e₂
        simp [e₁, e₂]) hf'
      refine ⟨x :: C, by simp at hlen ⊢; omega, x, C, rfl, ?_⟩
      simpa [← hla, List.drop_append, List.take_append, List.drop_of_length_le] using hC
    | cap a =>
      simp only [Generator.src, List.length_cons, List.length_nil] at hlen
      obtain ⟨La, x, y, Lc, rfl, hla⟩ := exists_split_two (L := L) (i := l.length) (by omega)
      have hf' := Fit.erase2 (L := La ++ x :: y :: Lc) (i := l.length) (by omega)
        (by simpa [evs, evOf] using hf)
      have hxy := Fit.cap (L := La ++ x :: y :: Lc) (i := l.length) (by simpa [evs, evOf] using hV)
        (by simpa [evs, evOf] using hf)
      rw [← hla, erase2_append] at hf'
      obtain ⟨C, hC⟩ := exists_traces_of_fit h (L := La ++ Lc) (by
        simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.map_append,
          List.map_cons, List.map_nil] at hL ⊢
        obtain ⟨e₁, e₂⟩ := List.append_inj hL (by simp [hla])
        simp at e₂
        simp [e₁, e₂]) hf'
      refine ⟨C, by simp at hlen ⊢; omega, x.1, ?_, ?_⟩
      · simp [← hla, TangleEnd.flip] at hxy ⊢
        simp [hxy]
      · simpa [← hla, List.drop_append, List.take_append, List.drop_of_length_le] using hC
    | coupon box => exact nomatch box

/-- Ends of one colour have the colours of their partners. -/
theorem fit_of_forall_eq {α : Type u} {w : List Ev} {L : List (TangleEnd α)} {c : α}
    (hV : Valid w (L.map Prod.snd)) (h : ∀ e ∈ L, e.1 = c) : Fit (mate w) L := fun n hn => by
  have hn' : mate w n < L.length := by simpa using hV.mate.lt n (by simpa using hn)
  simp [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn', h _ (List.getElem_mem _)]

/-- When colours on the bottom line determine all colours, no minimum closes an arc on itself. -/
theorem noClose_evs {κ : Type} : ∀ {w : List (Slice κ (NoCoupon κ))} {s : List (TangleEnd κ)},
    SlicedTangle.IsPath s w [] →
      (∀ C : List Bool, Traces w (List.replicate s.length false) [] C → true ∉ C) →
        NoClose (evs w)
  | [], _, _, _ => trivial
  | ⟨l, g, r⟩ :: w, _, ⟨rfl, h⟩, hC => by
    cases g with
    | crossing a b o =>
      show NoClose (evs w)
      refine noClose_evs h fun C hw => hC C ⟨by simp [Slice.src, Generator.src]; omega, ?_⟩
      convert hw using 1
      rw [List.eq_replicate_iff]
      refine ⟨by simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]; omega, fun x hx => ?_⟩
      simp at hx
      tauto
    | cup a =>
      have hcup : ∀ (c : Bool) (C : List Bool), Traces w (List.replicate l.length false ++
          c :: c :: List.replicate r.length false) [] C → true ∉ c :: C := fun c C hw =>
        hC (c :: C) ⟨by simp [Slice.src, Generator.src], c, C, rfl, by
          simpa [Slice.src, Generator.src] using hw⟩
      refine ⟨fun hm => ?_, noClose_evs h fun C hw hx => ?_⟩
      · let La : List (TangleEnd Bool) := l.map fun e => (false, e.2)
        let Lc : List (TangleEnd Bool) := r.map fun e => (false, e.2)
        have hla : La.length = l.length := List.length_map _
        have hV : Valid (evs w) (insert2 ((La ++ Lc).map Prod.snd) La.length a.2 !a.2) := by
          have e : (La ++ Lc).map Prod.snd = La.map Prod.snd ++ Lc.map Prod.snd := List.map_append
          have e' : La.length = (La.map Prod.snd).length := (List.length_map _).symm
          rw [e, e', insert2_append]
          have := valid_evs h
          simpa [La, Lc, Function.comp_def, Slice.tgt, Generator.tgt, TangleEnd.flip] using this
        have hf := Fit.insert2_close (L := La ++ Lc) (i := La.length) (w := evs w) a.2 true
          (by simp) (by rw [hla]; exact hm) hV
          (fit_of_forall_eq (c := false) ⟨by simp, hV⟩ fun e he => by
            rcases List.mem_append.1 he with he | he <;> obtain ⟨_, _, rfl⟩ := List.mem_map.1 he <;>
              rfl)
        rw [insert2_append] at hf
        obtain ⟨C, hC'⟩ := exists_traces_of_fit h (L := La ++ (true, a.2) :: (true, !a.2) :: Lc)
          (by simp [La, Lc, Function.comp_def, Slice.tgt, Generator.tgt, TangleEnd.flip]) hf
        refine hcup true C ?_ List.mem_cons_self
        simpa [La, Lc, Function.comp_def, List.map_const'] using hC'
      · refine hcup false C ?_ (List.mem_cons_of_mem _ hx)
        convert hw using 1
        rw [List.eq_replicate_iff]
        refine ⟨by simp [Slice.tgt, Generator.tgt], fun x hx => ?_⟩
        simp at hx
        tauto
    | cap a =>
      show NoClose (evs w)
      refine noClose_evs h fun C hw =>
        hC C ⟨by simp [Slice.src, Generator.src]; omega, false, ?_, ?_⟩
      · rw [List.drop_replicate, List.take_replicate]
        simp [Slice.src, Generator.src]
      · convert hw using 1
        rw [List.eq_replicate_iff]
        refine ⟨by simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]; omega, fun x hx => ?_⟩
        simp at hx
        tauto
    | coupon box => exact nomatch box

section BottomTangle

open BottomTangleDiagram

variable {n : ℕ}

/-- The directions of the ends of a bottom tangle. -/
theorem pairEnds_map_snd {κ : Type u} : ∀ {n : ℕ} (c : Fin n → κ),
    (pairEnds c).map Prod.snd = cutWord n
  | 0, _ => rfl
  | _ + 1, c => congrArg (false :: true :: ·) (pairEnds_map_snd fun i => c i.succ)

/-- The colours of the ends of a bottom tangle. -/
theorem pairEnds_map_fst {κ : Type u} : ∀ {n : ℕ} (c : Fin n → κ),
    (pairEnds c).map Prod.fst = (endLabels n).map c
  | 0, _ => rfl
  | n + 1, c => by
    rw [BottomTangleDiagram.pairEnds, List.map_cons, List.map_cons,
      pairEnds_map_fst fun i => c i.succ]
    simp [endLabels, List.finRange_succ, List.flatMap_map, List.map_flatMap]

/-- In a bottom tangle no minimum closes an arc on itself. -/
theorem noClose_bottomTangle (T : BottomTangleDiagram n) : NoClose (evs T.diagram.slices) := by
  refine noClose_evs T.diagram.isPath fun C hC hx => ?_
  obtain ⟨g, -, hbot, -, hC⟩ := Traces.exists_pieceColours (T := []) (C := C) T.diagram.isPath
    (StrandTrace.initial _) (fun _ => false) (by rw [List.ofFn_const]; exact hC)
  obtain ⟨z, hz⟩ := hC _ hx
  obtain ⟨i, rfl⟩ := T.bijective_component.2 z
  exact Bool.false_ne_true ((hbot _).symm.trans hz)

/-- The ends of a bottom tangle are partners in pairs. -/
theorem fit_bottomTangle (T : BottomTangleDiagram n) {κ : Type} (c : Fin n → κ) :
    Fit (mate (evs T.diagram.slices)) (pairEnds c) := by
  obtain ⟨v, hv, e, -⟩ := T.exists_componentColouring
  have h := fit_evs hv
  rw [← e, evs_colourStrands]
  intro k hk
  have hk' : k < (pairEnds (_root_.id : Fin n → Fin n)).length := by
    have h₁ := congrArg List.length (pairEnds_map_snd c)
    have h₂ := congrArg List.length (pairEnds_map_snd (_root_.id : Fin n → Fin n))
    simp only [List.length_map] at h₁ h₂
    omega
  have := congrArg (Option.map c) (h k hk')
  rw [← List.getElem?_map, ← List.getElem?_map, ← List.getElem?_map, ← List.getElem?_map,
    pairEnds_map_fst] at this
  rw [← List.getElem?_map, ← List.getElem?_map, pairEnds_map_fst]
  simpa using this

/-- A bottom tangle is a tangle cut out of a framed link. -/
theorem exists_isCutTangle_bottomTangle (T : BottomTangleDiagram n) :
    ∃ (W : List (Slab sig)) (h : WordCat.IsPath (cutWord n) W [])
      (K : Knot.FramedLink (ℝ × ℝ × ℝ) n), W.map evOfSlab = evs T.diagram.slices ∧
        IsCutTangle (FramedHom.stacking.wordClass W h) K := by
  obtain ⟨W, h, e⟩ := exists_slabs T.diagram.isPath
  have hb : ∀ n, ((List.replicate n [((), false), ((), true)]).flatten).map Prod.snd =
      cutWord n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.map_append, ih]; rfl
  rw [hb] at h
  have hA := admits_of_fit h (vb := pairEnds (Fin.val : Fin n → ℕ)) (pairEnds_map_snd _)
    (e ▸ fit_bottomTangle T _)
  rw [pairEnds_map_fst] at hA
  obtain ⟨K, hK⟩ := FurtherTheory.exists_isCutTangle_of_admits
    (noCircles_of_noClose h (e ▸ noClose_bottomTangle T)) hA
  exact ⟨W, h, K, e, hK⟩

end BottomTangle

end Lyubashenko.Contraction
