import Canon.Lyubashenko.Proofs.Bichrome.NoClose
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.LoopColour

/-!
# One loop has one arc above a line that has met it

In a drawing of a graph let `δ` be a red colour that one loop has and nothing else.  A minimum of
colour `δ` above a line that carries `δ` does not close an arc on itself: if it did, the choice
`false` on that arc and `true` below would be carried along the drawing and not be constant.

## Main results

* `Lyubashenko.Bichrome.exists_chain_of_fit`: fitting choices below the normal form are carried
  along the word.
* `Lyubashenko.Bichrome.exists_chain_of_mate_eq`: a minimum that closes an arc on itself.
* `Lyubashenko.Bichrome.mate_ne_of_loopColour`: the minimum does not close an arc on itself.
-/

open Canon Canon.SlicedTangle Canon.ColourSplit Canon.Skein Lyubashenko.Contraction
open scoped Classical Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {δ : κ}

/-- An end with the choice `b`. -/
def markEnd (b : Bool) (a : TangleEnd κ) : TangleEnd (κ × Bool) := ((a.1, b), a.2)

/-- The choices on a line of ends with choices. -/
def choices (M : List (TangleEnd (κ × Bool))) : List Bool := M.map (·.1.2)

theorem choices_map_markEnd (b : Bool) (L : List (TangleEnd κ)) :
    choices (L.map (markEnd b)) = List.replicate L.length b := by
  simp [choices, markEnd, List.map_const', Function.comp_def]

theorem dualEnds_map_markEnd (b : Bool) (L : List (TangleEnd κ)) :
    dualEnds (L.map (markEnd b)) = (dualEnds L).map (markEnd b) := by
  simp [dualEnds, markEnd, TangleEnd.flip, List.map_map, Function.comp_def]

/-- Choices that are `true` away from the colour are allowed. -/
theorem choices_mem_patterns : ∀ {M : List (TangleEnd (κ × Bool))},
    (∀ e ∈ M, e.1.2 = false → e.1.1 = δ) →
      choices M ∈ patterns δ (M.map fun e => (e.1.1, e.2))
  | [], _ => by simp [choices, patterns]
  | e :: M, h => Finset.mem_image.2 ⟨(e.1.2, choices M), Finset.mem_product.2
      ⟨by
        unfold bits
        by_cases he : e.1.1 = δ
        · simp [he]
        · have : e.1.2 = true := by
            cases hb : e.1.2
            · exact absurd (h e List.mem_cons_self hb) he
            · rfl
          simp [he, this],
        choices_mem_patterns fun x hx => h x (List.mem_cons_of_mem e hx)⟩, rfl⟩

theorem eq_map_markEnd : ∀ {M : List (TangleEnd (κ × Bool))},
    (∀ e ∈ M, e.1.2 = false → e.1.1 = δ) → (∀ e ∈ M, e.1.1 ≠ δ) →
      M = (M.map fun e => (e.1.1, e.2)).map (markEnd true)
  | [], _, _ => rfl
  | ⟨⟨c, b⟩, o⟩ :: M, h, h' => by
    obtain rfl : b = true := by
      cases b
      · exact absurd (h ((c, false), o) List.mem_cons_self rfl) (h' _ List.mem_cons_self)
      · rfl
    rw [List.map_cons, List.map_cons, ← eq_map_markEnd (M := M)
      (fun x hx => h x (List.mem_cons_of_mem _ hx)) fun x hx => h' x (List.mem_cons_of_mem _ hx)]
    rfl

variable {red : κ → Prop}

/-- Fitting choices below a lowered generator fit above it. -/
theorem fit_lowered {x : Slice κ Coupon} {g : List Ev} {l r B : List (TangleEnd (κ × Bool))}
    (hk : keep red x.gen = none) (hl : l.length = x.left.length)
    (hr : r.length = x.right.length)
    (hf : Fit (mate (evs (low red x).word ++ g))
      ((l ++ (x.gen.src.map (markEnd true) ++ r)) ++ ((block x.gen).map (markEnd true) ++ B))) :
    Fit (mate g) ((l ++ (x.gen.tgt.map (markEnd true) ++ r)) ++ B) := by
  set s := x.gen.src.map (markEnd true) with hs
  set t := x.gen.tgt.map (markEnd true) with ht
  have hblock : (block x.gen).map (markEnd true) = dualEnds s ++ t := by
    simp [block, hs, ht, dualEnds_map_markEnd]
  have p := (isPath_carryWord (Coupon := NoCoupon (κ × Bool)) l s r t).whisker [] B
  rw [low_of_keep_none hk, evs_carryWord_congr (l' := l) (s' := s) (r' := r)
    (b' := dualEnds s ++ t) (t' := t) hl.symm (by simp [hs]) hr.symm
    (by rw [← hblock, List.length_map]), ← evs_map_whisker_right _ B] at hf
  have hf' := (fit_cupFree_iff g p ((cupFree_carryWord _ _ _ _ _).map_whisker _ _)).1
    (by simpa [hblock] using hf)
  simpa using hf'

/-- **Fitting choices are carried along the word.** Choices below the normal form of a word that
fit along its arcs, and are `true` at the lowered ends and away from `δ`, are the start of choices
carried along the word. -/
theorem exists_chain_of_fit (hδ : red δ) : ∀ {a : List (Slice κ Coupon)}
    {L : List (TangleEnd κ)}, IsPath L a [] → IsSeparated red a →
    ∀ {M : List (TangleEnd (κ × Bool))}, (M.map fun e => (e.1.1, e.2)) = L →
      (∀ e ∈ M, e.1.2 = false → e.1.1 = δ) →
      Fit (mate (evs (nf red a).word)) (M ++ (nf red a).ends.map (markEnd true)) →
      ∃ Us ∈ chains δ a, IsChain (choices M) a Us
  | [], _, _, _, _, _, _, _ => ⟨[], Finset.mem_singleton_self _, trivial⟩
  | ⟨l₀, g, r₀⟩ :: a, _, ⟨rfl, h⟩, hs, M, hM, hb, hf => by
    have hs' : IsSeparated red a := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have ih := fun {M} => exists_chain_of_fit hδ h hs' (M := M)
    obtain ⟨Ml, Msr, rfl, hMl, hMsr⟩ := List.map_eq_append_iff.1 hM
    obtain ⟨Ms, Mr, rfl, hMs, hMr⟩ := List.map_eq_append_iff.1 hMsr
    subst hMl hMr
    simp only at hMs hf ⊢
    have hlr : ∀ e ∈ Ml ++ Mr, e.1.2 = false → e.1.1 = δ := fun e he => hb e (by
      rcases List.mem_append.1 he with he | he <;> simp [he])
    -- the choices above the slice give the chain
    have finish : ∀ Mt : List (TangleEnd (κ × Bool)), (Mt.map fun e => (e.1.1, e.2)) = g.tgt →
        (∀ e ∈ Mt, e.1.2 = false → e.1.1 = δ) → IsCarried g (choices Ms) (choices Mt) →
        Fit (mate (evs (nf red a).word))
          ((Ml ++ (Mt ++ Mr)) ++ (nf red a).ends.map (markEnd true)) →
        ∃ Us ∈ chains δ (⟨Ml.map fun e => (e.1.1, e.2), g, Mr.map fun e => (e.1.1, e.2)⟩ :: a),
          IsChain (choices (Ml ++ (Ms ++ Mr)))
            (⟨Ml.map fun e => (e.1.1, e.2), g, Mr.map fun e => (e.1.1, e.2)⟩ :: a) Us := by
      intro Mt hMt hbt hc hF
      have hb' : ∀ e ∈ Ml ++ (Mt ++ Mr), e.1.2 = false → e.1.1 = δ := by
        intro e he
        simp only [List.mem_append] at he
        rcases he with he | he | he
        · exact hlr e (List.mem_append_left _ he)
        · exact hbt e he
        · exact hlr e (List.mem_append_right _ he)
      obtain ⟨Us, hU, hch⟩ := ih (M := Ml ++ (Mt ++ Mr))
        (by simp [Slice.tgt, hMt]) hb' hF
      refine ⟨choices (Ml ++ (Mt ++ Mr)) :: Us, Finset.mem_image.2 ⟨(_, Us),
        Finset.mem_product.2 ⟨?_, hU⟩, rfl⟩, ⟨choices Ml, choices Ms, choices Mt, choices Mr,
          by simp [choices], by simp [choices], by simp [choices],
          by simp [choices, ← hMs], by simp [choices, ← hMt], hc⟩, hch⟩
      have e := choices_mem_patterns hb'
      simpa [Slice.tgt, hMt, choices] using e
    rcases hk : keep red g with _ | g'
    · -- lowered
      have hblue : ∀ e ∈ block g, e.1 ≠ δ := fun e he h' =>
        hs _ List.mem_cons_self hk e he (h' ▸ hδ)
      have hsrc : ∀ e ∈ g.src, e.1 ≠ δ := fun e he h' =>
        hblue e.flip (List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem he))) h'
      have hMs' : Ms = g.src.map (markEnd true) := by
        rw [← hMs]
        refine eq_map_markEnd (fun e he => hb e (by simp [he])) fun e he =>
          hsrc (e.1.1, e.2) ?_
        rw [← hMs]
        exact List.mem_map_of_mem he
      subst hMs'
      refine finish (g.tgt.map (markEnd true)) (by simp [markEnd, Function.comp_def])
        (fun e he h' => ?_) ?_ ?_
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 he
        simp [markEnd] at h'
      · rw [choices_map_markEnd, choices_map_markEnd]
        cases g with
        | crossing x y o => exact ⟨_, _, rfl, rfl⟩
        | cap x => exact ⟨_, rfl⟩
        | cup x => exact ⟨_, rfl⟩
        | coupon box => trivial
      · refine fit_lowered (x := ⟨Ml.map fun e => (e.1.1, e.2), g,
          Mr.map fun e => (e.1.1, e.2)⟩) hk (by simp) (by simp) ?_
        simpa [nf, Normal.below, evs_append, low_of_keep_none (x := (⟨Ml.map fun e => (e.1.1, e.2),
          g, Mr.map fun e => (e.1.1, e.2)⟩ : Slice κ Coupon)) hk] using hf
    · -- kept
      obtain rfl := liftNoCoupon_of_keep hk
      have hG := (reads_nf h hs').word
      set B := (nf red a).ends.map (markEnd true) with hB
      have hev : ∀ R R' : List (TangleEnd κ),
          evOf (⟨Ml.map fun e => (e.1.1, e.2), g', R⟩ : Slice κ (NoCoupon κ)) =
            evOf (⟨Ml.map fun e => (e.1.1, e.2), g', R'⟩ : Slice κ (NoCoupon κ)) := by
        cases g' with
        | coupon box => exact nomatch box
        | _ => intros; rfl
      have hf' : Fit (mate (evOf (⟨Ml.map fun e => (e.1.1, e.2), g',
          Mr.map fun e => (e.1.1, e.2)⟩ : Slice κ (NoCoupon κ)) :: evs (nf red a).word))
          ((Ml ++ (Ms ++ Mr)) ++ B) := by
        rw [← hev ((Mr.map fun e => (e.1.1, e.2)) ++ (nf red a).ends)]
        simpa [nf, Normal.below, low_of_keep (x := (⟨Ml.map fun e => (e.1.1, e.2), g'.liftNoCoupon,
          Mr.map fun e => (e.1.1, e.2)⟩ : Slice κ Coupon)) hk, evs, Slice.whisker, hB] using hf
      cases g' with
      | coupon box => exact nomatch box
      | crossing x y o =>
          obtain ⟨p, q, rfl⟩ := (List.length_eq_two (l := Ms)).1
            (by simpa [Generator.liftNoCoupon, Generator.src] using congrArg List.length hMs)
          simp only [Generator.liftNoCoupon, Generator.src, List.map_cons, List.map_nil,
            List.cons.injEq, and_true] at hMs
          obtain ⟨rfl, rfl⟩ := hMs
          simp only [evOf, List.length_map, List.cons_append, List.nil_append,
            List.append_assoc] at hf'
          have hF := hf'.swapAt o (by simp)
          rw [swapAt_append] at hF
          refine finish [q, p] rfl (fun e he => hb e ?_) ⟨_, _, rfl, rfl⟩ (by simpa using hF)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> simp
      | cap x =>
          obtain ⟨p, q, rfl⟩ := (List.length_eq_two (l := Ms)).1
            (by simpa [Generator.liftNoCoupon, Generator.src] using congrArg List.length hMs)
          simp only [evOf, List.length_map, List.cons_append, List.nil_append,
            List.append_assoc] at hf'
          have e₀ := hf' Ml.length (by simp)
          simp [mate] at e₀
          have hF := hf'.erase2 (by simp)
          rw [erase2_append] at hF
          exact finish [] rfl (by simp)
            ⟨p.1.2, by simp [choices, show q.1.2 = p.1.2 by rw [e₀]]⟩ (by simpa using hF)
      | cup x =>
          obtain rfl : Ms = [] := by
            simpa [Generator.liftNoCoupon, Generator.src] using hMs
          simp only [evOf, List.length_map, List.nil_append, List.append_assoc] at hf'
          set g := evs (nf red a).word
          let i := Ml.length
          have hGw : IsPath ((Ml.map fun e => (e.1.1, e.2)) ++ x :: x.flip ::
              ((Mr.map fun e => (e.1.1, e.2)) ++ (nf red a).ends)) (nf red a).word [] := by
            simpa [Slice.tgt, Generator.liftNoCoupon, Generator.tgt] using hG
          have hdir : (Ml ++ (Mr ++ B)).map Prod.snd =
              (Ml.map fun e => (e.1.1, e.2)).map Prod.snd ++
              ((Mr.map fun e => (e.1.1, e.2)) ++ (nf red a).ends).map Prod.snd := by
            simp [hB, markEnd, Function.comp_def]
          have hV : Valid g (insert2 ((Ml ++ (Mr ++ B)).map Prod.snd) i x.2 !x.2) := by
            have e : insert2 ((Ml ++ (Mr ++ B)).map Prod.snd) i x.2 (!x.2) =
                ((Ml.map fun e => (e.1.1, e.2)) ++ x :: x.flip ::
                  ((Mr.map fun e => (e.1.1, e.2)) ++ (nf red a).ends)).map Prod.snd := by
              rw [hdir, show i = ((Ml.map fun e => (e.1.1, e.2)).map Prod.snd).length by simp [i],
                insert2_append]
              simp [TangleEnd.flip]
            exact e ▸ valid_evs hGw
          -- the choice on the arc of the minimum
          obtain ⟨b, hb₀, hF⟩ : ∃ b : Bool, (b = false → x.1 = δ) ∧
              Fit (mate g) (insert2 (Ml ++ (Mr ++ B)) i ((x.1, b), x.2) ((x.1, b), !x.2)) := by
            by_cases hcl : mate g i = i + 1
            · exact ⟨true, fun h' => by simp at h',
                hf'.insert2_close x.2 (x.1, true) (by simp [i]) hcl hV⟩
            · have hp : del2 i (mate g i) < (Ml ++ (Mr ++ B)).length := by
                simpa using del2_mate_lt (D := (Ml ++ (Mr ++ B)).map Prod.snd) (d := x.2)
                  (by simp [i]) hV hcl
              obtain ⟨⟨⟨c, b⟩, o⟩, he⟩ : ∃ e, (Ml ++ (Mr ++ B))[del2 i (mate g i)]? = some e :=
                ⟨_, List.getElem?_eq_getElem hp⟩
              have hc : c = x.1 := by
                have hne : mate g i ≠ i := (valid_evs hGw).mate.ne (by simp [i])
                have hk' := fit_evs hGw i (by simp [i])
                have e1 : (Ml.map fun e => (e.1.1, e.2)) ++ x :: x.flip ::
                    ((Mr.map fun e => (e.1.1, e.2)) ++ (nf red a).ends) =
                    insert2 ((Ml ++ (Mr ++ B)).map fun e => (e.1.1, e.2)) i x x.flip := by
                  rw [List.map_append, show i = (Ml.map fun e => (e.1.1, e.2)).length by simp [i],
                    insert2_append]
                  simp [hB, markEnd, Function.comp_def]
                rw [e1, ← ins2_del2 hne hcl, getElem?_insert2 (by simp [i]),
                  getElem?_insert2_left (by simp [i]), List.getElem?_map, he] at hk'
                simpa using hk'
              subst hc
              refine ⟨b, fun h' => ?_, hf'.insert2_join x.2 (x.1, b) (by simp [i]) hcl hV
                (by rw [he]; rfl)⟩
              have hmem := List.mem_of_getElem? he
              simp only [hB, List.mem_append, List.mem_map, markEnd] at hmem
              rcases hmem with hm | hm | ⟨y, -, hm⟩
              · exact hlr _ (List.mem_append_left _ hm) h'
              · exact hlr _ (List.mem_append_right _ hm) h'
              · simp [h'] at hm
          rw [insert2_append] at hF
          refine finish [((x.1, b), x.2), ((x.1, b), !x.2)] ?_ (fun e he h' => ?_) ⟨b, rfl⟩
            (by simpa using hF)
          · simp [Generator.liftNoCoupon, Generator.tgt, TangleEnd.flip]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> exact hb₀ h'

theorem mem_chains_append : ∀ {p q : List (Slice κ Coupon)} {U V : List (List Bool)},
    U ∈ chains δ p → V ∈ chains δ q → U ++ V ∈ chains δ (p ++ q)
  | [], _, U, _, hU, hV => by
    obtain rfl : U = [] := Finset.mem_singleton.1 hU
    exact hV
  | x :: p, _, _, V, hU, hV => by
    obtain ⟨⟨u, U⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hu, hU⟩ := Finset.mem_product.1 hp
    show _ ∈ chains δ (x :: (p ++ _))
    exact Finset.mem_image.2 ⟨(u, U ++ V), Finset.mem_product.2 ⟨hu, mem_chains_append hU hV⟩, rfl⟩

/-- A constant choice is carried along. -/
theorem isChain_constChain (b : Bool) : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)},
    IsPath s w t → IsChain (constPattern δ b s) w (constChain δ b w)
  | _, _, [], _ => trivial
  | _, _, ⟨l, g, r⟩ :: w, ⟨rfl, h⟩ => by
    refine ⟨⟨constPattern δ b l, constPattern δ b g.src, constPattern δ b g.tgt,
      constPattern δ b r, by simp [constPattern, Slice.src], by simp [constPattern, Slice.tgt],
      by simp [constPattern], by simp [constPattern], by simp [constPattern], ?_⟩,
      isChain_constChain b h⟩
    cases g with
    | crossing x y o => exact ⟨_, _, rfl, rfl⟩
    | cup x => exact ⟨_, rfl⟩
    | cap x => exact ⟨_, rfl⟩
    | coupon box => trivial

/-- **A red minimum that closes an arc on itself** starts a choice that is carried along the word:
`false` on this arc and `true` below. -/
theorem exists_chain_of_mate_eq (hδ : red δ) {b a : List (Slice κ Coupon)} {x : Slice κ Coupon}
    {s : List (TangleEnd κ)} (hp : IsPath s (b ++ x :: a) []) (hs : IsSeparated red a)
    {c : TangleEnd κ} (hk : keep red x.gen = some (.cup c)) (hc : c.1 = δ)
    (hcl : mate (evs (nf red a).word) x.left.length = x.left.length + 1) :
    ∃ (U : List Bool) (Ua : List (List Bool)), U[x.left.length]? = some false ∧
      constChain δ true b ++ U :: Ua ∈ chains δ (b ++ x :: a) ∧
      IsChain (constPattern δ true s) (b ++ x :: a) (constChain δ true b ++ U :: Ua) := by
  obtain ⟨l, g, r⟩ := x
  obtain rfl : g = .cup c := (liftNoCoupon_of_keep hk).symm
  obtain ⟨s', hb, rfl, ha⟩ := isPath_append_iff.1 hp
  have hG : IsPath (l ++ c :: c.flip :: (r ++ (nf red a).ends)) (nf red a).word [] := by
    simpa [Slice.tgt, Generator.tgt] using (reads_nf ha hs).word
  set B := (nf red a).ends
  set gs := evs (nf red a).word
  have hf₀ : Fit (mate (.cup l.length c.2 :: gs)) (l ++ (r ++ B)) := by
    have := fit_evs (w := ⟨l, .cup c, r ++ B⟩ :: (nf red a).word) (S := l ++ (r ++ B))
      ⟨by simp [Slice.src, Generator.src], by simpa [Slice.tgt, Generator.tgt] using hG⟩
    simpa [evs, evOf, gs] using this
  set L := (l ++ (r ++ B)).map (markEnd true) with hL
  have hf₁ : Fit (mate (.cup l.length c.2 :: gs)) L := by
    intro n hn
    have e := hf₀ n (by simpa [hL] using hn)
    simp only [hL, List.getElem?_map, Option.map_map]
    simpa [markEnd, Function.comp_def, Option.map_map] using
      congrArg (Option.map fun z => (z, true)) e
  have hV : Valid gs (insert2 (L.map Prod.snd) l.length c.2 !c.2) := by
    have e : insert2 (L.map Prod.snd) l.length c.2 (!c.2) =
        (l ++ c :: c.flip :: (r ++ B)).map Prod.snd := by
      simp only [hL, List.map_append, List.map_map]
      rw [show l.length = (l.map (Prod.snd ∘ markEnd true)).length by simp, insert2_append]
      simp [markEnd, Function.comp_def, TangleEnd.flip]
    exact e ▸ valid_evs hG
  have hF := hf₁.insert2_close c.2 (c.1, false) (by simp [hL]) hcl hV
  set M : List (TangleEnd (κ × Bool)) := l.map (markEnd true) ++
    (((c.1, false), c.2) :: ((c.1, false), !c.2) :: r.map (markEnd true)) with hM
  have hMB : insert2 L l.length ((c.1, false), c.2) ((c.1, false), !c.2) =
      M ++ B.map (markEnd true) := by
    rw [hL, List.map_append, show l.length = (l.map (markEnd true)).length by simp,
      insert2_append]
    simp [hM]
  rw [hMB] at hF
  have hMδ : ∀ e ∈ M, e.1.2 = false → e.1.1 = δ := fun e he h' => by
    simp only [hM, List.mem_append, List.mem_cons, List.mem_map, markEnd] at he
    rcases he with ⟨_, _, rfl⟩ | rfl | rfl | ⟨_, _, rfl⟩
    · simp at h'
    · exact hc
    · exact hc
    · simp at h'
  obtain ⟨Ua, hUa, hca⟩ := exists_chain_of_fit hδ ha hs (M := M)
    (by simp [hM, markEnd, Function.comp_def, Slice.tgt, Generator.tgt, TangleEnd.flip]) hMδ hF
  have hMp : choices M ∈ patterns δ (⟨l, .cup c, r⟩ : Slice κ Coupon).tgt := by
    simpa [hM, markEnd, Function.comp_def, Slice.tgt, Generator.tgt, TangleEnd.flip] using
      choices_mem_patterns hMδ
  refine ⟨choices M, Ua, by simp [hM, choices], mem_chains_append (constChain_mem true b)
    (Finset.mem_image.2 ⟨(choices M, Ua), Finset.mem_product.2 ⟨hMp, hUa⟩, rfl⟩),
    (isChain_constChain true hb).append ?_⟩
  rw [top_constChain true hb]
  exact ⟨⟨List.replicate l.length true, [], [false, false], List.replicate r.length true,
    by simp [constPattern, Slice.src, Generator.src, List.map_const'],
    by simp [hM, choices, markEnd, List.map_const', Function.comp_def], by simp, rfl,
    by simp [Generator.tgt], ⟨false, rfl⟩⟩, hca⟩

/-- **A minimum of a loop above a line that has met the loop continues an arc.** -/
theorem mate_ne_of_loopColour
    {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {d : SlicedTangle κ Coupon [] []} (hd : IsDrawing (RibbonPicture.ofGraph T) d) (hδ : red δ)
    (i : Fin T.numLoops) (hi : T.loopColour i = δ)
    (huniq : ∀ e, T.strandColour e = δ → e = Sum.inl i)
    (hbox : ∀ j, ∀ e ∈ (T.label j).1 ++ (T.label j).2.1, e.1 ≠ δ)
    (hsep : IsSeparated red d.slices) {b a : List (Slice κ Coupon)} {x : Slice κ Coupon}
    (hx : d.slices = b ++ x :: a) {c : TangleEnd κ} (hk : keep red x.gen = some (.cup c))
    (hc : c.1 = δ) (hy : ∃ y ∈ b, ∃ e ∈ y.tgt, e.1 = δ) :
    mate (evs (nf red a).word) x.left.length ≠ x.left.length + 1 := by
  intro hcl
  obtain ⟨U, Ua, hU₀, hU, hU'⟩ := exists_chain_of_mate_eq hδ (hx ▸ d.isPath)
    (fun z hz => hsep z (by rw [hx]; simp [hz])) hk hc hcl
  have hbox' : ∀ z ∈ d.slices, ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
      z.gen = .coupon box → ∀ e ∈ s ++ t, e.1 ≠ δ :=
    hd.forall_couponLabel (fun p => ∀ e ∈ p.1 ++ p.2.1, e.1 ≠ δ) hbox
  obtain ⟨hconn, hsep'⟩ := isPreconnected_colourSet_loop i hi huniq
  obtain ⟨b₀, hb₀⟩ := hd.exists_eq_constChain hbox' hsep' hconn (hx ▸ hU) (hx ▸ hU')
  rw [hx] at hb₀
  simp only [constChain, List.map_append, List.map_cons] at hb₀
  obtain ⟨e₁, e₂⟩ := List.append_inj hb₀ (by simp)
  simp only [List.cons.injEq] at e₂
  obtain ⟨y, hy, e, he, rfl⟩ := hy
  have h₁ := List.map_inj_left.1 e₁ y hy
  have h₂ := List.map_inj_left.1 h₁ e he
  simp only [if_true] at h₂
  subst h₂
  have h₃ := List.mem_of_getElem? hU₀
  rw [e₂.1] at h₃
  simp [constPattern] at h₃

end Lyubashenko.Bichrome
