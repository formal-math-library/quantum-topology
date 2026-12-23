import Canon.Lemmas.WFoam.Wen.FrameFlow
import Canon.Lemmas.WFoam.Eval.StandardFamily

/-!
# The wen relations keep the values

On skeleta with wens the standard boxes of a vertex series and of a cap series that is its own
conjugate give values that the flip relations, W², CW and TV keep, as do the relations of
orientable foams.

## Main results

* `WFoamB.ArrowSpace.value_mapWords_of_strip_eq`: moving wens along the edges keeps the values.
* `WFoamB.ArrowSpace.value_twist`: putting wens at all ends of vertices and at caps keeps them.
* `WFoamB.ArrowSpace.value_of_wRel`: all relations of w-tangled foams keep them.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- The sites along the edges and then along the closed components, wens included. -/
def allSites (d : Diagram σ) : List Site :=
  d.strands.flatMap strandSites ++ d.loops.flatten.map Sum.inl

/-- The number of wens before a site. -/
def siteWens (x : Site) (L : List Site) : ℕ :=
  (L.takeWhile fun y => decide (y ≠ x)).count (Sum.inl Mark.wen)

theorem siteWens_cons (x a : Site) (t : List Site) :
    siteWens x (a :: t) =
      if a = x then 0 else (if a = Sum.inl Mark.wen then 1 else 0) + siteWens x t := by
  unfold siteWens
  by_cases h : a = x
  · simp [h]
  · rw [List.takeWhile_cons_of_pos (by simpa using h), List.count_cons, if_neg h]
    by_cases h' : a = Sum.inl Mark.wen
    · simp [h']; omega
    · simp [h']

theorem siteWens_append (x : Site) (l l' : List Site) :
    siteWens x (l ++ l') =
      if x ∈ l then siteWens x l else l.count (Sum.inl Mark.wen) + siteWens x l' := by
  induction l with
  | nil => simp [siteWens]
  | cons a t ih =>
    rw [List.cons_append, siteWens_cons, siteWens_cons, ih]
    by_cases h : a = x
    · subst h; simp
    · have hm : x ∈ a :: t ↔ x ∈ t := by simp [Ne.symm h]
      simp only [h, if_false, hm, List.count_cons]
      by_cases h' : a = Sum.inl Mark.wen <;> simp [h']
      split_ifs <;> omega

/-- The marks of a frame are the slots along the sites. -/
theorem marks_frameWith {n : ℕ} (ψ : Site → List (Fin n)) (d : Diagram σ) :
    (d.frameWith ψ).marks = d.allSites.flatMap (siteWord ψ) := by
  unfold marks words frameWith allSites
  simp only [strands_mk, loops_mk, List.map_map, List.flatten_append, List.flatMap_append]
  congr 1
  · rw [List.flatMap_assoc, ← List.flatMap_def]
    rfl
  · induction d.loops with
    | nil => rfl
    | cons w l ih =>
      rw [List.map_cons, List.flatten_cons, ih, List.flatten_cons, List.map_append,
        List.flatMap_append]

/-- The wens before a slot that stands at one site only are those before the site. -/
theorem wensBefore_flatMap_siteWord {n : ℕ} {ψ : Site → List (Fin n)} {i : Fin n} {x₀ : Site}
    (hx₀ : x₀ ≠ Sum.inl Mark.wen) (hi : ψ x₀ = [i]) (hu : ∀ x, i ∈ ψ x → x = x₀) :
    ∀ L : List Site, wensBefore i.1 (L.flatMap (siteWord ψ)) = siteWens x₀ L
  | [] => rfl
  | x :: L => by
    rw [List.flatMap_cons, wensBefore_append, siteWens_cons,
      wensBefore_flatMap_siteWord hx₀ hi hu L]
    by_cases hx : x = x₀
    · subst hx
      have hw : siteWord ψ x = [Mark.over i.1] := by
        rcases x with m | ε
        · simp only [siteWord]
          rw [if_neg fun e => hx₀ (congrArg Sum.inl e), hi]
          rfl
        · simp only [siteWord, hi]
          rfl
      rw [hw]
      simp [wensBefore_cons]
    · rw [if_neg hx]
      have hn : Mark.over i.1 ∉ siteWord ψ x := by
        intro h
        have key : ∀ l : List (Fin n), Mark.over i.1 ∈ l.map (fun j => Mark.over j.1) → i ∈ l := by
          intro l hl
          obtain ⟨j, hj, e⟩ := List.mem_map.1 hl
          exact Fin.ext (over_inj.1 e) ▸ hj
        rcases x with m | ε
        · simp only [siteWord] at h
          split_ifs at h
          · cases List.mem_singleton.1 h
          · exact hx (hu _ (key _ h))
        · exact hx (hu _ (key _ h))
      rw [if_neg hn]
      congr 1
      have hz : ∀ l : List (Fin n), wenCount (l.map fun j => Mark.over j.1) = 0 := fun l =>
        List.count_eq_zero.2 fun h => by
          obtain ⟨j, -, e⟩ := List.mem_map.1 h
          exact over_ne_wen _ e
      rcases x with m | ε
      · simp only [siteWord]
        by_cases hm : m = Mark.wen
        · subst hm; simp [wenCount]
        · rw [if_neg hm, hz, if_neg fun e => hm (Sum.inl.inj e)]
      · rw [if_neg (show (Sum.inr ε : Site) ≠ Sum.inl Mark.wen from Sum.inr_ne_inl)]
        exact hz _

/-- The wens before the site of a mark are those before the mark. -/
theorem siteWens_inl (c : ℕ) : ∀ L : List Site,
    siteWens (Sum.inl (Mark.over c)) L = wensBefore c (L.filterMap Sum.getLeft?)
  | [] => rfl
  | Sum.inl m :: L => by
    rw [siteWens_cons, List.filterMap_cons_some (f := Sum.getLeft?) (b := m) rfl, wensBefore_cons,
      siteWens_inl c L]
    simp only [Sum.inl.injEq]
  | Sum.inr ε :: L => by
    rw [siteWens_cons, List.filterMap_cons_none (f := Sum.getLeft?) rfl, siteWens_inl c L]
    simp

/-- The marks among the sites are the marks. -/
theorem filterMap_allSites (d : Diagram σ) : d.allSites.filterMap Sum.getLeft? = d.marks := by
  have hl : ∀ l : List Mark, (l.map (Sum.inl : Mark → Site)).filterMap Sum.getLeft? = l :=
    fun l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, List.filterMap_cons_some (f := Sum.getLeft?) (b := a) rfl, ih]
  unfold allSites marks words
  rw [List.filterMap_append, hl, List.flatten_append]
  congr 1
  induction d.strands with
  | nil => rfl
  | cons s S ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih, List.map_cons, List.flatten_cons]
    congr 1
    simp [strandSites, List.filterMap_cons, List.filterMap_append, hl]

/-- A map of words that keeps their parities of wens keeps the parity of the wens before an
end. -/
theorem siteWens_inr_mapWords {g : List Mark → List Mark}
    (hcount : ∀ w, wenCount (g w) % 2 = wenCount w % 2) (ε : End) (d : Diagram σ) :
    siteWens (Sum.inr ε) (d.mapWords g).allSites % 2 =
      siteWens (Sum.inr ε) d.allSites % 2 := by
  have hc : ∀ w : List Mark, (w.map (Sum.inl : Mark → Site)).count (Sum.inl Mark.wen) =
      wenCount w := fun w => List.count_map_of_injective _ _ Sum.inl_injective _
  have hs : ∀ (l : List Mark) (R : List Site),
      siteWens (Sum.inr ε) (l.map Sum.inl ++ R) = wenCount l + siteWens (Sum.inr ε) R :=
    fun l R => by
      rw [siteWens_append, if_neg (by simp), hc]
  have hloops : ∀ L : List (List Mark),
      siteWens (Sum.inr ε) ((L.map g).flatten.map Sum.inl) % 2 =
        siteWens (Sum.inr ε) (L.flatten.map Sum.inl) % 2 := by
    intro L
    induction L with
    | nil => rfl
    | cons w L ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, hs]
      have := hcount w
      omega
  unfold allSites Diagram.mapWords setStrands setLoops
  simp only [strands_mk, loops_mk]
  induction d.strands with
  | nil => simpa using hloops d.loops
  | cons s S ih =>
    simp only [List.map_cons, List.flatMap_cons, strandSites, List.cons_append,
      List.append_assoc, siteWens_cons, hs, List.nil_append]
    have := hcount s.2.1
    have hne : ∀ ε' : End, (Sum.inr ε' : Site) ≠ Sum.inl Mark.wen := fun _ => Sum.inr_ne_inl
    simp only [hne, if_false]
    split_ifs <;> omega

/-- The sites of a twisted diagram with the wens put outside the sites of the ends. -/
def outerSites (p : End → Bool) (s : Strand) : List Site :=
  (if p s.1 then [Sum.inl Mark.wen] else []) ++ strandSites s ++
    (if p s.2.2 then [Sum.inl Mark.wen] else [])

/-- The same sites with the wens inside. -/
def innerSites (p : End → Bool) (s : Strand) : List Site :=
  strandSites
    (s.1, (if p s.1 then [Mark.wen] else []) ++ s.2.1 ++ (if p s.2.2 then [Mark.wen] else []),
      s.2.2)

/-- Putting the wens outside changes the parity of the wens before exactly the ends at which
they stand. -/
theorem siteWens_outer_inner (p : End → Bool) {x : Site} (hx : x ≠ Sum.inl Mark.wen)
    (R : List Site) (S : List Strand) :
      (decide (siteWens x (S.flatMap (innerSites p) ++ R) % 2 = 1) !=
          decide (siteWens x (S.flatMap (outerSites p) ++ R) % 2 = 1)) =
        Sum.elim (fun _ => false) (fun ε => p ε && decide (ε ∈ endsOf S)) x := by
  induction S with
  | nil => cases x <;> simp [endsOf]
  | cons s S ih =>
    have hw : ∀ l : List Mark, (l.map (Sum.inl : Mark → Site)).count (Sum.inl Mark.wen) =
        wenCount l := fun l => List.count_map_of_injective _ _ Sum.inl_injective _
    simp only [List.flatMap_cons, innerSites, outerSites, List.append_assoc, strandSites,
      List.cons_append, List.map_append]
    generalize S.flatMap (innerSites p) ++ R = A at ih ⊢
    generalize S.flatMap (outerSites p) ++ R = B at ih ⊢
    rcases x with m | ε
    · have hm : m ≠ Mark.wen := fun e => hx (congrArg Sum.inl e)
      cases p s.1 <;> cases p s.2.2 <;>
        simp [siteWens_cons, siteWens_append, hw, Ne.symm hm] at ih ⊢ <;>
        split_ifs <;> simp [Nat.add_comm] at ih ⊢ <;> omega
    · simp only [Sum.elim_inr] at ih ⊢
      by_cases h1 : s.1 = ε
      · subst h1
        cases p s.1 <;> cases p s.2.2 <;>
          simp [siteWens_cons, endsOf]
      · by_cases h2 : s.2.2 = ε
        · subst h2
          have he : decide (s.2.2 ∈ endsOf (s :: S)) = true := by simp [endsOf]
          simp only [he, Bool.and_true]
          cases p s.1 <;> cases p s.2.2 <;>
            simp [siteWens_cons, siteWens_append, hw, h1] <;> omega
        · have he : decide (ε ∈ endsOf (s :: S)) = decide (ε ∈ endsOf S) :=
            decide_eq_decide.2 (by simp [endsOf, Ne.symm h1, Ne.symm h2])
          simp only [he] at ih ⊢
          rw [← ih]
          cases p s.1 <;> cases p s.2.2 <;>
            simp [siteWens_cons, siteWens_append, hw, h1, h2] <;>
            by_cases hA : siteWens (Sum.inr ε) A % 2 = 1 <;>
            by_cases hB : siteWens (Sum.inr ε) B % 2 = 1 <;> simp [hA, hB] <;> omega

/-- A wen next to an end, removed and put back. -/
theorem twistEnds_dropAt {d : Diagram σ} (hd : d.HasSkeleton) {ε : End}
    (h : NextTo Mark.wen ε d) : twistEnds (fun x => decide (x = ε)) (dropAt ε d) = d := by
  obtain ⟨s₀, hs₀, h0⟩ := h
  have hnd := hd.nodup_strandEnds
  unfold twistEnds dropAt setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map]
  conv_rhs => rw [← mk_eta d]
  refine congrArg (fun u => Diagram.mk _ _ _ u _ _) ?_
  conv_rhs => rw [← List.map_id' d.strands]
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply]
  have hne := ends_ne_of_nodup hnd hs
  by_cases e1 : s.1 = ε
  · have hs' : s = s₀ := eq_of_common_end hnd hs hs₀ (Or.inl e1)
      (h0.imp And.left And.left)
    subst hs'
    have e2 : s.2.2 ≠ ε := fun e => hne (e1.trans e.symm)
    obtain ⟨-, hh⟩ := h0.resolve_right fun h => e2 h.1
    obtain ⟨w, hw⟩ : ∃ w, s.2.1 = Mark.wen :: w := by
      cases hl : s.2.1 with
      | nil => simp [hl] at hh
      | cons a w => exact ⟨w, by simp [hl] at hh; rw [hh]⟩
    simp [e1, e2, hw]
    exact Prod.ext e1.symm (Prod.ext hw.symm rfl)
  · by_cases e2 : s.2.2 = ε
    · have hs' : s = s₀ := eq_of_common_end hnd hs hs₀ (Or.inr e2)
        (h0.imp And.left And.left)
      subst hs'
      obtain ⟨-, hh⟩ := h0.resolve_left fun h => e1 h.1
      obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.1 hh
      simp [e1, e2, hw]
      exact Prod.ext rfl (Prod.ext hw.symm e2.symm)
    · simp [e1, e2]

/-- Wens put at disjoint sets of ends. -/
theorem twistEnds_twistEnds {p q : End → Bool} (h : ∀ x, (p x && q x) = false) (d : Diagram σ) :
    twistEnds p (twistEnds q d) = twistEnds (fun x => p x || q x) d := by
  unfold twistEnds setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map]
  refine congrArg (fun u => Diagram.mk _ _ _ u _ _) (List.map_congr_left fun s _ => ?_)
  simp only [Function.comp_apply]
  have h1 := h s.1
  have h2 := h s.2.2
  rcases Bool.eq_false_or_eq_true (p s.1) with a | a <;>
    rcases Bool.eq_false_or_eq_true (q s.1) with b | b <;>
    rcases Bool.eq_false_or_eq_true (p s.2.2) with a' | a' <;>
    rcases Bool.eq_false_or_eq_true (q s.2.2) with b' | b' <;>
    simp [a, b, a', b'] at h1 h2 ⊢

end Diagram

namespace ArrowAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- The sign of the tails on no strand. -/
theorem tailSignSeries_false (X : Series K n) : tailSignSeries K (fun _ => false) X = X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_tailSignSeries]
  generalize GradedCompletion.component (degreePart K n) d X = x
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    have h : D.tailsOn (fun _ => false) = 0 := by simp [StrandDiagram.tailsOn]
    rw [map_smul, tailSign_of, h, pow_zero, one_smul]

end ArrowAlgebra

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-- **Moving wens along the edges keeps the values**: a map of the words that keeps their
passages, in order, and the parity of their wens keeps the value, with the signs of the
crossings changed so that the diagram without wens stays. -/
theorem value_mapWords_of_strip_eq (W : ℕ → Series K 2) (C : Series K 1) {d : Diagram Bool}
    (hd : d.Valid) {g : List Mark → List Mark}
    (hfilter : ∀ w, (g w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen)
    (hcount : ∀ w, wenCount (g w) % 2 = wenCount w % 2) {cs : List Bool}
    (hcs : cs.length = d.chords.length)
    (hs : ((d.mapWords g).setChords cs).strip = d.strip) :
    value K false (BoxValues.standard W C) ((d.mapWords g).setChords cs) =
      value K false (BoxValues.standard W C) d := by
  classical
  set d' := (d.mapWords g).setChords cs with hd'def
  set X := BoxValues.standard W C
  have hd' : d'.Valid := by
    have := hd.mapWords fun u => List.Perm.of_eq (hfilter u)
    refine ⟨this.1, ?_⟩
    rw [show d'.chords.length = (d.mapWords g).chords.length from hcs]
    exact this.2
  set e := Fintype.equivFin (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))
  set ψ : Site → List (Fin _) := fun x => (d.slotAt x).map e with hψ
  set F := d.frameWith ψ
  set F' := d'.frameWith ψ
  have hF : F.IsFrame _ := (hd.isLabelling_slotAt.map e).isFrame
  have hlab : d'.IsLabelling d.slotAt := by
    have h := slotAt_map_finCongr (d := d) (d' := d') hcs rfl rfl
    exact (funext h : (fun x => (d'.slotAt x).map _) = d.slotAt) ▸
      hd'.isLabelling_slotAt.map _
  have hF' : F'.IsFrame _ := (hlab.map e).isFrame
  -- the words of the two frames
  have hfw : ∀ w : List Mark, ((w.map Sum.inl).flatMap (siteWord ψ)).filter
      (fun x => x ≠ Mark.wen) =
        ((w.filter fun x => x ≠ Mark.wen).map Sum.inl).flatMap (siteWord ψ) ∧
      wenCount ((w.map Sum.inl).flatMap (siteWord ψ)) = wenCount w := by
    intro w
    induction w with
    | nil => exact ⟨rfl, rfl⟩
    | cons x w ih =>
      obtain ⟨ih1, ih2⟩ := ih
      unfold wenCount at ih2 ⊢
      rw [List.map_cons, List.flatMap_cons, List.filter_append, List.count_append, ih1, ih2]
      by_cases hx : x = Mark.wen
      · subst hx
        simp [siteWord]
        omega
      · have hn : Mark.wen ∉ siteWord ψ (Sum.inl x) := by
          simp [siteWord, hx]
          exact fun j _ => over_ne_wen _
        refine ⟨?_, ?_⟩
        · rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.flatMap_cons,
            List.filter_eq_self.2 fun y hy => decide_eq_true (p := y ≠ Mark.wen) fun h => hn (h ▸ hy)]
        · rw [List.count_eq_zero.2 hn, List.count_cons_of_ne hx, Nat.zero_add]
  have hes : ∀ ε, (siteWord ψ (Sum.inr ε)).filter (fun x => x ≠ Mark.wen) =
      siteWord ψ (Sum.inr ε) ∧ wenCount (siteWord ψ (Sum.inr ε)) = 0 := fun ε => by
    have hn : Mark.wen ∉ siteWord ψ (Sum.inr ε) := by
      simp [siteWord]
      exact fun j _ => over_ne_wen _
    exact ⟨List.filter_eq_self.2 fun y hy => decide_eq_true (p := y ≠ Mark.wen) fun h => hn (h ▸ hy),
      List.count_eq_zero.2 hn⟩
  have hsw : ∀ s : Strand, ((strandSites s).flatMap (siteWord ψ)).filter
        (fun x => x ≠ Mark.wen) =
        (strandSites (s.1, s.2.1.filter (fun x => x ≠ Mark.wen), s.2.2)).flatMap (siteWord ψ) ∧
      wenCount ((strandSites s).flatMap (siteWord ψ)) = wenCount s.2.1 := by
    intro s
    obtain ⟨h1, h2⟩ := hfw s.2.1
    obtain ⟨a1, a2⟩ := hes s.1
    obtain ⟨b1, b2⟩ := hes s.2.2
    simp only [strandSites, List.cons_append, List.flatMap_cons, List.flatMap_append,
      List.flatMap_nil, List.append_nil, List.filter_append, h1, a1, b1]
    unfold wenCount at h2 a2 b2 ⊢
    simp only [List.count_append, h2, a2, b2, Nat.zero_add, Nat.add_zero, and_self]
  have hf : F.mapWords (fun w => w.filter fun x => x ≠ Mark.wen) =
      F'.mapWords fun w => w.filter fun x => x ≠ Mark.wen := by
    unfold F F' Diagram.frameWith Diagram.mapWords setStrands setLoops
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
    rw [show d'.strands = d.strands.map (fun s => (s.1, g s.2.1, s.2.2)) from rfl,
      show d'.loops = d.loops.map g from rfl]
    simp only [List.map_map]
    refine congrArg₂ (fun u v => Diagram.mk _ _ _ u v _) ?_ ?_
    · refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply]
      rw [(hsw s).1, (hsw (s.1, g s.2.1, s.2.2)).1, hfilter]
    · refine List.map_congr_left fun w _ => ?_
      simp only [Function.comp_apply]
      rw [(hfw w).1, (hfw (g w)).1, hfilter]
  have hp : F.wordParities = F'.wordParities := by
    unfold wordParities words F F' Diagram.frameWith
    simp only [strands_mk, loops_mk, List.map_append, List.map_map]
    rw [show d'.strands = d.strands.map (fun s => (s.1, g s.2.1, s.2.2)) from rfl,
      show d'.loops = d.loops.map g from rfl]
    simp only [List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun s _ => ?_)
      (List.map_congr_left fun w _ => ?_)
    · simp only [Function.comp_apply]
      rw [(hsw s).2, (hsw (s.1, g s.2.1, s.2.2)).2, hcount]
    · simp only [Function.comp_apply]
      rw [(hfw w).2, (hfw (g w)).2, hcount]
  -- the signs of the slots
  have hS : ∀ z, flowSigns F F' (e z) =
      (decide (siteWens (d.siteOf z) d.allSites % 2 = 1) !=
        decide (siteWens (d.siteOf z) d'.allSites % 2 = 1)) := by
    intro z
    have hlen := d.length_slotAt_le (d.siteOf z)
    have hmem := d.mem_slotAt_siteOf z
    have hx₀ : d.siteOf z ≠ Sum.inl Mark.wen := fun h => by
      rw [h] at hmem
      simp [slotAt] at hmem
    have hone : ψ (d.siteOf z) = [e z] := by
      rcases hl : d.slotAt (d.siteOf z) with _ | ⟨a, _ | ⟨b, l⟩⟩
      · rw [hl] at hmem; simp at hmem
      · rw [hl] at hmem
        simp only [List.mem_singleton] at hmem
        subst hmem
        change (d.slotAt _).map e = _
        rw [hl]
        rfl
      · rw [hl] at hlen; simp at hlen
    have huniq : ∀ x, e z ∈ ψ x → x = d.siteOf z := fun x hx => by
      obtain ⟨y, hy, hye⟩ := List.mem_map.1 hx
      rw [← e.injective hye]
      exact ((d.nodup_slotAt x).2 y hy).symm
    unfold flowSigns F F'
    rw [marks_frameWith, marks_frameWith, wensBefore_flatMap_siteWord hx₀ hone huniq,
      wensBefore_flatMap_siteWord hx₀ hone huniq]
  have hend : ∀ z ε, d.siteOf z = Sum.inr ε → flowSigns F F' (e z) = false := by
    intro z ε hz
    rw [hS, hz, show d'.allSites = (d.mapWords g).allSites from rfl,
      siteWens_inr_mapWords hcount]
    exact bne_self_eq_false _
  -- the boxes
  rw [value_eq_boxEval_slotAt K false X hd' hcs rfl rfl
    (Y₂ := fun i => tailSignSeries K (fun j => flowSigns F F' (e (Sum.inl (i, j)))) (X.two d i))
    (Y₁ := fun k => tailSignSeries K (fun _ => flowSigns F F' (e (Sum.inr k))) (X.one d k))
    ?_ ?_ ?_]
  · symm
    unfold value boxEval
    rw [fillSeries_eq_of_filter_eq K hF hF' hf hp, tailSignSeries_boxProd]
    rfl
  · intro c h h'
    change crossingSeries K d'.chords[c] = tailSignSeries K _ (crossingSeries K d.chords[c])
    rw [tailSignSeries_crossingSeries, hS]
    refine congrArg _ ?_
    change _ = (d.chords[c] != (decide (siteWens (Sum.inl (Mark.over c)) d.allSites % 2 = 1) !=
      decide (siteWens (Sum.inl (Mark.over c)) d'.allSites % 2 = 1)))
    rw [siteWens_inl, siteWens_inl, filterMap_allSites, filterMap_allSites]
    have heq : d'.effSigns = d.effSigns := (congrArg Diagram.chords hs :)
    have heff := List.getElem_of_eq heq
      (i := c) (by simp only [effSigns, List.length_map, List.length_range]; exact h)
    simp only [effSigns, List.getElem_map, List.getElem_range, sgn] at heff
    rw [getD_eq_getElem_of_lt _ _ h, getD_eq_getElem_of_lt _ _ h'] at heff
    revert heff
    generalize decide (wensBefore c d.marks % 2 = 1) = p
    generalize decide (wensBefore c d'.marks % 2 = 1) = p'
    cases d'.chords[c] <;> cases d.chords[c] <;> cases p <;> cases p' <;> decide
  · intro v h h'
    rw [show (fun j => flowSigns F F' (e (Sum.inl (Sum.inr ⟨v, h'⟩, j)))) = fun _ => false from
      funext fun j => hend _ _ rfl, tailSignSeries_false]
    change vertexSeries K (W v) _ _ _ = vertexSeries K (W v) _ _ _
    have ho : ∀ ε, d'.isOut ε = d.isOut ε := fun ε => by
      unfold isOut strandInto
      rw [show d'.strands = d.strands.map (fun s => (s.1, g s.2.1, s.2.2)) from rfl,
        List.find?_map, Option.isSome_map]
      rfl
    rw [ho, ho]
    rfl
  · intro k h h'
    rw [show (fun _ : Fin 1 => flowSigns F F' (e (Sum.inr ⟨k, h'⟩))) = fun _ => false from
      funext fun _ => hend _ _ rfl, tailSignSeries_false]
    change switchSeries K (fun _ => !d'.isOut _) C = switchSeries K (fun _ => !d.isOut _) C
    have ho : d'.isOut (End.cap k) = d.isOut (End.cap k) := by
      unfold isOut strandInto
      rw [show d'.strands = d.strands.map (fun s => (s.1, g s.2.1, s.2.2)) from rfl,
        List.find?_map, Option.isSome_map]
      rfl
    rw [ho]

/-- **Wens at the three legs of vertices and at caps keep the values**, when the cap series is
its own conjugate. -/
theorem value_twist (W : ℕ → Series K 2) {C : Series K 1}
    (hself : tailSignSeries K (fun _ => true) C = C) {d : Diagram Bool} (hd : d.Valid)
    {V Cs : List ℕ} (hV : V.Nodup) (hV' : ∀ v ∈ V, v < d.vertices.length) (hC : Cs.Nodup)
    (hC' : ∀ k ∈ Cs, k < d.caps) :
    value K false (BoxValues.standard W C) (twist (potOf false V Cs) d) =
      value K false (BoxValues.standard W C) d := by
  classical
  set p := potOf false V Cs with hp
  set X := BoxValues.standard W C
  set d' := twist p d
  have hd' : d'.Valid := hd.twist p
  have hv : d'.vertices.length = d.vertices.length := length_twistTypes _ _
  set e := Fintype.equivFin (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))
  set ψ : Site → List (Fin _) := fun x => (d.slotAt x).map e with hψ
  set F := d.frameWith ψ
  set F₁ := d'.frameWith ψ
  set F₂ := twist p F
  have hF : F.IsFrame _ := (hd.isLabelling_slotAt.map e).isFrame
  have hlab : d'.IsLabelling d.slotAt := by
    have h := slotAt_map_finCongr (d := d) (d' := d') rfl hv rfl
    exact (funext h : (fun x => (d'.slotAt x).map _) = d.slotAt) ▸
      hd'.isLabelling_slotAt.map _
  have hF₁ : F₁.IsFrame _ := (hlab.map e).isFrame
  have hend : ∀ ε, Mark.wen ∉ siteWord ψ (Sum.inr ε) := fun ε => by
    simp [siteWord]
    exact fun j _ => over_ne_wen _
  have e1 : ∀ s : Strand, (innerSites p s).flatMap (siteWord ψ) =
      siteWord ψ (Sum.inr s.1) ++ ((if p s.1 then [Mark.wen] else []) ++
        ((s.2.1.map Sum.inl).flatMap (siteWord ψ) ++ ((if p s.2.2 then [Mark.wen] else []) ++
          siteWord ψ (Sum.inr s.2.2)))) := fun s => by
    cases h1 : p s.1 <;> cases h2 : p s.2.2 <;>
      simp [innerSites, strandSites, h1, h2, siteWord]
  have e2 : ∀ s : Strand, (outerSites p s).flatMap (siteWord ψ) =
      (if p s.1 then [Mark.wen] else []) ++ (strandSites s).flatMap (siteWord ψ) ++
        (if p s.2.2 then [Mark.wen] else []) := fun s => by
    cases h1 : p s.1 <;> cases h2 : p s.2.2 <;> simp [outerSites, h1, h2, siteWord]
  have hS₁ : F₁.strands = d.strands.map fun s =>
      (s.1, (innerSites p s).flatMap (siteWord ψ), s.2.2) := by
    unfold F₁ d' twist twistEnds Diagram.frameWith setVertices setStrands
    simp only [strands_mk, List.map_map]
    rfl
  have hS₂ : F₂.strands = d.strands.map fun s =>
      (s.1, (outerSites p s).flatMap (siteWord ψ), s.2.2) := by
    unfold F₂ F twist twistEnds Diagram.frameWith setVertices setStrands
    simp only [strands_mk, List.map_map]
    exact List.map_congr_left fun s _ => congrArg (fun u => (s.1, u, s.2.2)) (e2 s).symm
  have hword : ∀ s : Strand,
      ((innerSites p s).flatMap (siteWord ψ)).filter (fun x => x ≠ Mark.wen) =
        ((outerSites p s).flatMap (siteWord ψ)).filter (fun x => x ≠ Mark.wen) ∧
      wenCount ((innerSites p s).flatMap (siteWord ψ)) =
        wenCount ((outerSites p s).flatMap (siteWord ψ)) := fun s => by
    have a := fun ε => List.count_eq_zero.2 (hend ε)
    rw [e1, e2]
    cases p s.1 <;> cases p s.2.2 <;>
      simp [strandSites, wenCount, List.count_append, List.filter_append, a]
  have hf : F₁.mapWords (fun w => w.filter fun x => x ≠ Mark.wen) =
      F₂.mapWords fun w => w.filter fun x => x ≠ Mark.wen := by
    refine Diagram.ext_of rfl rfl rfl ?_ rfl rfl
    change F₁.strands.map _ = F₂.strands.map _
    rw [hS₁, hS₂, List.map_map, List.map_map]
    exact List.map_congr_left fun s _ => congrArg (fun u => (s.1, u, s.2.2)) (hword s).1
  have hpar : F₁.wordParities = F₂.wordParities := by
    unfold wordParities words
    rw [hS₁, hS₂, show F₁.loops = F₂.loops from rfl]
    simp only [List.map_append, List.map_map]
    exact congrArg (· ++ _) (List.map_congr_left fun s _ =>
      congrArg (· % 2) (hword s).2)
  have hF₂ : F₂.IsFrame (Fintype.card
      (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))) := by
    refine ⟨?_, hF.2.1, ?_⟩
    · have h := hF₁.1
      unfold HasSkeleton strandEnds at h ⊢
      rw [hS₁, List.flatMap_map] at h
      rw [hS₂, List.flatMap_map]
      exact h
    · have h := (congrArg Diagram.marks hf).symm
      have key : ∀ G : Diagram Unit, (G.mapWords fun w => w.filter fun x => x ≠ Mark.wen).marks =
          G.marks.filter fun x => x ≠ Mark.wen := fun G => by
        rw [marks_mapWords, marks, List.filter_flatten]
      rw [key, key] at h
      rw [h]
      exact hF₁.2.2
  have hS : ∀ z, flowSigns F₁ F₂ (e z) =
      match d.siteOf z with
      | Sum.inl _ => false
      | Sum.inr ε => p ε := by
    intro z
    have hlen := d.length_slotAt_le (d.siteOf z)
    have hmem := d.mem_slotAt_siteOf z
    have hx₀ : d.siteOf z ≠ Sum.inl Mark.wen := fun h => by
      rw [h] at hmem
      simp [slotAt] at hmem
    have hone : ψ (d.siteOf z) = [e z] := by
      rcases hl : d.slotAt (d.siteOf z) with _ | ⟨a, _ | ⟨b, l⟩⟩
      · rw [hl] at hmem; simp at hmem
      · rw [hl] at hmem
        simp only [List.mem_singleton] at hmem
        subst hmem
        change (d.slotAt _).map e = _
        rw [hl]
        rfl
      · rw [hl] at hlen; simp at hlen
    have huniq : ∀ x, e z ∈ ψ x → x = d.siteOf z := fun x hx => by
      obtain ⟨y, hy, hye⟩ := List.mem_map.1 hx
      rw [← e.injective hye]
      exact ((d.nodup_slotAt x).2 y hy).symm
    have hm : ∀ {G : Diagram Unit} {f : Strand → List Site},
        G.strands = d.strands.map (fun s => (s.1, (f s).flatMap (siteWord ψ), s.2.2)) →
        G.loops = d.loops.map (fun w => (w.map Sum.inl).flatMap (siteWord ψ)) →
        wensBefore (e z).1 G.marks = siteWens (d.siteOf z)
          (d.strands.flatMap f ++ d.loops.flatten.map Sum.inl) := fun {G f} hGs hGl => by
      rw [← wensBefore_flatMap_siteWord hx₀ hone huniq]
      refine congrArg _ ?_
      unfold marks words
      rw [hGs, hGl, List.map_map, List.flatten_append, List.flatMap_append, List.flatMap_assoc]
      congr 1
      induction d.loops with
      | nil => rfl
      | cons w l ih =>
        rw [List.map_cons, List.flatten_cons, ih, List.flatten_cons, List.map_append,
          List.flatMap_append]
    unfold flowSigns
    have hin : ∀ ε, d.siteOf z = Sum.inr ε → ε ∈ endsOf d.strands := by
      intro ε hε
      refine hd.1.symm.subset ?_
      rcases z with ⟨c | v, j⟩ | k
      · cases hε
      · cases hε
        exact mem_skeletonEnds_leg v.2 _
      · cases hε
        exact mem_skeletonEnds_cap k.2
    rw [hm hS₁ rfl, hm hS₂ rfl, siteWens_outer_inner p hx₀]
    rcases hsite : d.siteOf z with m | ε
    · rfl
    · simp [hin ε hsite]
  have ho : ∀ ε, d'.isOut ε = d.isOut ε := fun ε => by
    unfold isOut strandInto
    rw [show d'.strands = d.strands.map fun s => (s.1, (if p s.1 then [Mark.wen] else []) ++
        s.2.1 ++ (if p s.2.2 then [Mark.wen] else []), s.2.2) from rfl,
      List.find?_map, Option.isSome_map]
    rfl
  have hbox : boxProd e.toEmbedding (X.two d) (X.one d) =
      tailSignSeries K (flowSigns F₁ F₂) (boxProd e.toEmbedding
        (fun i => tailSignSeries K (fun j => flowSigns F₁ F₂ (e (Sum.inl (i, j)))) (X.two d i))
        (fun k => tailSignSeries K (fun _ => flowSigns F₁ F₂ (e (Sum.inr k))) (X.one d k))) := by
    rw [tailSignSeries_boxProd]
    simp only [Equiv.coe_toEmbedding, tailSignSeries_tailSignSeries]
  rw [value_eq_boxEval_slotAt K false X (d := d) hd' rfl hv rfl
    (Y₂ := fun i => tailSignSeries K (fun j => flowSigns F₁ F₂ (e (Sum.inl (i, j)))) (X.two d i))
    (Y₁ := fun k => tailSignSeries K (fun _ => flowSigns F₁ F₂ (e (Sum.inr k))) (X.one d k))
    ?_ ?_ ?_]
  · unfold value boxEval
    rw [fillSeries_eq_of_filter_eq K hF₁ hF₂ hf hpar,
      fillSeries_twist K hF₂ hF hV (by exact hV') hC (by exact hC'), ← hbox]
  · intro c h h'
    rw [show (fun j => flowSigns F₁ F₂ (e (Sum.inl (Sum.inl ⟨c, h'⟩, j)))) = fun _ => false from
      funext fun j => hS _, tailSignSeries_false]
    rfl
  · intro v h h'
    have hsv : (fun j => flowSigns F₁ F₂ (e (Sum.inl (Sum.inr ⟨v, h'⟩, j)))) =
        fun _ => decide (v ∈ V) := funext fun j => hS _
    rw [hsv]
    change vertexSeries K (W v) _ (!d'.isOut _) (!d'.isOut _) =
      tailSignSeries K _ (vertexSeries K (W v) _ _ _)
    rw [ho, ho, show d'.vertices[v] = (d.vertices[v] != decide (v ∈ V)) from
      getElem_twistTypes p d.vertices h']
    unfold vertexSeries
    rw [← switchSeries_tailSignSeries]
    refine congrArg (switchSeries K _) ?_
    cases decide (v ∈ V) <;> cases d.vertices[v] <;>
      simp [tailSignSeries_tailSignSeries, tailSignSeries_false]
  · intro k h h'
    change switchSeries K (fun _ => !d'.isOut _) C = tailSignSeries K _ (switchSeries K _ C)
    rw [ho, show (fun _ : Fin 1 => flowSigns F₁ F₂ (e (Sum.inr ⟨k, h'⟩))) =
        fun _ => decide (k ∈ Cs) from funext fun _ => hS _, ← switchSeries_tailSignSeries]
    refine congrArg (switchSeries K _) ?_
    cases decide (k ∈ Cs)
    · rw [tailSignSeries_false]
    · rw [hself]

/-- **The relations of w-tangled foams keep the values** of the standard boxes of a vertex
series and of a cap series that is its own conjugate. -/
theorem value_of_wRel {V : Series K 2} {C : Series K 1} (hV : IsVertexSeries V)
    (hC : IsCapSeries V C) (hself : tailSignSeries K (fun _ => true) C = C)
    {d d' : Diagram Bool} (h : WRel d d') :
    value K false (BoxValues.standard (fun _ => V) C) d' =
      value K false (BoxValues.standard (fun _ => V) C) d := by
  rcases h with h | ⟨hd, hd', h⟩
  · exact IsConjugatePair.value_of_oRel false ⟨hV, hV, hC, hself.symm ▸ hC⟩
      standard_mem_standardFamily h
  have hmodify : ∀ (l : List Bool) (v : ℕ), v < l.length →
      twistTypes (potOf false [v] []) (l.modify v not) = l := fun l v hv => by
    refine List.ext_getElem (by simp [length_twistTypes, List.length_modify]) fun i h1 h2 => ?_
    rw [getElem_twistTypes _ _ (by rwa [List.length_modify]), List.getElem_modify, potOf_leg]
    by_cases hi : v = i
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  rcases h with ⟨c, hc, e | ⟨hbef, e⟩⟩ | e | ⟨k, hk, hn, e⟩ | ⟨v, hv, h0, h1, h2, e⟩
  · subst e
    refine value_mapWords_of_strip_eq (cs := d.chords) _ C hd (filter_swapAdj_wen _)
      (fun u => by rw [wenCount_swapAdj]) rfl ?_
    exact strip_mapWords (filter_swapAdj_wen _) (fun u => by rw [wenCount_swapAdj])
      (fun c' u => by rw [wensBefore_swapAdj (under_ne_wen c) (under_ne_over c c')]) d
  · subst e
    obtain ⟨w, hw, hinf⟩ := hbef
    exact value_mapWords_of_strip_eq (cs := d.chords.modify c not) _ C hd (filter_swapAdj_wen _)
      (fun u => by rw [wenCount_swapAdj]) (List.length_modify _ _ _)
      (strip_swapAdj_over hd (List.mem_range.1 hc) hw hinf)
  · obtain rfl : d' = d.mapWords dropWens := e
    exact value_mapWords_of_strip_eq (cs := d.chords) _ C hd filter_dropWens wenCount_dropWens rfl
      (strip_mapWords filter_dropWens wenCount_dropWens wensBefore_dropWens d)
  · have he : twist (potOf false [] [k]) d' = d := by
      have hp : potOf false [] [k] = fun x => decide (x = End.cap k) := funext fun x => by
        induction x using End.cases' with
        | tangle i => simp [potOf, tangle_ne_cap]
        | leg w l => simp [potOf, leg_ne_cap]
        | cap j => simp [potOf, cap_inj]
      have ht : twistTypes (potOf false [] [k]) d.vertices = d.vertices :=
        List.ext_getElem (length_twistTypes _ _) fun i h1 h2 => by
          rw [getElem_twistTypes _ _ h2, potOf_leg]; simp
      rw [e]
      change (twistEnds _ (dropAt (End.cap k) d)).setVertices (twistTypes _ d.vertices) = d
      rw [ht, hp, twistEnds_dropAt hd.1 hn]
      exact mk_eta d
    conv_rhs => rw [← he]
    exact (value_twist _ hself hd' List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
      (List.nodup_singleton k) fun j hj => by
        rw [List.mem_singleton] at hj
        subst hj
        rw [e]
        exact List.mem_range.1 hk).symm
  · have hskel : ∀ {ε : End} {G : Diagram Bool}, G.HasSkeleton → (dropAt ε G).HasSkeleton := by
      intro ε G hG
      have : (dropAt ε G).strandEnds = G.strandEnds := by
        unfold dropAt strandEnds setStrands
        simp only [strands_mk, List.flatMap_map]
        refine List.flatMap_congr fun s _ => ?_
        split_ifs <;> rfl
      unfold HasSkeleton at hG ⊢
      rw [this]
      exact hG
    have h01 : End.leg v 1 ≠ End.leg v 0 := by simp [leg_inj]
    have h02 : End.leg v 2 ≠ End.leg v 0 := by simp [leg_inj]
    have h12 : End.leg v 2 ≠ End.leg v 1 := by simp [leg_inj]
    have he : twist (potOf false [v] []) d' = d := by
      have hends : twistEnds (potOf false [v] [])
          (dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))) = d := by
        conv_rhs => rw [← twistEnds_dropAt hd.1 h0, ← twistEnds_dropAt (hskel hd.1) h1,
          ← twistEnds_dropAt (hskel (hskel hd.1)) h2]
        rw [twistEnds_twistEnds fun x => by
            by_cases hx : x = End.leg v 0 <;> simp [hx, Ne.symm h01],
          twistEnds_twistEnds fun x => by
            by_cases hx : x = End.leg v 2
            · subst hx; simp [h02, h12]
            · simp [hx]]
        refine congrArg (fun q => twistEnds q _) (funext fun x => ?_)
        induction x using End.cases' with
        | tangle i => simp [potOf, tangle_ne_leg]
        | leg w l =>
          simp only [potOf, List.mem_singleton, leg_inj]
          by_cases hw : w = v
          · subst hw; fin_cases l <;> simp
          · simp [hw]
        | cap j => simp [potOf, Ne.symm (leg_ne_cap _ _ _)]
      rw [e]
      change (twistEnds _ (dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) d)))).setVertices (twistTypes _ (d.vertices.modify v not)) = d
      rw [hmodify _ _ (List.mem_range.1 hv), hends]
      exact mk_eta d
    conv_rhs => rw [← he]
    exact (value_twist _ hself hd' (List.nodup_singleton v) (fun w hw => by
        rw [List.mem_singleton] at hw
        subst hw
        rw [e]
        change w < (d.vertices.modify w not).length
        rw [List.length_modify]
        exact List.mem_range.1 hv) List.nodup_nil fun _ h => absurd h List.not_mem_nil).symm

end ArrowSpace

end WFoamB
