import Canon.Lemmas.WFoam.Numbering.SplitCong
import Canon.Lemmas.WFoam.Eval.MoveR4Frames
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscDrop

/-!
# The relations of w-tangled foams when a cap is split

A move away from the cap is the same move after the cap is split. A crossing under the edge next
to the cap passes the new vertex by R4 and leaves over the two caps by two moves CP
(`WFoamB.cong_removeChords_split`). A wen next to the cap is, by CW at the two caps and TV, the
change of the type of the new vertex (`WFoamB.cong_dropAt_split`). So the relations of
orientable w-tangled foams, those of w-tangled foams, and either of them with the forgetting of
the crossings stay congruent when a cap is split; this is assembled in
`Canon.Lemmas.WFoam.Numbering.SplitStep`.
-/

namespace WFoamB

open Diagram

variable {M : Diagram Bool → Diagram Bool → Prop} {κ : Type}
  {u : κ → Diagram Bool → Diagram Bool}

/-- A crossing next to the stem of a vertex whose other two edges run bare to two caps, under
the edge of the stem, can be removed. -/
theorem cong_removeChords_split (hM : ∀ a b, ORel a b → M a b) {X : Diagram Bool} (hX : X.Valid)
    {N c C c₀ : ℕ} (hN : N < X.vertices.length) (hc : c < X.caps) (hC : C < X.caps)
    (h1 : (End.leg N 1, [], End.cap c) ∈ X.strands)
    (h2 : (End.leg N 2, [], End.cap C) ∈ X.strands) (hc₀ : c₀ < X.chords.length)
    (hn : NextTo (Mark.under c₀) (End.leg N 0) X) :
    Cong M u X (X.removeChords [c₀]) := by
  obtain ⟨n, hnn⟩ : ∃ n, n = X.chords.length := ⟨_, rfl⟩
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = moveR4 true N c₀ X := ⟨_, rfl⟩
  have v₁ : X₁.Valid := hX₁ ▸ valid_moveR4 hX hN hc₀
  obtain ⟨φ, hφ⟩ : ∃ φ : Mark → List Mark, φ = fun z => if z = Mark.under c₀ then []
      else if z = Mark.over c₀ then [Mark.over c₀, Mark.over n] else [z] := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Strand → Strand, ψ = fun s =>
      if s.1 = End.leg N 1 then (s.1, Mark.under c₀ :: s.2.1, s.2.2)
      else if s.2.2 = End.leg N 1 then (s.1, s.2.1 ++ [Mark.under c₀], s.2.2) else s := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Strand → Strand, χ = fun s =>
      if s.1 = End.leg N 2 then (s.1, Mark.under n :: s.2.1, s.2.2)
      else if s.2.2 = End.leg N 2 then (s.1, s.2.1 ++ [Mark.under n], s.2.2) else s := ⟨_, rfl⟩
  have hS : X₁.strands = X.strands.map fun s => χ (ψ (s.1, s.2.1.flatMap φ, s.2.2)) := by
    have : X₁.strands = ((X.strands.map fun s => (s.1, s.2.1.flatMap φ, s.2.2)).map ψ).map χ := by
      rw [hX₁, hφ, hψ, hχ, hnn]
      rfl
    rw [this, List.map_map, List.map_map]
    rfl
  have hL : X₁.loops = X.loops.map fun w => w.flatMap φ := by
    rw [hX₁, hφ, hnn]
    rfl
  obtain ⟨x, y, hCh⟩ : ∃ x y, X₁.chords = X.chords.set c₀ x ++ [y] := by
    rw [hX₁]
    exact ⟨_, _, rfl⟩
  have hCl : X₁.chords.length = n + 1 := by
    rw [hCh, List.length_append, List.length_set, List.length_singleton, hnn]
  have hne : (2 : Leg) ≠ 1 := by decide
  have m1 : ((End.leg N 1, [Mark.under c₀], End.cap c) : Strand) ∈ X₁.strands := by
    rw [hS]
    refine List.mem_map.2 ⟨_, h1, ?_⟩
    rw [hψ, hχ]
    simp [leg_inj, (leg_ne_cap _ _ _).symm]
  have m2 : ((End.leg N 2, [Mark.under n], End.cap C) : Strand) ∈ X₁.strands := by
    rw [hS]
    refine List.mem_map.2 ⟨_, h2, ?_⟩
    rw [hψ, hχ]
    simp [leg_inj, (leg_ne_cap _ _ _).symm, hne]
  have r₁ : ORel X X₁ := ⟨hX, v₁, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨true, N, List.mem_range.2 hN, c₀, List.mem_range.2 hc₀, hn, hX₁⟩)))))⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂, X₂ = X₁.removeChords [n] := ⟨_, rfl⟩
  obtain ⟨S, hS2⟩ : ∃ S, S = (Finset.range X₁.chords.length).filter fun k => k ∉ [n] := ⟨_, rfl⟩
  have e₂ : X₂ = X₁.kept S := hX₂.trans ((removeChords_eq_kept v₁ _).trans (by rw [hS2]))
  have hmem : ∀ k, k ∈ S ↔ k < n := fun k => by
    rw [hS2, Finset.mem_filter, Finset.mem_range, hCl, List.mem_singleton]
    omega
  have hrank : ∀ k ≤ n, rank S k = k := fun k hk =>
    rank_eq_self fun j hj => (hmem j).2 (by omega)
  have v₂ : X₂.Valid := e₂ ▸ v₁.kept S
  have capsX₁ : X₁.caps = X.caps := by rw [hX₁]; rfl
  have r₂ : ORel X₁ X₂ := ⟨v₁, v₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨n, List.mem_range.2 (by omega), C, List.mem_range.2 (capsX₁ ▸ hC),
      ⟨_, m2, Or.inr ⟨rfl, rfl⟩⟩, hX₂⟩))))))⟩
  have m3 : ((End.leg N 1, [Mark.under c₀], End.cap c) : Strand) ∈ X₂.strands := by
    rw [e₂, strands_kept]
    refine List.mem_map.2 ⟨_, m1, ?_⟩
    have : Mark.within S (Mark.under c₀) = true := decide_eq_true ((hmem _).2 (by omega))
    rw [Mark.keep_cons_of_within this, Mark.keep_nil]
    exact congrArg (fun k => ((End.leg N 1, [Mark.under k], End.cap c) : Strand))
      (hrank c₀ (by omega))
  have hl₂ : X₂.chords.length = n := by
    rw [e₂, chords_kept, length_keptAttrs, hCl,
      show rank S (n + 1) = rank S n + if n ∈ S then 1 else 0 from rank_succ S n,
      if_neg (fun h => Nat.lt_irrefl n ((hmem n).1 h)), hrank n le_rfl, Nat.add_zero]
  obtain ⟨X₃, hX₃⟩ : ∃ X₃, X₃ = X₂.removeChords [c₀] := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (Finset.range n).filter fun k => k ∉ [c₀] := ⟨_, rfl⟩
  have e₃ : X₃ = X₁.kept T := by
    rw [hX₃, removeChords_eq_kept v₂, hl₂, ← hT, e₂, kept_kept]
    refine kept_congr v₁ fun k hk => ?_
    rw [keptOf, Finset.mem_filter, hmem]
    constructor
    · rintro ⟨h, h'⟩
      rwa [hrank k h.le] at h'
    · intro h
      have : k < n := by
        rw [hT, Finset.mem_filter, Finset.mem_range] at h
        exact h.1
      exact ⟨this, by rwa [hrank k this.le]⟩
  have r₃ : ORel X₂ X₃ := ⟨v₂, e₃ ▸ v₁.kept T, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr ⟨c₀, List.mem_range.2 (by omega), c,
      List.mem_range.2 (by rw [e₂, caps_kept, capsX₁]; exact hc),
      ⟨_, m3, Or.inr ⟨rfl, rfl⟩⟩, hX₃⟩))))))⟩
  have hcT : c₀ ∉ T := by rw [hT, Finset.mem_filter]; simp
  have hnT : n ∉ T := by rw [hT, Finset.mem_filter]; simp
  have eT : X₁.kept T = X.removeChords [c₀] := by
    rw [removeChords_eq_kept hX, ← hnn, ← hT]
    have hw0 : Mark.keep T [Mark.under c₀] = [] := by
      unfold Mark.keep
      simp [hcT]
    have hwn : Mark.keep T [Mark.under n] = [] := by
      unfold Mark.keep
      simp [hnT]
    have hφk : ∀ w, Mark.keep T (w.flatMap φ) = Mark.keep T w := by
      intro w
      induction w with
      | nil => rfl
      | cons z w ih =>
        rw [List.flatMap_cons, Mark.keep_append, ih, ← List.singleton_append (l := w),
          Mark.keep_append]
        refine congrArg (· ++ _) ?_
        rw [hφ]
        dsimp only
        by_cases hu : z = Mark.under c₀
        · rw [if_pos hu, hu, hw0, Mark.keep_nil]
        · rw [if_neg hu]
          by_cases ho : z = Mark.over c₀
          · rw [if_pos ho, ho]
            unfold Mark.keep
            simp [hcT, hnT]
          · rw [if_neg ho]
    have hψk : ∀ s : Strand, Mark.keep T (ψ s).2.1 = Mark.keep T s.2.1 ∧ (ψ s).1 = s.1 ∧
        (ψ s).2.2 = s.2.2 := fun s => by
      rw [hψ]
      dsimp only
      split_ifs
      · exact ⟨by rw [← List.singleton_append, Mark.keep_append, hw0, List.nil_append], rfl, rfl⟩
      · exact ⟨by rw [Mark.keep_append, hw0, List.append_nil], rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    have hχk : ∀ s : Strand, Mark.keep T (χ s).2.1 = Mark.keep T s.2.1 ∧ (χ s).1 = s.1 ∧
        (χ s).2.2 = s.2.2 := fun s => by
      rw [hχ]
      dsimp only
      split_ifs
      · exact ⟨by rw [← List.singleton_append, Mark.keep_append, hwn, List.nil_append], rfl, rfl⟩
      · exact ⟨by rw [Mark.keep_append, hwn, List.append_nil], rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    have hset : ∀ l : List Bool, keptAttrs T (l.set c₀ x) = keptAttrs T l := by
      intro l
      induction l using List.reverseRecOn with
      | nil => rfl
      | append_singleton l a ih =>
        by_cases hlt : c₀ < l.length
        · rw [List.set_append_left _ _ hlt, keptAttrs_concat, keptAttrs_concat, ih,
            List.length_set]
        · rw [List.set_append_right _ _ (Nat.le_of_not_lt hlt)]
          rcases Nat.eq_zero_or_pos (c₀ - l.length) with h0 | h0
          · rw [h0, List.set_cons_zero, keptAttrs_concat, keptAttrs_concat,
              if_neg (show l.length ∉ T by
                rw [show l.length = c₀ by omega]; exact hcT), if_neg (show l.length ∉ T by
                rw [show l.length = c₀ by omega]; exact hcT)]
          · rw [List.set_eq_of_length_le (by simp; omega)]
    refine eq_of_parts ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ends_kept, ends_kept, hX₁]; rfl
    · rw [vertices_kept, vertices_kept, hX₁]; rfl
    · rw [caps_kept, caps_kept, capsX₁]
    · rw [strands_kept, strands_kept, hS, List.map_map]
      refine List.map_congr_left fun s _ => ?_
      obtain ⟨a1, a2, a3⟩ := hψk (s.1, s.2.1.flatMap φ, s.2.2)
      obtain ⟨b1, b2, b3⟩ := hχk (ψ (s.1, s.2.1.flatMap φ, s.2.2))
      dsimp only [Function.comp_def]
      rw [b1, b2, b3, a1, a2, a3, hφk]
    · rw [loops_kept, loops_kept, hL, List.map_map]
      exact List.map_congr_left fun w _ => hφk w
    · rw [chords_kept, chords_kept, hCh, keptAttrs_concat, List.length_set, ← hnn, if_neg hnT,
        List.append_nil, hset]
  rw [← eT, ← e₃]
  exact (Cong.of M u (hM _ _ r₁)).trans M u ((Cong.of M u (hM _ _ r₂)).trans M u
    (Cong.of M u (hM _ _ r₃)))

/-- A wen at a cap, when the cap is split, changes the type of the new vertex. -/
theorem cong_dropAt_split (hM : ∀ a b, WRel a b → M a b) {a : Diagram Bool} {c : ℕ} (ha : a.Valid)
    (ha' : (dropAt (End.cap c) a).Valid) (hc : c < a.caps)
    (hn : NextTo Mark.wen (End.cap c) a) (t : Bool) :
    Cong M u (a.capSplit t c) ((dropAt (End.cap c) a).capSplit (!t) c) := by
  obtain ⟨N, hN⟩ : ∃ N, N = a.vertices.length := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = capStemSwap N c := ⟨_, rfl⟩
  have hρi : Function.Injective ρ := ρ.injective
  have hw : ∀ f, [Mark.wen].map (Mark.map f) = [Mark.wen] := fun _ => rfl
  have hu : ∀ f : ℕ → ℕ, ([] : List Mark).map (Mark.map f) = [] := fun _ => rfl
  obtain ⟨X₃, hX₃⟩ : ∃ X₃, X₃ = capSplitWith [Mark.wen] t c a := ⟨_, rfl⟩
  have s₃ : X₃.strands = (a.strands.map fun s => (ρ s.1, s.2.1, ρ s.2.2)) ++
      [(End.leg N 1, [Mark.wen], End.cap c), (End.leg N 2, [Mark.wen], End.cap a.caps)] := by
    rw [hX₃, strands_capSplitWith hw t hc, hρ, hN]
  have sB : ∀ (t : Bool) (d : Diagram Bool), d.vertices.length = N → c < d.caps →
      (d.capSplit t c).strands = (d.strands.map fun s => (ρ s.1, s.2.1, ρ s.2.2)) ++
        [(End.leg N 1, [], End.cap c), (End.leg N 2, [], End.cap d.caps)] := fun t d hd hc => by
    rw [hρ, ← hd]
    exact strands_capSplitWith hu t hc
  have v₃ : X₃.Valid := by
    rw [hX₃]
    refine (ha.juxt (show (splitPiece [Mark.wen] t : Diagram Bool).Valid by
      cases t <;> decide)).mapEnds_swap ?_ ?_
    · exact cap_mem_skeletonEnds.2 (Nat.lt_add_right _ hc)
    · refine leg_mem_skeletonEnds ?_ 0
      change a.vertices.length < (a.vertices ++ [t]).length
      rw [List.length_append]
      exact Nat.lt_add_of_pos_right Nat.one_pos
  have mρ : ∀ s ∈ a.strands, ∀ ε : End, ε = End.leg N 1 ∨ ε = End.leg N 2 ∨ ε = End.cap c ∨
      ε = End.cap a.caps → ρ s.1 ≠ ε ∧ ρ s.2.2 ≠ ε := by
    intro s hs ε hε
    have key : ∀ e ∈ a.skeletonEnds, ρ e ≠ ε := by
      intro e he
      rw [hρ]
      by_cases h : e = End.cap c
      · subst h
        rw [capStemSwap_left]
        rcases hε with rfl | rfl | rfl | rfl
        · simp [leg_inj]
        · simp [leg_inj]
        · exact leg_ne_cap _ _ _
        · exact leg_ne_cap _ _ _
      · rw [hN, capStemSwap_of_mem he h]
        rintro rfl
        rcases hε with rfl | rfl | rfl | rfl
        · exact absurd (lt_of_leg_mem_skeletonEnds he) (by omega)
        · exact absurd (lt_of_leg_mem_skeletonEnds he) (by omega)
        · exact h rfl
        · exact absurd (cap_mem_skeletonEnds.1 he) (Nat.lt_irrefl _)
    exact ⟨key _ (ha.ends_mem hs).1, key _ (ha.ends_mem hs).2⟩
  have mρ0 : ∀ s ∈ a.strands, (ρ s.1 = End.leg N 0 ↔ s.1 = End.cap c) ∧
      (ρ s.2.2 = End.leg N 0 ↔ s.2.2 = End.cap c) := fun s _ => by
    have hr : ρ (End.cap c) = End.leg N 0 := hρ ▸ capStemSwap_left N c
    constructor <;> rw [← hr, hρi.eq_iff]
  have hdrop : ∀ ε : End, ε = End.leg N 1 ∨ ε = End.leg N 2 ∨ ε = End.cap c ∨ ε = End.cap a.caps →
      ∀ l : List Strand, (∀ s ∈ l, s ∈ a.strands) →
      (l.map fun s => (ρ s.1, s.2.1, ρ s.2.2)).map (fun s =>
        if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s) =
        l.map fun s => (ρ s.1, s.2.1, ρ s.2.2) := by
    intro ε hε l hl
    rw [List.map_map]
    refine List.map_congr_left fun s hs => ?_
    obtain ⟨h1, h2⟩ := mρ s (hl s hs) ε hε
    simp [h1, h2]
  obtain ⟨b, hb⟩ : ∃ b, b = dropAt (End.cap c) a := ⟨_, rfl⟩
  have bs : b.strands = a.strands.map fun s =>
      if s.1 = End.cap c then (s.1, s.2.1.tail, s.2.2)
      else if s.2.2 = End.cap c then (s.1, s.2.1.dropLast, s.2.2) else s := by rw [hb]; rfl
  have hstem : (a.strands.map fun s => (ρ s.1, s.2.1, ρ s.2.2)).map (fun s =>
      if s.1 = End.leg N 0 then (s.1, s.2.1.tail, s.2.2)
      else if s.2.2 = End.leg N 0 then (s.1, s.2.1.dropLast, s.2.2) else s) =
      b.strands.map fun s => (ρ s.1, s.2.1, ρ s.2.2) := by
    rw [bs, List.map_map, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    obtain ⟨i1, i2⟩ := mρ0 s hs
    dsimp only [Function.comp_def]
    simp only [i1, i2]
    split_ifs <;> rfl
  have hleg : ∀ (l : Leg), l ≠ 0 → (End.leg N l : End) ≠ End.leg N 0 := fun l hl h =>
    hl (leg_inj.1 h).2
  have d0 : (dropAt (End.leg N 0) X₃).strands = (b.strands.map fun s => (ρ s.1, s.2.1, ρ s.2.2)) ++
      [(End.leg N 1, [Mark.wen], End.cap c), (End.leg N 2, [Mark.wen], End.cap a.caps)] := by
    change X₃.strands.map _ = _
    rw [s₃, List.map_append, hstem]
    simp [leg_inj, (leg_ne_cap _ _ _).symm]
  have hbv : ∀ s ∈ b.strands, ∃ s' ∈ a.strands, s'.1 = s.1 ∧ s'.2.2 = s.2.2 := fun s hs => by
    rw [bs] at hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    exact ⟨r, hr, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
  have hdropb : ∀ ε : End, ε = End.leg N 1 ∨ ε = End.leg N 2 ∨ ε = End.cap c ∨ ε = End.cap a.caps →
      (b.strands.map fun s => (ρ s.1, s.2.1, ρ s.2.2)).map (fun s =>
        if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s) =
        b.strands.map fun s => (ρ s.1, s.2.1, ρ s.2.2) := by
    intro ε hε
    rw [List.map_map]
    refine List.map_congr_left fun s hs => ?_
    obtain ⟨r, hr, r1, r2⟩ := hbv s hs
    obtain ⟨h1, h2⟩ := mρ r hr ε hε
    rw [r1] at h1
    rw [r2] at h2
    simp [h1, h2]
  have d1 : (dropAt (End.leg N 1) (dropAt (End.leg N 0) X₃)).strands =
      (b.strands.map fun s => (ρ s.1, s.2.1, ρ s.2.2)) ++
      [(End.leg N 1, [], End.cap c), (End.leg N 2, [Mark.wen], End.cap a.caps)] := by
    change (dropAt (End.leg N 0) X₃).strands.map _ = _
    rw [d0, List.map_append, hdropb _ (Or.inl rfl)]
    simp [leg_inj, (leg_ne_cap _ _ _).symm]
  have d2 : (dropAt (End.leg N 2) (dropAt (End.leg N 1) (dropAt (End.leg N 0) X₃))).strands =
      (b.strands.map fun s => (ρ s.1, s.2.1, ρ s.2.2)) ++
      [(End.leg N 1, [], End.cap c), (End.leg N 2, [], End.cap a.caps)] := by
    change (dropAt (End.leg N 1) (dropAt (End.leg N 0) X₃)).strands.map _ = _
    rw [d1, List.map_append, hdropb _ (Or.inr (Or.inl rfl))]
    simp [leg_inj, (leg_ne_cap _ _ _).symm]
  obtain ⟨w, hw', hwn⟩ : ∃ s ∈ a.strands, (s.1 = End.cap c ∧ s.2.1.head? = some Mark.wen) ∨
      (s.2.2 = End.cap c ∧ s.2.1.getLast? = some Mark.wen) := hn
  have n0 : NextTo Mark.wen (End.leg N 0) X₃ := by
    refine ⟨(ρ w.1, w.2.1, ρ w.2.2), s₃ ▸ List.mem_append_left _
      (List.mem_map.2 ⟨w, hw', rfl⟩), ?_⟩
    obtain ⟨i1, i2⟩ := mρ0 w hw'
    rcases hwn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨i1.2 h1, h2⟩
    · exact Or.inr ⟨i2.2 h1, h2⟩
  have n1 : NextTo Mark.wen (End.leg N 1) (dropAt (End.leg N 0) X₃) :=
    ⟨_, d0 ▸ List.mem_append_right _ (List.mem_cons_self ..), Or.inl ⟨rfl, rfl⟩⟩
  have n2 : NextTo Mark.wen (End.leg N 2) (dropAt (End.leg N 1) (dropAt (End.leg N 0) X₃)) :=
    ⟨_, d1 ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      Or.inl ⟨rfl, rfl⟩⟩
  have hbN : b.vertices.length = N := by rw [hb, hN]; rfl
  have hbC : b.caps = a.caps := by rw [hb]; rfl
  have vb : (b.capSplit (!t) c).Valid := (hb ▸ ha').capSplit _ (hbC ▸ hc)
  have eTV : b.capSplit (!t) c = (dropAt (End.leg N 2) (dropAt (End.leg N 1)
      (dropAt (End.leg N 0) X₃))).setVertices (X₃.vertices.modify N not) := by
    refine eq_of_parts ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hb, hX₃]; rfl
    · change b.vertices ++ [!t] = X₃.vertices.modify N not
      rw [hX₃, hb]
      change a.vertices ++ [!t] = (a.vertices ++ [t]).modify N not
      rw [hN]
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_modify]
      rcases Nat.lt_trichotomy i a.vertices.length with h | h | h
      · simp [List.getElem?_append_left h, Ne.symm (Nat.ne_of_lt h)]
      · subst h; simp
      · simp [List.getElem?_eq_none (show (a.vertices ++ [t]).length ≤ i by simp; omega),
          List.getElem?_eq_none (show (a.vertices ++ [!t]).length ≤ i by simp; omega)]
    · rw [hb, hX₃]; rfl
    · rw [sB _ b hbN (hbC ▸ hc), hbC]
      exact d2.symm
    · rw [hb, hX₃]; rfl
    · rw [hb, hX₃]; rfl
  have vN : N < X₃.vertices.length := by
    rw [hX₃, hN]
    change _ < (a.vertices ++ [t]).length
    simp
  have rTV : WRel X₃ (b.capSplit (!t) c) := Or.inr ⟨v₃, vb, Or.inr (Or.inr (Or.inr
    ⟨N, List.mem_range.2 vN, n0, n1, n2, eTV⟩))⟩
  have c1 : (dropAt (End.cap c) X₃).strands = (a.strands.map fun s => (ρ s.1, s.2.1, ρ s.2.2)) ++
      [(End.leg N 1, [], End.cap c), (End.leg N 2, [Mark.wen], End.cap a.caps)] := by
    change X₃.strands.map _ = _
    rw [s₃, List.map_append, hdrop _ (Or.inr (Or.inr (Or.inl rfl))) _ fun _ h => h]
    have : c ≠ a.caps := Nat.ne_of_lt hc
    simp [leg_ne_cap]
    intro h
    exact absurd (Sum.inr.inj (Sum.inr.inj h)).symm this
  have c2 : dropAt (End.cap a.caps) (dropAt (End.cap c) X₃) = a.capSplit t c := by
    refine eq_of_parts ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hX₃]; rfl
    · rw [hX₃]; rfl
    · rw [hX₃]; rfl
    · change (dropAt (End.cap c) X₃).strands.map _ = _
      rw [c1, sB _ a hN.symm hc, List.map_append,
        hdrop _ (Or.inr (Or.inr (Or.inr rfl))) _ fun _ h => h]
      simp [leg_ne_cap]
    · rw [hX₃]; rfl
    · rw [hX₃]; rfl
  have hcaps : X₃.caps = a.caps + 1 := by rw [hX₃]; rfl
  have v4 : (dropAt (End.cap c) X₃).Valid := v₃.dropAt_wen ⟨_, s₃ ▸ List.mem_append_right _
    (List.mem_cons_self ..), Or.inr ⟨rfl, rfl⟩⟩
  have r4 : WRel X₃ (dropAt (End.cap c) X₃) := Or.inr ⟨v₃, v4, Or.inr (Or.inr (Or.inl
    ⟨c, List.mem_range.2 (by omega), ⟨_, s₃ ▸ List.mem_append_right _ (List.mem_cons_self ..),
      Or.inr ⟨rfl, rfl⟩⟩, rfl⟩))⟩
  have r5 : WRel (dropAt (End.cap c) X₃) (a.capSplit t c) := Or.inr ⟨v4, ha.capSplit t hc,
    Or.inr (Or.inr (Or.inl ⟨a.caps, List.mem_range.2 (by change a.caps < X₃.caps; omega),
      ⟨_, c1 ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        Or.inr ⟨rfl, rfl⟩⟩, c2.symm⟩))⟩
  rw [← hb]
  exact ((Cong.of M u (hM _ _ r5)).symm M u).trans M u
    (((Cong.of M u (hM _ _ r4)).symm M u).trans M u (Cong.of M u (hM _ _ rTV)))

end WFoamB
