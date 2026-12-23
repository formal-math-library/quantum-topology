/-
The rim of a band after one of the arcs is slid onto a chord.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimOfTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlidTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeAppend

/-!
# The rim after a slide

The segments of a band follow each other as the darts of a tree in which an arc `AQ` goes on from
the end of an arc `AP`.  A simple chord from the start of `AP` to the end of `AQ`, on the side of
the two, gives the spine without `AQ` a band along the tree with the chord beside `AP`.

## Main results

* `chord_turns`: the darts and the turns along a chord.
* `IsBandIn.exists_slid_rim`: **the rim.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

section Chord

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ Γ₁ : Set E}

/-- The darts of a simple chord off a spine: they differ, out and back, follow each other at its
inner points and only its two ends are at the spine. -/
theorem chord_turns {ch : List D} (hL : ch ≠ [])
    (hΓ : ∀ x, M.edge x ∈ Γ ↔ M.edge x ∈ Γ₁ ∨ x ∈ ch ∨ M.flip x ∈ ch)
    (hch : ch.IsChain fun x y => M.vert (M.flip x) = M.vert y)
    (hv : (ch.map M.vert ++ [M.vert (M.flip (ch.getLast hL))]).Nodup)
    (hoff : ∀ x ∈ ch.tail, ¬OnSpine M Γ₁ (M.vert x)) :
    (ch ++ (ch.map M.flip).reverse).Nodup ∧
      M.vert (ch.head hL) ≠ M.vert (M.flip (ch.getLast hL)) ∧
      ch.IsChain (fun x y => IsNextIn M Γ y (M.flip x) ∧ IsNextIn M Γ (M.flip x) y) ∧
      ∀ e, M.edge e ∈ Γ → M.edge e ∉ Γ₁ → OnSpine M Γ₁ (M.vert e) →
        e = ch.head hL ∨ e = M.flip (ch.getLast hL) := by
  set W := ch.map M.vert ++ [M.vert (M.flip (ch.getLast hL))] with hW
  have hlen : W.length = ch.length + 1 := by simp [hW]
  have hpos : 0 < ch.length := List.length_pos_iff.2 hL
  have hd : ∀ i (hi : i < ch.length), W[i]'(by omega) = M.vert ch[i] := fun i hi => by
    simp [hW, hi]
  have hf : ∀ i (hi : i < ch.length), W[i + 1]'(by omega) = M.vert (M.flip ch[i]) := fun i hi => by
    by_cases h : i + 1 < ch.length
    · rw [hd _ h]
      exact (List.isChain_iff_getElem.1 hch i h).symm
    · obtain rfl : i = ch.length - 1 := by omega
      simp [hW, List.getElem_append, h, List.getLast_eq_getElem]
  have hW' : ∀ {i k} (hi : i < W.length) (hk : k < W.length), W[i] = W[k] → i = k :=
    fun hi hk e => (hv.getElem_inj_iff).1 e
  have hflip : ∀ i (hi : i < ch.length) k (hk : k < ch.length), M.flip ch[i] ≠ ch[k] := by
    intro i hi k hk e
    have e₁ : i + 1 = k := hW' (by omega) (by omega) (by rw [hf i hi, hd k hk, e])
    have e₂ : k + 1 = i := hW' (by omega) (by omega) (by rw [hf k hk, hd i hi, ← e, M.flip_flip])
    omega
  have hcases : ∀ e, M.edge e ∈ Γ → M.edge e ∉ Γ₁ →
      ∃ k, ∃ hk : k < ch.length, e = ch[k] ∨ e = M.flip ch[k] := fun e he he₁ => by
    rcases ((hΓ e).1 he).resolve_left he₁ with h | h <;>
      obtain ⟨k, hk, e'⟩ := List.mem_iff_getElem.1 h
    exacts [⟨k, hk, Or.inl e'.symm⟩, ⟨k, hk, Or.inr (by rw [e', M.flip_flip])⟩]
  have htail : ∀ i (hi : i + 1 < ch.length), ch[i + 1] ∈ ch.tail := fun i hi =>
    List.mem_iff_getElem.2 ⟨i, by rw [List.length_tail]; omega, by rw [List.getElem_tail]⟩
  refine ⟨List.nodup_append.2 ⟨(List.nodup_append.1 hv).1.of_map, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact List.nodup_reverse.2 ((List.nodup_append.1 hv).1.of_map.map M.flip.injective)
  · intro x hx y hy e
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    exact hflip i hi k hk e.symm
  · intro e
    rw [List.head_eq_getElem, List.getLast_eq_getElem, ← hd, ← hf] at e
    have := hW' _ _ e
    omega
  · refine List.isChain_iff_getElem.2 fun i hi => ?_
    have he : M.vert (M.flip ch[i]) = M.vert ch[i + 1] := List.isChain_iff_getElem.1 hch i hi
    have honly : ∀ z, M.vert z = M.vert ch[i + 1] → M.edge z ∈ Γ →
        z = ch[i + 1] ∨ z = M.flip ch[i] := fun z hz hzΓ => by
      obtain ⟨k, hk, rfl | rfl⟩ := hcases z hzΓ fun h => hoff _ (htail i hi) ⟨z, hz, h⟩
      · obtain rfl : k = i + 1 := hW' (by omega) (by omega) (by rw [hd k hk, hd _ hi, hz])
        exact Or.inl rfl
      · have : k + 1 = i + 1 := hW' (by omega) (by omega) (by rw [hf k hk, hd _ hi, hz])
        obtain rfl : k = i := by omega
        exact Or.inr rfl
    have hne := (hflip i (by omega) (i + 1) hi).symm
    exact ⟨IsNextIn.of_pair he hne honly,
      IsNextIn.of_pair he.symm hne.symm fun z hz hzΓ => (honly z (hz.trans he) hzΓ).symm⟩
  · intro e he he₁ hon
    obtain ⟨k, hk, rfl | rfl⟩ := hcases e he he₁
    · rcases k with _ | k
      · exact Or.inl (List.head_eq_getElem hL).symm
      · exact absurd hon (hoff _ (htail k hk))
    · by_cases h : k + 1 < ch.length
      · rw [← hf k hk, hd _ h] at hon
        exact absurd hon (hoff _ (htail k h))
      · obtain rfl : k = ch.length - 1 := by omega
        exact Or.inr (by rw [List.getLast_eq_getElem])

end Chord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm₁ κ₁ Rm₂ κ₂ : Type t}
  {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {Γ Γ₁ Γ₂ : Set E} {j₁ : Rm₁ → D} {disc₁ : κ₁ → F} {j₂ : Rm₂ → D} {disc₂ : κ₂ → F}

/-- **The rim after the slide.** -/
theorem IsBandIn.exists_slid_rim (h₁ : IsBandIn S₁ M o base Y Γ₁ j₁ disc₁)
    (h₂ : IsBandIn S₂ M o base Y Γ₂ j₂ disc₂) {q a r₀ c : TreeShape}
    {Wq Wa Wr Wc aq aa ar ac cq ca cr cc : List (List D)} {AP AQ ch : List D} {cs : List κ₁}
    (hcs : ∀ i, i ∈ cs)
    (hdiscs : cq ++ ca ++ cr ++ cc = cs.map fun i => ((S₁.side i).map j₁).reverse)
    (hwq : q.IsSegmentWord (fun A => (A.map M.flip).reverse) Wq aq cq)
    (hwa : a.IsSegmentWord (fun A => (A.map M.flip).reverse) Wa aa ca)
    (hwr : r₀.IsSegmentWord (fun A => (A.map M.flip).reverse) Wr ar cr)
    (hwc : c.IsSegmentWord (fun A => (A.map M.flip).reverse) Wc ac cc)
    (hne : ∀ A ∈ Wq ++ Wa ++ Wr ++ Wc, A ≠ [])
    (hq₀ : Wq ≠ []) (ha₀ : Wa ≠ []) (hr₀ : Wr ≠ [])
    (hP : AP ≠ []) (hQ : AQ ≠ []) (hL : ch ≠ []) {d₀ : D} (hd₀ : Wq.flatten.head? = some d₀)
    (hnd : (Wq ++ AP :: ((AQ :: (Wa ++ (AQ.map M.flip).reverse :: Wr)) ++
      (AP.map M.flip).reverse :: Wc)).flatten.Nodup)
    (hrange : ∀ x, (Y (M.face x) = none ∧ M.edge x ∈ Γ₁) ↔ x ∈ (Wq ++ AP ::
      ((AQ :: (Wa ++ (AQ.map M.flip).reverse :: Wr)) ++ (AP.map M.flip).reverse :: Wc)).flatten)
    (hchain : ((Wq ++ AP :: ((AQ :: (Wa ++ (AQ.map M.flip).reverse :: Wr)) ++
      (AP.map M.flip).reverse :: Wc)).flatten ++ [d₀]).IsChain
        fun x y => IsNextIn M Γ₁ y (M.flip x))
    (hsub₁ : Γ₁ ⊆ Γ) (hsub₂ : Γ₂ ⊆ Γ)
    (hΓ : ∀ x, M.edge x ∈ Γ ↔ M.edge x ∈ Γ₁ ∨ x ∈ ch ∨ M.flip x ∈ ch)
    (hΓ₂ : ∀ x, M.edge x ∈ Γ₂ ↔ M.edge x ∈ Γ ∧ x ∉ AQ ∧ M.flip x ∉ AQ)
    (hch : ch.IsChain fun x y => M.vert (M.flip x) = M.vert y)
    (hv : (ch.map M.vert ++ [M.vert (M.flip (ch.getLast hL))]).Nodup)
    (hoff : ∀ x ∈ ch.tail, ¬OnSpine M Γ₁ (M.vert x)) (hch₁ : ∀ x ∈ ch, M.edge x ∉ Γ₁)
    (hY : ∀ x ∈ ch, Y (M.face x) = none ∧ Y (M.face (M.flip x)) = none)
    (hjP : IsNextIn M Γ (AP.head hP) (ch.head hL))
    (hjL : IsNextIn M Γ (M.flip (ch.getLast hL)) (M.flip (AQ.getLast hQ))) :
    ∃ (pair : Rm₂ → Rm₂) (b₂ : Rm₂) (arcs segs : List (List Rm₂)) (cs₂ : List κ₂),
      IsSubdividedRim S₂ pair b₂ (q.append (.spike a (.spike r₀ c))) arcs cs₂ segs ∧
      segs.map (·.map j₂) = Wq ++ ch :: (Wa ++ (ch.map M.flip).reverse ::
        AP :: (Wr ++ (AP.map M.flip).reverse :: Wc)) ∧
      arcs.map (·.map j₂) = aq ++ ch :: (aa ++ AP :: (ar ++ ac)) ∧
      cs₂.map disc₂ = cs.map disc₁ ∧ j₂ b₂ = d₀ ∧
      (∀ b, pair b ≠ b → M.flip (j₂ b) = j₂ (pair b)) ∧
      ∀ b, pair b = b → Y (M.face (M.flip (j₂ b))) ≠ none := by
  classical
  -- the discs
  choose f hf using fun i => h₂.exists_disc (disc₁ i) (by simp [h₁.colour_eq i])
  have hcs₂ : ∀ i, i ∈ cs.map f := fun i => by
    obtain ⟨i₁, hi⟩ := h₁.exists_disc (disc₂ i) (by simp [h₂.colour_eq i])
    exact List.mem_map.2 ⟨i₁, hcs i₁, h₂.disc_injective ((hf i₁).trans hi)⟩
  have hside : ((cs.map f).map fun i => ((S₂.side i).map j₂).reverse) =
      cq ++ (ca ++ (cr ++ cc)) := by
    rw [List.map_map, ← List.append_assoc, ← List.append_assoc, hdiscs]
    refine List.map_congr_left fun i _ => congrArg List.reverse
      (List.map_injective_iff.2 M.flip.injective ?_)
    simp only [List.map_map]
    exact (h₂.side_eq _).trans ((congrArg (fun f => walk M (base.1 f)) (hf i)).trans
      (h₁.side_eq i).symm)
  have hw : (q.append (.spike a (.spike r₀ c))).IsSegmentWord (fun A => (A.map M.flip).reverse)
      (Wq ++ ch :: (Wa ++ (ch.map M.flip).reverse ::
        AP :: (Wr ++ (AP.map M.flip).reverse :: Wc)))
      (aq ++ ch :: (aa ++ AP :: (ar ++ ac)))
      ((cs.map f).map fun i => ((S₂.side i).map j₂).reverse) := by
    rw [hside]
    exact hwq.append (.spike hwa (.spike hwr hwc))
  -- the darts
  have hnil : ∀ {W : List (List D)}, W ≠ [] → (∀ A ∈ W, A ≠ []) → W.flatten ≠ [] :=
    fun {W} hW h e => by
      obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil W hW
      exact h A hA (List.flatten_eq_nil_iff.1 e A hA)
  set qf := Wq.flatten
  set af := Wa.flatten
  set rf := Wr.flatten
  set Z := (AP.map M.flip).reverse ++ Wc.flatten
  set bQ := (AQ.map M.flip).reverse with hbQ
  set bL := (ch.map M.flip).reverse with hbL
  have hold : (Wq ++ AP :: ((AQ :: (Wa ++ bQ :: Wr)) ++ (AP.map M.flip).reverse :: Wc)).flatten =
      qf ++ AP ++ AQ ++ af ++ bQ ++ rf ++ Z := by
    simp [qf, af, rf, Z, List.append_assoc]
  have hnew' : (Wq ++ ch :: (Wa ++ bL :: AP :: (Wr ++ (AP.map M.flip).reverse :: Wc))).flatten =
      qf ++ ch ++ af ++ bL ++ AP ++ rf ++ Z := by
    simp [qf, af, rf, Z, List.append_assoc]
  rw [hold] at hnd hchain
  simp only [hold] at hrange
  have hd₀' : d₀ ∈ qf := List.mem_of_head? hd₀
  obtain ⟨hchnd, hends, hint, hnewd⟩ := chord_turns hL hΓ hch hv hoff
  have hchΓ : ∀ x ∈ ch, M.edge x ∈ Γ ∧ M.edge x ∉ Γ₁ := fun x hx =>
    ⟨(hΓ x).2 (Or.inr (Or.inl hx)), hch₁ x hx⟩
  have hmem : ∀ x ∈ qf ++ AP ++ AQ ++ af ++ bQ ++ rf ++ Z, M.edge x ∈ Γ₁ := fun x hx =>
    ((hrange x).2 hx).2
  have hQ₁ : ∀ x ∈ AQ, M.edge x ∈ Γ₁ := fun x hx => hmem x (by simp [hx])
  have hchain₂ := isChain_slid hsub₁ hsub₂
    (hnil hq₀ fun A hA => hne A (by simp [hA])) hP hQ
    (hnil ha₀ fun A hA => hne A (by simp [hA]))
    (hnil hr₀ fun A hA => hne A (by simp [hA])) hL hd₀' hnd hmem hchain hchΓ hnewd hends hjP hjL
    (fun x hx h => ((hΓ₂ x).1 h).2.1 hx) hint
  have hsplit : (qf ++ AP ++ AQ ++ af ++ bQ ++ rf ++ Z).Perm
      ((qf ++ af ++ AP ++ rf ++ Z) ++ (AQ ++ bQ)) :=
    List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega
  have hsplit₂ : (qf ++ ch ++ af ++ bL ++ AP ++ rf ++ Z).Perm
      ((qf ++ af ++ AP ++ rf ++ Z) ++ (ch ++ bL)) :=
    List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega
  obtain ⟨hndK, -, hdisj⟩ := List.nodup_append.1 (hsplit.nodup_iff.1 hnd)
  have hKΓ : ∀ x ∈ qf ++ af ++ AP ++ rf ++ Z, M.edge x ∈ Γ₁ := fun x hx =>
    hmem x (hsplit.mem_iff.2 (List.mem_append_left _ hx))
  have hbmem : ∀ {A : List D} {x : D}, x ∈ (A.map M.flip).reverse ↔ M.flip x ∈ A := fun {A x} => by
    rw [List.mem_reverse, List.mem_map]
    exact ⟨fun ⟨y, hy, e⟩ => by rwa [← e, M.flip_flip], fun h => ⟨_, h, M.flip_flip x⟩⟩
  refine (h₂.exists_subdividedRim hcs₂ hw ?_ (d₀ := d₀) ?_ ?_ ?_ ?_ ?_).elim fun pair h => ?_
  · intro A hA
    simp only [List.mem_append, List.mem_cons] at hA hne
    rcases hA with h | rfl | h | rfl | rfl | h | rfl | h
    exacts [hne A (Or.inl (Or.inl (Or.inl h))), hL, hne A (Or.inl (Or.inl (Or.inr h))),
      by simp [hbL, hL], hP, hne A (Or.inl (Or.inr h)), by simp [hP], hne A (Or.inr h)]
  · rw [List.flatten_append, List.head?_append_of_ne_nil _ (hnil hq₀ fun A hA => hne A (by
      simp [hA]))]
    exact hd₀
  · rw [hnew', hsplit₂.nodup_iff, List.nodup_append]
    refine ⟨hndK, hchnd, fun x hx y hy e => ?_⟩
    subst e
    rcases List.mem_append.1 hy with hy | hy
    · exact hch₁ x hy (hKΓ x hx)
    · exact hch₁ _ (hbmem.1 hy) (by rw [M.edge_flip_eq]; exact hKΓ x hx)
  · intro x
    rw [hnew', hsplit₂.mem_iff, List.mem_append, List.mem_append (s := ch), hbmem, hΓ₂, hΓ]
    constructor
    · rintro ⟨hx, h | h, hxQ, hfQ⟩
      · refine Or.inl ((List.mem_append.1 (hsplit.mem_iff.1 ((hrange x).1 ⟨hx, h⟩))).resolve_right
          fun h' => ?_)
        rcases List.mem_append.1 h' with h' | h'
        exacts [hxQ h', hfQ (hbmem.1 h')]
      · exact Or.inr h
    · rintro (h | h)
      · refine ⟨((hrange x).2 (hsplit.mem_iff.2 (List.mem_append_left _ h))).1, Or.inl (hKΓ x h),
          fun h' => ?_, fun h' => ?_⟩
        · exact hdisj x h x (List.mem_append_left _ h') rfl
        · exact hdisj x h x (List.mem_append_right _ (hbmem.2 h')) rfl
      · refine ⟨?_, Or.inr h, fun h' => ?_, fun h' => ?_⟩
        · rcases h with h | h
          · exact (hY x h).1
          · simpa only [M.flip_flip] using (hY _ h).2
        · rcases h with h | h
          · exact hch₁ x h (hQ₁ x h')
          · exact hch₁ _ h (by rw [M.edge_flip_eq]; exact hQ₁ x h')
        · rcases h with h | h
          · exact hch₁ x h (by rw [← M.edge_flip_eq]; exact hQ₁ _ h')
          · exact hch₁ _ h (hQ₁ _ h')
  · rw [hnew']
    exact (List.isChain_append.1 hchain₂).1
  · intro x hx
    rw [hnew'] at hx
    exact (List.isChain_append.1 hchain₂).2.2 x hx d₀ rfl
  · obtain ⟨b₂, arcs, segs, hrim, hsegs, harcs, hb₂, hpair, hpair'⟩ := h
    refine ⟨pair, b₂, arcs, segs, cs.map f, hrim, hsegs, harcs, ?_, hb₂, hpair, hpair'⟩
    rw [List.map_map]
    exact List.map_congr_left fun i _ => hf i

end ShortProofs.TuraevViroExtended

end
