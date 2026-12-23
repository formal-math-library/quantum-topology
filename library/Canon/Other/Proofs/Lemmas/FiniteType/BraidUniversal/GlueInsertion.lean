import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Gluing
import Mathlib.Data.Fintype.EquivFin

/-!
# Insertion of a piece of chord diagram on three strands

If a loop runs down a strand `b`, along `w` and down a strand `c` without a break, and chords
inside `{b, w, c}` lie below the other ends of `b` and above those of `c`, then these chords form a
connected summand of the circle diagram. The loop also does not see strands without chords.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {m N : ℕ} {α β : Type*}

section Circle

variable [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

namespace StrandLoop

/-- The product of two circle classes is the class of their connected sum. -/
theorem toCircle_mul (k j : ℕ) (a : FramedChordSpace R Skeleton.circle k)
    (b : FramedChordSpace R Skeleton.circle j) :
    toCircle k a * toCircle j b = toCircle (k + j) (FramedChordSpace.connectSum a b) := by
  show DirectSum.of (ChordSpace R Skeleton.circle) k (ChordSpace.ofFramed R a) *
      DirectSum.of (ChordSpace R Skeleton.circle) j (ChordSpace.ofFramed R b) =
    DirectSum.of (ChordSpace R Skeleton.circle) (k + j)
      (ChordSpace.ofFramed R (FramedChordSpace.connectSum a b))
  rw [DirectSum.of_mul_of, ← ChordSpace.connectSum_ofFramed]
  rfl

/-- Reading one circle word after another gives the product of the two diagrams. -/
theorem toCircle_classOf_mul {k j : ℕ} (hk : Fintype.card α = k) (hj : Fintype.card β = j)
    (l : List α) (l' : List β) :
    toCircle (R := R) k (ChordWord.classOf R k fun _ => l) *
        toCircle j (ChordWord.classOf R j fun _ => l') =
      toCircle (k + j)
        (ChordWord.classOf R (k + j) fun _ => l'.map Sum.inr ++ l.map Sum.inl) := by
  rw [toCircle_mul]
  refine congrArg _ ?_
  let : BEq (α ⊕ β) := instBEqOfDecidableEq
  have hcl := fun a => (count_append_left (f := (Sum.inl : α → α ⊕ β)) (g := Sum.inr)
    Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) l l' a).2
  have hcr := fun b => (count_append_left (f := (Sum.inr : β → α ⊕ β)) (g := Sum.inl)
    Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) l' l b).1
  by_cases h : (∀ a, l.count a = 2) ∧ ∀ b, l'.count b = 2
  · let e := Fintype.equivFinOfCardEq hk
    let e' := Fintype.equivFinOfCardEq hj
    let W : ChordWord Skeleton.circle (Fin k) := ⟨fun _ => l.map e, fun a => by
      rw [Finset.sum_eq_single (Sum.inl 0) (by rintro (c | c) - h <;>
        first | exact absurd (congrArg _ (Subsingleton.elim c 0)) h | exact c.elim0) (by simp),
        ← e.apply_symm_apply a, List.count_map_of_injective _ _ e.injective, h.1]⟩
    let W' : ChordWord Skeleton.circle (Fin j) := ⟨fun _ => l'.map e', fun a => by
      rw [Finset.sum_eq_single (Sum.inl 0) (by rintro (c | c) - h <;>
        first | exact absurd (congrArg _ (Subsingleton.elim c 0)) h | exact c.elim0) (by simp),
        ← e'.apply_symm_apply a, List.count_map_of_injective _ _ e'.injective, h.2]⟩
    rw [show ChordWord.classOf R k (fun _ : Skeleton.circle.Component => l) =
        FramedChordSpace.ofDiagram R (.mk W) from
          (ChordWord.classOf_congr e fun _ => .refl _).trans (ChordWord.classOf_word_fin W),
      show ChordWord.classOf R j (fun _ : Skeleton.circle.Component => l') =
        FramedChordSpace.ofDiagram R (.mk W') from
          (ChordWord.classOf_congr e' fun _ => .refl _).trans (ChordWord.classOf_word_fin W'),
      FramedChordSpace.connectSum_mk, ← ChordWord.classOf_word_fin]
    refine (ChordWord.classOf_congr ((Equiv.sumCongr e e').trans finSumFinEquiv) fun c =>
      .of_eq ?_).symm
    simp [W, W', ChordWord.closeUp, ChordWord.cutOpen, ChordWord.stack, ChordWord.relabel,
      Function.comp_def, List.map_map]
  · have h0 : ChordWord.classOf R (k + j)
        (fun _ : Skeleton.circle.Component => l'.map Sum.inr ++ l.map Sum.inl) = 0 :=
      dif_neg fun H =>
          h ⟨fun a => (hcl a).symm.trans (by simpa [-List.count_append] using H.2 (.inl a)),
        fun b => (hcr b).symm.trans (by simpa [-List.count_append] using H.2 (.inr b))⟩
    rw [h0]
    rcases not_and_or.1 h with h | h
    · rw [show ChordWord.classOf R k (fun _ : Skeleton.circle.Component => l) = 0 from
        dif_neg fun H => h fun a => by simpa using H.2 a]
      exact LinearMap.map_zero₂ _ _
    · rw [show ChordWord.classOf R j (fun _ : Skeleton.circle.Component => l') = 0 from
        dif_neg fun H => h fun b => by simpa using H.2 b]
      exact map_zero _

variable (L : StrandLoop m)

/-- A loop may be read from any of its strands. -/
theorem labelledValue_eq_of_isRotated (k : ℕ) (u : List (α × (Fin m × Fin m)))
    {l : List α} (hl : L.reading u ~r l) :
    L.labelledValue (R := R) k u =
      if ∀ x ∈ u, x.2.1 ≠ x.2.2 then
        L.wordSign (u.map Prod.snd) • toCircle k (ChordWord.classOf R k fun _ => l)
      else 0 := by
  unfold labelledValue
  rw [ChordWord.classOf_congr_order (w' := fun _ => l) fun c => by
    rcases c with c | c
    · exact hl
    · exact c.elim0]

end StrandLoop

end Circle

namespace StrandLoop

variable (L : StrandLoop m)

/-- The ends on a strand that no chord of the word touches. -/
theorem ends_eq_nil {u : List (α × (Fin m × Fin m))} {s : Fin m}
    (h : ∀ x ∈ u, x.2.1 ≠ s ∧ x.2.2 ≠ s) : ends u s = [] := by
  simp only [ends, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x hx
  simp [(h x hx).1, (h x hx).2]

/-- A word in which strands are renamed by an injective map. -/
theorem ends_map_strand (f : Fin m → Fin N) (hf : Function.Injective f)
    (u : List (α × (Fin m × Fin m))) (s : Fin m) :
    ends (u.map fun x => (x.1, f x.2.1, f x.2.2)) (f s) = ends u s := by
  simp [ends, List.filter_map, Function.comp_def, hf.eq_iff]

/-- The reading from the beginning of another list of the strands in the same cyclic order. -/
theorem reading_isRotated {l : List (Fin m)} (hl : L.strands ~r l)
    (u : List (α × (Fin m × Fin m))) :
    L.reading u ~r l.flatMap fun s => L.orient s (ends u s) := by
  obtain ⟨k, rfl⟩ := hl
  rw [List.rotate_eq_drop_append_take_mod]
  unfold reading
  conv_lhs => rw [← List.take_append_drop (k % L.strands.length) L.strands]
  rw [List.flatMap_append, List.flatMap_append]
  exact List.isRotated_append

/-- Chords inside `{b, w, c}` between a word off `w` and `c` and a word off `b` and `w` form a
connected summand, if the loop runs down `b`, along `w` and down `c` in succession. -/
theorem wordValue_insert {b w c : Fin m} {rest : List (Fin m)}
    (hL : L.strands ~r b :: w :: c :: rest) (hb : L.isUp b = false) (hc : L.isUp c = false)
    {x g y : List (Fin m × Fin m)}
    (hx : ∀ p ∈ x, p.1 ≠ w ∧ p.2 ≠ w ∧ p.1 ≠ c ∧ p.2 ≠ c)
    (hy : ∀ p ∈ y, p.1 ≠ b ∧ p.2 ≠ b ∧ p.1 ≠ w ∧ p.2 ≠ w)
    (hg : ∀ p ∈ g, (p.1 = b ∨ p.1 = w ∨ p.1 = c) ∧ (p.2 = b ∨ p.2 = w ∨ p.2 = c)) :
    L.wordValue (R := R) (x ++ g ++ y) =
      L.wordValue (x ++ y.map fun p => (Equiv.swap b c p.1, Equiv.swap b c p.2)) *
        L.wordValue g := by
  have hnd : (b :: w :: c :: rest).Nodup := hL.perm.nodup_iff.1 L.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hbw, hbc, hbr⟩, ⟨hwc, hwr⟩, hcr, -⟩ := hnd
  -- names for the letters
  let A := Fin x.length ⊕ Fin y.length
  let B := Fin g.length
  let ux : List ((A ⊕ B) × (Fin m × Fin m)) := (label x).map fun z => (.inl (.inl z.1), z.2)
  let ug : List ((A ⊕ B) × (Fin m × Fin m)) := (label g).map fun z => (.inr z.1, z.2)
  let uy : List ((A ⊕ B) × (Fin m × Fin m)) := (label y).map fun z => (.inl (.inr z.1), z.2)
  let σ : Fin m → Fin m := Equiv.swap b c
  let vx : List (A × (Fin m × Fin m)) := (label x).map fun z => (.inl z.1, z.2)
  let vy : List (A × (Fin m × Fin m)) := (label y).map fun z => (.inr z.1, z.2)
  let vy' : List (A × (Fin m × Fin m)) := vy.map fun z => (z.1, σ z.2.1, σ z.2.2)
  have hfst : ∀ (u : List (Fin m × Fin m)) {γ : Type} (f : Fin u.length → γ),
      (label u).map (fun z => f z.1) = (List.finRange u.length).map f :=
    fun u γ f => by simp [label, Function.comp_def]
  have hnames : ((ux ++ ug ++ uy).map Prod.fst).Nodup ∧
      ∀ a, a ∈ (ux ++ ug ++ uy).map Prod.fst := by
    simp only [ux, ug, uy, List.map_append, List.map_map, Function.comp_def]
    rw [hfst x fun i => (Sum.inl (Sum.inl i) : A ⊕ B), hfst g fun i => (Sum.inr i : A ⊕ B),
      hfst y fun i => (Sum.inl (Sum.inr i) : A ⊕ B)]
    constructor
    · simp [List.nodup_append, List.nodup_map_iff_inj_on, List.nodup_finRange, A]
    · rintro ((a | a) | a) <;> simp
  have hnames' : ((vx ++ vy').map Prod.fst).Nodup ∧ ∀ a, a ∈ (vx ++ vy').map Prod.fst := by
    simp only [vx, vy', vy, List.map_append, List.map_map, Function.comp_def]
    rw [hfst x fun i => (Sum.inl i : A), hfst y fun i => (Sum.inr i : A)]
    constructor
    · simp [List.nodup_append, List.nodup_map_iff_inj_on, List.nodup_finRange, A]
    · rintro (a | a) <;> simp
  have hsnd : (ux ++ ug ++ uy).map Prod.snd = x ++ g ++ y := by
    simp [ux, ug, uy, Function.comp_def, map_snd_label]
  have hsnd' : (vx ++ vy').map Prod.snd = x ++ y.map fun p => (σ p.1, σ p.2) := by
    conv_rhs => rw [← map_snd_label x, ← map_snd_label y]
    simp [vx, vy', vy, Function.comp_def]
  rw [← hsnd, ← L.labelledValue_eq _ hnames.1 hnames.2 rfl,
    show (x ++ y.map fun p => (Equiv.swap b c p.1, Equiv.swap b c p.2)) =
      (vx ++ vy').map Prod.snd from hsnd'.symm,
    ← L.labelledValue_eq _ hnames'.1 hnames'.2 rfl]
  -- the three readings
  have mem_label : ∀ {u : List (Fin m × Fin m)} {z}, z ∈ label u → z.2 ∈ u := fun {u z} hz => by
    have := List.mem_map_of_mem (f := Prod.snd) hz
    rwa [map_snd_label] at this
  have endsG : ∀ s, s ≠ b → s ≠ w → s ≠ c → ends (label g) s = [] := fun s h1 h2 h3 =>
    ends_eq_nil fun z hz => by
      have hp := hg z.2 (mem_label hz)
      constructor
      · rcases hp.1 with h | h | h <;> rw [h] <;> exact Ne.symm (by assumption)
      · rcases hp.2 with h | h | h <;> rw [h] <;> exact Ne.symm (by assumption)
  have xw : ends (label x) w = [] := ends_eq_nil fun z hz =>
    ⟨(hx _ (mem_label hz)).1, (hx _ (mem_label hz)).2.1⟩
  have xc : ends (label x) c = [] := ends_eq_nil fun z hz =>
    ⟨(hx _ (mem_label hz)).2.2.1, (hx _ (mem_label hz)).2.2.2⟩
  have yb : ends (label y) b = [] := ends_eq_nil fun z hz =>
    ⟨(hy _ (mem_label hz)).1, (hy _ (mem_label hz)).2.1⟩
  have yw : ends (label y) w = [] := ends_eq_nil fun z hz =>
    ⟨(hy _ (mem_label hz)).2.2.1, (hy _ (mem_label hz)).2.2.2⟩
  have exl : ∀ s, ends ux s = (ends (label x) s).map fun i => .inl (.inl i) := fun s =>
    ends_map (fun i => (Sum.inl (Sum.inl i) : A ⊕ B)) (label x) s
  have egl : ∀ s, ends ug s = (ends (label g) s).map .inr :=
      fun s => ends_map (fun i => (Sum.inr i : A ⊕ B)) (label g) s
  have eyl : ∀ s, ends uy s = (ends (label y) s).map fun i => .inl (.inr i) := fun s =>
    ends_map (fun i => (Sum.inl (Sum.inr i) : A ⊕ B)) (label y) s
  have evx : ∀ s, ends vx s = (ends (label x) s).map Sum.inl :=
      fun s => ends_map (fun i => (Sum.inl i : A)) (label x) s
  have evy : ∀ s, ends vy s = (ends (label y) s).map Sum.inr :=
      fun s => ends_map (fun i => (Sum.inr i : A)) (label y) s
  have evy' : ∀ s, ends vy' (σ s) = ends vy s := fun s =>
    ends_map_strand σ (Equiv.injective _) vy s
  have σb : σ b = c := Equiv.swap_apply_left b c
  have σc : σ c = b := Equiv.swap_apply_right b c
  have σo : ∀ {s}, s ≠ b → s ≠ c → σ s = s := fun h h' => Equiv.swap_apply_of_ne_of_ne h h'
  let eg : List B := ends (label g) b ++ L.orient w (ends (label g) w) ++ ends (label g) c
  let er : List A := rest.flatMap fun s => L.orient s (ends (vx ++ vy') s)
  let eb : List A := (ends (label x) b).map Sum.inl
  let ec : List A := (ends (label y) c).map Sum.inr
  have hr : ∀ s ∈ rest, s ≠ b ∧ s ≠ w ∧ s ≠ c := fun s hs =>
    ⟨by rintro rfl; exact hbr hs, by rintro rfl; exact hwr hs, by rintro rfl; exact hcr hs⟩
  have r1 : L.reading (ux ++ ug ++ uy) ~r
      eg.map Sum.inr ++ (ec ++ er ++ eb).map Sum.inl := by
    refine (L.reading_isRotated hL _).trans ?_
    have hrest : rest.flatMap (fun s => L.orient s (ends (ux ++ ug ++ uy) s)) =
        er.map Sum.inl := by
      simp only [er, List.map_flatMap]
      refine List.flatMap_congr fun s hs => ?_
      obtain ⟨h1, h2, h3⟩ := hr s hs
      rw [← orient_map]
      refine congrArg _ ?_
      have := evy' s
      rw [σo h1 h3] at this
      simp only [ends_append, exl, egl, eyl, evx, evy, this, List.map_append, List.map_map,
        endsG s h1 h2 h3, List.map_nil, List.append_nil]
      rfl
    simp only [List.flatMap_cons, hrest]
    simp only [ends_append, exl, egl, eyl, xw, xc, yb, yw, List.map_nil, List.nil_append,
      List.append_nil]
    simp only [orient, hb, hc, Bool.false_eq_true, if_false]
    simp only [eg, ec, eb, List.map_append, List.map_map, List.append_assoc, orient,
      apply_ite (List.map (Sum.inr : B → A ⊕ B)), List.map_reverse]
    exact List.isRotated_append.trans (by simp [Function.comp_def]; rfl)
  have r2 : L.reading (vx ++ vy') ~r ec ++ er ++ eb := by
    refine (L.reading_isRotated hL _).trans ?_
    have e1 : ends vy' b = ec := by
      rw [← σc, evy']
      exact evy c
    have e2 : ends vy' w = [] := by
      rw [← σo (Ne.symm hbw) hwc, evy']
      simp [evy, yw]
    have e3 : ends vy' c = [] := by
      rw [← σb, evy']
      simp [evy, yb]
    simp only [List.flatMap_cons, ends_append, e1, e2, e3]
    simp only [evx, xw, xc, List.map_nil, List.append_nil]
    simp only [orient, hb, hc, Bool.false_eq_true, if_false, List.reverse_nil, ite_self,
      List.nil_append]
    simp only [eb, List.append_assoc]
    exact List.isRotated_append.trans (by simp [er, orient, evx, ends_append]; rfl)
  have r3 : L.reading (label g) ~r eg := by
    refine (L.reading_isRotated hL _).trans ?_
    have h0 : rest.flatMap (fun s => L.orient s (ends (label g) s)) = [] :=
      List.flatMap_eq_nil_iff.2 fun s hs => by
        obtain ⟨h1, h2, h3⟩ := hr s hs
        simp [endsG s h1 h2 h3, orient]
    simp only [List.flatMap_cons, h0, List.append_nil]
    simp [eg, orient, hb, hc]
    rfl
  unfold wordValue
  rw [L.labelledValue_eq_of_isRotated _ _ r1, L.labelledValue_eq_of_isRotated _ _ r2,
    L.labelledValue_eq_of_isRotated _ _ r3]
  have hsgn : ∀ s, L.endSign (σ s) = L.endSign s := fun s => by
    by_cases h1 : s = b
    · rw [h1, σb]; simp [endSign, hb, hc]
    · by_cases h2 : s = c
      · rw [h2, σc]; simp [endSign, hb, hc]
      · rw [σo h1 h2]
  have hcond : (∀ z ∈ ux ++ ug ++ uy, z.2.1 ≠ z.2.2) ↔
      (∀ z ∈ vx ++ vy', z.2.1 ≠ z.2.2) ∧ ∀ z ∈ label g, z.2.1 ≠ z.2.2 := by
    simp only [ux, ug, uy, vx, vy', vy, σ, List.forall_mem_append, List.forall_mem_map,
      (Equiv.injective _).ne_iff]
    tauto
  by_cases h : ∀ z ∈ ux ++ ug ++ uy, z.2.1 ≠ z.2.2
  · rw [if_pos h, if_pos (hcond.1 h).1, if_pos (hcond.1 h).2, smul_mul_smul_comm,
      toCircle_classOf_mul rfl (Fintype.card_fin _), hsnd, hsnd', map_snd_label]
    refine congr (congrArg _ ?_) ?_
    · rw [wordSign_append, wordSign_append, wordSign_append]
      have : L.wordSign (y.map fun p => (σ p.1, σ p.2)) = L.wordSign y := by
        simp [wordSign, Function.comp_def, hsgn]
      rw [this]
      ring
    · rw [Fintype.card_sum, Fintype.card_fin]
  · rw [if_neg h]
    rcases not_and_or.1 (fun h' => h (hcond.2 h')) with h' | h'
    · rw [if_neg h', zero_mul]
    · rw [if_neg h', mul_zero]

/-- Strands without chords can be left out of a loop: if the strands of `L'` in the range of `e`
are, in their order along the loop, those of `L` with the same directions, then a word on the
strands of `L` has one value on both. -/
theorem wordValue_map_embedding (L' : StrandLoop N) (e : Fin m ↪ Fin N)
    (hs : L'.strands.filter (fun s => decide (∃ i, e i = s)) ~r L.strands.map e)
    (hup : ∀ i, L'.isUp (e i) = L.isUp i) (u : List (Fin m × Fin m)) :
    L'.wordValue (R := R) (u.map fun p => (e p.1, e p.2)) = L.wordValue u := by
  let v : List (Fin u.length × (Fin N × Fin N)) :=
    (label u).map fun z => (z.1, e z.2.1, e z.2.2)
  have hfst : v.map Prod.fst = List.finRange u.length := by
    simp [v, label, Function.comp_def]
  have hsnd : v.map Prod.snd = u.map fun p => (e p.1, e p.2) := by
    conv_rhs => rw [← map_snd_label u]
    simp [v, Function.comp_def]
  rw [← hsnd, ← L'.labelledValue_eq v (hfst ▸ List.nodup_finRange _)
    (fun a => hfst ▸ List.mem_finRange a) (Fintype.card_fin _)]
  have hskip : ∀ l : List (Fin N), l.flatMap (fun s => L'.orient s (ends v s)) =
      (l.filter fun s => decide (∃ i, e i = s)).flatMap fun s => L'.orient s (ends v s) := by
    intro l
    induction l with
    | nil => rfl
    | cons s l ih =>
      by_cases h : ∃ i, e i = s
      · simp [h, ih]
      · rw [List.flatMap_cons, ih, ends_eq_nil (u := v) (s := s) fun z hz => ?_]
        · simp [h, orient]
        · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
          exact ⟨fun h' => h ⟨_, h'⟩, fun h' => h ⟨_, h'⟩⟩
  have hread : L'.reading v ~r L.reading (label u) := by
    obtain ⟨k, hk⟩ := hs
    rw [reading, hskip]
    have h1 : L.reading (label u) =
        (L.strands.map e).flatMap fun s => L'.orient s (ends v s) := by
      rw [reading, List.flatMap_map]
      refine List.flatMap_congr fun i _ => ?_
      simp only [v, orient, hup, ends_map_strand e e.injective]
    rw [h1, ← hk, List.rotate_eq_drop_append_take_mod]
    generalize hl : L'.strands.filter (fun s => decide (∃ i, e i = s)) = l
    conv_lhs => rw [← List.take_append_drop (k % l.length) l]
    rw [List.flatMap_append, List.flatMap_append]
    exact List.isRotated_append
  rw [L'.labelledValue_eq_of_isRotated _ _ hread, wordValue, labelledValue]
  simp only [v, List.forall_mem_map, e.injective.ne_iff]
  refine if_congr Iff.rfl (congrArg (· • _) ?_) rfl
  simp [wordSign, endSign, hup, Function.comp_def, List.map_map]

end StrandLoop

namespace StrandBlocks

open HorizontalChordAlgebra GradedCompletion

variable (R) in
/-- A product of chords, read from the top. -/
def chordWordProd (u : List (Fin m × Fin m)) : HorizontalChordAlgebra R m :=
  (u.map fun p => chord p.1 p.2).prod

/-- Writing one word below another multiplies their products of chords. -/
theorem chordWordProd_append (u v : List (Fin m × Fin m)) :
    chordWordProd R (u ++ v) = chordWordProd R u * chordWordProd R v := by
  simp [chordWordProd]

/-- The chords inside a set of strands span their subalgebra by products. -/
theorem chordsInside_eq_span (S : Finset (Fin m)) :
    Subalgebra.toSubmodule (chordsInside (R := R) S) =
      Submodule.span R (chordWordProd R '' {u | ∀ p ∈ u, p.1 ∈ S ∧ p.2 ∈ S}) := by
  rw [chordsInside, Algebra.adjoin_eq_span]
  refine congrArg (Submodule.span R) (Set.ext fun z => ⟨fun hz => ?_, ?_⟩)
  · induction hz using Submonoid.closure_induction with
    | mem z hz =>
      obtain ⟨i, hi, j, hj, rfl⟩ := hz
      exact ⟨[(i, j)], by simp [hi, hj], by simp [chordWordProd]⟩
    | one => exact ⟨[], by simp, by simp [chordWordProd]⟩
    | mul _ _ _ _ h h' =>
      obtain ⟨u, hu, rfl⟩ := h
      obtain ⟨v, hv, rfl⟩ := h'
      exact ⟨u ++ v, fun p hp => (List.mem_append.1 hp).elim (hu p) (hv p),
        chordWordProd_append u v⟩
  · rintro ⟨u, hu, rfl⟩
    refine list_prod_mem fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    exact Submonoid.subset_closure ⟨p.1, (hu p hp).1, p.2, (hu p hp).2, rfl⟩

/-- A statement linear in an element built from chords inside `S` need only be shown for products
of such chords. -/
theorem chordsInside_induction {S : Finset (Fin m)} {M : Type*} [AddCommGroup M] [Module R M]
    (f g : HorizontalChordAlgebra R m →ₗ[R] M)
    (h : ∀ u, (∀ p ∈ u, p.1 ∈ S ∧ p.2 ∈ S) → f (chordWordProd R u) = g (chordWordProd R u))
    {z : HorizontalChordAlgebra R m} (hz : z ∈ chordsInside (R := R) S) : f z = g z := by
  rw [← Subalgebra.mem_toSubmodule, chordsInside_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨u, hu, rfl⟩ := hz; exact h u hu
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

/-- An injective renaming of the strands moves a product of chords letter by letter. -/
theorem strandMap_chordWordProd (f : Fin N → Option (Fin m)) (e : Fin m → Fin N)
    (hf : ∀ a i, f a = some i ↔ a = e i) (u : List (Fin m × Fin m)) :
    strandMap f (chordWordProd R u) = chordWordProd R (u.map fun p => (e p.1, e p.2)) := by
  have hc : ∀ i j, blockChord f i j = (chord (e i) (e j) : HorizontalChordAlgebra R N) := by
    intro i j
    have hfl : ∀ i, (Finset.univ.filter fun a => f a = some i) = {e i} := fun i => by
      ext a
      simp [hf]
    rcases eq_or_ne i j with rfl | h
    · simp [blockChord]
    · simp [blockChord, h, hfl]
  rw [chordWordProd, chordWordProd, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  simp [hc]

end StrandBlocks

namespace StrandLoop

open StrandBlocks HorizontalChordAlgebra GradedCompletion

variable (L : StrandLoop m)

/-- The insertion lemma for elements of the algebra of horizontal chords and any linear map that
takes products of chords to their values. -/
theorem map_mul_mul_of_inside (G : HorizontalChordAlgebra R m →ₗ[R] UnframedCircleSum R)
    (hG : ∀ u, G (chordWordProd R u) = L.wordValue u) {b w c : Fin m} {rest : List (Fin m)}
    (hL : L.strands ~r b :: w :: c :: rest) (hb : L.isUp b = false) (hc : L.isUp c = false)
    {X Y : Finset (Fin m)} (hX : w ∉ X ∧ c ∉ X) (hY : b ∉ Y ∧ w ∉ Y)
    {x g y : HorizontalChordAlgebra R m} (hx : x ∈ chordsInside (R := R) X)
    (hg : g ∈ chordsInside (R := R) {b, w, c}) (hy : y ∈ chordsInside (R := R) Y) :
    G (x * g * y) = G (x * strandMap (some ∘ Equiv.swap b c) y) * G g := by
  have hf : ∀ a i, (some ∘ Equiv.swap b c) a = some i ↔ a = Equiv.swap b c i := fun a i => by
    simpa using Equiv.swap_apply_eq_iff
  refine chordsInside_induction (G ∘ₗ LinearMap.mulLeft R (x * g))
    (LinearMap.mulRight R (G g) ∘ₗ G ∘ₗ LinearMap.mulLeft R x ∘ₗ
      (strandMap (some ∘ Equiv.swap b c)).toLinearMap) (fun v hv => ?_) hy
  refine chordsInside_induction (G ∘ₗ LinearMap.mulRight R (chordWordProd R v) ∘ₗ
      LinearMap.mulLeft R x)
    (LinearMap.mulLeft R (G (x * strandMap (some ∘ Equiv.swap b c) (chordWordProd R v))) ∘ₗ G)
    (fun k hk => ?_) hg
  refine chordsInside_induction (G ∘ₗ LinearMap.mulRight R (chordWordProd R v) ∘ₗ
      LinearMap.mulRight R (chordWordProd R k))
    (LinearMap.mulRight R (G (chordWordProd R k)) ∘ₗ G ∘ₗ
      LinearMap.mulRight R (strandMap (some ∘ Equiv.swap b c) (chordWordProd R v)))
    (fun u hu => ?_) hx
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
    strandMap_chordWordProd _ _ hf, ← chordWordProd_append, hG]
  refine L.wordValue_insert hL hb hc (fun p hp => ?_) (fun p hp => ?_) fun p hp => by
    simpa using hk p hp
  · exact ⟨fun e => hX.1 (e ▸ (hu p hp).1), fun e => hX.1 (e ▸ (hu p hp).2),
      fun e => hX.2 (e ▸ (hu p hp).1), fun e => hX.2 (e ▸ (hu p hp).2)⟩
  · exact ⟨fun e => hY.1 (e ▸ (hv p hp).1), fun e => hY.1 (e ▸ (hv p hp).2),
      fun e => hY.2 (e ▸ (hv p hp).1), fun e => hY.2 (e ▸ (hv p hp).2)⟩

/-- The insertion lemma in each degree for series of horizontal chords. -/
theorem component_mul_mul_of_inside (G : HorizontalChordAlgebra R m →ₗ[R] UnframedCircleSum R)
    (hG : ∀ u, G (chordWordProd R u) = L.wordValue u) {b w c : Fin m} {rest : List (Fin m)}
    (hL : L.strands ~r b :: w :: c :: rest) (hb : L.isUp b = false) (hc : L.isUp c = false)
    {X Y : Finset (Fin m)} (hX : w ∉ X ∧ c ∉ X) (hY : b ∉ Y ∧ w ∉ Y)
    {x g y : gradedCompletion (degree R m)} (hx : x ∈ seriesInside (R := R) X)
    (hg : g ∈ seriesInside (R := R) {b, w, c}) (hy : y ∈ seriesInside (R := R) Y) (k : ℕ) :
    G (component k (x * g * y)) =
      ∑ p ∈ Finset.antidiagonal k,
        G (component p.1 (x * strandMapSeries (some ∘ Equiv.swap b c) y)) *
          G (component p.2 g) := by
  simp only [component_mul, Finset.sum_mul, map_sum, component_strandMapSeries']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun t => ⟨(t.2.1 + t.1.2, t.2.2), (t.2.1, t.1.2)⟩)
    (fun t => ⟨(t.2.1 + t.1.2, t.2.2), (t.2.1, t.1.2)⟩) ?_ ?_ ?_ ?_ fun t _ => ?_
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    simp [h.2]
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    simp [h.2]
  · exact L.map_mul_mul_of_inside G hG hL hb hc hX hY (hx _) (hg _) (hy _)

/-- Leaving out strands without chords, for elements of the algebra. -/
theorem map_strandMap_embedding (L' : StrandLoop N)
    (G : HorizontalChordAlgebra R m →ₗ[R] UnframedCircleSum R)
    (G' : HorizontalChordAlgebra R N →ₗ[R] UnframedCircleSum R)
    (hG : ∀ u, G (chordWordProd R u) = L.wordValue u)
    (hG' : ∀ u, G' (chordWordProd R u) = L'.wordValue u)
    (e : Fin m ↪ Fin N) (f : Fin N → Option (Fin m)) (hf : ∀ a i, f a = some i ↔ a = e i)
    (hs : L'.strands.filter (fun s => decide (∃ i, e i = s)) ~r L.strands.map e)
    (hup : ∀ i, L'.isUp (e i) = L.isUp i) (z : HorizontalChordAlgebra R m) :
    G' (strandMap f z) = G z := by
  have hz : z ∈ chordsInside (R := R) (Finset.univ : Finset (Fin m)) :=
    algHom_mem (AlgHom.id R _) _
      (fun i j => chord_mem_chordsInside (Finset.mem_univ i) (Finset.mem_univ j)) z
  refine chordsInside_induction (G' ∘ₗ (strandMap f).toLinearMap) G (fun u _ => ?_) hz
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    strandMap_chordWordProd f e hf, hG, hG']
  exact L.wordValue_map_embedding L' e hs hup u

end StrandLoop

end Canon.FiniteType

end
