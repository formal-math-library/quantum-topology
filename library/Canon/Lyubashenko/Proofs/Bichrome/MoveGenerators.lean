import Canon.Lyubashenko.Proofs.Bichrome.Moves

/-!
# The lowered generators of the isotopy moves

The two sides of a move have the same coupons, and every colour of a lowered generator of a move
is a colour of its first or of its last line.

## Main results

* `Lyubashenko.Bichrome.isSeparated_iff_of_move`
* `Lyubashenko.Bichrome.colours_of_move`
-/

open Canon Canon.SlicedTangle Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {red : κ → Prop}

/-- The coupons of a word have blue ends. -/
def CouponsBlue (red : κ → Prop) (W : List (Slice κ Coupon)) : Prop :=
  ∀ x ∈ W, ∀ s t (box : Coupon s t), x.gen = .coupon box → ∀ a ∈ s ++ t, ¬ red a.1

theorem mem_dualEnds {s : List (TangleEnd κ)} {a : TangleEnd κ} :
    a ∈ dualEnds s ↔ a.flip ∈ s := by
  simp only [dualEnds, List.mem_reverse, List.mem_map]
  exact ⟨fun ⟨b, hb, e⟩ => e ▸ by simpa using hb, fun h => ⟨a.flip, h, by simp⟩⟩

theorem isSeparated_iff {W : List (Slice κ Coupon)} : IsSeparated red W ↔ CouponsBlue red W := by
  constructor
  · intro h x hx s t box e a ha
    have hb := h x hx (by simp [e, keep])
    rw [e] at hb
    rcases List.mem_append.1 ha with ha | ha
    · exact hb a.flip (List.mem_append_left _ (by simpa [mem_dualEnds, Generator.src] using ha))
    · exact hb a (List.mem_append_right _ ha)
  · rintro h ⟨l, g, r⟩ hx hk a ha
    cases g with
    | crossing p q o => simp [keep] at hk
    | cap p => simp [keep] at hk
    | cup p =>
      simp only [keep] at hk
      split_ifs at hk with hp
      simp only [block, Generator.src, Generator.tgt, dualEnds, List.map_nil, List.reverse_nil,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      exacts [hp, hp]
    | @coupon s t box =>
      rcases List.mem_append.1 ha with ha | ha
      · exact h _ hx s t box rfl a.flip (List.mem_append_left _ (mem_dualEnds.1 ha))
      · exact h _ hx s t box rfl a (List.mem_append_right _ ha)

theorem couponsBlue_map_whisker {W : List (Slice κ Coupon)} (l r : List (TangleEnd κ)) :
    CouponsBlue red (W.map (Slice.whisker · l r)) ↔ CouponsBlue red W :=
  ⟨fun h x hx => h (x.whisker l r) (List.mem_map_of_mem hx), fun h x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h y hy⟩

theorem gen_ne_coupon_of_mem_passRight (a : TangleEnd κ) (o : Bool) :
    ∀ {s : List (TangleEnd κ)} {x : Slice κ Coupon}, x ∈ passRight a o s →
      ∃ p q, x.gen = .crossing p q o
  | [], _, h => by simp [passRight] at h
  | b :: s, x, h => by
    simp only [passRight, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨y, hy, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact gen_ne_coupon_of_mem_passRight a o (x := y) hy

theorem exists_cup_of_mem_cupsWord : ∀ {s : List (TangleEnd κ)} {x : Slice κ Coupon},
    x ∈ cupsWord s → ∃ a, x.gen = .cup a
  | [], _, h => by simp [cupsWord] at h
  | b :: s, x, h => by
    simp only [cupsWord, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨y, hy, rfl⟩
    · exact ⟨_, rfl⟩
    · exact exists_cup_of_mem_cupsWord (x := y) hy

theorem exists_cap_of_mem_capsWord : ∀ {s : List (TangleEnd κ)} {x : Slice κ Coupon},
    x ∈ capsWord s → ∃ a, x.gen = .cap a
  | [], _, h => by simp [capsWord] at h
  | b :: s, x, h => by
    simp only [capsWord, List.mem_append, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨y, hy, rfl⟩ | rfl
    · exact exists_cap_of_mem_capsWord (x := y) hy
    · exact ⟨_, rfl⟩

theorem couponsBlue_append {W W' : List (Slice κ Coupon)} :
    CouponsBlue red (W ++ W') ↔ CouponsBlue red W ∧ CouponsBlue red W' := by
  simp only [CouponsBlue, List.mem_append (s := W), or_imp, forall_and]

theorem couponsBlue_cons {x : Slice κ Coupon} {W : List (Slice κ Coupon)} :
    CouponsBlue red (x :: W) ↔ CouponsBlue red [x] ∧ CouponsBlue red W :=
  couponsBlue_append (W := [x])

theorem couponsBlue_singleton_congr {x y : Slice κ Coupon} (h : x.gen = y.gen) :
    CouponsBlue red [x] ↔ CouponsBlue red [y] := by
  simp [CouponsBlue, h]

theorem couponsBlue_of_gen {W : List (Slice κ Coupon)}
    (h : ∀ x ∈ W, ∀ s t (box : Coupon s t), x.gen ≠ .coupon box) : CouponsBlue red W :=
  fun x hx s t box e => absurd e (h x hx s t box)

/-- The two sides of a move have the same coupons. -/
theorem isSeparated_iff_of_move {w w' : List (Slice κ Coupon)} (h : IsotopyMove w w')
    (l r : List (TangleEnd κ)) :
    IsSeparated red (w.map (Slice.whisker · l r)) ↔
      IsSeparated red (w'.map (Slice.whisker · l r)) := by
  rw [isSeparated_iff, isSeparated_iff, couponsBlue_map_whisker, couponsBlue_map_whisker]
  rcases h with h | ⟨p, q, box, x, o, rfl, rfl⟩ | ⟨p, q, box, rfl, rfl⟩
  · cases h with
    | interchange g h m =>
      simp only [CouponsBlue, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      exact and_comm
    | _ =>
      exact iff_of_true (couponsBlue_of_gen (by simp))
        (couponsBlue_of_gen (by simp))
  · rw [couponsBlue_cons, couponsBlue_append]
    have e : ∀ z : List (TangleEnd κ), CouponsBlue red (passRight (Coupon := Coupon) x o z) :=
      fun z => couponsBlue_of_gen fun y hy => by
        obtain ⟨a, b, e⟩ := gen_ne_coupon_of_mem_passRight x o hy
        simp [e]
    simp only [e, and_true, true_and]
    exact couponsBlue_singleton_congr rfl
  · have eu : ∀ z a b : List (TangleEnd κ),
        CouponsBlue red ((cupsWord (Coupon := Coupon) z).map (Slice.whisker · a b)) :=
      fun z a b => (couponsBlue_map_whisker a b).2 <| couponsBlue_of_gen fun y hy => by
        obtain ⟨c, e⟩ := exists_cup_of_mem_cupsWord hy
        simp [e]
    have en : ∀ z a b : List (TangleEnd κ),
        CouponsBlue red ((capsWord (Coupon := Coupon) z).map (Slice.whisker · a b)) :=
      fun z a b => (couponsBlue_map_whisker a b).2 <| couponsBlue_of_gen fun y hy => by
        obtain ⟨c, e⟩ := exists_cap_of_mem_capsWord hy
        simp [e]
    rw [couponsBlue_append, couponsBlue_append, couponsBlue_cons]
    conv_rhs => rw [couponsBlue_cons]
    simp only [eu, en, and_true, true_and]
    exact couponsBlue_singleton_congr rfl

theorem exists_of_mem_ends : ∀ {W : List (Slice κ Coupon)} {e : TangleEnd κ},
    e ∈ (nf red W).ends → ∃ x ∈ W, keep red x.gen = none ∧ e ∈ block x.gen
  | [], e, h => by simp [nf] at h
  | x :: W, e, h => by
    simp only [nf, Normal.below, List.mem_append] at h
    rcases h with h | h
    · rcases hk : keep red x.gen with _ | g
      · exact ⟨x, List.mem_cons_self, hk, by simpa [low_of_keep_none hk] using h⟩
      · simp [low_of_keep hk] at h
    · obtain ⟨y, hy, p⟩ := exists_of_mem_ends h
      exact ⟨y, List.mem_cons_of_mem x hy, p⟩

/-- The colour of `e` is a colour of one of the lines. -/
def OnLines (s t : List (TangleEnd κ)) (e : TangleEnd κ) : Prop := ∃ b ∈ s ++ t, b.1 = e.1

theorem onLines_block {s t : List (TangleEnd κ)} {g : Generator κ Coupon}
    (h : ∀ b ∈ g.src ++ g.tgt, OnLines s t b) {e : TangleEnd κ} (he : e ∈ block g) :
    OnLines s t e := by
  rcases List.mem_append.1 he with he | he
  · exact h e.flip (List.mem_append_left _ (mem_dualEnds.1 he))
  · exact h e (List.mem_append_right _ he)

/-- Every colour of the lowered ends of a move is on its first or last line. -/
theorem colours_of_move {w w' : List (Slice κ Coupon)} (h : IsotopyMove w w')
    {s t : List (TangleEnd κ)} (hw : IsPath s w t) (hw' : IsPath s w' t)
    (l r : List (TangleEnd κ)) {e : TangleEnd κ}
    (he : e ∈ (nf red (w.map (Slice.whisker · l r))).ends ∨
      e ∈ (nf red (w'.map (Slice.whisker · l r))).ends) : OnLines s t e := by
  obtain ⟨x, hx, hk, hb⟩ : ∃ x, (x ∈ w ∨ x ∈ w') ∧ keep red x.gen = none ∧ e ∈ block x.gen := by
    rcases he with he | he <;> obtain ⟨y, hy, hk, hb⟩ := exists_of_mem_ends he <;>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exacts [⟨x, Or.inl hx, hk, hb⟩, ⟨x, Or.inr hx, hk, hb⟩]
  refine onLines_block (fun b hb => ?_) hb
  rcases h with h | ⟨p, q, box, y, o, rfl, rfl⟩ | ⟨p, q, box, rfl, rfl⟩
  · cases h with
    | interchange g h m =>
      obtain rfl : s = g.src ++ (m ++ h.src) := by simpa [Slice.src] using hw.1.symm
      obtain rfl : g.tgt ++ (m ++ h.tgt) = t := by simpa [Slice.tgt, IsPath] using hw.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      refine ⟨b, ?_, rfl⟩
      rcases hx with (rfl | rfl) | (rfl | rfl) <;>
        simp only [List.mem_append] at hb ⊢ <;> tauto
    | curl c o | zigzagLeft c | zigzagRight c =>
      obtain rfl : s = [c] := by simpa [Slice.src, Generator.src] using hw.1.symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      refine ⟨c, by simp, ?_⟩
      rcases hx with hx | hx <;> (repeat' rcases hx with rfl | hx) <;>
        simp [keep, Generator.src, Generator.tgt, TangleEnd.flip] at hk hb ⊢ <;>
        rcases hb with rfl | rfl <;> rfl
    | slideCup y c o =>
      obtain rfl : [c, c.flip, y] = t := by simpa [Slice.tgt, Generator.tgt, IsPath] using hw'.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      refine ⟨c, by simp, ?_⟩
      rcases hx with (rfl | rfl | rfl) | rfl <;>
        simp [keep, Generator.src, Generator.tgt, TangleEnd.flip] at hk hb ⊢ <;>
        rcases hb with rfl | rfl <;> rfl
    | _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx <;> (repeat' rcases hx with rfl | hx) <;>
        simp [keep] at hk
  · obtain rfl : s = y :: p := by simpa [Slice.src, Generator.src] using hw.1.symm
    obtain rfl : t = q ++ [y] := IsPath.tgt_unique hw
      ⟨by simp [Slice.src, Generator.src],
        by simpa [Slice.tgt, Generator.tgt] using isPath_passRight (Coupon := Coupon) y o q⟩
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | hx) | hx | rfl
    · exact ⟨b, by simp [Generator.src, Generator.tgt] at hb ⊢; tauto, rfl⟩
    · obtain ⟨c, d, e'⟩ := gen_ne_coupon_of_mem_passRight y o hx
      simp [e', keep] at hk
    · obtain ⟨c, d, e'⟩ := gen_ne_coupon_of_mem_passRight y o hx
      simp [e', keep] at hk
    · exact ⟨b, by simp [Generator.src, Generator.tgt] at hb ⊢; tauto, rfl⟩
  · have hp : IsPath (dualEnds q) ((cupsWord (Coupon := Coupon) p).map
        (Slice.whisker · (dualEnds q) []) ++ ⟨dualEnds q, .coupon box, dualEnds p⟩ ::
          (capsWord (dualEnds q)).map (Slice.whisker · [] (dualEnds p))) (dualEnds p) := by
      refine IsPath.append (t := dualEnds q ++ (p ++ dualEnds p)) ?_ ⟨rfl, ?_⟩
      · simpa using (isPath_cupsWord (Coupon := Coupon) p).whisker (dualEnds q) []
      · simpa [Slice.tgt, Generator.tgt, dualEnds_dualEnds] using
          (isPath_capsWord (Coupon := Coupon) (dualEnds q)).whisker [] (dualEnds p)
    obtain rfl : s = dualEnds q := IsPath.src_unique (by simp) hw hp
    obtain rfl : t = dualEnds p := IsPath.tgt_unique hw hp
    have on : ∀ c : TangleEnd κ, c ∈ p ∨ c ∈ q ∨ c.flip ∈ p ∨ c.flip ∈ q →
        OnLines (dualEnds q) (dualEnds p) c := by
      intro c hc
      rcases hc with h | h | h | h
      · exact ⟨c.flip, by simp [mem_dualEnds, h], rfl⟩
      · exact ⟨c.flip, by simp [mem_dualEnds, h], rfl⟩
      · exact ⟨c, by simp [mem_dualEnds, h], rfl⟩
      · exact ⟨c, by simp [mem_dualEnds, h], rfl⟩
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩) | (⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩)
    · obtain ⟨c, hc⟩ := exists_cup_of_mem_cupsWord hz
      have hm := mem_of_cup_mem_cupsWord hz c hc
      simp only [Slice.whisker, hc, Generator.src, Generator.tgt, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> apply on <;> simp [TangleEnd.flip_flip, hm]
    · simp only [Generator.src, Generator.tgt, List.mem_append] at hb
      apply on
      tauto
    · obtain ⟨c, hc⟩ := exists_cap_of_mem_capsWord hz
      simp [Slice.whisker, hc, keep] at hk
    · obtain ⟨c, hc⟩ := exists_cup_of_mem_cupsWord hz
      have hm := mem_of_cup_mem_cupsWord hz c hc
      simp only [Slice.whisker, hc, Generator.src, Generator.tgt, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hb
      rw [mem_dualEnds] at hm
      rcases hb with rfl | rfl <;> apply on <;> simp [TangleEnd.flip_flip, hm]
    · simp only [Generator.src, Generator.tgt, List.mem_append] at hb
      apply on
      tauto
    · obtain ⟨c, hc⟩ := exists_cap_of_mem_capsWord hz
      simp [Slice.whisker, hc, keep] at hk

end Lyubashenko.Bichrome
