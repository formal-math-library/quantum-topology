import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Cut
import Mathlib.Data.Finset.Max

/-!
# Discs with a numbered rim

When the boundary vertices of a disc are numbered along the boundary, a chord cuts the numbers
into an interval and its complement, and a boundary edge without chords carries a triangle which
can be removed.
-/

namespace Canon.TriangleSurface

open Finset

variable {β : Type*} [LinearOrder β] {α : Type*} [DecidableEq α]

/-- Two numbers are next to each other in a finite set read cyclically. -/
def IsCyclicSide (S : Finset β) (a b : β) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ((∀ c ∈ S, c ≤ a ∨ b ≤ c) ∨ ∀ c ∈ S, a ≤ c ∧ c ≤ b)

/-- Above a number which is not the greatest there is a next one. -/
theorem exists_next {S : Finset β} {a d : β} (ha : a ∈ S) (hd : d ∈ S) (had : a < d) :
    ∃ b, b ≤ d ∧ IsCyclicSide S a b ∧ ∀ c ∈ S, c ≤ a ∨ b ≤ c := by
  have hne : (S.filter (a < ·)).Nonempty := ⟨d, mem_filter.2 ⟨hd, had⟩⟩
  obtain ⟨hb, hab⟩ := mem_filter.1 ((S.filter (a < ·)).min'_mem hne)
  have key : ∀ c ∈ S, c ≤ a ∨ (S.filter (a < ·)).min' hne ≤ c := fun c hc ↦
    (le_or_gt c a).imp_right fun h ↦ min'_le _ _ (mem_filter.2 ⟨hc, h⟩)
  exact ⟨_, min'_le _ _ (mem_filter.2 ⟨hd, had⟩), ⟨ha, hb, hab, Or.inl key⟩, key⟩

/-- Below a number which is not the least there is a previous one. -/
theorem exists_prev {S : Finset β} {c b : β} (hc : c ∈ S) (hb : b ∈ S) (hcb : c < b) :
    ∃ a, c ≤ a ∧ IsCyclicSide S a b ∧ ∀ x ∈ S, x ≤ a ∨ b ≤ x := by
  have hne : (S.filter (· < b)).Nonempty := ⟨c, mem_filter.2 ⟨hc, hcb⟩⟩
  obtain ⟨ha, hab⟩ := mem_filter.1 ((S.filter (· < b)).max'_mem hne)
  have key : ∀ x ∈ S, x ≤ (S.filter (· < b)).max' hne ∨ b ≤ x := fun x hx ↦
    (lt_or_ge x b).imp_left fun h ↦ le_max' _ _ (mem_filter.2 ⟨hx, h⟩)
  exact ⟨_, le_max' _ _ (mem_filter.2 ⟨hc, hcb⟩), ⟨ha, hb, hab, Or.inl key⟩, key⟩

/-- A property passed from each number to the next reaches every greater number. -/
theorem forall_ge_of_next {S : Finset β} {Q : β → Prop} {a : β} (ha : a ∈ S) (h₀ : Q a)
    (step : ∀ c d, IsCyclicSide S c d → (∀ x ∈ S, x ≤ c ∨ d ≤ x) → a ≤ c → Q c → Q d) :
    ∀ d ∈ S, a ≤ d → Q d := by
  intro d
  induction h : (S.filter (· < d)).card using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    intro hd had
    rcases had.eq_or_lt with rfl | had
    · exact h₀
    obtain ⟨c, hac, hs, hnext⟩ := exists_prev ha hd had
    refine step c d hs hnext hac (ih _ ?_ c rfl hs.1 hac)
    subst h
    refine card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨c, ?_, ?_⟩)
    · intro x hx
      obtain ⟨hx, hxc⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hx, hxc.trans hs.2.2.1⟩
    · exact mem_filter.2 ⟨hs.1, hs.2.2.1⟩
    · simp

/-- A number inserted between the first two numbers splits the side between them and leaves the
other sides. -/
theorem isCyclicSide_insert_iff {S : Finset β} {a q b o c d : β} (ha : a ∈ S) (hb : b ∈ S)
    (ho : o ∈ S) (haq : a < q) (hqb : q < b) (hbo : b < o) (hS : ∀ x ∈ S, x = a ∨ b ≤ x) :
    IsCyclicSide (insert q S) c d ↔
      c = a ∧ d = q ∨ c = q ∧ d = b ∨ IsCyclicSide S c d ∧ ¬ (c = a ∧ d = b) := by
  have hqS : q ∉ S := fun h ↦ by
    rcases hS q h with e | e
    exacts [haq.ne' e, hqb.not_ge e]
  refine ⟨fun ⟨hc, hd, hcd, hx⟩ ↦ ?_, ?_⟩
  · rcases mem_insert.1 hc with rfl | hc'
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      have hd' := (mem_insert.1 hd).resolve_left hcd.ne'
      have h₁ : b ≤ d := (hS d hd').resolve_left fun e ↦ (e ▸ hcd).not_gt haq
      rcases hx with hx | hx
      · exact ((hx b (mem_insert_of_mem hb)).resolve_left hqb.not_ge).antisymm h₁
      · exact absurd (hx a (mem_insert_of_mem ha)).1 haq.not_ge
    rcases mem_insert.1 hd with rfl | hd'
    · exact Or.inl ⟨(hS c hc').resolve_right fun e ↦ (e.trans hcd.le).not_gt hqb, rfl⟩
    refine Or.inr (Or.inr ⟨⟨hc', hd', hcd, hx.imp (fun hx x hx' ↦ hx x (mem_insert_of_mem hx'))
      fun hx x hx' ↦ hx x (mem_insert_of_mem hx')⟩, ?_⟩)
    rintro ⟨rfl, rfl⟩
    rcases hx with hx | hx
    · exact (hx q (mem_insert_self q S)).elim haq.not_ge hqb.not_ge
    · exact (hx o (mem_insert_of_mem ho)).2.not_gt hbo
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨hc, hd, hcd, hx⟩, hne⟩)
    · refine ⟨mem_insert_of_mem ha, mem_insert_self _ S, haq, Or.inl fun x hx ↦ ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact Or.inr le_rfl
      · exact (hS x hx).imp (fun e ↦ e.le) hqb.le.trans
    · refine ⟨mem_insert_self _ S, mem_insert_of_mem hb, hqb, Or.inl fun x hx ↦ ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact Or.inl le_rfl
      · exact (hS x hx).imp_left fun e ↦ e.le.trans haq.le
    refine ⟨mem_insert_of_mem hc, mem_insert_of_mem hd, hcd, ?_⟩
    rcases hx with hx | hx
    · refine Or.inl fun x hx' ↦ ?_
      rcases mem_insert.1 hx' with rfl | hx'
      · rcases hS c hc with rfl | h
        · have hbd : b ≤ d := (hS d hd).resolve_left hcd.ne'
          exact absurd ⟨rfl, ((hx b hb).resolve_left (haq.trans hqb).not_ge).antisymm hbd⟩ hne
        · exact Or.inl (hqb.le.trans h)
      · exact hx x hx'
    · refine Or.inr fun x hx' ↦ ?_
      rcases mem_insert.1 hx' with rfl | hx'
      · exact ⟨(hx a ha).1.trans haq.le, hqb.le.trans (hx b hb).2⟩
      · exact hx x hx'

variable {T : Finset (Finset α)} {S : Finset β} {v : β → α}

/-- The boundary of a set of triangles is numbered cyclically by a finite set. -/
structure IsLabelledRim (T : Finset (Finset α)) (S : Finset β) (v : β → α) : Prop where
  three_le : 3 ≤ S.card
  injOn : Set.InjOn v S
  boundary_iff : ∀ e, e ∈ boundary T ↔ ∃ a b, IsCyclicSide S a b ∧ e = {v a, v b}

namespace IsLabelledRim

variable (hl : IsLabelledRim T S v)
include hl

/-- A side gives a boundary edge. -/
theorem mem_boundary {a b : β} (h : IsCyclicSide S a b) : ({v a, v b} : Finset α) ∈ boundary T :=
  (hl.boundary_iff _).2 ⟨a, b, h, rfl⟩

/-- Equal pairs of labels come from equal pairs of numbers. -/
theorem eq_of_pair_eq {a b c d : β} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hcd : c < d) (h : ({v a, v b} : Finset α) = {v c, v d}) : a = c ∧ b = d := by
  have h₁ : v a ∈ ({v c, v d} : Finset α) := h ▸ mem_insert_self _ _
  have h₂ : v b ∈ ({v c, v d} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at h₁ h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd (hl.injOn ha hb (h₁.trans h₂.symm)) hab.ne
  · exact ⟨hl.injOn ha hc h₁, hl.injOn hb hd h₂⟩
  · obtain rfl := hl.injOn ha hd h₁
    obtain rfl := hl.injOn hb hc h₂
    exact absurd (hab.trans hcd) (lt_irrefl _)
  · exact absurd (hl.injOn ha hb (h₁.trans h₂.symm)) hab.ne

/-- Each number is on two sides; the boundary vertices are the labels. -/
theorem exists_two_sides {a : β} (ha : a ∈ S) :
    ∃ e f, e ∈ boundary T ∧ f ∈ boundary T ∧ e ≠ f ∧ v a ∈ e ∧ v a ∈ f := by
  have hne : S.Nonempty := ⟨a, ha⟩
  have hm := S.min'_mem hne
  have hM := S.max'_mem hne
  have hmM : S.min' hne < S.max' hne :=
    min'_lt_max'_of_card S (by have := hl.three_le; omega)
  have hclose : IsCyclicSide S (S.min' hne) (S.max' hne) :=
    ⟨hm, hM, hmM, Or.inr fun c hc ↦ ⟨S.min'_le c hc, S.le_max' c hc⟩⟩
  have third : ∃ c ∈ S, c ≠ S.min' hne ∧ c ≠ S.max' hne := by
    by_contra h
    push Not at h
    have : S ⊆ {S.min' hne, S.max' hne} := fun c hc ↦ by
      rcases eq_or_ne c (S.min' hne) with e | e
      · simp [e]
      · simp [h c hc e]
    have := (card_le_card this).trans card_le_two
    have := hl.three_le
    omega
  obtain ⟨c, hc, hcm, hcM⟩ := third
  have hmc := lt_of_le_of_ne (S.min'_le c hc) hcm.symm
  have hcM' := lt_of_le_of_ne (S.le_max' c hc) hcM
  have distinct : ∀ {x y z w : β}, IsCyclicSide S x y → IsCyclicSide S z w → (x ≠ z ∨ y ≠ w) →
      ({v x, v y} : Finset α) ≠ {v z, v w} := fun hxy hzw h e ↦ by
    obtain ⟨e₁, e₂⟩ := hl.eq_of_pair_eq hxy.1 hxy.2.1 hzw.1 hzw.2.1 hxy.2.2.1 hzw.2.2.1 e
    exact h.elim (· e₁) (· e₂)
  rcases eq_or_ne a (S.min' hne) with rfl | h₁
  · obtain ⟨b, hbc, hs, -⟩ := exists_next hm hc hmc
    exact ⟨_, _, hl.mem_boundary hs, hl.mem_boundary hclose,
      distinct hs hclose (Or.inr (hbc.trans_lt hcM').ne), by simp, by simp⟩
  rcases eq_or_ne a (S.max' hne) with rfl | h₂
  · obtain ⟨b, hcb, hs, -⟩ := exists_prev hc hM hcM'
    exact ⟨_, _, hl.mem_boundary hs, hl.mem_boundary hclose,
      distinct hs hclose (Or.inl (hmc.trans_le hcb).ne'), by simp, by simp⟩
  · obtain ⟨p, -, hp, -⟩ := exists_prev hm ha (lt_of_le_of_ne (S.min'_le a ha) h₁.symm)
    obtain ⟨n, -, hn, -⟩ := exists_next ha hM (lt_of_le_of_ne (S.le_max' a ha) h₂)
    exact ⟨_, _, hl.mem_boundary hp, hl.mem_boundary hn, distinct hp hn (Or.inl hp.2.2.1.ne),
      by simp, by simp⟩

/-- The boundary vertices are the labels. -/
theorem vertices_boundary : vertices (boundary T) = S.image v := by
  ext x
  rw [mem_vertices, mem_image]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨a, b, hs, rfl⟩ := (hl.boundary_iff e).1 he
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [⟨a, hs.1, rfl⟩, ⟨b, hs.2.1, rfl⟩]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨e, -, he, -, -, hae, -⟩ := hl.exists_two_sides ha
    exact ⟨e, he, hae⟩

end IsLabelledRim

/-- In a disc two sides at a vertex away from a cut lie on the same side of the cut. -/
theorem IsSplit.mem_edges_iff {Z A B : Finset (Finset α)} (h : IsSplit T Z A B) (hT : IsDisc T)
    (hA : IsDisc A) {x : α} (hx : x ∉ vertices Z) {e f : Finset α} (he : e ∈ boundary T)
    (hf : f ∈ boundary T) (hef : e ≠ f) (hxe : x ∈ e) (hxf : x ∈ f) :
    e ∈ edges A ↔ f ∈ edges A := by
  have key : ∀ e f, e ∈ boundary T → f ∈ boundary T → e ≠ f → x ∈ e → x ∈ f →
      e ∈ edges A → f ∈ edges A := by
    intro e f he hf hef hxe hxf heA
    by_contra hfA
    have hsub : (boundary A).filter (x ∈ ·) ⊆ ((boundary T).filter (x ∈ ·)).erase f := by
      intro d hd
      obtain ⟨hd, hxd⟩ := mem_filter.1 hd
      rw [h.boundary_left, mem_union, mem_inter] at hd
      rcases hd with ⟨hdA, hdT⟩ | hdZ
      · exact mem_erase.2 ⟨fun e ↦ hfA (e ▸ hdA), mem_filter.2 ⟨hdT, hxd⟩⟩
      · exact absurd (mem_vertices.2 ⟨d, hdZ, hxd⟩) hx
    have h₁ := card_le_card hsub
    have heA' : e ∈ boundary A := by
      rw [h.boundary_left]; exact mem_union_left _ (mem_inter.2 ⟨heA, he⟩)
    rw [card_erase_of_mem (mem_filter.2 ⟨hf, hxf⟩), hT.card_boundary_at x, hA.card_boundary_at x,
      if_pos (mem_vertices.2 ⟨e, he, hxe⟩), if_pos (mem_vertices.2 ⟨e, heA', hxe⟩)] at h₁
    omega
  exact ⟨key e f he hf hef hxe hxf, key f e hf he hef.symm hxf hxe⟩

/-- At an end of a cut exactly one of the two sides lies in each part. -/
theorem IsSplit.mem_edges_iff_not {A B : Finset (Finset α)} {d : Finset α}
    (h : IsSplit T {d} A B) (hT : IsDisc T) (hA : IsDisc A) {x : α} (hxd : x ∈ d)
    (hd : d ∉ boundary T) {e f : Finset α} (he : e ∈ boundary T) (hf : f ∈ boundary T)
    (hef : e ≠ f) (hxe : x ∈ e) (hxf : x ∈ f) : e ∈ edges A ↔ f ∉ edges A := by
  have hpair : (boundary T).filter (x ∈ ·) = {e, f} := by
    refine (eq_of_subset_of_card_le (by simp [insert_subset_iff, he, hf, hxe, hxf]) ?_).symm
    rw [card_pair hef, hT.card_boundary_at x, if_pos (mem_vertices.2 ⟨e, he, hxe⟩)]
  have hfil : (boundary A).filter (x ∈ ·) =
      insert d (({e, f} : Finset (Finset α)).filter (· ∈ edges A)) := by
    ext c
    rw [← hpair, h.boundary_left]
    simp only [mem_filter, mem_union, mem_inter, mem_singleton, mem_insert]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h₁, h₂⟩ | h₁, h₃⟩
      exacts [Or.inr ⟨⟨h₂, h₃⟩, h₁⟩, Or.inl h₁]
    · rintro (rfl | ⟨⟨h₂, h₃⟩, h₁⟩)
      exacts [⟨Or.inr rfl, hxd⟩, ⟨Or.inl ⟨h₁, h₂⟩, h₃⟩]
  have hcard := hA.card_boundary_at x
  rw [hfil, card_insert_of_notMem (by
    simp only [mem_filter, mem_insert, mem_singleton]
    rintro ⟨rfl | rfl, -⟩
    exacts [hd he, hd hf]), if_pos (mem_vertices.2 ⟨d, by
      rw [h.boundary_left]; exact mem_union_right _ (mem_singleton_self d), hxd⟩)] at hcard
  rw [filter_insert, filter_singleton] at hcard
  by_cases h₁ : e ∈ edges A <;> by_cases h₂ : f ∈ edges A <;> simp [h₁, h₂, hef] at hcard ⊢

/-- A chord cuts a disc with numbered rim into discs numbered by the two sides of the chord. -/
theorem IsLabelledRim.exists_chord_split (hl : IsLabelledRim T S v) (hT : IsDisc T) {a b : β}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hns : ¬ IsCyclicSide S a b)
    (he : ({v a, v b} : Finset α) ∈ edges T) :
    ∃ A B, IsDisc A ∧ IsDisc B ∧ A ∪ B = T ∧ A.card < T.card ∧ B.card < T.card ∧
      vertices A ∩ vertices B = {v a, v b} ∧
      IsLabelledRim A (S.filter fun c ↦ a ≤ c ∧ c ≤ b) v ∧
      IsLabelledRim B (S.filter fun c ↦ c ≤ a ∨ b ≤ c) v := by
  have hvab : v a ≠ v b := fun e ↦ hab.ne (hl.injOn ha hb e)
  have hd : ({v a, v b} : Finset α) ∉ boundary T := fun hd ↦ by
    obtain ⟨c, d, hs, hcd⟩ := (hl.boundary_iff _).1 hd
    obtain ⟨rfl, rfl⟩ := hl.eq_of_pair_eq ha hb hs.1 hs.2.1 hab hs.2.2.1 hcd
    exact hns hs
  have hvz : vertices ({({v a, v b} : Finset α)} : Finset (Finset α)) = {v a, v b} := by
    simp [vertices]
  have hend : ∀ x ∈ ({v a, v b} : Finset α), x ∈ vertices (boundary T) := fun x hx ↦ by
    rw [hl.vertices_boundary]
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [mem_image_of_mem v ha, mem_image_of_mem v hb]
  have hZ : IsCurve T {({v a, v b} : Finset α)} := by
    refine ⟨singleton_subset_iff.2 (mem_sdiff.2 ⟨he, hd⟩), singleton_nonempty _, ?_, ?_⟩
    · intro x hx y hy
      rw [mem_singleton] at hx hy
      subst hx hy
      exact Relation.ReflTransGen.refl
    · intro x hx
      rw [hvz] at hx
      rw [if_pos (hend x hx), filter_singleton, if_pos hx, card_singleton]
  obtain ⟨A, B, hs, hA, hB, -⟩ := hT.exists_split_arc hZ fun h ↦ Finset.disjoint_left.1 h
    (hvz.symm ▸ mem_insert_self (v a) _) (hend _ (mem_insert_self _ _))
  -- consecutive sides away from the ends of the chord lie in the same part
  have hrun : ∀ X Y, IsSplit T {({v a, v b} : Finset α)} X Y → IsDisc X →
      ∀ lo n c d hi, IsCyclicSide S lo n → (∀ x ∈ S, x ≤ lo ∨ n ≤ x) →
      IsCyclicSide S c d → (∀ x ∈ S, x ≤ c ∨ d ≤ x) → lo ≤ c → d ≤ hi →
      (∀ x ∈ S, lo < x → x < hi → x ≠ a ∧ x ≠ b) →
      (({v c, v d} : Finset α) ∈ edges X ↔ {v lo, v n} ∈ edges X) := by
    intro X Y hXY hX lo n c d hi hlon hn hcd hnext hloc hdhi hfree
    suffices hQ : ∀ d' ∈ S, n ≤ d' → d' ≤ hi → ∀ c', IsCyclicSide S c' d' →
        (∀ x ∈ S, x ≤ c' ∨ d' ≤ x) →
        (({v c', v d'} : Finset α) ∈ edges X ↔ {v lo, v n} ∈ edges X) by
      refine hQ d hcd.2.1 ?_ hdhi c hcd hnext
      exact (hn d hcd.2.1).resolve_left (hloc.trans_lt hcd.2.2.1).not_ge
    refine forall_ge_of_next hlon.2.1 ?_ ?_
    · intro _ c' hc' hc'next
      have h : c' = lo := by
        rcases hn c' hc'.1 with h | h
        · exact h.antisymm ((hc'next lo hlon.1).resolve_right hlon.2.2.1.not_ge)
        · exact absurd hc'.2.2.1 h.not_gt
      rw [h]
    · intro p q hpq hpqn hnp ih hqb c' hc' hc'next
      obtain rfl : c' = p := le_antisymm ((hpqn c' hc'.1).resolve_right hc'.2.2.1.not_ge)
        ((hc'next p hpq.1).resolve_right hpq.2.2.1.not_ge)
      obtain ⟨o, -, hop, hon⟩ := exists_prev hlon.1 hpq.1 (hlon.2.2.1.trans_le hnp)
      rw [← ih (hpq.2.2.1.le.trans hqb) o hop hon]
      obtain ⟨hxa, hxb⟩ := hfree c' hc'.1 (hlon.2.2.1.trans_le hnp) (hpq.2.2.1.trans_le hqb)
      refine hXY.mem_edges_iff hT hX (x := v c') ?_ (hl.mem_boundary hc') (hl.mem_boundary hop)
        ?_ (by simp) (by simp)
      · rw [hvz]
        simp only [mem_insert, mem_singleton]
        rintro (h | h)
        exacts [hxa (hl.injOn hc'.1 ha h), hxb (hl.injOn hc'.1 hb h)]
      · exact fun h ↦ hop.2.2.1.ne'
          (hl.eq_of_pair_eq hc'.1 hc'.2.1 hop.1 hop.2.1 hc'.2.2.1 hop.2.2.1 h).1
  have hne : S.Nonempty := ⟨a, ha⟩
  set m := S.min' hne
  set M := S.max' hne
  have hma : m ≤ a := S.min'_le a ha
  have hbM : b ≤ M := S.le_max' b hb
  have hmM : IsCyclicSide S m M := ⟨S.min'_mem hne, S.max'_mem hne, hma.trans_lt
    (hab.trans_le hbM), Or.inr fun c hc ↦ ⟨S.min'_le c hc, S.le_max' c hc⟩⟩
  have hnclose : ¬ (m = a ∧ M = b) := fun h ↦ hns (h.1 ▸ h.2 ▸ hmM)
  have hconsec : ¬ ∀ x ∈ S, x ≤ a ∨ b ≤ x := fun h ↦ hns ⟨ha, hb, hab, Or.inl h⟩
  push Not at hconsec
  obtain ⟨i, hi, hai, hib⟩ := hconsec
  obtain ⟨n, hni, han, hn⟩ := exists_next ha hi hai
  have hnb : n < b := hni.trans_lt hib
  wlog hA' : ({v a, v n} : Finset α) ∈ edges A generalizing A B with H
  · refine H B A hs.symm hB hA ?_
    have h := mem_edges.1 (boundary_subset_edges (hl.mem_boundary han))
    obtain ⟨hc, u, hu, heu⟩ := h
    rw [← hs.union_eq, mem_union] at hu
    exact hu.elim (fun hu ↦ absurd (mem_edges.2 ⟨hc, u, hu, heu⟩) hA')
      fun hu ↦ mem_edges.2 ⟨hc, u, hu, heu⟩
  have hinner : ∀ c d, IsCyclicSide S c d → (∀ x ∈ S, x ≤ c ∨ d ≤ x) → a ≤ c → d ≤ b →
      ({v c, v d} : Finset α) ∈ edges A := fun c d hcd hnx hac hdb ↦
    (hrun A B hs hA a n c d b han hn hcd hnx hac hdb fun x _ h₁ h₂ ↦ ⟨h₁.ne', h₂.ne⟩).2 hA'
  -- outer sides
  have hclose : ∀ c d, IsCyclicSide S c d → (∀ x ∈ S, x ≤ c ∨ d ≤ x) → d ≤ a ∨ b ≤ c →
      (({v c, v d} : Finset α) ∈ edges A ↔ {v m, v M} ∈ edges A) := by
    intro c d hcd hnx h
    rcases h with h | h
    · have hmc : m ≤ c := S.min'_le c hcd.1
      have hma' : m < a := hmc.trans_lt (hcd.2.2.1.trans_le h)
      obtain ⟨n', -, hn', hn'x⟩ := exists_next hmM.1 ha hma'
      rw [hrun A B hs hA m n' c d a hn' hn'x hcd hnx hmc h
        fun x _ _ h₂ ↦ ⟨h₂.ne, (h₂.trans hab).ne⟩]
      refine hs.mem_edges_iff hT hA (x := v m) ?_ (hl.mem_boundary hn') (hl.mem_boundary hmM) ?_
        (by simp) (by simp)
      · rw [hvz]
        simp only [mem_insert, mem_singleton]
        rintro (e | e)
        exacts [hma'.ne (hl.injOn hmM.1 ha e), (hma'.trans hab).ne (hl.injOn hmM.1 hb e)]
      · intro e
        have e₂ := (hl.eq_of_pair_eq hn'.1 hn'.2.1 hmM.1 hmM.2.1 hn'.2.2.1 hmM.2.2.1 e).2
        exact ((hn'x a ha).resolve_left hma'.not_ge).trans_lt (hab.trans_le hbM) |>.ne e₂
    · have hdM : d ≤ M := S.le_max' d hcd.2.1
      have hbM' : b < M := h.trans_lt (hcd.2.2.1.trans_le hdM)
      obtain ⟨n', -, hn', hn'x⟩ := exists_next hb hmM.2.1 hbM'
      obtain ⟨p, hbp, hp, hpx⟩ := exists_prev hb hmM.2.1 hbM'
      have hfree : ∀ x ∈ S, b < x → x < M → x ≠ a ∧ x ≠ b :=
        fun x _ h₁ _ ↦ ⟨(hab.trans h₁).ne', h₁.ne'⟩
      rw [hrun A B hs hA b n' c d M hn' hn'x hcd hnx h hdM hfree,
        ← hrun A B hs hA b n' p M M hn' hn'x hp hpx hbp le_rfl hfree]
      refine hs.mem_edges_iff hT hA (x := v M) ?_ (hl.mem_boundary hp) (hl.mem_boundary hmM) ?_
        (by simp) (by simp)
      · rw [hvz]
        simp only [mem_insert, mem_singleton]
        rintro (e | e)
        exacts [(hab.trans hbM').ne' (hl.injOn hmM.2.1 ha e), hbM'.ne' (hl.injOn hmM.2.1 hb e)]
      · intro e
        have e₁ := (hl.eq_of_pair_eq hp.1 hp.2.1 hmM.1 hmM.2.1 hp.2.2.1 hmM.2.2.1 e).1
        exact ((hma.trans_lt hab).trans_le hbp).ne' e₁
  have hmMA : ({v m, v M} : Finset α) ∉ edges A := by
    rcases hma.eq_or_lt with h | h
    · refine (hs.mem_edges_iff_not hT hA (x := v a) (by simp) hd (hl.mem_boundary han)
        (hl.mem_boundary hmM) ?_ (by simp) (by simp [h])).1 hA'
      intro e
      exact (hnb.trans_le hbM).ne
        (hl.eq_of_pair_eq han.1 han.2.1 hmM.1 hmM.2.1 han.2.2.1 hmM.2.2.1 e).2
    · obtain ⟨p, -, hp, hpx⟩ := exists_prev hmM.1 ha h
      rw [← hclose p a hp hpx (Or.inl le_rfl)]
      refine (hs.mem_edges_iff_not hT hA (x := v a) (by simp) hd (hl.mem_boundary han)
        (hl.mem_boundary hp) ?_ (by simp) (by simp)).1 hA'
      intro e
      exact hp.2.2.1.ne (hl.eq_of_pair_eq han.1 han.2.1 hp.1 hp.2.1 han.2.2.1 hp.2.2.1 e).1.symm
  have hzone : ∀ c d, IsCyclicSide S c d → (∀ x ∈ S, x ≤ c ∨ d ≤ x) →
      a ≤ c ∧ d ≤ b ∨ d ≤ a ∨ b ≤ c := by
    intro c d hcd hnx
    rcases hnx a ha with h | h
    · rcases hnx b hb with h' | h'
      exacts [Or.inr (Or.inr h'), Or.inl ⟨h, h'⟩]
    · exact Or.inr (Or.inl h)
  have hB' : ∀ c d, IsCyclicSide S c d →
      (({v c, v d} : Finset α) ∈ edges B ↔ ({v c, v d} : Finset α) ∉ edges A) := by
    intro c d hcd
    refine ⟨fun h₁ h₂ ↦ ?_, fun h₂ ↦ ?_⟩
    · have h := mem_inter.2 ⟨h₂, h₁⟩
      rw [hs.edges_inter, mem_singleton] at h
      exact hd (h ▸ hl.mem_boundary hcd)
    · obtain ⟨hc, u, hu, heu⟩ := mem_edges.1 (boundary_subset_edges (hl.mem_boundary hcd))
      rw [← hs.union_eq, mem_union] at hu
      exact hu.elim (fun hu ↦ absurd (mem_edges.2 ⟨hc, u, hu, heu⟩) h₂)
        fun hu ↦ mem_edges.2 ⟨hc, u, hu, heu⟩
  have hside : ∀ c d, IsCyclicSide S c d →
      (({v c, v d} : Finset α) ∈ edges A ↔ (∀ x ∈ S, x ≤ c ∨ d ≤ x) ∧ a ≤ c ∧ d ≤ b) := by
    intro c d hcd
    refine ⟨fun h ↦ ?_, fun h ↦ hinner c d hcd h.1 h.2.1 h.2.2⟩
    rcases hcd.2.2.2 with hx | hx
    · rcases hzone c d hcd hx with hz | hz
      · exact ⟨hx, hz⟩
      · exact absurd ((hclose c d hcd hx hz).1 h) hmMA
    · have e₁ : c = m := ((hx m hmM.1).1).antisymm (S.min'_le c hcd.1)
      have e₂ : d = M := (S.le_max' d hcd.2.1).antisymm (hx M hmM.2.1).2
      exact absurd (e₁ ▸ e₂ ▸ h) hmMA
  refine ⟨A, B, hA, hB, hs.union_eq, ?_, ?_, hs.vertices_inter.trans hvz, ?_, ?_⟩
  · rw [← hs.union_eq, card_union_of_disjoint hs.disjoint]
    exact Nat.lt_add_of_pos_right (card_pos.2 hs.connected_right.1)
  · rw [← hs.union_eq, card_union_of_disjoint hs.disjoint]
    exact Nat.lt_add_of_pos_left (card_pos.2 hs.connected_left.1)
  · have haI : a ∈ S.filter fun c ↦ a ≤ c ∧ c ≤ b := mem_filter.2 ⟨ha, le_rfl, hab.le⟩
    have hbI : b ∈ S.filter fun c ↦ a ≤ c ∧ c ≤ b := mem_filter.2 ⟨hb, hab.le, le_rfl⟩
    refine ⟨?_, hl.injOn.mono (coe_subset.2 (filter_subset _ _)), fun e ↦ ?_⟩
    · rw [Nat.succ_le_iff, two_lt_card_iff]
      exact ⟨a, i, b, haI, mem_filter.2 ⟨hi, hai.le, hib.le⟩, hbI, hai.ne, hab.ne, hib.ne⟩
    rw [hs.boundary_left, mem_union, mem_inter, mem_singleton, hl.boundary_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨heA, c, d, hcd, rfl⟩ | rfl)
      · obtain ⟨hx, h₁, h₂⟩ := (hside c d hcd).1 heA
        exact ⟨c, d, ⟨mem_filter.2 ⟨hcd.1, h₁, hcd.2.2.1.le.trans h₂⟩,
          mem_filter.2 ⟨hcd.2.1, h₁.trans hcd.2.2.1.le, h₂⟩, hcd.2.2.1,
          Or.inl fun x hx' ↦ hx x (mem_filter.1 hx').1⟩, rfl⟩
      · exact ⟨a, b, ⟨haI, hbI, hab, Or.inr fun x hx ↦ (mem_filter.1 hx).2⟩, rfl⟩
    · rintro ⟨c, d, ⟨hc, hd', hcd, hx | hx⟩, rfl⟩
      · obtain ⟨hc, hac, hcb⟩ := mem_filter.1 hc
        obtain ⟨hd', had, hdb⟩ := mem_filter.1 hd'
        have hx' : ∀ x ∈ S, x ≤ c ∨ d ≤ x := by
          intro x hxS
          rcases le_total x a with h | h
          · exact Or.inl (h.trans hac)
          rcases le_total b x with h' | h'
          · exact Or.inr (hdb.trans h')
          exact hx x (mem_filter.2 ⟨hxS, h, h'⟩)
        exact Or.inl ⟨hinner c d ⟨hc, hd', hcd, Or.inl hx'⟩ hx' hac hdb,
          c, d, ⟨hc, hd', hcd, Or.inl hx'⟩, rfl⟩
      · rw [(hx a haI).1.antisymm (mem_filter.1 hc).2.1,
          (mem_filter.1 hd').2.2.antisymm (hx b hbI).2]
        exact Or.inr rfl
  · have haO : a ∈ S.filter fun c ↦ c ≤ a ∨ b ≤ c := mem_filter.2 ⟨ha, Or.inl le_rfl⟩
    have hbO : b ∈ S.filter fun c ↦ c ≤ a ∨ b ≤ c := mem_filter.2 ⟨hb, Or.inr le_rfl⟩
    have hmO : m ∈ S.filter fun c ↦ c ≤ a ∨ b ≤ c := mem_filter.2 ⟨hmM.1, Or.inl hma⟩
    have hMO : M ∈ S.filter fun c ↦ c ≤ a ∨ b ≤ c := mem_filter.2 ⟨hmM.2.1, Or.inr hbM⟩
    refine ⟨?_, hl.injOn.mono (coe_subset.2 (filter_subset _ _)), fun e ↦ ?_⟩
    · rw [Nat.succ_le_iff, two_lt_card_iff]
      rcases hma.eq_or_lt with h | h
      · have hbM' : b < M := hbM.lt_of_ne fun e ↦ hnclose ⟨h, e.symm⟩
        exact ⟨a, b, M, haO, hbO, hMO, hab.ne, (hab.trans hbM').ne, hbM'.ne⟩
      · exact ⟨m, a, b, hmO, haO, hbO, h.ne, (h.trans hab).ne, hab.ne⟩
    rw [hs.boundary_right, mem_union, mem_inter, mem_singleton, hl.boundary_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨heB, c, d, hcd, rfl⟩ | rfl)
      · have hnA := (hB' c d hcd).1 heB
        rcases hcd.2.2.2 with hx | hx
        · rcases hzone c d hcd hx with hz | hz
          · exact absurd ((hside c d hcd).2 ⟨hx, hz⟩) hnA
          · refine ⟨c, d, ⟨mem_filter.2 ⟨hcd.1, ?_⟩, mem_filter.2 ⟨hcd.2.1, ?_⟩, hcd.2.2.1,
              Or.inl fun x hx' ↦ hx x (mem_filter.1 hx').1⟩, rfl⟩
            · exact hz.imp (hcd.2.2.1.le.trans) id
            · exact hz.imp id fun h ↦ h.trans hcd.2.2.1.le
        · exact ⟨c, d, ⟨mem_filter.2 ⟨hcd.1, Or.inl (hx a ha).1⟩,
            mem_filter.2 ⟨hcd.2.1, Or.inr (hx b hb).2⟩, hcd.2.2.1,
            Or.inr fun x hx' ↦ hx x (mem_filter.1 hx').1⟩, rfl⟩
      · refine ⟨a, b, ⟨haO, hbO, hab, Or.inl fun x hx ↦ (mem_filter.1 hx).2⟩, rfl⟩
    · rintro ⟨c, d, ⟨hc, hd', hcd, hx | hx⟩, rfl⟩
      · obtain ⟨hc, hc'⟩ := mem_filter.1 hc
        obtain ⟨hd', hd''⟩ := mem_filter.1 hd'
        rcases hx a haO with h | h
        · rcases hx b hbO with h' | h'
          · have hx' : ∀ x ∈ S, x ≤ c ∨ d ≤ x := fun x hxS ↦ by
              rcases le_total x b with h₁ | h₁
              · exact Or.inl (h₁.trans h')
              · exact hx x (mem_filter.2 ⟨hxS, Or.inr h₁⟩)
            refine Or.inl ⟨(hB' c d ⟨hc, hd', hcd, Or.inl hx'⟩).2 fun hA₁ ↦ ?_, c, d,
              ⟨hc, hd', hcd, Or.inl hx'⟩, rfl⟩
            exact absurd ((hside c d ⟨hc, hd', hcd, Or.inl hx'⟩).1 hA₁).2.2
              (h'.trans_lt hcd).not_ge
          · have e₁ : c = a := (hc'.resolve_right fun h₂ ↦
              absurd (h₂.trans_lt (hcd.trans_le h')) (lt_irrefl b)).antisymm h
            have e₂ : d = b := h'.antisymm (hd''.resolve_left fun h₂ ↦
              absurd ((h.trans_lt hcd).trans_le h₂) (lt_irrefl a))
            rw [e₁, e₂]
            exact Or.inr rfl
        · have hx' : ∀ x ∈ S, x ≤ c ∨ d ≤ x := fun x hxS ↦ by
            rcases le_total a x with h₁ | h₁
            · exact Or.inr (h.trans h₁)
            · exact hx x (mem_filter.2 ⟨hxS, Or.inl h₁⟩)
          refine Or.inl ⟨(hB' c d ⟨hc, hd', hcd, Or.inl hx'⟩).2 fun hA₁ ↦ ?_, c, d,
            ⟨hc, hd', hcd, Or.inl hx'⟩, rfl⟩
          exact absurd ((hside c d ⟨hc, hd', hcd, Or.inl hx'⟩).1 hA₁).2.1
            (hcd.trans_le h).not_ge
      · have e₁ : c = m := ((hx m hmO).1).antisymm (S.min'_le c (mem_filter.1 hc).1)
        have e₂ : d = M := (S.le_max' d (mem_filter.1 hd').1).antisymm (hx M hMO).2
        rw [e₁, e₂]
        exact Or.inl ⟨(hB' m M hmM).2 hmMA, m, M, hmM, rfl⟩

/-- The triangle on a side whose apex is not on the rim may be removed, leaving a disc. -/
theorem IsLabelledRim.erase_ear (hl : IsLabelledRim T S v) (hT : IsDisc T) {a b : β}
    (hab : IsCyclicSide S a b) {w : α} (htT : ({v a, v b, w} : Finset α) ∈ T)
    (hwS : w ∉ S.image v) :
    IsDisc (T.erase {v a, v b, w}) ∧
      boundary (T.erase {v a, v b, w}) =
        insert {v a, w} (insert {w, v b} ((boundary T).erase {v a, v b})) ∧
      ∀ s ∈ T.erase {v a, v b, w},
        s ∩ {v a, v b, w} ⊆ {v a, w} ∨ s ∩ {v a, v b, w} ⊆ {w, v b} := by
  have hvab : v a ≠ v b := fun e ↦ hab.2.2.1.ne (hl.injOn hab.1 hab.2.1 e)
  have hbd := hl.mem_boundary hab
  have hdeg := (TriangleSurface.mem_boundary.1 hbd).2
  have hsub : ({v a, v b} : Finset α) ⊆ {v a, v b, w} := by simp [insert_subset_iff]
  have hwa : w ≠ v a := fun e ↦ hwS (mem_image.2 ⟨a, hab.1, e.symm⟩)
  have hwb : w ≠ v b := fun e ↦ hwS (mem_image.2 ⟨b, hab.2.1, e.symm⟩)
  have hea : ({v a, w} : Finset α) ∈ edges T :=
    mem_edges.2 ⟨card_pair hwa.symm, _, htT, by simp [insert_subset_iff]⟩
  have heb : ({w, v b} : Finset α) ∈ edges T :=
    mem_edges.2 ⟨card_pair hwb, _, htT, by simp [insert_subset_iff]⟩
  have hwV : w ∉ vertices (boundary T) := by rwa [hl.vertices_boundary]
  have hne : ({v a, w} : Finset α) ≠ {w, v b} := fun e ↦ by
    have : v a ∈ ({w, v b} : Finset α) := e ▸ mem_insert_self _ _
    simp [hwa.symm, hvab] at this
  have hend : ∀ {x}, x ∈ ({v a, v b} : Finset α) → x ∈ vertices (boundary T) :=
    fun {x} hx ↦ mem_vertices.2 ⟨_, hbd, hx⟩
  set Z : Finset (Finset α) := {{v a, w}, {w, v b}} with hZdef
  have hvz : vertices Z = {v a, v b, w} := by
    ext x; simp [hZdef, vertices]; tauto
  have hint : ∀ e ∈ Z, e ∈ interior T := by
    intro e he
    simp only [hZdef, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    exacts [mem_interior_of_mem hea (v := w) (by simp) hwV,
      mem_interior_of_mem heb (v := w) (by simp) hwV]
  have hZ : IsCurve T Z := by
    refine ⟨hint, insert_nonempty _ _, fun e he f hf ↦ ?_, fun x hx ↦ ?_⟩
    · refine Relation.ReflTransGen.single ⟨he, hf, w, ?_⟩
      simp only [hZdef, mem_insert, mem_singleton] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp
    · rw [hvz] at hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [if_pos (hend (mem_insert_self _ _))]
        simp [hZdef, filter_insert, filter_singleton, hwa.symm, hvab]
      · rw [if_pos (hend (mem_insert_of_mem (mem_singleton_self _)))]
        simp [hZdef, filter_insert, filter_singleton, hwb.symm, hvab.symm]
      · rw [if_neg hwV]
        simp [hZdef, filter_insert, filter_singleton, hne]
  obtain ⟨A, B, hs, hA, hB, -⟩ := hT.exists_split_arc hZ fun h ↦ Finset.disjoint_left.1 h
    (hvz.symm ▸ mem_insert_self (v a) _) (hend (mem_insert_self _ _))
  wlog htA : ({v a, v b, w} : Finset α) ∈ A generalizing A B with H
  · refine H B A hs.symm hB hA ?_
    rw [← hs.union_eq, mem_union] at htT
    exact htT.resolve_left htA
  have hside : ∀ e, e.card = 2 → e ⊆ {v a, v b, w} → degree A e = 1 := by
    intro e he2 het
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he2
    have hA' : ∀ e, e ⊆ {v a, v b, w} → e.card = 2 → e ∈ boundary T ∨ e ∈ Z →
        degree A e = 1 := by
      intro e h₁ h₂ h₃
      refine (TriangleSurface.mem_boundary.1 ?_).2
      rw [hs.boundary_left, mem_union, mem_inter]
      exact h₃.imp (fun h ↦ ⟨mem_edges.2 ⟨h₂, _, htA, h₁⟩, h⟩) id
    refine hA' _ het he2 ?_
    have hp := het (mem_insert_self p {q})
    have hq := het (mem_insert_of_mem (mem_singleton_self q))
    simp only [mem_insert, mem_singleton] at hp hq
    simp only [hZdef, mem_insert, mem_singleton]
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hpq
        | exact Or.inl hbd
        | exact Or.inl (pair_comm (v a) (v b) ▸ hbd)
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inl (pair_comm _ _))
        | exact Or.inr (Or.inr rfl)
        | exact Or.inr (Or.inr (pair_comm _ _))
  have hA1 : A = {{v a, v b, w}} := eq_singleton_iff_unique_mem.2 ⟨htA, fun s hs' ↦ by
    induction hA.connected.2 _ htA s hs' with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, hy, e, he, -, hex, hey⟩ := hxy
      obtain rfl := ih hx
      exact card_le_one.1 (hside e (mem_edges.1 he).1 hex).le _ (mem_filter.2 ⟨hy, hey⟩) _
        (mem_filter.2 ⟨htA, hex⟩)⟩
  have hBeq : B = T.erase {v a, v b, w} := by
    rw [← hs.union_eq, hA1, union_comm, erase_union_distrib, erase_singleton, union_empty,
      erase_eq_of_notMem]
    exact disjoint_left.1 hs.disjoint htA
  refine ⟨hBeq ▸ hB, ?_, fun s hs' ↦ ?_⟩
  · rw [← hBeq, hs.boundary_right]
    ext e
    simp only [hZdef, mem_union, mem_inter, mem_insert, mem_singleton, mem_erase]
    refine ⟨?_, ?_⟩
    · rintro (⟨heB, he⟩ | h)
      · refine Or.inr (Or.inr ⟨fun e' ↦ ?_, he⟩)
        subst e'
        obtain ⟨-, u, hu, heu⟩ := mem_edges.1 heB
        have : u = {v a, v b, w} := by
          refine card_le_one.1 hdeg.le _ (mem_filter.2 ⟨?_, heu⟩) _ (mem_filter.2 ⟨htT, hsub⟩)
          rw [← hs.union_eq]; exact mem_union_right _ hu
        exact disjoint_left.1 hs.disjoint htA (this ▸ hu)
      · exact h.elim Or.inl fun h ↦ Or.inr (Or.inl h)
    · rintro (h | h | ⟨hne', he⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · refine Or.inl ⟨?_, he⟩
        obtain ⟨h2, u, hu, heu⟩ := mem_edges.1 (boundary_subset_edges he)
        rw [← hs.union_eq, mem_union, hA1, mem_singleton] at hu
        rcases hu with rfl | hu
        · exfalso
          have hemA : e ∈ boundary A := TriangleSurface.mem_boundary.2
            ⟨mem_edges.2 ⟨h2, _, htA, heu⟩, hside e h2 heu⟩
          obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 h2
          have hp := heu (mem_insert_self p {q})
          have hq := heu (mem_insert_of_mem (mem_singleton_self q))
          simp only [mem_insert, mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
            first
              | exact hpq rfl
              | exact hne' rfl
              | exact hne' (pair_comm _ _)
              | exact hwV (mem_vertices.2 ⟨_, he, mem_insert_self _ _⟩)
              | exact hwV (mem_vertices.2 ⟨_, he, mem_insert_of_mem (mem_singleton_self _)⟩)
        · exact mem_edges.2 ⟨h2, u, hu, heu⟩
  · obtain ⟨hne', hs'⟩ := mem_erase.1 hs'
    by_cases hva : v a ∈ s
    · refine Or.inl fun x hx ↦ ?_
      obtain ⟨hxs, hx⟩ := mem_inter.1 hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · refine absurd ?_ hne'
        exact card_le_one.1 hdeg.le _ (mem_filter.2 ⟨hs', by simp [insert_subset_iff, hva, hxs]⟩) _
          (mem_filter.2 ⟨htT, hsub⟩)
      · exact Or.inr rfl
    · refine Or.inr fun x hx ↦ ?_
      obtain ⟨hxs, hx⟩ := mem_inter.1 hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      exacts [absurd hxs hva, Or.inr rfl, Or.inl rfl]


/-- Without chords the triangle at a boundary edge has its third vertex inside, and the rest is a
disc. -/
theorem IsLabelledRim.exists_ear (hl : IsLabelledRim T S v) (hT : IsDisc T) {a b : β}
    (hab : IsCyclicSide S a b) (hcard : T.card ≠ 1)
    (hchord : ∀ c ∈ S, ∀ d ∈ S, c < d → ({v c, v d} : Finset α) ∈ edges T →
      IsCyclicSide S c d) :
    ∃ w, w ∉ S.image v ∧ ({v a, v b, w} : Finset α) ∈ T ∧
      IsDisc (T.erase {v a, v b, w}) ∧
      boundary (T.erase {v a, v b, w}) =
        insert {v a, w} (insert {w, v b} ((boundary T).erase {v a, v b})) ∧
      ∀ s ∈ T.erase {v a, v b, w},
        s ∩ {v a, v b, w} ⊆ {v a, w} ∨ s ∩ {v a, v b, w} ⊆ {w, v b} := by
  have hvab : v a ≠ v b := fun e ↦ hab.2.2.1.ne (hl.injOn hab.1 hab.2.1 e)
  have hbd := hl.mem_boundary hab
  obtain ⟨hbe, hdeg⟩ := TriangleSurface.mem_boundary.1 hbd
  obtain ⟨t, ht⟩ := card_eq_one.1 hdeg
  obtain ⟨htT, hsub⟩ := mem_filter.1 (ht.symm ▸ mem_singleton_self t : t ∈ _)
  obtain ⟨w, hw⟩ : ∃ w, t \ {v a, v b} = {w} := card_eq_one.1 (by
    rw [card_sdiff_of_subset hsub, hT.card_eq t htT, card_pair hvab])
  have hwt : w ∈ t ∧ w ∉ ({v a, v b} : Finset α) :=
    mem_sdiff.1 (hw.symm ▸ mem_singleton_self w : w ∈ _)
  have hwa : w ≠ v a := fun e ↦ hwt.2 (by simp [e])
  have hwb : w ≠ v b := fun e ↦ hwt.2 (by simp [e])
  obtain rfl : t = {v a, v b, w} := by
    rw [← sdiff_union_of_subset hsub, hw]
    ext x; simp; tauto
  have hea : ({v a, w} : Finset α) ∈ edges T :=
    mem_edges.2 ⟨card_pair hwa.symm, _, htT, by simp [insert_subset_iff]⟩
  have heb : ({w, v b} : Finset α) ∈ edges T :=
    mem_edges.2 ⟨card_pair hwb, _, htT, by simp [insert_subset_iff]⟩
  have hwS : w ∉ S.image v := fun hw' ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hw'
    have side : ∀ x ∈ S, v c ≠ v x → ({v c, v x} : Finset α) ∈ edges T →
        ({v c, v x} : Finset α) ∈ boundary T := by
      intro x hx hne he
      rcases lt_trichotomy c x with h | h | h
      · exact hl.mem_boundary (hchord c hc x hx h he)
      · exact absurd (congrArg v h) hne
      · rw [pair_comm] at he ⊢
        exact hl.mem_boundary (hchord x hx c hc h he)
    have h₁ := TriangleSurface.mem_boundary.1 (side a hab.1 hwa (pair_comm (v a) (v c) ▸ hea))
    have h₂ := TriangleSurface.mem_boundary.1 (side b hab.2.1 hwb heb)
    refine hcard (card_eq_one.2 ⟨{v a, v b, v c}, eq_singleton_iff_unique_mem.2
      ⟨htT, fun s hs ↦ ?_⟩⟩)
    induction hT.connected.2 _ htT s hs with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, hy, e, he, -, hex, hey⟩ := hxy
      have ih' : x = {v a, v b, v c} := ih hx
      subst ih'
      have he2 := (mem_edges.1 he).1
      have hdeg1 : degree T e = 1 := by
        obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he2
        have hp := hex (mem_insert_self p {q})
        have hq := hex (mem_insert_of_mem (mem_singleton_self q))
        simp only [mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          first
            | exact absurd rfl hpq
            | exact hdeg
            | exact pair_comm (v a) (v b) ▸ hdeg
            | exact h₁.2
            | exact pair_comm (v c) (v a) ▸ h₁.2
            | exact h₂.2
            | exact pair_comm (v c) (v b) ▸ h₂.2
      exact card_le_one.1 hdeg1.le _ (mem_filter.2 ⟨hy, hey⟩) _ (mem_filter.2 ⟨htT, hex⟩)
  exact ⟨w, hwS, htT, hl.erase_ear hT hab htT hwS⟩

end Canon.TriangleSurface
