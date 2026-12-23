/-
An immersed disc with a new chord of any length between two vertices of its rim.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Criterion
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Collar
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Discs with a chord

Two vertices of the rim of an immersed disc with different images are joined by a new chord of
any positive number of inner vertices.  Each side of the chord is filled by two rows of triangles
on new vertices beside its rim and a cone over them; the two sides form an immersed disc with the
old word on its rim.

## Main definitions

* `strip q c l`: the two rows of triangles beside a list and the fan over them.

## Main results

* `disc_strip`: the filling of a cycle is a disc.
* `disc_union_strip`: a disc with the filling of a cycle attached along a common path is a disc.
* `isImmersed_id_strip`: a filling has no edge between members of the cycle but its sides.
* `exists_chordDiscs`: the immersed disc with a chord.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U : Type*}

/-- The pairs of a list with one more member. -/
theorem pairs_concat (L : List U) (g h : U) :
    pairs (L ++ [g] ++ [h]) = pairs (L ++ [g]) ++ [(g, h)] := by
  rw [List.append_assoc, List.singleton_append, pairs_append_cons]
  rfl

variable [DecidableEq U]

/-- The three triangles at one side `p`: two beside it and one under the apex `c`. -/
def block (q : U → U) (c : U) (p : U × U) : Finset (Finset U) :=
  {{p.1, p.2, q p.1}, {q p.1, p.2, q p.2}, {c, q p.1, q p.2}}

/-- The triangles beside the pairs of a list, on the vertices `q`, with the fan at `c`. -/
def strip (q : U → U) (c : U) (l : List U) : Finset (Finset U) :=
  (pairs l).toFinset.biUnion (block q c)

variable {q : U → U} {c : U}

/-- The filling of a list with one more member. -/
theorem strip_concat (L : List U) (g h : U) :
    strip q c (L ++ [g] ++ [h]) = strip q c (L ++ [g]) ∪ block q c (g, h) := by
  rw [strip, pairs_concat, List.toFinset_append, Finset.union_biUnion]
  simp [strip]

/-- The vertices of a triangle beside a pair. -/
theorem exists_pair_of_mem_strip {l : List U} {t : Finset U} (ht : t ∈ strip q c l) :
    ∃ p ∈ pairs l, t ∈ block q c p ∧
      ∀ x ∈ t, x = c ∨ x = p.1 ∨ x = p.2 ∨ x = q p.1 ∨ x = q p.2 := by
  obtain ⟨p, hp, ht⟩ := Finset.mem_biUnion.1 ht
  refine ⟨p, List.mem_toFinset.1 hp, ht, fun x hx => ?_⟩
  simp only [block, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> simp at hx <;> tauto

/-- The vertices of the filling of a list. -/
theorem mem_of_mem_strip {l : List U} {t : Finset U} (ht : t ∈ strip q c l) {x : U} (hx : x ∈ t) :
    x = c ∨ x ∈ l ∨ x ∈ l.map q := by
  obtain ⟨p, hp, -, h⟩ := exists_pair_of_mem_strip ht
  obtain ⟨h₁, h₂⟩ := mem_of_mem_pairs hp
  rcases h x hx with e | rfl | rfl | rfl | rfl
  exacts [Or.inl e, Or.inr (Or.inl h₁), Or.inr (Or.inl h₂),
    Or.inr (Or.inr (List.mem_map_of_mem h₁)), Or.inr (Or.inr (List.mem_map_of_mem h₂))]

/-- A triangle beside a list without repetition with a member `y` or its new vertex comes from a
pair through `y`. -/
theorem eq_of_mem_strip {r l : List U} (hr : (c :: r ++ r.map q).Nodup) (hl : l ⊆ r)
    {t : Finset U} (ht : t ∈ strip q c l) :
    ∃ p ∈ pairs l, ∀ y ∈ r, y ∈ t ∨ q y ∈ t → y = p.1 ∨ y = p.2 := by
  obtain ⟨p, hp, -, h⟩ := exists_pair_of_mem_strip ht
  have h₁ := hl (mem_of_mem_pairs hp).1
  have h₂ := hl (mem_of_mem_pairs hp).2
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
    not_or] at hr
  obtain ⟨⟨hcr, hcq⟩, -, hq, hd⟩ := hr
  have hinj := List.inj_on_of_nodup_map hq
  refine ⟨p, hp, fun y hy h' => ?_⟩
  rcases h' with h' | h' <;> rcases h _ h' with e | e | e | e | e
  · exact absurd (e ▸ hy) hcr
  · exact Or.inl e
  · exact Or.inr e
  · exact absurd e (hd y hy _ (List.mem_map_of_mem h₁))
  · exact absurd e (hd y hy _ (List.mem_map_of_mem h₂))
  · exact absurd (e ▸ List.mem_map_of_mem hy) hcq
  · exact absurd e.symm (hd _ h₁ _ (List.mem_map_of_mem hy))
  · exact absurd e.symm (hd _ h₂ _ (List.mem_map_of_mem hy))
  · exact Or.inl (hinj hy h₁ e)
  · exact Or.inr (hinj hy h₂ e)

/-- Three more members of a union. -/
theorem union_triple {T : Type*} [DecidableEq T] (A S : Finset T) (a b d : T) :
    A ∪ (S ∪ {a, b, d}) = insert d (insert b (insert a (A ∪ S))) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

omit [DecidableEq U] in
/-- The names beside a list without repetition. -/
theorem names_ne {r : List U} (hr : (c :: r ++ r.map q).Nodup) {a : U} (ha : a ∈ r) :
    a ≠ c ∧ q a ≠ c ∧ ∀ b ∈ r, a ≠ q b ∧ (q a = q b → a = b) := by
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hr
  obtain ⟨⟨hcr, hcq⟩, -, hq, hd⟩ := hr
  exact ⟨fun e => hcr (e ▸ ha), fun e => hcq (e ▸ List.mem_map_of_mem ha),
    fun b hb => ⟨hd a ha _ (List.mem_map_of_mem hb),
      fun e => List.inj_on_of_nodup_map hq ha hb e⟩⟩

/-- A triangle with a new third vertex is glued on the first side of the rim. -/
theorem Disc.glue_triangle {u x v : U} {l : List U} {D : Finset (Finset U)}
    (h : Disc (u :: v :: l) D) (hx : x ∉ u :: v :: l) (hxD : ∀ t ∈ D, x ∉ t) :
    Disc (u :: x :: v :: l) (insert {u, x, v} D) := by
  simp only [List.mem_cons, not_or] at hx
  have huv := h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at huv
  have h₂ : Disc [v, u, x] {{v, u, x}} :=
    Disc.triangle (by simp [Ne.symm huv.1.1, Ne.symm hx.1, Ne.symm hx.2.1])
  have key := Disc.glue h h₂ fun t ht s hs y hyt hys => by
    rw [Finset.mem_singleton] at hs
    subst hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hys
    rcases hys with rfl | rfl | rfl
    exacts [Or.inr rfl, Or.inl rfl, absurd hyt (hxD t ht)]
  rw [Finset.union_comm, ← Finset.insert_eq] at key
  have e : ({u, x, v} : Finset U) = {v, u, x} := by ext; simp; tauto
  simpa [e] using key

variable {A : Finset (Finset U)} {r L : List U} {g₀ g h : U}

/-- The last two triangles at a new side. -/
theorem disc_append_side (hr : (c :: r ++ r.map q).Nodup)
    (hA : ∀ t ∈ A, ∀ y ∈ t, y ≠ c ∧ y ∉ r.map q) (hL : L ++ [g] ++ [h] ⊆ r)
    (hh : h ∉ L ++ [g]) {R : List U}
    (hd : Disc (h :: q g :: c :: R)
      (insert {g, h, q g} (A ∪ strip q c (L ++ [g])))) :
    Disc (q h :: c :: R ++ [h]) (A ∪ strip q c (L ++ [g] ++ [h])) := by
  have hhr : h ∈ r := hL (by simp)
  have hgr : g ∈ r := hL (by simp)
  have hr' := hr
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
    not_or] at hr'
  obtain ⟨⟨hcr, hcq⟩, -, hq, hd'⟩ := hr'
  have hgh : g ≠ h := fun e => hh (by simp [e])
  have hqh : ∀ t ∈ insert {g, h, q g} (A ∪ strip q c (L ++ [g])), q h ∉ t := by
    intro t ht hqt
    rcases Finset.mem_insert.1 ht with rfl | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hqt
      rcases hqt with e | e | e
      exacts [hd' g hgr _ (List.mem_map_of_mem hhr) e.symm,
        hd' h hhr _ (List.mem_map_of_mem hhr) e.symm,
        hgh (List.inj_on_of_nodup_map hq hgr hhr e.symm)]
    rcases Finset.mem_union.1 ht with ht | ht
    · exact (hA t ht _ hqt).2 (List.mem_map_of_mem hhr)
    · obtain ⟨p, hp, hpy⟩ := eq_of_mem_strip hr (fun y hy => hL (List.mem_append_left _ hy)) ht
      rcases hpy h hhr (Or.inr hqt) with e | e
      exacts [hh (e ▸ (mem_of_mem_pairs hp).1), hh (e ▸ (mem_of_mem_pairs hp).2)]
  have h₁ := hd.glue_triangle (x := q h) (fun hm => by
    obtain ⟨t, ht, hyt⟩ := hd.exists_mem hm
    exact hqh t ht hyt) hqh
  have h₂ := h₁.rotate
  simp only [List.cons_append] at h₂
  have h₃ := h₂.notch (by simp) fun t ht hqt hct => by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hct
      rcases hct with e | e | e
      exacts [hcr (e ▸ hhr), hcq (e ▸ List.mem_map_of_mem hhr), hcq (e ▸ List.mem_map_of_mem hgr)]
    · exact hqh t ht hqt
  have e₁ : ({h, q h, q g} : Finset U) = {q g, h, q h} := by ext; simp; tauto
  have e₂ : ({q h, q g, c} : Finset U) = {c, q g, q h} := by ext; simp; tauto
  rw [e₁, e₂] at h₃
  rw [strip_concat, block, union_triple]
  simpa only [List.cons_append] using h₃

/-- One more side of the rim which is new. -/
theorem disc_step_new (hr : (c :: r ++ r.map q).Nodup)
    (hA : ∀ t ∈ A, ∀ y ∈ t, y ≠ c ∧ y ∉ r.map q) (hhA : ∀ t ∈ A, h ∉ t)
    (hL : L ++ [g] ++ [h] ⊆ r) (hh : h ∉ L ++ [g]) {X : List U}
    (hd : Disc (q g :: c :: q g₀ :: g₀ :: X ++ [g]) (A ∪ strip q c (L ++ [g]))) :
    Disc (q h :: c :: q g₀ :: g₀ :: X ++ [g, h]) (A ∪ strip q c (L ++ [g] ++ [h])) := by
  have hhr : h ∈ r := hL (by simp)
  have hgh : g ≠ h := fun e => hh (by simp [e])
  have hhs : ∀ t ∈ A ∪ strip q c (L ++ [g]), h ∉ t := by
    intro t ht hht
    rcases Finset.mem_union.1 ht with ht | ht
    · exact hhA t ht hht
    · obtain ⟨p, hp, hpy⟩ := eq_of_mem_strip hr (fun y hy => hL (List.mem_append_left _ hy)) ht
      rcases hpy h hhr (Or.inl hht) with e | e
      exacts [hh (e ▸ (mem_of_mem_pairs hp).1), hh (e ▸ (mem_of_mem_pairs hp).2)]
  have h₀ : Disc (g :: q g :: c :: q g₀ :: g₀ :: X) (A ∪ strip q c (L ++ [g])) := by
    simpa using Disc.rotate_append (q g :: c :: q g₀ :: g₀ :: X) [g] hd
  have h₁ := h₀.glue_triangle (x := h) (fun hm => by
    obtain ⟨t, ht, hyt⟩ := h₀.exists_mem hm
    exact hhs t ht hyt) hhs
  have h₂ := disc_append_side hr hA hL hh (R := q g₀ :: g₀ :: X ++ [g])
    (by simpa using h₁.rotate)
  simpa using h₂

/-- One more side of the rim which is already a side of the disc. -/
theorem disc_step_old (hr : (c :: r ++ r.map q).Nodup)
    (hA : ∀ t ∈ A, ∀ y ∈ t, y ≠ c ∧ y ∉ r.map q)
    (hL : L ++ [g] ++ [h] ⊆ r) (hh : h ∉ L ++ [g]) {X : List U}
    (hd : Disc (q g :: c :: q g₀ :: g₀ :: X ++ [h, g]) (A ∪ strip q c (L ++ [g]))) :
    Disc (q h :: c :: q g₀ :: g₀ :: X ++ [h]) (A ∪ strip q c (L ++ [g] ++ [h])) := by
  have hhr : h ∈ r := hL (by simp)
  have hgr : g ∈ r := hL (by simp)
  have h₀ : Disc (h :: g :: q g :: c :: q g₀ :: g₀ :: X) (A ∪ strip q c (L ++ [g])) := by
    simpa using Disc.rotate_append (q g :: c :: q g₀ :: g₀ :: X) [h, g] hd
  have h₁ := h₀.notch (by simp) fun t ht hht hqt => by
    rcases Finset.mem_union.1 ht with ht | ht
    · exact (hA t ht _ hqt).2 (List.mem_map_of_mem hgr)
    · obtain ⟨p, hp, hpy⟩ := eq_of_mem_strip hr (fun y hy => hL (List.mem_append_left _ hy)) ht
      rcases hpy h hhr (Or.inl hht) with e | e
      exacts [hh (e ▸ (mem_of_mem_pairs hp).1), hh (e ▸ (mem_of_mem_pairs hp).2)]
  have e : ({h, g, q g} : Finset U) = {g, h, q g} := by ext; simp; tauto
  rw [e] at h₁
  simpa using disc_append_side hr hA hL hh (R := q g₀ :: g₀ :: X) h₁

/-- The sides along which the filling runs outside the disc. -/
theorem disc_run_new (hr : (c :: r ++ r.map q).Nodup)
    (hA : ∀ t ∈ A, ∀ y ∈ t, y ≠ c ∧ y ∉ r.map q) :
    ∀ (m L X : List U) (g : U), (L ++ [g] ++ m).Nodup → L ++ [g] ++ m ⊆ r →
      (∀ y ∈ m, ∀ t ∈ A, y ∉ t) →
      Disc (q g :: c :: q g₀ :: g₀ :: X ++ [g]) (A ∪ strip q c (L ++ [g])) →
      Disc (q ((g :: m).getLast (by simp)) :: c :: q g₀ :: g₀ :: X ++ g :: m)
        (A ∪ strip q c (L ++ g :: m))
  | [], L, X, g, _, _, _, hd => by simpa using hd
  | h :: m, L, X, g, hn, hs, hm, hd => by
    have hh : h ∉ L ++ [g] := fun e => (List.nodup_append.1 hn).2.2 h e h (by simp) rfl
    have h₁ := disc_step_new hr hA (hm h (by simp))
      (fun y hy => hs (by simp at hy ⊢; tauto)) hh hd
    have h₂ := disc_run_new hr hA m (L ++ [g]) (X ++ [g]) h (by simpa using hn)
      (by simpa using hs) (fun y hy => hm y (List.mem_cons_of_mem _ hy)) (by simpa using h₁)
    simpa [List.getLast_cons] using h₂

/-- The sides along which the filling runs on the rim of the disc. -/
theorem disc_run_old (hr : (c :: r ++ r.map q).Nodup)
    (hA : ∀ t ∈ A, ∀ y ∈ t, y ≠ c ∧ y ∉ r.map q) :
    ∀ (m L X : List U) (g : U), (L ++ [g] ++ m).Nodup → L ++ [g] ++ m ⊆ r →
      Disc (q g :: c :: q g₀ :: g₀ :: X ++ (g :: m).reverse) (A ∪ strip q c (L ++ [g])) →
      Disc (q ((g :: m).getLast (by simp)) :: c :: q g₀ :: g₀ :: X ++ [(g :: m).getLast (by simp)])
        (A ∪ strip q c (L ++ g :: m))
  | [], L, X, g, _, _, hd => by simpa using hd
  | h :: m, L, X, g, hn, hs, hd => by
    have hh : h ∉ L ++ [g] := fun e => (List.nodup_append.1 hn).2.2 h e h (by simp) rfl
    have h₁ := disc_step_old hr hA (X := X ++ m.reverse)
      (fun y hy => hs (by simp at hy ⊢; tauto)) hh (by simpa using hd)
    have h₂ := disc_run_old hr hA m (L ++ [g]) X h (by simpa using hn) (by simpa using hs)
      (by simpa using h₁)
    simpa [List.getLast_cons] using h₂

/-- The filling is closed at its last side. -/
theorem disc_close {l : List U} {gl : U} (hl : l ≠ [])
    (hr : (c :: (g₀ :: l ++ [gl]) ++ (g₀ :: l ++ [gl]).map q).Nodup)
    (hA : ∀ t ∈ A, ∀ y ∈ t, y ≠ c ∧ y ∉ (g₀ :: l ++ [gl]).map q)
    (hg : ∀ t ∈ A, g₀ ∈ t → gl ∉ t) {X : List U} (hX : X ≠ [])
    (hd : Disc (q gl :: c :: q g₀ :: g₀ :: X ++ [gl]) (A ∪ strip q c (g₀ :: l ++ [gl]))) :
    Disc (g₀ :: X ++ [gl]) (A ∪ strip q c (g₀ :: l ++ [gl] ++ [g₀])) := by
  obtain ⟨g₁, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨h0c, hq0c, h0⟩ := names_ne hr (a := g₀) (by simp)
  obtain ⟨hlc, hqlc, hl'⟩ := names_ne hr (a := gl) (by simp)
  have hnd : (g₀ :: (g₁ :: l') ++ [gl]).Nodup :=
    (List.nodup_cons.1 (List.nodup_append.1 hr).1).2
  have hg₀ : g₀ ∉ g₁ :: l' ++ [gl] := (List.nodup_cons.1 hnd).1
  have hne : gl ≠ g₀ := fun e => hg₀ (by simp [e])
  have hg₁ : gl ≠ g₁ := fun e =>
    (List.nodup_append.1 hnd).2.2 g₁ (by simp) gl (by simp) e.symm
  have hlast : ∀ {p}, p ∈ pairs (g₀ :: (g₁ :: l') ++ [gl]) →
      (g₀ = p.1 ∨ g₀ = p.2) → gl ≠ p.1 ∧ gl ≠ p.2 := by
    intro p hp e
    rw [List.cons_append, List.cons_append, pairs_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hne, hg₁⟩
    · rcases e with rfl | rfl
      exacts [absurd (mem_of_mem_pairs hp).1 hg₀, absurd (mem_of_mem_pairs hp).2 hg₀]
  have hstrip : ∀ t ∈ strip q c (g₀ :: (g₁ :: l') ++ [gl]),
      ¬((g₀ ∈ t ∨ q g₀ ∈ t) ∧ (gl ∈ t ∨ q gl ∈ t)) := fun t ht ⟨h₁, h₂⟩ => by
    obtain ⟨p, hp, hpy⟩ := eq_of_mem_strip hr (List.Subset.refl _) ht
    obtain ⟨a, b⟩ := hlast hp (hpy g₀ (by simp) h₁)
    exact (hpy gl (by simp) h₂).elim a b
  have hAq : ∀ t ∈ A, q g₀ ∉ t ∧ q gl ∉ t := fun t ht =>
    ⟨fun h => (hA t ht _ h).2 (List.mem_map_of_mem (by simp)),
      fun h => (hA t ht _ h).2 (List.mem_map_of_mem (by simp))⟩
  have h₁ := hd.notch (by simp) fun t ht h₁ h₂ => by
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [(hAq t ht).2 h₁, hstrip t ht ⟨Or.inr h₂, Or.inr h₁⟩]
  have h₂ := h₁.notch (by simp) fun t ht h₁ h₂ => by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h₂
      rcases h₂ with e | e | e
      exacts [(h0 gl (by simp)).1 e, h0c e, (h0 g₀ (by simp)).1 e]
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [(hAq t ht).2 h₁, hstrip t ht ⟨Or.inl h₂, Or.inr h₁⟩]
  have h₂' := Disc.rotate_append (q gl :: g₀ :: X) [gl] h₂
  simp only [List.cons_append, List.nil_append] at h₂'
  have h₃ := h₂'.notch hX fun t ht h₁ h₂ => by
    simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁
      rcases h₁ with e | e | e
      exacts [(hl' gl (by simp)).1 e, (hl' g₀ (by simp)).1 e, hne e]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁
      rcases h₁ with e | e | e
      exacts [(hl' gl (by simp)).1 e, hlc e, (hl' g₀ (by simp)).1 e]
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [hg t ht h₂ h₁, hstrip t ht ⟨Or.inl h₂, Or.inl h₁⟩]
  have e₁ : ({q gl, q g₀, g₀} : Finset U) = {q gl, g₀, q g₀} := by ext; simp; tauto
  have e₂ : ({gl, q gl, g₀} : Finset U) = {gl, g₀, q gl} := by ext; simp; tauto
  have e₃ : ({q gl, c, q g₀} : Finset U) = {c, q gl, q g₀} := by ext; simp; tauto
  rw [e₁, e₂, e₃] at h₃
  rw [strip_concat, block,
    show ({{gl, g₀, q gl}, {q gl, g₀, q g₀}, {c, q gl, q g₀}} : Finset (Finset U)) =
      {{c, q gl, q g₀}, {q gl, g₀, q g₀}, {gl, g₀, q gl}} by
        ext
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto,
    union_triple]
  simpa using h₃.rotate

/-- The first side of a filling. -/
theorem disc_first (hr : (c :: r ++ r.map q).Nodup)
    (hA : ∀ t ∈ A, ∀ y ∈ t, y ≠ c ∧ y ∉ r.map q) {g₁ : U} (hs : [g₀] ++ [g₁] ⊆ r)
    (hne : g₁ ≠ g₀) {X : List U}
    (hd : Disc (q g₀ :: g₀ :: X ++ [g₁]) (insert {g₀, g₁, q g₀} A)) :
    Disc (q g₁ :: c :: q g₀ :: g₀ :: X ++ [g₁]) (A ∪ strip q c ([g₀] ++ [g₁])) := by
  -- the triangle under the apex
  have h₀g : g₀ ∈ r := hs (by simp)
  have h₁g : g₁ ∈ r := hs (by simp)
  have hr' := hr
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
    not_or] at hr'
  obtain ⟨⟨hcr, hcq⟩, -, hq, hd'⟩ := hr'
  have hnew : ∀ t ∈ insert {g₀, g₁, q g₀} A, q g₁ ∉ t ∧ c ∉ t := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨fun e => hd' g₀ h₀g _ (List.mem_map_of_mem h₁g) e.symm,
        fun e => hd' g₁ h₁g _ (List.mem_map_of_mem h₁g) e.symm,
        fun e => hne (List.inj_on_of_nodup_map hq h₁g h₀g e)⟩,
        fun e => hcr (e ▸ h₀g), fun e => hcr (e ▸ h₁g),
        fun e => hcq (e ▸ List.mem_map_of_mem h₀g)⟩
    · exact ⟨fun h => (hA t ht _ h).2 (List.mem_map_of_mem h₁g), fun h => (hA t ht _ h).1 rfl⟩
  have h₀ : Disc (g₁ :: q g₀ :: g₀ :: X) (insert {g₀, g₁, q g₀} A) := by
    simpa using Disc.rotate_append (q g₀ :: g₀ :: X) [g₁] hd
  have h₁ := h₀.glue_triangle (x := q g₁) (fun hm => by
    obtain ⟨t, ht, hyt⟩ := h₀.exists_mem hm
    exact (hnew t ht).1 hyt) fun t ht => (hnew t ht).1
  have hc' : ∀ t ∈ insert {g₁, q g₁, q g₀} (insert {g₀, g₁, q g₀} A), c ∉ t := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hcr (e ▸ h₁g), fun e => hcq (e ▸ List.mem_map_of_mem h₁g),
        fun e => hcq (e ▸ List.mem_map_of_mem h₀g)⟩
    · exact (hnew t ht).2
  have h₁' := h₁.rotate
  simp only [List.cons_append] at h₁'
  have h₂ := h₁'.glue_triangle (x := c) (fun hm => by
    obtain ⟨t, ht, hyt⟩ := h₁'.exists_mem hm
    exact hc' t ht hyt) hc'
  have e₁ : ({g₁, q g₁, q g₀} : Finset U) = {q g₀, g₁, q g₁} := by ext; simp; tauto
  have e₂ : ({q g₁, c, q g₀} : Finset U) = {c, q g₀, q g₁} := by ext; simp; tauto
  rw [e₁, e₂] at h₂
  rw [show A ∪ strip q c ([g₀] ++ [g₁]) = _ from congrArg (A ∪ ·)
    (show strip q c ([g₀] ++ [g₁]) = ∅ ∪ block q c (g₀, g₁) from strip_concat [] g₀ g₁),
    block, union_triple, Finset.union_empty]
  simpa using h₂

/-- **The filling of a cycle is a disc.** -/
theorem disc_strip {g₁ : U} {m : List U} (hm : m ≠ [])
    (hr : (c :: (g₀ :: g₁ :: m) ++ (g₀ :: g₁ :: m).map q).Nodup) :
    Disc (g₀ :: g₁ :: m) (strip q c (g₀ :: g₁ :: m ++ [g₀])) := by
  have hn : (g₀ :: g₁ :: m).Nodup := (List.nodup_cons.1 (List.nodup_append.1 hr).1).2
  have hqn : q g₀ ∉ [g₀, g₁] := fun e =>
    (List.nodup_append.1 hr).2.2 (q g₀) (by simp at e ⊢; tauto) _ (by simp) rfl
  have hA : ∀ t ∈ (∅ : Finset (Finset U)), ∀ y ∈ t,
      y ≠ c ∧ y ∉ (g₀ :: g₁ :: m).map q := fun t ht => absurd ht (Finset.notMem_empty _)
  have h01 : g₁ ≠ g₀ := fun e => by simp [e] at hn
  have h₀ : Disc (q g₀ :: g₀ :: [] ++ [g₁]) (insert {g₀, g₁, q g₀} ∅) := by
    have e : ({q g₀, g₀, g₁} : Finset U) = {g₀, g₁, q g₀} := by ext; simp; tauto
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hqn
    simpa [e] using Disc.triangle (a := q g₀) (b := g₀) (c := g₁)
      (by simp [hqn, Ne.symm h01])
  have h₁ := disc_first hr hA (by simp) h01 h₀
  have h₂ := disc_run_new hr hA m [g₀] [] g₁ (by simpa using hn) (by simp) (by simp) h₁
  obtain ⟨m', gl, rfl⟩ : ∃ m' gl, m = m' ++ [gl] :=
    ⟨m.dropLast, m.getLast hm, (List.dropLast_append_getLast hm).symm⟩
  have h₃ := disc_close (A := ∅) (g₀ := g₀) (l := g₁ :: m') (gl := gl) (by simp)
    (by simpa using hr) (by simp) (by simp) (X := g₁ :: m') (by simp)
    (by simpa [List.getLast_cons] using h₂)
  simpa using h₃

/-- **A disc with the filling of a cycle attached along a common path is a disc.** -/
theorem disc_union_strip {g₁ gj : U} {zs v X : List U} (hv : v ≠ [] ∨ X ≠ [])
    (hr : (c :: (g₀ :: g₁ :: zs ++ gj :: v) ++ (g₀ :: g₁ :: zs ++ gj :: v).map q).Nodup)
    (hd : Disc (g₀ :: X ++ gj :: (g₁ :: zs).reverse) A)
    (hA : ∀ t ∈ A, ∀ y ∈ t, y ≠ c ∧ y ∉ (g₀ :: g₁ :: zs ++ gj :: v).map q ∧ y ∉ v)
    (hij : v = [] → ∀ t ∈ A, g₀ ∈ t → gj ∉ t) :
    Disc (g₀ :: X ++ gj :: v) (A ∪ strip q c (g₀ :: g₁ :: zs ++ gj :: v ++ [g₀])) := by
  have hn : (g₀ :: g₁ :: zs ++ gj :: v).Nodup :=
    (List.nodup_cons.1 (List.nodup_append.1 hr).1).2
  have hA₁ : ∀ t ∈ A, ∀ y ∈ t, y ≠ c ∧ y ∉ (g₀ :: g₁ :: zs ++ gj :: v).map q :=
    fun t ht y hy => ⟨(hA t ht y hy).1, (hA t ht y hy).2.1⟩
  have h01 : g₁ ≠ g₀ := fun e => by simp [e] at hn
  have hq0 : ∀ t ∈ A, q g₀ ∉ t := fun t ht h => (hA₁ t ht _ h).2 (by simp)
  -- the first triangle
  have hd₀ : Disc (g₁ :: g₀ :: (X ++ gj :: zs.reverse)) A := by
    simpa using Disc.rotate_append (g₀ :: (X ++ gj :: zs.reverse)) [g₁] (by simpa using hd)
  have h₀' := hd₀.glue_triangle (x := q g₀) (fun hm => by
    obtain ⟨t, ht, hyt⟩ := hd₀.exists_mem hm
    exact hq0 t ht hyt) hq0
  have e₀ : ({g₁, q g₀, g₀} : Finset U) = {g₀, g₁, q g₀} := by ext; simp; tauto
  rw [e₀] at h₀'
  have h₀ : Disc (q g₀ :: g₀ :: (X ++ gj :: zs.reverse) ++ [g₁]) (insert {g₀, g₁, q g₀} A) := by
    simpa using h₀'.rotate
  have h₁ := disc_first hr hA₁ (by simp) h01 h₀
  -- along the path
  have h₂ := disc_run_old hr hA₁ (zs ++ [gj]) [g₀] X g₁
    (hn.sublist (by simp))
    (by intro y; simp; tauto) (by simpa using h₁)
  -- along the rest
  have h₃ := disc_run_new hr hA₁ v (g₀ :: g₁ :: zs) X gj (by simpa using hn) (by simp)
    (fun y hy t ht h => (hA t ht y h).2.2 hy)
    (by simpa [List.getLast_cons] using h₂)
  rcases List.eq_nil_or_concat v with rfl | ⟨v', gl, rfl⟩
  · simpa using disc_close (A := A) (g₀ := g₀) (l := g₁ :: zs) (gl := gj) (by simp)
      (by simpa using hr) (by simpa using hA₁) (hij rfl) (X := X) (by simpa using hv)
      (by simpa using h₃)
  · have hgl : ∀ t ∈ A, g₀ ∈ t → gl ∉ t := fun t ht _ h =>
      (hA t ht gl h).2.2 (by simp)
    simpa using disc_close (A := A) (g₀ := g₀) (l := g₁ :: zs ++ gj :: v') (gl := gl) (by simp)
      (by simpa using hr) (by simpa using hA₁) hgl (X := X ++ gj :: v') (by simp)
      (by simpa [List.getLast_cons, List.getLast_append] using h₃)

variable {V : Type*}

/-- The fillings of both sides of a chord form an immersed disc. -/
theorem isImmersed_strips {f : U → V} {W r r' : List U} {q' : U → U} {c' : U}
    (hW : ∀ p ∈ sides W, f p.1 ≠ f p.2)
    (hr : (c :: r ++ r.map q).Nodup) (hr' : (c' :: r' ++ r'.map q').Nodup)
    (hnew : ∀ x ∈ c :: r.map q ++ c' :: r'.map q', x ∉ W)
    (hsep : ∀ x ∈ c :: r.map q, x ∉ c' :: r' ++ r'.map q')
    (hsep' : ∀ x ∈ c' :: r'.map q', x ∉ r)
    (hinj : ∀ x, (x ∈ c :: r ++ r.map q ∨ x ∈ c' :: r' ++ r'.map q') → x ∉ W →
      ∀ y, (y ∈ c :: r ++ r.map q ∨ y ∈ c' :: r' ++ r'.map q') → f x = f y → x = y)
    (hside : ∀ p, p ∈ sides r ∨ p ∈ sides r' → p.1 ∈ W → p.2 ∈ W → p ∈ sides W)
    (hchord : ∀ y, y ∈ r → y ∈ r' → y ∉ W → ∀ i i',
      (IsSide r y i ∨ IsSide r' y i) → (IsSide r y i' ∨ IsSide r' y i') → i ∈ W → i' ∈ W →
        f i = f i' → i = i')
    (honly : ∀ y, y ∈ r ∨ y ∈ r' → y ∈ W ∨ (y ∈ r ∧ y ∈ r')) :
    IsImmersed f W (strip q c (r ++ r.take 1) ∪ strip q' c' (r' ++ r'.take 1)) := by
  -- a triangle beside the side `p` of one of the two rims
  have hmem : ∀ t ∈ strip q c (r ++ r.take 1) ∪ strip q' c' (r' ++ r'.take 1),
      ∃ (d : U) (k : U → U) (s : List U) (p : U × U), p ∈ sides s ∧ t ∈ block k d p ∧
        ((d = c ∧ k = q ∧ s = r) ∨ (d = c' ∧ k = q' ∧ s = r')) := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht <;>
      obtain ⟨p, hp, hb, -⟩ := exists_pair_of_mem_strip ht
    exacts [⟨c, q, r, p, hp, hb, Or.inl ⟨rfl, rfl, rfl⟩⟩,
      ⟨c', q', r', p, hp, hb, Or.inr ⟨rfl, rfl, rfl⟩⟩]
  -- its vertices on the rim
  have hrim : ∀ {d : U} {k : U → U} {s : List U} {p : U × U}, p ∈ sides s →
      ((d = c ∧ k = q ∧ s = r) ∨ (d = c' ∧ k = q' ∧ s = r')) → ∀ {t}, t ∈ block k d p →
      d ∉ W ∧ k p.1 ∉ W ∧ k p.2 ∉ W ∧
        ∀ x ∈ t, x ∈ W → x = p.1 ∧ t = {p.1, p.2, k p.1} ∨ x = p.2 := by
    intro d k s p hp hs t ht
    obtain ⟨h₁, h₂⟩ := mem_of_mem_sides hp
    have hd : d ∉ W ∧ k p.1 ∉ W ∧ k p.2 ∉ W := by
      rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        refine ⟨hnew _ ?_, hnew _ ?_, hnew _ ?_⟩ <;> simp [List.mem_map_of_mem h₁,
          List.mem_map_of_mem h₂]
    obtain ⟨hd₀, hd₁, hd₂⟩ := hd
    refine ⟨hd₀, hd₁, hd₂, fun x hx hxW => ?_⟩
    simp only [block, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx <;>
      rcases hx with rfl | rfl | rfl <;>
      first
        | exact absurd hxW hd₀
        | exact absurd hxW hd₁
        | exact absurd hxW hd₂
        | exact Or.inr rfl
        | exact Or.inl ⟨rfl, rfl⟩
  have hvert : ∀ t ∈ strip q c (r ++ r.take 1) ∪ strip q' c' (r' ++ r'.take 1), ∀ x ∈ t,
      x ∈ c :: r ++ r.map q ∨ x ∈ c' :: r' ++ r'.map q' := by
    intro t ht x hx
    have key : ∀ {s : List U} {k : U → U} {d : U},
        x = d ∨ x ∈ s ++ s.take 1 ∨ x ∈ (s ++ s.take 1).map k → x ∈ d :: s ++ s.map k := by
      rintro s k d (rfl | h | h)
      · exact List.mem_cons_self
      · exact List.mem_append_left _
          (List.mem_cons_of_mem _ ((List.mem_append.1 h).elim id List.mem_of_mem_take))
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
        exact List.mem_append_right _
          (List.mem_map_of_mem ((List.mem_append.1 hy).elim id List.mem_of_mem_take))
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [Or.inl (key (mem_of_mem_strip ht hx)), Or.inr (key (mem_of_mem_strip ht hx))]
  refine ⟨fun t ht y hy s hs z hz hyW e => hinj y (hvert t ht y hy) hyW z (hvert s hs z hz) e, hW,
    fun t ht i hi i' hi' hiW hiW' hne => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨d, k, s, p, hp, hb, hs⟩ := hmem t ht
    obtain ⟨-, -, -, h⟩ := hrim hp hs hb
    have hps : p ∈ sides r ∨ p ∈ sides r' := by
      rcases hs with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      exacts [Or.inl hp, Or.inr hp]
    rcases h i hi hiW with ⟨rfl, -⟩ | rfl <;> rcases h i' hi' hiW' with ⟨rfl, -⟩ | rfl
    exacts [absurd rfl hne, Or.inl (hside p hps hiW hiW'), Or.inr (hside p hps hiW' hiW),
      absurd rfl hne]
  · obtain ⟨d, k, s, p, hp, hb, hs⟩ := hmem t ht
    obtain ⟨hd₀, hd₁, -, -⟩ := hrim hp hs hb
    simp only [block, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    exacts [⟨k p.1, by simp, hd₁⟩, ⟨k p.1, by simp, hd₁⟩, ⟨d, by simp, hd₀⟩]
  · -- the corners at one inner vertex
    suffices key : ∀ t ∈ strip q c (r ++ r.take 1) ∪ strip q' c' (r' ++ r'.take 1), ∀ y ∈ t,
        y ∉ W → ∀ i ∈ t, i ∈ W →
          (y ∈ r ∧ y ∈ r' ∧ (IsSide r y i ∨ IsSide r' y i)) ∨
          ∃ k s g, ((k = q ∧ s = r) ∨ (k = q' ∧ s = r')) ∧ g ∈ s ∧ y = k g ∧
            (i = g ∨ (g, i) ∈ sides s) by
      intro t ht s hs y hyt hys hyW i hi i' hi' hiW hiW' e
      rcases key t ht y hyt hyW i hi hiW with ⟨hy, hy', hi₁⟩ | ⟨k, u, g, hk, hg, hyk, hi₁⟩ <;>
        rcases key s hs y hys hyW i' hi' hiW' with ⟨hy₂, hy₂', hi₂⟩ | ⟨k', u', g', hk', hg', hyk',
          hi₂⟩
      · exact hchord y hy hy' hyW i i' hi₁ hi₂ hiW hiW' e
      · rcases hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hy' fun h => hsep y
            (List.mem_cons_of_mem _ (hyk' ▸ List.mem_map_of_mem hg')) (by simp [h])
        · exact absurd hy fun h => hsep' y
            (List.mem_cons_of_mem _ (hyk' ▸ List.mem_map_of_mem hg')) h
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hy₂' fun h => hsep y
            (List.mem_cons_of_mem _ (hyk ▸ List.mem_map_of_mem hg)) (by simp [h])
        · exact absurd hy₂ fun h => hsep' y
            (List.mem_cons_of_mem _ (hyk ▸ List.mem_map_of_mem hg)) h
      · have h12 : k = k' ∧ u = u' := by
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact absurd (List.mem_append_right _ (by rw [hyk']; exact List.mem_map_of_mem hg'))
              (hsep y (List.mem_cons_of_mem _ (by rw [hyk]; exact List.mem_map_of_mem hg)))
          · exact absurd (List.mem_append_right _ (by rw [hyk]; exact List.mem_map_of_mem hg))
              (hsep y (List.mem_cons_of_mem _ (by rw [hyk']; exact List.mem_map_of_mem hg')))
          · exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := h12
        have hu : u.Nodup ∧ (u.map k).Nodup := by
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨(List.nodup_cons.1 (List.nodup_append.1 hr).1).2, (List.nodup_append.1 hr).2.1⟩,
            ⟨(List.nodup_cons.1 (List.nodup_append.1 hr').1).2, (List.nodup_append.1 hr').2.1⟩]
        obtain rfl : g = g' := List.inj_on_of_nodup_map hu.2 hg hg' (hyk.symm.trans hyk')
        have hne : ∀ {b}, (g, b) ∈ sides u → g ∈ W → b ∈ W → f g ≠ f b := fun {b} hb hgW hbW => by
          refine hW (g, b) (hside (g, b) ?_ hgW hbW)
          rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [Or.inl hb, Or.inr hb]
        rcases hi₁ with rfl | hi₁ <;> rcases hi₂ with rfl | hi₂
        exacts [rfl, absurd e (hne hi₂ hiW hiW'), absurd e.symm (hne hi₁ hiW' hiW),
          congrArg Prod.snd (sides_inj hu.1 hi₁ hi₂ (Or.inl rfl))]
    intro t ht y hy hyW i hi hiW
    obtain ⟨d, k, s, p, hp, hb, hs⟩ := hmem t ht
    obtain ⟨-, -, -, hx⟩ := hrim hp hs hb
    obtain ⟨h₁, h₂⟩ := mem_of_mem_sides hp
    have hks : (k = q ∧ s = r) ∨ (k = q' ∧ s = r') :=
      hs.imp (fun h => ⟨h.2.1, h.2.2⟩) (fun h => ⟨h.2.1, h.2.2⟩)
    have hIs : ∀ {a b}, IsSide s a b → IsSide r a b ∨ IsSide r' a b := fun h => by
      rcases hks with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [Or.inl h, Or.inr h]
    have hyrr : y ∈ s → y ∈ r ∧ y ∈ r' := fun h => by
      refine (honly y ?_).resolve_left hyW
      rcases hks with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [Or.inl h, Or.inr h]
    have hnd : s.Nodup := by
      rcases hks with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [(List.nodup_cons.1 (List.nodup_append.1 hr).1).2,
        (List.nodup_cons.1 (List.nodup_append.1 hr').1).2]
    simp only [block, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hx i hi hiW with ⟨rfl, rfl⟩ | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact absurd hiW hyW
      · exact Or.inl ⟨(hyrr h₂).1, (hyrr h₂).2, hIs (Or.inr hp)⟩
      · exact Or.inr ⟨k, s, p.1, hks, h₁, rfl, Or.inl rfl⟩
    · rcases hb with rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact Or.inl ⟨(hyrr h₁).1, (hyrr h₁).2, hIs (Or.inl hp)⟩
        · exact absurd hiW hyW
        · exact Or.inr ⟨k, s, p.1, hks, h₁, rfl, Or.inr hp⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact Or.inr ⟨k, s, p.1, hks, h₁, rfl, Or.inr hp⟩
        · exact absurd hiW hyW
        · exact Or.inr ⟨k, s, p.2, hks, h₂, rfl, Or.inl rfl⟩
      · -- under the apex there is no vertex of the rim
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        obtain ⟨hd₀, hd₁, hd₂, -⟩ := hrim hp hs (t := {d, k p.1, k p.2}) (by simp [block])
        rcases hi with e | e | e <;> rw [e] at hiW
        exacts [absurd hiW hd₀, absurd hiW hd₁, absurd hiW hd₂]

omit [DecidableEq U] in
/-- An immersion is one on every word with the same members and sides. -/
theorem IsImmersed.congr_rim {f : U → V} {W W' : List U} {D : Finset (Finset U)}
    (h : IsImmersed f W D) (hm : ∀ x, x ∈ W' ↔ x ∈ W) (hs : ∀ p, p ∈ sides W' ↔ p ∈ sides W) :
    IsImmersed f W' D :=
  ⟨fun t ht y hy s hs' x hx hyw => h.injOn_inner t ht y hy s hs' x hx (mt (hm y).2 hyw),
    fun p hp => h.side_ne p ((hs p).1 hp),
    fun t ht a ha b hb haw hbw hab => (h.isSide t ht a ha b hb ((hm a).1 haw) ((hm b).1 hbw)
      hab).imp (hs _).2 (hs _).2,
    fun t ht => (h.exists_inner t ht).imp fun y hy => ⟨hy.1, mt (hm y).1 hy.2⟩,
    fun t ht s hs' y hyt hys hyw a ha b hb haw hbw =>
      h.corner_inj t ht s hs' y hyt hys (mt (hm y).2 hyw) a ha b hb ((hm a).1 haw) ((hm b).1 hbw)⟩

/-- In the filling of a cycle every triangle has a new vertex and two members of the cycle in one
triangle form a side. -/
theorem isImmersed_id_strip {r : List U} (hr : (c :: r ++ r.map q).Nodup) (hlen : 2 ≤ r.length) :
    IsImmersed id r (strip q c (r ++ r.take 1)) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ e => e, fun p hp => ne_of_mem_sides
    (List.nodup_cons.1 (List.nodup_append.1 hr).1).2 hlen hp, fun t ht a ha b hb har hbr hab => ?_,
    fun t ht => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ e => e⟩
  · obtain ⟨p, hp, -, hx⟩ := exists_pair_of_mem_strip ht
    obtain ⟨h₁, h₂⟩ := mem_of_mem_sides hp
    have key : ∀ x ∈ t, x ∈ r → x = p.1 ∨ x = p.2 := fun x hxt hxr => by
      obtain ⟨hxc, -, hxq⟩ := names_ne hr hxr
      rcases hx x hxt with e | e | e | e | e
      exacts [absurd e hxc, Or.inl e, Or.inr e, absurd e (hxq _ h₁).1, absurd e (hxq _ h₂).1]
    rcases key a ha har with rfl | rfl <;> rcases key b hb hbr with rfl | rfl
    exacts [absurd rfl hab, Or.inl hp, Or.inr hp, absurd rfl hab]
  · obtain ⟨p, hp, hb, -⟩ := exists_pair_of_mem_strip ht
    obtain ⟨h₁, -⟩ := mem_of_mem_sides hp
    simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
      not_or] at hr
    obtain ⟨⟨hcr, -⟩, -, -, hd⟩ := hr
    have hq : q p.1 ∉ r := fun e => hd _ e _ (List.mem_map_of_mem h₁) rfl
    simp only [block, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    exacts [⟨q p.1, by simp, hq⟩, ⟨q p.1, by simp, hq⟩, ⟨c, by simp, hcr⟩]

omit [DecidableEq U] in
/-- Every pair of a list that has members between its ends has one of them as a member. -/
theorem exists_mem_of_mem_pairs {a b : U} {l : List U} (hl : l ≠ []) {p : U × U}
    (hp : p ∈ pairs (a :: l ++ [b])) : p.1 ∈ l ∨ p.2 ∈ l := by
  obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.cons_append, List.cons_append, pairs_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact Or.inr (by simp)
  · have h : p.1 ∈ (pairs (x :: (l' ++ [b]))).map Prod.fst := List.mem_map_of_mem hp
    rw [map_fst_pairs, ← List.cons_append, List.dropLast_concat] at h
    exact Or.inl h

variable {I J : U} {u v zs : List U} {c₁ c₂ : U} {q₁ q₂ : U → U}

omit [DecidableEq U] in
/-- A vertex of both rims is on the chord. -/
theorem eq_or_mem_of_mem_rims (hn : (I :: u ++ J :: v ++ zs).Nodup) {x : U}
    (h₁ : x ∈ I :: u ++ J :: zs.reverse) (h₂ : x ∈ I :: zs ++ J :: v) :
    x = I ∨ x = J ∨ x ∈ zs := by
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse] at h₁ h₂
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_cons,
    List.mem_append] at hn
  rcases h₁ with h | h₁ | h | h
  exacts [Or.inl h, (by
    rcases h₂ with h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h),
      absurd rfl (hn.2.1.2.2 x h₁ x (Or.inr h))]),
    Or.inr (Or.inl h), Or.inr (Or.inr h)]

omit [DecidableEq U] in
/-- A side of one of the two rims is a side of the whole or has a vertex on the chord and no
others on the whole but its ends. -/
theorem sides_rims (hz : zs ≠ []) (hn : (I :: u ++ J :: v ++ zs).Nodup) {p : U × U}
    (hp : p ∈ sides (I :: u ++ J :: zs.reverse) ∨ p ∈ sides (I :: zs ++ J :: v)) :
    p ∈ sides (I :: u ++ J :: v) ∨ (p.1 ∈ zs ∨ p.2 ∈ zs) ∧
      ∀ x, x = p.1 ∨ x = p.2 → x ∈ I :: u ++ J :: v → x = I ∨ x = J := by
  have hd : ∀ x ∈ I :: u ++ J :: v, x ∉ zs := fun x hx hx' =>
    (List.nodup_append.1 hn).2.2 x hx x hx' rfl
  have key : ∀ (a b : U) (l : List U), l ≠ [] → (∀ y ∈ l, y ∈ zs) → (a = I ∨ a = J) →
      (b = I ∨ b = J) → p ∈ pairs (a :: l ++ [b]) → (p.1 ∈ zs ∨ p.2 ∈ zs) ∧
        ∀ x, x = p.1 ∨ x = p.2 → x ∈ I :: u ++ J :: v → x = I ∨ x = J := by
    intro a b l hl hsub ha hb h
    refine ⟨(exists_mem_of_mem_pairs hl h).imp (hsub _) (hsub _), fun x hx hxW => ?_⟩
    have hm : x ∈ a :: l ++ [b] := by
      rcases hx with rfl | rfl
      exacts [(mem_of_mem_pairs h).1, (mem_of_mem_pairs h).2]
    rw [List.mem_append, List.mem_cons, List.mem_singleton] at hm
    rcases hm with (rfl | hm) | rfl
    exacts [ha, absurd (hsub x hm) (hd x hxW), hb]
  rw [sides_glue, List.mem_append, sides_glue, List.mem_append] at hp
  rw [sides_glue, List.mem_append]
  rcases hp with (h | h) | (h | h)
  exacts [Or.inl (Or.inl h),
    Or.inr (key J I zs.reverse (by simpa using hz) (by simp) (Or.inr rfl) (Or.inl rfl) h),
    Or.inr (key I J zs hz (fun _ => id) (Or.inl rfl) (Or.inr rfl) h), Or.inl (Or.inr h)]

/-- **The fillings of the two sides of a chord form a disc.** -/
theorem disc_union_chord (hz : zs ≠ []) (hn : (I :: u ++ J :: v ++ zs).Nodup)
    (hlen : 3 ≤ (I :: u ++ J :: v).length)
    (hr₁ : (c₁ :: (I :: u ++ J :: zs.reverse) ++ (I :: u ++ J :: zs.reverse).map q₁).Nodup)
    (hr₂ : (c₂ :: (I :: zs ++ J :: v) ++ (I :: zs ++ J :: v).map q₂).Nodup)
    (hsep : ∀ x ∈ c₁ :: (I :: u ++ J :: zs.reverse).map q₁,
      x ∉ c₂ :: (I :: zs ++ J :: v) ++ (I :: zs ++ J :: v).map q₂)
    (hsep' : ∀ x ∈ c₂ :: (I :: zs ++ J :: v).map q₂, x ∉ I :: u ++ J :: zs.reverse) :
    let D₁ := strip q₁ c₁
      (I :: u ++ J :: zs.reverse ++ (I :: u ++ J :: zs.reverse).take 1)
    let D₂ := strip q₂ c₂ (I :: zs ++ J :: v ++ (I :: zs ++ J :: v).take 1)
    Disc (I :: u ++ J :: zs.reverse) D₁ ∧ Disc (J :: v ++ I :: zs) D₂ ∧
      (∀ t ∈ D₁, ∀ s ∈ D₂, ∀ x ∈ t, x ∈ s → x = I ∨ x = J ∨ x ∈ zs) ∧
      Disc (I :: u ++ J :: v) (D₁ ∪ D₂) := by
  intro D₁ D₂
  obtain ⟨z₀, zs', rfl⟩ := List.exists_cons_of_ne_nil hz
  have hd₁ : Disc (I :: u ++ J :: (z₀ :: zs').reverse) D₁ := by
    obtain ⟨a, m, hm, e⟩ : ∃ a m, m ≠ [] ∧ u ++ J :: (z₀ :: zs').reverse = a :: m := by
      cases u with
      | nil => exact ⟨J, (z₀ :: zs').reverse, by simp, rfl⟩
      | cons a u => exact ⟨a, u ++ J :: (z₀ :: zs').reverse, by simp, rfl⟩
    have e' : I :: u ++ J :: (z₀ :: zs').reverse = I :: a :: m := by rw [List.cons_append, e]
    have := disc_strip (c := c₁) (q := q₁) hm (g₀ := I) (g₁ := a) (e' ▸ hr₁)
    rw [← e'] at this
    exact this
  have hd₂ : Disc (I :: (z₀ :: zs') ++ J :: v) D₂ :=
    disc_strip (c := c₂) (q := q₂) (g₀ := I) (g₁ := z₀) (m := zs' ++ J :: v) (by simp) hr₂
  have hvert : ∀ t ∈ D₁, ∀ x ∈ t, x = c₁ ∨ x ∈ I :: u ++ J :: (z₀ :: zs').reverse ∨
      x ∈ (I :: u ++ J :: (z₀ :: zs').reverse).map q₁ := by
    intro t ht x hx
    rcases mem_of_mem_strip ht hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((List.mem_append.1 h).elim id List.mem_of_mem_take))
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact Or.inr (Or.inr (List.mem_map_of_mem
        ((List.mem_append.1 hy).elim id List.mem_of_mem_take)))
  refine ⟨hd₁, Disc.rotate_append (I :: z₀ :: zs') (J :: v) hd₂, fun t ht s hs x hxt hxs => ?_, ?_⟩
  · have h₂ : x ∈ c₂ :: (I :: (z₀ :: zs') ++ J :: v) ++ (I :: (z₀ :: zs') ++ J :: v).map q₂ := by
      rcases mem_of_mem_strip hs hxs with rfl | h | h
      · simp
      · exact List.mem_append_left _
          (List.mem_cons_of_mem _ ((List.mem_append.1 h).elim id List.mem_of_mem_take))
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
        exact List.mem_append_right _ (List.mem_map_of_mem
          ((List.mem_append.1 hy).elim id List.mem_of_mem_take))
    rcases hvert t ht x hxt with rfl | h | h
    · exact absurd h₂ (hsep _ List.mem_cons_self)
    · rcases List.mem_append.1 h₂ with h' | h'
      · rcases List.mem_cons.1 h' with rfl | h'
        · exact absurd h (hsep' _ List.mem_cons_self)
        · exact eq_or_mem_of_mem_rims hn h h'
      · exact absurd h (hsep' _ (List.mem_cons_of_mem _ h'))
    · exact absurd h₂ (hsep _ (List.mem_cons_of_mem _ h))
  have hd₁n := hd₁.nodup
  have hne : I ≠ J := fun e => (List.nodup_cons.1 (List.nodup_append.1 hn).1).1 (by simp [e])
  refine disc_union_strip (A := D₁) ?_ hr₂ hd₁ (fun t ht y hy => ?_) fun hv t ht h₀ h₁ => ?_
  · rcases v with _ | ⟨b, v'⟩
    · rcases u with _ | ⟨a, u'⟩
      · exact absurd hlen (by simp)
      · exact Or.inr (List.cons_ne_nil a u')
    · exact Or.inl (List.cons_ne_nil b v')
  · refine ⟨fun e => ?_, fun hm => ?_, fun hv => ?_⟩
    · subst e
      rcases hvert t ht _ hy with h | h | h
      exacts [hsep _ List.mem_cons_self (by simp [← h]), hsep' _ List.mem_cons_self h,
        hsep _ (List.mem_cons_of_mem _ h) (by simp)]
    · rcases hvert t ht _ hy with rfl | h | h
      exacts [hsep _ List.mem_cons_self (List.mem_append_right _ hm),
        hsep' _ (List.mem_cons_of_mem _ hm) h,
        hsep _ (List.mem_cons_of_mem _ h) (List.mem_append_right _ hm)]
    · have hy₂ : y ∈ c₂ :: (I :: (z₀ :: zs') ++ J :: v) ++ (I :: (z₀ :: zs') ++ J :: v).map q₂ :=
        List.mem_append_left _ (by simp [hv])
      rcases hvert t ht _ hy with rfl | h | h
      · exact hsep _ List.mem_cons_self hy₂
      · have hn₂ := (List.nodup_cons.1 (List.nodup_append.1 hr₂).1).2
        obtain ⟨-, hJv, hdis⟩ := List.nodup_append.1 hn₂
        rcases eq_or_mem_of_mem_rims hn h (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
          with rfl | rfl | hyz
        exacts [hdis _ List.mem_cons_self _ (List.mem_cons_of_mem _ hv) rfl,
          (List.nodup_cons.1 hJv).1 hv,
          hdis _ (List.mem_cons_of_mem _ hyz) _ (List.mem_cons_of_mem _ hv) rfl]
      · exact hsep _ (List.mem_cons_of_mem _ h) hy₂
  -- with `v` empty the two ends are no side of the first rim
  obtain ⟨u₀, u', rfl⟩ : ∃ a l, u = a :: l :=
    List.exists_cons_of_ne_nil fun e => by subst e hv; simp at hlen
  obtain ⟨p, hp, -, hx⟩ := exists_pair_of_mem_strip ht
  obtain ⟨m₁, m₂⟩ := mem_of_mem_sides hp
  have hI : I ∈ I :: (u₀ :: u') ++ J :: (z₀ :: zs').reverse := by simp
  have hJ : J ∈ I :: (u₀ :: u') ++ J :: (z₀ :: zs').reverse := by simp
  have hpick : ∀ {x}, x ∈ I :: (u₀ :: u') ++ J :: (z₀ :: zs').reverse → x ∈ t →
      x = p.1 ∨ x = p.2 := fun {x} hx' hxt => by
    obtain ⟨hc, -, hq⟩ := names_ne hr₁ hx'
    rcases hx _ hxt with e | e | e | e | e
    exacts [absurd e hc, Or.inl e, Or.inr e, absurd e (hq _ m₁).1, absurd e (hq _ m₂).1]
  have hnext : (I, u₀) ∈ sides (I :: (u₀ :: u') ++ J :: (z₀ :: zs').reverse) := by
    rw [List.cons_append, List.cons_append, sides_cons_cons]
    exact List.mem_cons_self
  have hprev : (z₀, I) ∈ sides (I :: (u₀ :: u') ++ J :: (z₀ :: zs').reverse) := by
    rw [show I :: (u₀ :: u') ++ J :: (z₀ :: zs').reverse =
      (I :: u₀ :: (u' ++ J :: zs'.reverse)) ++ [z₀] by simp, mem_sides_rotate, sides_cons_cons]
    exact List.mem_cons_self
  rcases hpick hI h₀ with e | e <;> rcases hpick hJ h₁ with e' | e'
  · exact hne (e.trans e'.symm)
  · have h := sides_inj hd₁n hp hnext (Or.inl e.symm)
    rw [h] at e'
    exact (List.nodup_append.1 hd₁n).2.2 u₀ (by simp) J List.mem_cons_self e'.symm
  · have h := sides_inj hd₁n hp hprev (Or.inr e.symm)
    rw [h] at e'
    exact (List.nodup_cons.1 (List.nodup_append.1 hd₁n).2.1).1 (by simp [e'])
  · exact hne (e.trans e'.symm)

/-- The fillings of the two sides of a chord are immersed when the new vertices have new images
and the ends of the chord different ones. -/
theorem isImmersed_chord {f : U → V} (hz : zs ≠ []) (hn : (I :: u ++ J :: v ++ zs).Nodup)
    (hr₁ : (c₁ :: (I :: u ++ J :: zs.reverse) ++ (I :: u ++ J :: zs.reverse).map q₁).Nodup)
    (hr₂ : (c₂ :: (I :: zs ++ J :: v) ++ (I :: zs ++ J :: v).map q₂).Nodup)
    (hsep : ∀ x ∈ c₁ :: (I :: u ++ J :: zs.reverse).map q₁,
      x ∉ c₂ :: (I :: zs ++ J :: v) ++ (I :: zs ++ J :: v).map q₂)
    (hsep' : ∀ x ∈ c₂ :: (I :: zs ++ J :: v).map q₂, x ∉ I :: u ++ J :: zs.reverse)
    (hnew : ∀ x ∈ c₁ :: (I :: u ++ J :: zs.reverse).map q₁ ++
      c₂ :: (I :: zs ++ J :: v).map q₂, x ∉ I :: u ++ J :: v)
    (hinj : ∀ x, (x ∈ c₁ :: (I :: u ++ J :: zs.reverse) ++ (I :: u ++ J :: zs.reverse).map q₁ ∨
      x ∈ c₂ :: (I :: zs ++ J :: v) ++ (I :: zs ++ J :: v).map q₂) → x ∉ I :: u ++ J :: v →
      ∀ y, (y ∈ c₁ :: (I :: u ++ J :: zs.reverse) ++ (I :: u ++ J :: zs.reverse).map q₁ ∨
        y ∈ c₂ :: (I :: zs ++ J :: v) ++ (I :: zs ++ J :: v).map q₂) → f x = f y → x = y)
    (hW : ∀ p ∈ sides (I :: u ++ J :: v), f p.1 ≠ f p.2) (hIJ : f I ≠ f J) :
    IsImmersed f (I :: u ++ J :: v)
      (strip q₁ c₁ (I :: u ++ J :: zs.reverse ++ (I :: u ++ J :: zs.reverse).take 1) ∪
        strip q₂ c₂ (I :: zs ++ J :: v ++ (I :: zs ++ J :: v).take 1)) := by
  have hd : ∀ x ∈ I :: u ++ J :: v, x ∉ zs := fun x hx hx' =>
    (List.nodup_append.1 hn).2.2 x hx x hx' rfl
  refine isImmersed_strips hW hr₁ hr₂ hnew hsep hsep' hinj (fun p hp h₁ h₂ => ?_) ?_ ?_
  · exact (sides_rims hz hn hp).resolve_right fun h =>
      h.1.elim (hd _ h₁) (hd _ h₂)
  · intro y hy hy' hyW a a' ha ha' haW haW' e
    have hend : ∀ {a}, IsSide (I :: u ++ J :: zs.reverse) y a ∨ IsSide (I :: zs ++ J :: v) y a →
        a ∈ I :: u ++ J :: v → a = I ∨ a = J := by
      intro a h haW
      have h' : (y, a) ∈ sides (I :: u ++ J :: zs.reverse) ∨ (y, a) ∈ sides (I :: zs ++ J :: v) ∨
          (a, y) ∈ sides (I :: u ++ J :: zs.reverse) ∨ (a, y) ∈ sides (I :: zs ++ J :: v) := by
        rcases h with (h | h) | (h | h)
        exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))]
      rw [← or_assoc] at h'
      rcases h' with h' | h'
      · rcases sides_rims hz hn h' with h'' | ⟨-, h''⟩
        · exact absurd (mem_of_mem_sides h'').1 hyW
        · exact h'' a (Or.inr rfl) haW
      · rcases sides_rims hz hn h' with h'' | ⟨-, h''⟩
        · exact absurd (mem_of_mem_sides h'').2 hyW
        · exact h'' a (Or.inl rfl) haW
    rcases hend ha haW with rfl | rfl <;> rcases hend ha' haW' with rfl | rfl
    exacts [rfl, absurd e hIJ, absurd e.symm hIJ, rfl]
  · intro y hy
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse] at hy ⊢
    tauto

/-- The new vertices of a disc with a chord of `n` inner vertices and a rim of `N` vertices: the
inner vertices, and on each side an apex and a vertex beside each vertex of the rim. -/
abbrev ChordNames (n N : ℕ) : Type :=
  Fin n ⊕ Bool × Option (Fin (N + n + 1))

/-- **An immersed disc with a new chord.**  Two vertices of the rim with different images are
joined by a chord of `n` inner vertices between two discs without edges between rim vertices but
their sides, which together are an immersed disc with the same word on the rim. -/
theorem exists_chordDiscs [Infinite V] {π : U → V} {i j : U} {u v : List U}
    (hw : (i :: u ++ j :: v).Nodup) (hlen : 3 ≤ (i :: u ++ j :: v).length)
    (hside : ∀ p ∈ sides (i :: u ++ j :: v), π p.1 ≠ π p.2) (hij : π i ≠ π j)
    {n : ℕ} (hn : 0 < n) :
    let N := (i :: u ++ j :: v).length
    let zs : List (U ⊕ ChordNames n N) := (List.finRange n).map fun a => .inr (.inl a)
    ∃ (π₂ : U ⊕ ChordNames n N → V) (D₁ D₂ : Finset (Finset (U ⊕ ChordNames n N))),
      (∀ x, π₂ (.inl x) = π x) ∧ Function.Injective (fun x => π₂ (.inr x)) ∧
      (∀ x, π₂ (.inr x) ∉ rimImage π (i :: u ++ j :: v)) ∧
      Disc (.inl i :: u.map .inl ++ .inl j :: zs.reverse) D₁ ∧
      Disc (.inl j :: v.map .inl ++ .inl i :: zs) D₂ ∧
      (∀ t ∈ D₁, ∀ s ∈ D₂, ∀ x ∈ t, x ∈ s → x = .inl i ∨ x = .inl j ∨ x ∈ zs) ∧
      (IsImmersed id (.inl i :: u.map .inl ++ .inl j :: zs.reverse) D₁ ∧
        IsImmersed id (.inl j :: v.map .inl ++ .inl i :: zs) D₂) ∧
      Disc ((i :: u ++ j :: v).map .inl) (D₁ ∪ D₂) ∧
      IsImmersed π₂ ((i :: u ++ j :: v).map .inl) (D₁ ∪ D₂) ∧
      ((i :: u ++ j :: v).map .inl).map π₂ = (i :: u ++ j :: v).map π := by
  intro N zs
  let _ : BEq (U ⊕ ChordNames n N) := instBEqOfDecidableEq
  have : Infinite ↥(rimImage π (i :: u ++ j :: v))ᶜ :=
    (List.finite_toSet _).infinite_compl.to_subtype
  let e₁ : ChordNames n N ↪ ↥(rimImage π (i :: u ++ j :: v))ᶜ :=
    ((Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding _)
  let π₂ : U ⊕ ChordNames n N → V := Sum.elim π fun x => (e₁ x : V)
  let W : List (U ⊕ ChordNames n N) :=
    Sum.inl i :: u.map Sum.inl ++ Sum.inl j :: v.map Sum.inl
  have hW : (i :: u ++ j :: v).map Sum.inl = W := by simp [W]
  let names := W ++ zs
  let q : Bool → U ⊕ ChordNames n N → U ⊕ ChordNames n N := fun b g =>
    .inr (.inr (b, some ⟨names.idxOf g, lt_of_le_of_lt names.idxOf_le_length
      (by simp [names, W, zs, N]; omega)⟩))
  let c : Bool → U ⊕ ChordNames n N := fun b => .inr (.inr (b, none))
  have hzs : zs ≠ [] := fun e => by
    have := congrArg List.length e
    simp [zs] at this
    omega
  -- old names, the chord, new names
  have hold : ∀ {y}, y ∈ names → (∀ b, y ≠ c b) ∧ ∀ b g, y ≠ q b g := fun {y} hy => by
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 (hW ▸ hy)
      exact ⟨fun b => by simp [c], fun b g => by simp [q]⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨fun b => by simp [c], fun b g => by simp [q]⟩
  have hznd : zs.Nodup := (List.nodup_finRange n).map fun a b e => by simpa using e
  have hnd : names.Nodup := List.nodup_append.2 ⟨hW ▸ hw.map Sum.inl_injective, hznd,
    fun a ha b hb e => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 (hW ▸ ha)
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
      simp at e⟩
  have hrim : ∀ {r : List (U ⊕ ChordNames n N)} {l : List (U ⊕ ChordNames n N)},
      (r ++ l).Perm names → ∀ b, (c b :: r ++ r.map (q b)).Nodup := fun {r l} hp b => by
    have hr : r.Nodup := (List.nodup_append.1 (hp.nodup_iff.2 hnd)).1
    have hsub : ∀ {y}, y ∈ r → y ∈ names := fun h => hp.subset (List.mem_append_left _ h)
    simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
      List.mem_map, not_or]
    refine ⟨⟨fun h => (hold (hsub h)).1 b rfl, fun ⟨g, _, h⟩ => by simp [c, q] at h⟩, hr,
      hr.map_on fun g hg g' _ h => ?_, ?_⟩
    · simp only [q, Sum.inr.injEq, Prod.mk.injEq, true_and, Option.some.injEq, Fin.mk.injEq] at h
      exact (List.idxOf_inj (hsub hg)).1 h
    · rintro y hy x ⟨g, -, rfl⟩
      exact (hold (hsub hy)).2 b g
  let r₁ : List (U ⊕ ChordNames n N) := .inl i :: u.map .inl ++ .inl j :: zs.reverse
  let r₂ : List (U ⊕ ChordNames n N) := .inl i :: zs ++ .inl j :: v.map .inl
  have hp₁ : (r₁ ++ v.map Sum.inl).Perm names := List.perm_iff_count.2 fun a => by
    simp [r₁, names, W, List.count_cons, List.count_append]
    omega
  have hp₂ : (r₂ ++ u.map Sum.inl).Perm names := List.perm_iff_count.2 fun a => by
    simp [r₂, names, W, List.count_cons, List.count_append]
    omega
  have hsub₁ : ∀ y ∈ r₁, y ∈ names := fun y hy => hp₁.subset (List.mem_append_left _ hy)
  have hsub₂ : ∀ y ∈ r₂, y ∈ names := fun y hy => hp₂.subset (List.mem_append_left _ hy)
  have hfresh : ∀ {b} {r : List (U ⊕ ChordNames n N)} {x}, x ∈ c b :: r.map (q b) →
      x ∉ names ∧ ∃ o, x = Sum.inr (Sum.inr (b, o)) := fun {b r x} hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨fun h => (hold h).1 b rfl, _, rfl⟩
    · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨fun h => (hold h).2 b g rfl, _, rfl⟩
  have hsep : ∀ x ∈ c true :: r₁.map (q true), x ∉ c false :: r₂ ++ r₂.map (q false) := by
    intro x hx hx'
    obtain ⟨hx₁, o, rfl⟩ := hfresh hx
    rcases List.mem_append.1 hx' with h | h
    · rcases List.mem_cons.1 h with h | h
      exacts [by simp [c] at h, hx₁ (hsub₂ _ h)]
    · obtain ⟨g, -, h⟩ := List.mem_map.1 h
      simp [q] at h
  have hsep' : ∀ x ∈ c false :: r₂.map (q false), x ∉ r₁ := fun x hx h =>
    (hfresh hx).1 (hsub₁ _ h)
  obtain ⟨hd₁, hd₂, hmeet, hd⟩ := disc_union_chord hzs hnd
    (by simpa [W, ← hW] using hlen) (hrim hp₁ true) (hrim hp₂ false) hsep hsep'
  have himm := isImmersed_chord (f := π₂) hzs hnd (hrim hp₁ true) (hrim hp₂ false) hsep hsep'
    (fun x hx => ?_) (fun x hx hxW y hy e => ?_) ?_ hij
  · refine ⟨π₂, _, _, fun x => rfl, fun a b h => e₁.injective (Subtype.ext h),
      fun x => (e₁ x).2, hd₁, hd₂, hmeet, ⟨isImmersed_id_strip (hrim hp₁ true) (by simp; omega),
        (isImmersed_id_strip (hrim hp₂ false) (by simp [r₂]; omega)).congr_rim
          (fun x => List.perm_append_comm.mem_iff)
          fun p => mem_sides_append_comm _ _⟩, hW ▸ hd, hW ▸ himm, ?_⟩
    rw [List.map_map]
    rfl
  · rcases List.mem_append.1 hx with h | h <;>
      exact fun h' => (hfresh h).1 (List.mem_append_left _ h')
  · have key : ∀ {y}, (y ∈ c true :: r₁ ++ r₁.map (q true) ∨
        y ∈ c false :: r₂ ++ r₂.map (q false)) → y ∈ W ∨ ∃ a, y = Sum.inr a := by
      intro y hy
      have h : y ∈ names ∨ ∃ a, y = Sum.inr a := by
        rcases hy with h | h <;> rcases List.mem_append.1 h with h | h
        · rcases List.mem_cons.1 h with rfl | h
          exacts [Or.inr ⟨_, rfl⟩, Or.inl (hsub₁ _ h)]
        · obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
          exact Or.inr ⟨_, rfl⟩
        · rcases List.mem_cons.1 h with rfl | h
          exacts [Or.inr ⟨_, rfl⟩, Or.inl (hsub₂ _ h)]
        · obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
          exact Or.inr ⟨_, rfl⟩
      rcases h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
          exact Or.inr ⟨_, rfl⟩
      · exact Or.inr h
    obtain ⟨a, rfl⟩ := (key hx).resolve_left hxW
    rcases key hy with hy | ⟨b, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (hW ▸ hy)
      exact absurd (List.mem_map.2 ⟨b, hb, e.symm⟩) (e₁ a).2
    · exact congrArg Sum.inr (e₁.injective (Subtype.ext e))
  · intro p hp
    rw [show Sum.inl i :: u.map Sum.inl ++ Sum.inl j :: v.map Sum.inl =
      (i :: u ++ j :: v).map (Sum.inl (β := ChordNames n N)) from hW.symm, sides_map] at hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact hside p' hp'

end ShortProofs.TuraevViroExtended.DiscMoves
