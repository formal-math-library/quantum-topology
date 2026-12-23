/-
The orientation and the Euler count of a triangulated disc with embedded rim.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Cone
import Mathlib.Data.Finset.Powerset

/-!
# The triangles of a disc in cyclic order

The triangles of a disc can be given cyclic orders in the sense of the rim.  An ordered pair of
neighbours is then either a side of exactly one triangle or a side of the rim read backwards.  The
neighbours of a vertex are chained by triangles, the disc is connected, and the vertices and the
triangles are one more than the sides.

## Main definitions

* `IsOriented w D σ`: the orders `σ` of the triangles fit the rim.

## Main results

* `Disc.exists_isOriented`: such orders exist.
* `Disc.eqvGen_link`: the neighbours of a vertex are chained.
* `Disc.apply_eq_apply`: connectedness.
* `Disc.card_discVertices_add_card`: the Euler count.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {V : Type*}

/-- A cycle of at least three vertices without repetition has no side in both directions. -/
theorem swap_notMem_sides {u v : V} {l : List V} (h : (u :: v :: l).Nodup) (hl : l ≠ []) :
    (v, u) ∉ sides (u :: v :: l) := by
  obtain ⟨z, m, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  intro e
  rw [sides_cons_cons, List.mem_cons] at e
  rcases e with e | e
  · exact h.1.1 (congrArg Prod.fst e).symm
  · have := eq_head_of_mem_pairs (m := z :: m ++ [u]) (by simp; tauto) e
    simp at this
    exact h.1.2.1 this.symm

/-- The two members of a side of a cycle without repetition of at least two vertices differ. -/
theorem ne_of_mem_sides {p : V × V} : ∀ {w : List V}, w.Nodup → 2 ≤ w.length →
    p ∈ sides w → p.1 ≠ p.2
  | [], _, h, _ => by simp at h
  | a :: l, hw, h, hp => by
    intro e
    have hl : l ≠ [] := fun hl => by simp [hl] at h
    obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil hl
    simp only [List.nodup_cons, List.mem_cons, not_or] at hw
    have key : ∀ L : List V, L.Nodup → p ∈ pairs L → False := fun L hL hp => by
      induction L with
      | nil => exact List.not_mem_nil hp
      | cons c L ih =>
        cases L with
        | nil => exact List.not_mem_nil hp
        | cons d L =>
          rcases List.mem_cons.1 hp with rfl | hp
          · exact (List.nodup_cons.1 hL).1 (by simp [show c = d from e])
          · exact ih (List.nodup_cons.1 hL).2 hp
    rw [sides_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hw.1.1 e
    · exact key _ (by simp [List.nodup_cons, List.nodup_append]; grind) hp

/-- Reversing a list reverses its pairs. -/
theorem mem_pairs_reverse {p : V × V} : ∀ l : List V, p ∈ pairs l.reverse ↔ p.swap ∈ pairs l
  | [] => by simp [pairs_nil]
  | [a] => by simp [pairs_singleton]
  | a :: b :: l => by
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      pairs_append_cons, ← List.reverse_cons, List.mem_append, mem_pairs_reverse (b :: l),
      pairs_cons_cons, pairs_cons_cons, pairs_singleton]
    obtain ⟨x, y⟩ := p
    simp [Prod.ext_iff, or_comm, and_comm]

/-- Reversing a cycle reverses its sides. -/
theorem mem_sides_reverse {p : V × V} : ∀ w : List V, p ∈ sides w.reverse ↔ p.swap ∈ sides w
  | [] => by simp [sides, pairs_nil]
  | a :: l => by
    rw [List.reverse_cons, mem_sides_rotate,
      show sides (a :: l.reverse) = pairs (a :: l.reverse ++ [a]) from rfl,
      show a :: l.reverse ++ [a] = (a :: l ++ [a]).reverse by simp, mem_pairs_reverse]
    rfl

variable [DecidableEq V] {w : List V} {D : Finset (Finset V)}

/-- The cyclic orders `σ` of the triangles of `D` fit the rim `w`. -/
structure IsOriented (w : List V) (D : Finset (Finset V)) (σ : Finset V → List V) : Prop where
  exists_eq : ∀ t ∈ D, ∃ x y z, [x, y, z].Nodup ∧ σ t = [x, y, z] ∧ t = {x, y, z}
  swap_notMem : ∀ t ∈ D, ∀ p ∈ sides (σ t), p.swap ∉ sides w
  eq_of_mem : ∀ t ∈ D, ∀ s ∈ D, ∀ p ∈ sides (σ t), p ∈ sides (σ s) → t = s
  exists_side : ∀ t ∈ D, ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
    (y, x) ∈ sides w ∨ ∃ s ∈ D, (x, y) ∈ sides (σ s)

/-- The members of a side of an ordered triangle lie in it and differ. -/
theorem IsOriented.mem_of_mem {σ : Finset V → List V} (hσ : IsOriented w D σ) {t : Finset V}
    (ht : t ∈ D) {p : V × V} (hp : p ∈ sides (σ t)) : p.1 ∈ t ∧ p.2 ∈ t ∧ p.1 ≠ p.2 := by
  obtain ⟨x, y, z, hn, e, rfl⟩ := hσ.exists_eq t ht
  rw [e] at hp
  exact ⟨by simpa using (mem_of_mem_sides hp).1, by simpa using (mem_of_mem_sides hp).2,
    ne_of_mem_sides hn (by simp) hp⟩

namespace Disc

omit [DecidableEq V] in
/-- The sides of the triangle, in its order. -/
theorem sides_triangle (x y z : V) : sides [x, y, z] = [(x, y), (y, z), (z, x)] :=
  rfl

/-- Two discs glued along a side have no triangle in common. -/
theorem notMem_of_meet {u v : V} {w₁ : List V} {D₁ D₂ : Finset (Finset V)} (h₁ : Disc w₁ D₁)
    (hmeet : ∀ t ∈ D₁, ∀ s ∈ D₂, ∀ x ∈ t, x ∈ s → x = u ∨ x = v) {t : Finset V} (ht : t ∈ D₁) :
    t ∉ D₂ := fun e => by
  have hsub : t ⊆ ({u, v} : Finset V) := fun y hy => by simpa using hmeet t ht t e y hy hy
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [h₁.card_eq ht] at this
  omega

/-- **The triangles of a disc can be ordered in the sense of the rim.** -/
theorem exists_isOriented (hd : Disc w D) : ∃ σ, IsOriented w D σ := by
  induction hd with
  | @triangle a b c h =>
    refine ⟨fun _ => [a, b, c], fun t ht => ⟨a, b, c, h, rfl, Finset.mem_singleton.1 ht⟩, ?_,
      fun t ht s hs _ _ _ => (Finset.mem_singleton.1 ht).trans (Finset.mem_singleton.1 hs).symm,
      ?_⟩
    all_goals simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    · intro t _ p hp
      rw [sides_triangle] at hp ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl | rfl <;> simp [Prod.ext_iff] <;> grind
    · intro t ht x hx y hy hxy
      rw [Finset.mem_singleton.1 ht] at hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      simp only [sides_triangle, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_singleton,
        exists_eq_left, Prod.ext_iff]
      grind
  | @notch a x b l D h hl hab ih =>
    obtain ⟨σ, hσ⟩ := ih
    have hn := h.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨hax, hne, hal⟩, ⟨hxb, hxl⟩, hbl, hl'⟩ := hn
    let T : Finset V := {a, x, b}
    have hT : T ∉ D := fun e => hab T e (by simp [T]) (by simp [T])
    let σ' := Function.update σ T [a, b, x]
    have hσT : σ' T = [a, b, x] := Function.update_self T [a, b, x] σ
    have hσD : ∀ t ∈ D, σ' t = σ t := fun t ht =>
      Function.update_of_ne (fun e : t = T => hT (e ▸ ht)) [a, b, x] σ
    have hold : sides (a :: x :: b :: l) = (a, x) :: (x, b) :: pairs (b :: l ++ [a]) := by
      rw [sides_cons_cons, List.cons_append, List.cons_append, pairs_cons_cons]
    have hnew : sides (a :: b :: l) = (a, b) :: pairs (b :: l ++ [a]) := sides_cons_cons a b l
    have hba : (b, a) ∉ sides (a :: b :: l) :=
      swap_notMem_sides (by simp [List.nodup_cons, hne, hal, hbl, hl']) hl
    have hx : ∀ p ∈ sides (a :: b :: l), p.1 ≠ x ∧ p.2 ≠ x := fun p hp => by
      obtain ⟨e₁, e₂⟩ := mem_of_mem_sides hp
      simp only [List.mem_cons] at e₁ e₂
      constructor <;> intro e <;> grind
    have hiff : ∀ p : V × V, p ≠ (a, b) → p ≠ (a, x) → p ≠ (x, b) →
        (p ∈ sides (a :: b :: l) ↔ p ∈ sides (a :: x :: b :: l)) := fun p h₁ h₂ h₃ => by
      simp [hold, hnew, h₁, h₂, h₃]
    have hTsides : ∀ p, p ∈ sides (σ' T) ↔ p = (a, b) ∨ p = (b, x) ∨ p = (x, a) := fun p => by
      simp [hσT, sides_triangle]
    refine ⟨σ', fun t ht => ?_, fun t ht p hp => ?_, fun t ht s hs p hp hp' => ?_,
      fun t ht y hy z hz hyz => ?_⟩
    · rcases Finset.mem_insert.1 ht with rfl | ht
      · exact ⟨a, b, x, by simp [hne, hax, Ne.symm hxb], hσT, by ext; simp; tauto⟩
      · rw [hσD t ht]
        exact hσ.exists_eq t ht
    · rcases Finset.mem_insert.1 ht with rfl | ht
      · rcases (hTsides p).1 hp with rfl | rfl | rfl
        exacts [hba, fun e => (hx _ e).1 rfl, fun e => (hx _ e).2 rfl]
      · rw [hσD t ht] at hp
        obtain ⟨h₁, h₂, -⟩ := hσ.mem_of_mem ht hp
        intro e
        by_cases hp₁ : p.swap = (a, b)
        · rw [Prod.ext_iff] at hp₁
          exact hab t ht (by simpa using (congrArg (· ∈ t) hp₁.1).mp h₂)
            (by simpa using (congrArg (· ∈ t) hp₁.2).mp h₁)
        · exact hσ.swap_notMem t ht p hp ((hiff _ hp₁
            (fun e' => (hx _ e).2 (congrArg Prod.snd e'))
            fun e' => (hx _ e).1 (congrArg Prod.fst e')).1 e)
    · have key : ∀ t ∈ D, ∀ p ∈ sides (σ t), p ∉ sides (σ' T) := fun t ht p hp e => by
        obtain ⟨h₁, h₂, -⟩ := hσ.mem_of_mem ht hp
        rcases (hTsides p).1 e with rfl | rfl | rfl
        · exact hab t ht h₁ h₂
        · exact hσ.swap_notMem t ht _ hp (by simp [hold])
        · exact hσ.swap_notMem t ht _ hp (by simp [hold])
      rcases Finset.mem_insert.1 ht with rfl | ht <;> rcases Finset.mem_insert.1 hs with rfl | hs
      · rfl
      · exact absurd hp (key s hs p (hσD s hs ▸ hp'))
      · exact absurd hp' (key t ht p (hσD t ht ▸ hp))
      · exact hσ.eq_of_mem t ht s hs p (hσD t ht ▸ hp) (hσD s hs ▸ hp')
    · by_cases h₁ : (z, y) = (a, b)
      · exact Or.inl (by rw [h₁, hnew]; exact List.mem_cons_self)
      by_cases h₂ : (y, z) ∈ sides (σ' T)
      · exact Or.inr ⟨T, Finset.mem_insert_self _ _, h₂⟩
      have hold' : ∃ s ∈ D, y ∈ s ∧ z ∈ s := by
        rcases Finset.mem_insert.1 ht with rfl | ht
        · obtain ⟨s, hs, hsa, hsx⟩ := h.exists_mem_side (p := (a, x)) (by simp [hold])
          obtain ⟨r, hr, hrx, hrb⟩ := h.exists_mem_side (p := (x, b)) (by simp [hold])
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
          rw [hTsides] at h₂
          simp only [Prod.ext_iff] at h₁ h₂
          rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
          all_goals first
            | exact absurd rfl hyz
            | exact ⟨s, hs, hsa, hsx⟩
            | exact ⟨r, hr, hrx, hrb⟩
            | grind
        · exact ⟨t, ht, hy, hz⟩
      obtain ⟨r, hr, hyr, hzr⟩ := hold'
      rcases hσ.exists_side r hr y hyr z hzr hyz with e | ⟨s, hs, e⟩
      · refine Or.inl ((hiff _ h₁ (fun e' => ?_) fun e' => ?_).2 e)
        all_goals
          rw [Prod.ext_iff] at e'
          exact h₂ ((hTsides _).2 (by simp only [Prod.ext_iff] at e' ⊢; grind))
      · exact Or.inr ⟨s, Finset.mem_insert_of_mem hs, (hσD s hs).symm ▸ e⟩
  | @glue u v l₁ l₂ D₁ D₂ h₁ h₂ hmeet ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁
    obtain ⟨σ₂, hσ₂⟩ := ih₂
    have hl₁ : l₁ ≠ [] := fun e => by simpa [e] using h₁.three_le_length
    have hl₂ : l₂ ≠ [] := fun e => by simpa [e] using h₂.three_le_length
    have hW := (Disc.glue h₁ h₂ hmeet).nodup
    have hside : ∀ p : V × V, p ∈ sides (u :: l₂ ++ v :: l₁) ↔
        p ∈ pairs (u :: l₂ ++ [v]) ∨ p ∈ pairs (v :: l₁ ++ [u]) := fun p => by
      rw [sides_glue, List.mem_append]
    have hnuv := not_isSide_glue hW hl₁ hl₂
    have hvu₁ : (v, u) ∉ sides (u :: v :: l₁) := swap_notMem_sides h₁.nodup hl₁
    have huv₂ : (u, v) ∉ sides (v :: u :: l₂) := swap_notMem_sides h₂.nodup hl₂
    have hmeet' : ∀ t ∈ D₁, ∀ s ∈ D₂, ∀ p : V × V, p.1 ≠ p.2 → p.1 ∈ t → p.2 ∈ t → p.1 ∈ s →
        p.2 ∈ s → p = (u, v) ∨ p = (v, u) := fun t ht s hs p hne a₁ a₂ b₁ b₂ => by
      rcases hmeet t ht s hs _ a₁ b₁ with e | e <;> rcases hmeet t ht s hs _ a₂ b₂ with e' | e' <;>
        simp [Prod.ext_iff, e, e'] at hne ⊢
    let σ := fun t => if t ∈ D₁ then σ₁ t else σ₂ t
    have e₁ : ∀ t ∈ D₁, σ t = σ₁ t := fun t ht => if_pos ht
    have e₂ : ∀ t ∈ D₂, σ t = σ₂ t := fun t ht => if_neg fun e => h₁.notMem_of_meet hmeet e ht
    refine ⟨σ, fun t ht => ?_, fun t ht p hp e => ?_, fun t ht s hs p hp hp' => ?_,
      fun t ht y hy z hz hyz => ?_⟩
    · rcases Finset.mem_union.1 ht with ht | ht
      · exact e₁ t ht ▸ hσ₁.exists_eq t ht
      · exact e₂ t ht ▸ hσ₂.exists_eq t ht
    · rcases Finset.mem_union.1 ht with ht | ht
      · rw [e₁ t ht] at hp
        obtain ⟨m₁, m₂, hne⟩ := hσ₁.mem_of_mem ht hp
        rcases (hside _).1 e with e' | e'
        · obtain ⟨s, hs, n₂, n₁⟩ := h₂.exists_mem_side (p := p.swap)
            (by rw [sides_cons_cons]; exact List.mem_cons_of_mem _ e')
          rcases hmeet' t ht s hs p hne m₁ m₂ n₁ n₂ with rfl | rfl
          exacts [hnuv (Or.inr e), hnuv (Or.inl e)]
        · exact hσ₁.swap_notMem t ht p hp (by rw [sides_cons_cons]; exact List.mem_cons_of_mem _ e')
      · rw [e₂ t ht] at hp
        obtain ⟨m₁, m₂, hne⟩ := hσ₂.mem_of_mem ht hp
        rcases (hside _).1 e with e' | e'
        · exact hσ₂.swap_notMem t ht p hp (by rw [sides_cons_cons]; exact List.mem_cons_of_mem _ e')
        · obtain ⟨s, hs, n₂, n₁⟩ := h₁.exists_mem_side (p := p.swap)
            (by rw [sides_cons_cons]; exact List.mem_cons_of_mem _ e')
          rcases hmeet' s hs t ht p hne n₁ n₂ m₁ m₂ with rfl | rfl
          exacts [hnuv (Or.inr e), hnuv (Or.inl e)]
    · have key : ∀ t ∈ D₁, ∀ s ∈ D₂, p ∈ sides (σ₁ t) → p ∈ sides (σ₂ s) → False :=
        fun t ht s hs hp hp' => by
          obtain ⟨m₁, m₂, hne⟩ := hσ₁.mem_of_mem ht hp
          obtain ⟨n₁, n₂, -⟩ := hσ₂.mem_of_mem hs hp'
          rcases hmeet' t ht s hs p hne m₁ m₂ n₁ n₂ with rfl | rfl
          · exact hσ₂.swap_notMem s hs _ hp' (by simp [sides_cons_cons])
          · exact hσ₁.swap_notMem t ht _ hp (by simp [sides_cons_cons])
      rcases Finset.mem_union.1 ht with ht | ht <;> rcases Finset.mem_union.1 hs with hs | hs
      · exact hσ₁.eq_of_mem t ht s hs p (e₁ t ht ▸ hp) (e₁ s hs ▸ hp')
      · exact (key t ht s hs (e₁ t ht ▸ hp) (e₂ s hs ▸ hp')).elim
      · exact (key s hs t ht (e₁ s hs ▸ hp') (e₂ t ht ▸ hp)).elim
      · exact hσ₂.eq_of_mem t ht s hs p (e₂ t ht ▸ hp) (e₂ s hs ▸ hp')
    · rcases Finset.mem_union.1 ht with ht | ht
      · rcases hσ₁.exists_side t ht y hy z hz hyz with e | ⟨s, hs, e⟩
        · rw [sides_cons_cons, List.mem_cons] at e
          rcases e with e | e
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
            obtain ⟨r, hr, hvr, hur⟩ := h₂.exists_mem_side (p := (y, z)) (by simp [sides_cons_cons])
            rcases hσ₂.exists_side r hr y hvr z hur hyz with e' | ⟨s, hs, e'⟩
            · exact absurd e' huv₂
            · exact Or.inr ⟨s, Finset.mem_union_right _ hs, (e₂ s hs).symm ▸ e'⟩
          · exact Or.inl ((hside _).2 (Or.inr e))
        · exact Or.inr ⟨s, Finset.mem_union_left _ hs, (e₁ s hs).symm ▸ e⟩
      · rcases hσ₂.exists_side t ht y hy z hz hyz with e | ⟨s, hs, e⟩
        · rw [sides_cons_cons, List.mem_cons] at e
          rcases e with e | e
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
            obtain ⟨r, hr, hur, hvr⟩ := h₁.exists_mem_side (p := (y, z)) (by simp [sides_cons_cons])
            rcases hσ₁.exists_side r hr y hur z hvr hyz with e' | ⟨s, hs, e'⟩
            · exact absurd e' hvu₁
            · exact Or.inr ⟨s, Finset.mem_union_left _ hs, (e₁ s hs).symm ▸ e'⟩
          · exact Or.inl ((hside _).2 (Or.inl e))
        · exact Or.inr ⟨s, Finset.mem_union_right _ hs, (e₂ s hs).symm ▸ e⟩
  | @rotate a l D h ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨σ, hσ.exists_eq, fun t ht p hp e => ?_, hσ.eq_of_mem, fun t ht y hy z hz hyz => ?_⟩
    · exact hσ.swap_notMem t ht p hp ((mem_sides_rotate a l).1 e)
    · exact (hσ.exists_side t ht y hy z hz hyz).imp_left (mem_sides_rotate a l).2

/-- Two neighbours of `x` lie in one triangle at `x`. -/
def Linked (D : Finset (Finset V)) (x y z : V) : Prop :=
  ∃ t ∈ D, x ∈ t ∧ y ∈ t ∧ z ∈ t ∧ y ≠ x ∧ z ≠ x

/-- **The neighbours of a vertex are chained by its triangles.** -/
theorem eqvGen_link (hd : Disc w D) {x y z : V} (hy : ∃ t ∈ D, x ∈ t ∧ y ∈ t)
    (hz : ∃ t ∈ D, x ∈ t ∧ z ∈ t) (hyx : y ≠ x) (hzx : z ≠ x) :
    Relation.EqvGen (Linked D x) y z := by
  have mono : ∀ {A B : Finset (Finset V)}, A ⊆ B → ∀ {p q}, Relation.EqvGen (Linked A x) p q →
      Relation.EqvGen (Linked B x) p q := fun {A B} hAB {p q} e =>
    Relation.EqvGen.mono (r := Linked A x) (p := Linked B x)
      (fun _ _ ⟨t, ht, h⟩ => ⟨t, hAB ht, h⟩) p q e
  induction hd generalizing y z with
  | triangle h =>
    obtain ⟨t, ht, hxt, hyt⟩ := hy
    obtain ⟨s, hs, -, hzs⟩ := hz
    rw [Finset.mem_singleton.1 hs, ← Finset.mem_singleton.1 ht] at hzs
    exact .rel _ _ ⟨t, ht, hxt, hyt, hzs, hyx, hzx⟩
  | @notch a m b l D h hl hab ih =>
    have old : ∀ p, (∃ t ∈ insert {a, m, b} D, x ∈ t ∧ p ∈ t) → p ≠ x →
        ∃ q, (∃ t ∈ D, x ∈ t ∧ q ∈ t) ∧ q ≠ x ∧
          Relation.EqvGen (Linked (insert {a, m, b} D) x) p q := by
      rintro p ⟨t, ht, hxt, hpt⟩ hpx
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · have hn := h.nodup
        simp only [List.nodup_cons, List.mem_cons, not_or] at hn
        obtain ⟨s, hs, hsa, hsm⟩ := h.exists_mem_side (p := (a, m)) (by simp [sides_cons_cons])
        obtain ⟨r, hr, hrm, hrb⟩ := h.exists_mem_side (p := (m, b))
          (by simp [sides_cons_cons, pairs_cons_cons])
        have key : ∀ q, q ∈ ({a, m, b} : Finset V) → q ≠ x →
            Relation.EqvGen (Linked (insert {a, m, b} D) x) p q := fun q hq hqx =>
          .rel _ _ ⟨_, ht, hxt, hpt, hq, hpx, hqx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
        rcases hxt with rfl | rfl | rfl
        · exact ⟨m, ⟨s, hs, hsa, hsm⟩, Ne.symm hn.1.1, key m (by simp) (Ne.symm hn.1.1)⟩
        · exact ⟨a, ⟨s, hs, hsm, hsa⟩, hn.1.1, key a (by simp) hn.1.1⟩
        · exact ⟨m, ⟨r, hr, hrb, hrm⟩, hn.2.1.1, key m (by simp) hn.2.1.1⟩
      · exact ⟨p, ⟨t, ht', hxt, hpt⟩, hpx, .refl p⟩
    obtain ⟨y', hy', hy'x, ey⟩ := old y hy hyx
    obtain ⟨z', hz', hz'x, ez⟩ := old z hz hzx
    exact ey.trans _ _ _ ((mono (Finset.subset_insert _ _) (ih hy' hz' hy'x hz'x)).trans _ _ _
      (ez.symm _ _))
  | @glue u v l₁ l₂ D₁ D₂ h₁ h₂ hmeet ih₁ ih₂ =>
    have g₁ : D₁ ⊆ D₁ ∪ D₂ := Finset.subset_union_left
    have g₂ : D₂ ⊆ D₁ ∪ D₂ := Finset.subset_union_right
    have key : ∀ p q, (∃ t ∈ D₁, x ∈ t ∧ p ∈ t) → (∃ t ∈ D₂, x ∈ t ∧ q ∈ t) → p ≠ x → q ≠ x →
        Relation.EqvGen (Linked (D₁ ∪ D₂) x) p q := fun p q hp hq hpx hqx => by
      obtain ⟨t, ht, hxt, hpt⟩ := hp
      obtain ⟨s, hs, hxs, hqs⟩ := hq
      obtain ⟨r₁, hr₁, a₁, b₁⟩ := h₁.exists_mem_side (p := (u, v)) (by simp [sides_cons_cons])
      obtain ⟨r₂, hr₂, b₂, a₂⟩ := h₂.exists_mem_side (p := (v, u)) (by simp [sides_cons_cons])
      have hne : u ≠ v := fun e => by simpa [e] using h₁.nodup
      rcases hmeet t ht s hs x hxt hxs with rfl | rfl
      · exact (mono g₁ (ih₁ ⟨t, ht, hxt, hpt⟩ ⟨r₁, hr₁, a₁, b₁⟩ hpx hne.symm)).trans _ _ _
          (mono g₂ (ih₂ ⟨r₂, hr₂, a₂, b₂⟩ ⟨s, hs, hxs, hqs⟩ hne.symm hqx))
      · exact (mono g₁ (ih₁ ⟨t, ht, hxt, hpt⟩ ⟨r₁, hr₁, b₁, a₁⟩ hpx hne)).trans _ _ _
          (mono g₂ (ih₂ ⟨r₂, hr₂, b₂, a₂⟩ ⟨s, hs, hxs, hqs⟩ hne hqx))
    obtain ⟨t, ht, hxt, hyt⟩ := hy
    obtain ⟨s, hs, hxs, hzs⟩ := hz
    rcases Finset.mem_union.1 ht with ht | ht <;> rcases Finset.mem_union.1 hs with hs | hs
    · exact mono g₁ (ih₁ ⟨t, ht, hxt, hyt⟩ ⟨s, hs, hxs, hzs⟩ hyx hzx)
    · exact key y z ⟨t, ht, hxt, hyt⟩ ⟨s, hs, hxs, hzs⟩ hyx hzx
    · exact (key z y ⟨s, hs, hxs, hzs⟩ ⟨t, ht, hxt, hyt⟩ hzx hyx).symm _ _
    · exact mono g₂ (ih₂ ⟨t, ht, hxt, hyt⟩ ⟨s, hs, hxs, hzs⟩ hyx hzx)
  | rotate h ih => exact ih hy hz hyx hzx

/-- **A disc is connected**: a function that is constant on each triangle is constant. -/
theorem apply_eq_apply (hd : Disc w D) {α : Type*} (g : V → α)
    (hg : ∀ t ∈ D, ∀ x ∈ t, ∀ y ∈ t, g x = g y) {x y : V} (hx : ∃ t ∈ D, x ∈ t)
    (hy : ∃ t ∈ D, y ∈ t) : g x = g y := by
  induction hd generalizing x y with
  | triangle h =>
    obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨s, hs, hys⟩ := hy
    rw [Finset.mem_singleton.1 hs, ← Finset.mem_singleton.1 ht] at hys
    exact hg t ht x hxt y hys
  | @notch a m b l D h hl hab ih =>
    obtain ⟨r, hr, har⟩ := h.exists_mem (y := a) (by simp)
    have key : ∀ p, (∃ t ∈ insert {a, m, b} D, p ∈ t) → g p = g a := by
      rintro p ⟨t, ht, hpt⟩
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · exact hg _ ht p hpt a (by simp)
      · exact ih (fun t ht => hg t (Finset.mem_insert_of_mem ht)) ⟨t, ht', hpt⟩ ⟨r, hr, har⟩
    exact (key x hx).trans (key y hy).symm
  | @glue u v l₁ l₂ D₁ D₂ h₁ h₂ hmeet ih₁ ih₂ =>
    have key : ∀ p, (∃ t ∈ D₁ ∪ D₂, p ∈ t) → g p = g u := by
      rintro p ⟨t, ht, hpt⟩
      rcases Finset.mem_union.1 ht with ht' | ht'
      · exact ih₁ (fun t ht => hg t (Finset.mem_union_left _ ht)) ⟨t, ht', hpt⟩
          (h₁.exists_mem (by simp))
      · exact ih₂ (fun t ht => hg t (Finset.mem_union_right _ ht)) ⟨t, ht', hpt⟩
          (h₂.exists_mem (by simp))
    exact (key x hx).trans (key y hy).symm
  | rotate h ih => exact ih hg hx hy

end Disc

/-- The vertices of a set of triangles. -/
def discVertices (D : Finset (Finset V)) : Finset V :=
  D.biUnion id

/-- The sides of a set of triangles. -/
def discEdges (D : Finset (Finset V)) : Finset (Finset V) :=
  D.biUnion (Finset.powersetCard 2)

theorem mem_discVertices {D : Finset (Finset V)} {x : V} :
    x ∈ discVertices D ↔ ∃ t ∈ D, x ∈ t := by
  simp [discVertices]

theorem pair_mem_discEdges {D : Finset (Finset V)} {x y : V} (hxy : x ≠ y) :
    ({x, y} : Finset V) ∈ discEdges D ↔ ∃ t ∈ D, x ∈ t ∧ y ∈ t := by
  simp [discEdges, Finset.mem_powersetCard, Finset.card_pair hxy, Finset.insert_subset_iff]

/-- **The Euler count of a disc.** -/
theorem Disc.card_discVertices_add_card (hd : Disc w D) :
    (discVertices D).card + D.card = (discEdges D).card + 1 := by
  induction hd with
  | @triangle a b c h =>
    have h3 : ({a, b, c} : Finset V).card = 3 :=
      (Disc.triangle h).card_eq (Finset.mem_singleton_self _)
    simp [discVertices, discEdges, Finset.card_powersetCard, h3]
  | @notch a x b l D h hl hab ih =>
    have hn := h.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨s, hs, hsa, hsx⟩ := h.exists_mem_side (p := (a, x)) (by simp [sides_cons_cons])
    obtain ⟨r, hr, hrx, hrb⟩ := h.exists_mem_side (p := (x, b))
      (by simp [sides_cons_cons, pairs_cons_cons])
    have hT : ({a, x, b} : Finset V) ∉ D := fun e => hab _ e (by simp) (by simp)
    have hab' : ({a, b} : Finset V) ∉ discEdges D := fun e => by
      obtain ⟨t, ht, ha, hb⟩ := (pair_mem_discEdges hn.1.2.1).1 e
      exact hab t ht ha hb
    have hv : discVertices (insert {a, x, b} D) = discVertices D := by
      refine (Finset.biUnion_insert ..).trans (Finset.union_eq_right.2 fun p hp => ?_)
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [mem_discVertices.2 ⟨s, hs, hsa⟩, mem_discVertices.2 ⟨s, hs, hsx⟩,
        mem_discVertices.2 ⟨r, hr, hrb⟩]
    have he : discEdges (insert {a, x, b} D) = insert {a, b} (discEdges D) := by
      refine (Finset.biUnion_insert ..).trans (Finset.ext fun e => ?_)
      rw [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h₁ | h₁)
        · obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.1 h₁
          obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hc
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
            Finset.mem_singleton] at hsub
          have e₁ : ({a, x} : Finset V) ∈ discEdges D :=
            (pair_mem_discEdges hn.1.1).2 ⟨s, hs, hsa, hsx⟩
          have e₂ : ({x, b} : Finset V) ∈ discEdges D :=
            (pair_mem_discEdges hn.2.1.1).2 ⟨r, hr, hrx, hrb⟩
          have e₁' := Finset.pair_comm a x ▸ e₁
          have e₂' := Finset.pair_comm x b ▸ e₂
          obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := hsub
          all_goals first
            | exact absurd rfl hpq
            | exact Or.inl rfl
            | exact Or.inr e₁
            | exact Or.inr e₂
            | exact Or.inl (Finset.pair_comm _ _)
            | exact Or.inr e₁'
            | exact Or.inr e₂'
        · exact Or.inr h₁
      · rintro (rfl | h₁)
        · exact Or.inl (Finset.mem_powersetCard.2
            ⟨by simp [Finset.insert_subset_iff], Finset.card_pair hn.1.2.1⟩)
        · exact Or.inr h₁
    rw [hv, he, Finset.card_insert_of_notMem hT, Finset.card_insert_of_notMem hab']
    omega
  | @glue u v l₁ l₂ D₁ D₂ h₁ h₂ hmeet ih₁ ih₂ =>
    have hne : u ≠ v := fun e => by simpa [e] using h₁.nodup
    obtain ⟨r₁, hr₁, a₁, b₁⟩ := h₁.exists_mem_side (p := (u, v)) (by simp [sides_cons_cons])
    obtain ⟨r₂, hr₂, b₂, a₂⟩ := h₂.exists_mem_side (p := (v, u)) (by simp [sides_cons_cons])
    have hv : discVertices D₁ ∩ discVertices D₂ = {u, v} := by
      ext p
      simp only [Finset.mem_inter, mem_discVertices, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨t, ht, hpt⟩, s, hs, hps⟩
        exact hmeet t ht s hs p hpt hps
      · rintro (rfl | rfl)
        exacts [⟨⟨r₁, hr₁, a₁⟩, r₂, hr₂, a₂⟩, ⟨⟨r₁, hr₁, b₁⟩, r₂, hr₂, b₂⟩]
    have he : discEdges D₁ ∩ discEdges D₂ = {{u, v}} := by
      ext e
      rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · simp only [discEdges, Finset.mem_biUnion, Finset.mem_powersetCard]
        rintro ⟨⟨t, ht, hte, hc⟩, s, hs, hse, -⟩
        exact Finset.eq_of_subset_of_card_le
          (fun p hp => by simpa using hmeet t ht s hs p (hte hp) (hse hp))
          (by rw [hc, Finset.card_pair hne])
      · rintro rfl
        exact ⟨(pair_mem_discEdges hne).2 ⟨r₁, hr₁, a₁, b₁⟩,
          (pair_mem_discEdges hne).2 ⟨r₂, hr₂, a₂, b₂⟩⟩
    have hd : D₁ ∩ D₂ = ∅ := Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_left.2 fun t ht => h₁.notMem_of_meet hmeet ht)
    have k₁ := Finset.card_union_add_card_inter (discVertices D₁) (discVertices D₂)
    have k₂ := Finset.card_union_add_card_inter (discEdges D₁) (discEdges D₂)
    have k₃ := Finset.card_union_add_card_inter D₁ D₂
    rw [hv, Finset.card_pair hne] at k₁
    rw [he, Finset.card_singleton] at k₂
    rw [hd, Finset.card_empty] at k₃
    have hvU : discVertices (D₁ ∪ D₂) = discVertices D₁ ∪ discVertices D₂ :=
      Finset.union_biUnion
    have heU : discEdges (D₁ ∪ D₂) = discEdges D₁ ∪ discEdges D₂ := Finset.union_biUnion
    rw [hvU, heU]
    omega
  | rotate h ih => exact ih

end ShortProofs.TuraevViroExtended.DiscMoves
