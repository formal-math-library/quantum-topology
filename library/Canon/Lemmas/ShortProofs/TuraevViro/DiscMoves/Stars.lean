/-
The triangles at a vertex on the rim of a disc, and discs under renaming.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Cone

/-!
# Rim stars

The triangles at a vertex of the rim of a disc form a fan from the vertex before it to the vertex
after it, and a disc is carried to a disc by a renaming that is injective on its vertices.

## Main results

* `Disc.exists_star`: the fan at a rim vertex.
* `Disc.map`: renaming.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {V : Type*} [DecidableEq V]

/-- A member of a list of length at least two lies in a triangle of a fan along it. -/
theorem exists_mem_fan (v : V) : ∀ {l : List V} {a b y : V}, y ∈ a :: b :: l →
    ∃ t ∈ fan v (a :: b :: l), y ∈ t
  | l, a, b, y, hy => by
    rw [fan_cons_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨{v, y, b}, by simp, by simp⟩
    · cases l with
      | nil => exact ⟨{v, a, b}, by simp, by simp_all⟩
      | cons z l =>
        obtain ⟨t, ht, hyt⟩ := exists_mem_fan v hy
        exact ⟨t, Finset.mem_insert_of_mem ht, hyt⟩

/-- The triangles of `D` at `i` form the fan along `L` from `h` to `j`. -/
def IsStar (D : Finset (Finset V)) (h i j : V) (L : List V) : Prop :=
  L.head? = some h ∧ L.getLast? = some j ∧ (i :: L).Nodup ∧ 2 ≤ L.length ∧
    D.filter (i ∈ ·) = fan i L

/-- The members of a star lie in triangles at its centre. -/
theorem IsStar.exists_mem {D : Finset (Finset V)} {h i j y : V} {L : List V}
    (hs : IsStar D h i j L) (hy : y ∈ L) : ∃ t ∈ D, i ∈ t ∧ y ∈ t := by
  obtain ⟨-, -, -, hlen, hfan⟩ := hs
  match L, hlen with
  | a :: b :: l, _ =>
    obtain ⟨t, ht, hyt⟩ := exists_mem_fan i hy
    rw [← hfan, Finset.mem_filter] at ht
    exact ⟨t, ht.1, ht.2, hyt⟩

namespace Disc

variable {w : List V} {D : Finset (Finset V)}

/-- **The triangles at a vertex of the rim are a fan** from the vertex before it to the vertex
after it. -/
theorem exists_star (hd : Disc w D) :
    ∀ {h i j : V}, (h, i) ∈ sides w → (i, j) ∈ sides w → ∃ L, IsStar D h i j L := by
  induction hd with
  | @triangle a b c hn =>
    intro h i j hh hj
    simp only [sides_cons_cons, List.cons_append, List.nil_append, pairs_cons_cons,
      pairs_singleton, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hh hj
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨hab, hac⟩, hbc, -⟩ := hn
    refine ⟨[h, j], rfl, rfl, ?_, le_rfl, ?_⟩
    · rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hj with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp_all [Ne.symm]
    · rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hj with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        first
          | exact absurd h1 hab | exact absurd h1.symm hab | exact absurd h1 hac
          | exact absurd h1.symm hac | exact absurd h1 hbc | exact absurd h1.symm hbc
          | (rw [fan_cons_cons, fan_singleton, Finset.filter_singleton, if_pos (by simp)]
             simp only [insert_empty_eq, Finset.singleton_inj]
             ext; simp; tauto)
  | @notch a x b l D hd hl hab ih =>
    intro h i j hh hj
    have hnd := hd.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hax, hab', hal⟩, ⟨hxb, hxl⟩, hbl, hl'⟩ := hnd
    have hnd' : (a :: b :: l).Nodup := by simp [List.nodup_cons, hab', hal, hbl, hl']
    have hside : ∀ {p}, p ∈ sides (a :: b :: l) → p = (a, b) ∨ p ∈ sides (a :: x :: b :: l) := by
      intro p hp
      simp only [sides_cons_cons, List.cons_append, pairs_cons_cons, List.mem_cons] at hp ⊢
      tauto
    have hax' : (a, x) ∈ sides (a :: x :: b :: l) := by simp [sides_cons_cons]
    have hxb' : (x, b) ∈ sides (a :: x :: b :: l) := by simp [sides_cons_cons, pairs_cons_cons]
    rcases hside hh with e | hh₁ <;> rcases hside hj with e' | hj₁
    · simp only [Prod.mk.injEq] at e e'
      exact absurd (e'.1.symm.trans e.2) hab'
    · -- at `b`
      simp only [Prod.mk.injEq] at e
      obtain ⟨e₁, e₂⟩ := e
      rw [e₂] at hj₁ ⊢
      rw [e₁]
      obtain ⟨L, hL⟩ := ih hxb' hj₁
      obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := id hL
      have haL : a ∉ L := fun e => by
        obtain ⟨t, ht, hbt, hat⟩ := hL.exists_mem e
        exact hab t ht hat hbt
      obtain ⟨L', rfl⟩ : ∃ L', L = x :: L' := by
        cases L with
        | nil => simp at h₀
        | cons z L' => exact ⟨L', by simp_all⟩
      refine ⟨a :: x :: L', rfl, by rwa [List.getLast?_cons_cons], ?_, by simp, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, not_or] at h₂ haL ⊢
        exact ⟨⟨Ne.symm hab', h₂.1⟩, haL, h₂.2⟩
      · rw [Finset.filter_insert, if_pos (by simp), h₄, fan_cons_cons b a x L']
        congr 1
        ext; simp; tauto
    · -- at `a`
      simp only [Prod.mk.injEq] at e'
      obtain ⟨e₁, e₂⟩ := e'
      rw [e₁] at hh₁ ⊢
      rw [e₂]
      obtain ⟨L, hL⟩ := ih hh₁ hax'
      obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := id hL
      have hbL : b ∉ L := fun e => by
        obtain ⟨t, ht, hat, hbt⟩ := hL.exists_mem e
        exact hab t ht hat hbt
      obtain ⟨L', rfl⟩ : ∃ L', L = L' ++ [x] := List.getLast?_eq_some_iff.1 h₁
      have hh0 : (L' ++ [x] ++ [b]).head? = some h := by
        rw [List.head?_append, h₀]
        rfl
      refine ⟨L' ++ [x] ++ [b], hh0, by simp, ?_, by simp, ?_⟩
      · rw [← List.cons_append, List.nodup_append]
        refine ⟨h₂, List.nodup_singleton _, fun y hy z hz e => ?_⟩
        obtain rfl := List.mem_singleton.1 hz
        subst e
        rcases List.mem_cons.1 hy with e | e
        exacts [hab' e.symm, hbL e]
      · rw [Finset.filter_insert, if_pos (by simp), h₄, List.append_assoc, List.singleton_append,
          fan_append_cons a x L' [b], fan_cons_cons, fan_singleton]
        simp
    · -- elsewhere
      have hi : i ≠ a ∧ i ≠ x ∧ i ≠ b := by
        have hne : ∀ {p q : V × V}, p ∈ sides (a :: x :: b :: l) → q ∈ sides (a :: b :: l) →
            (p.1 = q.1 ∨ p.2 = q.2) → q ∈ sides (a :: x :: b :: l) → p = q :=
          fun hp _ e hq => sides_inj hd.nodup hp hq e
        have hab₁ : (a, b) ∈ sides (a :: b :: l) := by simp [sides_cons_cons]
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
        · have h1 := sides_inj hnd' hj hab₁ (Or.inl e)
          have h2 := hne hax' hj (Or.inl e.symm) hj₁
          simp only [Prod.mk.injEq] at h1 h2
          exact hxb (h2.2.trans h1.2)
        · have := (mem_of_mem_sides hj).1
          simp [e, hxb, hxl, Ne.symm hax] at this
        · have h1 := sides_inj hnd' hh hab₁ (Or.inr e)
          have h2 := hne hxb' hh (Or.inr e.symm) hh₁
          simp only [Prod.mk.injEq] at h1 h2
          exact hax (h1.1.symm.trans h2.1.symm)
      obtain ⟨L, hL₀, hL₁, hL₂, hL₃, hL₄⟩ := ih hh₁ hj₁
      exact ⟨L, hL₀, hL₁, hL₂, hL₃, by rw [Finset.filter_insert, if_neg (by simp [hi]), hL₄]⟩
  | @glue u v l₁ l₂ D₁ D₂ hd₁ hd₂ hmeet ih₁ ih₂ =>
    intro h i j hh hj
    have hnd := (Disc.glue hd₁ hd₂ hmeet).nodup
    have hnd₁ := hd₁.nodup
    have hnd₂ := hd₂.nodup
    have huv₁ : (u, v) ∈ sides (u :: v :: l₁) := by simp [sides_cons_cons]
    have hvu₂ : (v, u) ∈ sides (v :: u :: l₂) := by simp [sides_cons_cons]
    have hs₁ : ∀ {p}, p ∈ pairs (v :: l₁ ++ [u]) → p ∈ sides (u :: v :: l₁) := fun e => by
      rw [sides_cons_cons]; exact List.mem_cons_of_mem _ e
    have hs₂ : ∀ {p}, p ∈ pairs (u :: l₂ ++ [v]) → p ∈ sides (v :: u :: l₂) := fun e => by
      rw [sides_cons_cons]; exact List.mem_cons_of_mem _ e
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd₁ hnd₂
    -- two stars meeting along the side are joined
    have join : ∀ {i m : V} {L₁ L₂ : List V} {A B : Finset (Finset V)} {h j : V},
        (∀ t ∈ A, ∀ s ∈ B, ∀ y ∈ t, y ∈ s → y = i ∨ y = m) → IsStar A h i m L₁ →
        IsStar B m i j L₂ → ∃ L, IsStar (A ∪ B) h i j L := by
      intro i m L₁ L₂ A B h j hAB hA hB
      obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := id hA
      obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := id hB
      obtain ⟨M₁, rfl⟩ := List.getLast?_eq_some_iff.1 a₁
      obtain ⟨M₂, rfl⟩ : ∃ M, L₂ = m :: M := by
        cases L₂ with
        | nil => simp at b₀
        | cons z M => exact ⟨M, by simp_all⟩
      have hM₂ : M₂ ≠ [] := by rintro rfl; simp at b₃
      refine ⟨M₁ ++ m :: M₂, ?_, ?_, ?_, ?_, ?_⟩
      · cases M₁ <;> simp_all
      · obtain ⟨z, M, rfl⟩ := List.exists_cons_of_ne_nil hM₂
        rw [List.getLast?_cons_cons] at b₁
        simpa [List.getLast?_append] using b₁
      · have hdis : ∀ y ∈ M₁, ∀ z ∈ m :: M₂, y ≠ z := by
          intro y hy z hz e
          subst e
          obtain ⟨t, ht, -, hyt⟩ := hA.exists_mem (y := y) (List.mem_append_left _ hy)
          obtain ⟨s, hs, -, hys⟩ := hB.exists_mem (y := y) hz
          rcases hAB t ht s hs y hyt hys with rfl | rfl
          · exact (List.nodup_cons.1 b₂).1 hz
          · exact (List.nodup_append.1 (List.nodup_cons.1 a₂).2).2.2 y hy y (by simp) rfl
        rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append]
        exact ⟨⟨fun e => (List.nodup_cons.1 a₂).1 (List.mem_append_left _ e),
          (List.nodup_cons.1 b₂).1⟩, (List.nodup_append.1 (List.nodup_cons.1 a₂).2).1,
          (List.nodup_cons.1 b₂).2, hdis⟩
      · simp only [List.length_append, List.length_cons] at b₃ ⊢
        omega
      · rw [Finset.filter_union, a₄, b₄, fan_append_cons i m M₁ M₂]
    rw [sides_glue, List.mem_append] at hh hj
    rcases hh with hh | hh <;> rcases hj with hj | hj
    · -- inside the second
      obtain ⟨L, h₀, h₁, h₂, h₃, h₄⟩ := ih₂ (hs₂ hh) (hs₂ hj)
      refine ⟨L, h₀, h₁, h₂, h₃, ?_⟩
      rw [Finset.filter_union, h₄, Finset.filter_false_of_mem, Finset.empty_union]
      intro t ht hit
      have h1 : i ∈ l₂ ∨ i = v := by simpa using snd_mem_tail_of_mem_pairs hh
      obtain ⟨s, hs, -, his⟩ := hd₂.exists_mem_side (hs₂ hh)
      rcases h1 with h1 | h1
      · rcases hmeet t ht s hs i hit his with rfl | rfl
        exacts [hnd₂.2.1 h1, hnd₂.1.2 h1]
      · subst h1
        have := (mem_of_mem_pairs hj).1
        rw [← List.mem_toFinset] at this
        have h2 : (i, j) ∈ (pairs (u :: l₂ ++ [i])) := hj
        have h3 : i ∈ (pairs (u :: l₂ ++ [i])).map Prod.fst := List.mem_map.2 ⟨(i, j), h2, rfl⟩
        rw [List.cons_append, map_fst_pairs,
          ← List.cons_append, List.dropLast_concat] at h3
        rcases List.mem_cons.1 h3 with e | e
        exacts [hnd₁.1.1 e.symm, hnd₂.1.2 e]
    · -- at `v`
      have h1 : i ∈ l₂ ∨ i = v := by simpa using snd_mem_tail_of_mem_pairs hh
      have h2 : i = v := by
        rcases h1 with h1 | h1
        · obtain ⟨t, ht, hit, -⟩ := hd₁.exists_mem_side (hs₁ hj)
          obtain ⟨s, hs, -, his⟩ := hd₂.exists_mem_side (hs₂ hh)
          rcases hmeet t ht s hs i hit his with rfl | rfl
          exacts [absurd h1 hnd₂.2.1, rfl]
        · exact h1
      subst h2
      obtain ⟨L₂, hL₂⟩ := ih₂ (hs₂ hh) hvu₂
      obtain ⟨L₁, hL₁⟩ := ih₁ huv₁ (hs₁ hj)
      rw [Finset.union_comm]
      exact join (fun t ht s hs y hy hys => (hmeet s hs t ht y hys hy).symm) hL₂ hL₁
    · -- at `u`
      have h1 : i ∈ l₁ ∨ i = u := by simpa using snd_mem_tail_of_mem_pairs hh
      have h2 : i = u := by
        rcases h1 with h1 | h1
        · obtain ⟨t, ht, -, hit⟩ := hd₁.exists_mem_side (hs₁ hh)
          obtain ⟨s, hs, his, -⟩ := hd₂.exists_mem_side (hs₂ hj)
          rcases hmeet t ht s hs i hit his with rfl | rfl
          exacts [rfl, absurd h1 hnd₁.2.1]
        · exact h1
      subst h2
      obtain ⟨L₁, hL₁⟩ := ih₁ (hs₁ hh) huv₁
      obtain ⟨L₂, hL₂⟩ := ih₂ hvu₂ (hs₂ hj)
      exact join (fun t ht s hs y hy hys => hmeet t ht s hs y hy hys) hL₁ hL₂
    · -- inside the first
      obtain ⟨L, h₀, h₁, h₂, h₃, h₄⟩ := ih₁ (hs₁ hh) (hs₁ hj)
      refine ⟨L, h₀, h₁, h₂, h₃, ?_⟩
      rw [Finset.filter_union, h₄, Finset.filter_false_of_mem, Finset.union_empty]
      intro t ht hit
      have h1 : i ∈ l₁ ∨ i = u := by simpa using snd_mem_tail_of_mem_pairs hh
      obtain ⟨s, hs, -, his⟩ := hd₁.exists_mem_side (hs₁ hh)
      rcases h1 with h1 | h1
      · rcases hmeet s hs t ht i his hit with rfl | rfl
        exacts [hnd₁.1.2 h1, hnd₁.2.1 h1]
      · subst h1
        have h3 : i ∈ (pairs (v :: l₁ ++ [i])).map Prod.fst := List.mem_map.2 ⟨(i, j), hj, rfl⟩
        rw [List.cons_append, map_fst_pairs,
          ← List.cons_append, List.dropLast_concat] at h3
        rcases List.mem_cons.1 h3 with e | e
        exacts [hnd₁.1.1 e, hnd₁.1.2 e]
  | @rotate a l D hd ih =>
    intro h i j hh hj
    exact ih ((mem_sides_rotate a l).1 hh) ((mem_sides_rotate a l).1 hj)

/-- **A renaming injective on the vertices carries a disc to a disc.** -/
theorem map {W : Type*} [DecidableEq W] (f : V → W) (hd : Disc w D) :
    (∀ t ∈ D, ∀ y ∈ t, ∀ s ∈ D, ∀ z ∈ s, f y = f z → y = z) →
      Disc (w.map f) (D.image (Finset.image f)) := by
  induction hd with
  | @triangle a b c hn =>
    intro hf
    have hinj : Set.InjOn f {y | y ∈ [a, b, c]} := fun y hy z hz =>
      hf {a, b, c} (by simp) y (by simpa using hy) {a, b, c} (by simp) z (by simpa using hz)
    have := Disc.triangle ((List.nodup_map_iff_inj_on hn).2 hinj)
    simpa [Finset.image_insert] using this
  | @notch a x b l D hd hl hab ih =>
    intro hf
    have hf' : ∀ t ∈ D, ∀ y ∈ t, ∀ s ∈ D, ∀ z ∈ s, f y = f z → y = z := fun t ht y hy s hs =>
      hf t (Finset.mem_insert_of_mem ht) y hy s (Finset.mem_insert_of_mem hs)
    have := Disc.notch (a := f a) (x := f x) (b := f b) (l := l.map f)
      (D := D.image (Finset.image f)) (ih hf') (by simpa using hl) (by
        simp only [Finset.mem_image]
        rintro t ⟨s, hs, rfl⟩ hat hbt
        obtain ⟨y, hy, ey⟩ := Finset.mem_image.1 hat
        obtain ⟨z, hz, ez⟩ := Finset.mem_image.1 hbt
        have hy' := hf s (Finset.mem_insert_of_mem hs) y hy {a, x, b} (Finset.mem_insert_self _ _)
          a (by simp) ey
        have hz' := hf s (Finset.mem_insert_of_mem hs) z hz {a, x, b} (Finset.mem_insert_self _ _)
          b (by simp) ez
        exact hab s hs (hy' ▸ hy) (hz' ▸ hz))
    simpa [Finset.image_insert] using this
  | @glue u v l₁ l₂ D₁ D₂ hd₁ hd₂ hmeet ih₁ ih₂ =>
    intro hf
    have := Disc.glue (u := f u) (v := f v) (l₁ := l₁.map f) (l₂ := l₂.map f)
      (ih₁ fun t ht y hy s hs => hf t (Finset.mem_union_left _ ht) y hy s
        (Finset.mem_union_left _ hs))
      (ih₂ fun t ht y hy s hs => hf t (Finset.mem_union_right _ ht) y hy s
        (Finset.mem_union_right _ hs))
      (by
        simp only [Finset.mem_image]
        rintro t ⟨t', ht', rfl⟩ s ⟨s', hs', rfl⟩ x hxt hxs
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxt
        obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hxs
        obtain rfl := hf s' (Finset.mem_union_right _ hs') z hz t' (Finset.mem_union_left _ ht')
          y hy e
        exact (hmeet t' ht' s' hs' z hy hz).imp (congrArg f) (congrArg f))
    simpa [Finset.image_union] using this
  | @rotate a l D hd ih =>
    intro hf
    simpa using Disc.rotate (a := f a) (l := l.map f) (by simpa using ih hf)

end Disc

end ShortProofs.TuraevViroExtended.DiscMoves
