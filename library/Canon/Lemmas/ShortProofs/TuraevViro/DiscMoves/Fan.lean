/-
Fans of triangles at a vertex, and the sweep of a fan from one vertex onto another by flips.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Step
import Mathlib.Data.List.Rotate

/-!
# Fans and the sweep

A fan at a vertex `v` along a list of vertices has the triangle `v a b` for each two consecutive
members `a`, `b`.  If a fan at `v` starts at `q`, flipping its edges one after another carries all
but one triangle of it to a fan at `q`.

## Main definitions

* `pairs`, `sides`: the consecutive pairs of a list, and of a list read round a cycle.
* `fan`, `cone`: the fan along a list and the cone over a cycle.

## Main results

* `reach_sweep`: the sweep.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {V : Type*}

/-- The consecutive pairs of a list. -/
def pairs : List V → List (V × V)
  | a :: b :: l => (a, b) :: pairs (b :: l)
  | _ => []

/-- The consecutive pairs of a list read round a cycle. -/
def sides (w : List V) : List (V × V) :=
  pairs (w ++ w.take 1)

/-- Two vertices are the ends of one side of a cycle. -/
def IsSide (w : List V) (x y : V) : Prop :=
  (x, y) ∈ sides w ∨ (y, x) ∈ sides w

theorem pairs_cons_cons (a b : V) (l : List V) : pairs (a :: b :: l) = (a, b) :: pairs (b :: l) :=
  rfl

theorem pairs_singleton (a : V) : pairs [a] = [] :=
  rfl

theorem pairs_nil : pairs ([] : List V) = [] :=
  rfl

/-- The pairs of a list through `a` are those up to `a` and those from `a`. -/
theorem pairs_append_cons (l : List V) (a : V) (m : List V) :
    pairs (l ++ a :: m) = pairs (l ++ [a]) ++ pairs (a :: m) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => simpa [pairs_cons_cons] using ih

/-- Both members of a pair are members of the list. -/
theorem mem_of_mem_pairs {p : V × V} : ∀ {l : List V}, p ∈ pairs l → p.1 ∈ l ∧ p.2 ∈ l
  | a :: b :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · exact ⟨List.mem_cons_of_mem _ (mem_of_mem_pairs h).1,
        List.mem_cons_of_mem _ (mem_of_mem_pairs h).2⟩
  | [_], h => absurd h List.not_mem_nil
  | [], h => absurd h List.not_mem_nil

/-- The second member of a pair is in the tail of the list. -/
theorem snd_mem_tail_of_mem_pairs {p : V × V} :
    ∀ {l : List V}, p ∈ pairs l → p.2 ∈ l.tail
  | a :: b :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · exact List.mem_of_mem_tail (snd_mem_tail_of_mem_pairs h)
  | [_], h => absurd h List.not_mem_nil
  | [], h => absurd h List.not_mem_nil

/-- The first vertex of a list without repetitions is joined by a pair only to the second. -/
theorem eq_head_of_mem_pairs {b y : V} : ∀ {m : List V}, b ∉ m → (b, y) ∈ pairs (b :: m) →
    m.head? = some y
  | [], _, h => absurd h List.not_mem_nil
  | a :: m, hb, h => by
    rcases List.mem_cons.1 h with h | h
    · simp_all
    · exact absurd (mem_of_mem_pairs h).1 hb

/-- The members of a side are members of the cycle. -/
theorem mem_of_mem_sides {p : V × V} {w : List V} (h : p ∈ sides w) : p.1 ∈ w ∧ p.2 ∈ w := by
  obtain ⟨h₁, h₂⟩ := mem_of_mem_pairs h
  simp only [List.mem_append] at h₁ h₂
  exact ⟨h₁.elim id (List.mem_of_mem_take), h₂.elim id (List.mem_of_mem_take)⟩

theorem IsSide.symm {w : List V} {x y : V} (h : IsSide w x y) : IsSide w y x :=
  Or.symm h

/-- Turning a cycle keeps its sides. -/
theorem mem_sides_rotate {p : V × V} (a : V) (l : List V) :
    p ∈ sides (l ++ [a]) ↔ p ∈ sides (a :: l) := by
  cases l with
  | nil => rfl
  | cons b l =>
    have h : (b :: l ++ [a]) ++ (b :: l ++ [a]).take 1 = (b :: l) ++ a :: [b] := by simp
    rw [sides, h, pairs_append_cons, sides]
    simp [pairs_cons_cons, pairs_singleton, or_comm]

/-- The sides of two cycles glued along a side, outer pairs only. -/
theorem sides_glue (u v : V) (l₁ l₂ : List V) :
    sides (u :: l₂ ++ v :: l₁) = pairs (u :: l₂ ++ [v]) ++ pairs (v :: l₁ ++ [u]) := by
  rw [sides, show (u :: l₂ ++ v :: l₁) ++ (u :: l₂ ++ v :: l₁).take 1 =
    (u :: l₂) ++ v :: (l₁ ++ [u]) by simp, pairs_append_cons]
  rfl

theorem sides_cons_cons (u v : V) (l : List V) :
    sides (u :: v :: l) = (u, v) :: pairs (v :: l ++ [u]) := by
  simp [sides, pairs_cons_cons]

/-- The pairs of the image of a list. -/
theorem pairs_map {W : Type*} (f : V → W) : ∀ l : List V,
    pairs (l.map f) = (pairs l).map fun p => (f p.1, f p.2)
  | a :: b :: l => by
    have := pairs_map f (b :: l)
    simp only [List.map_cons] at this ⊢
    rw [pairs_cons_cons, this, pairs_cons_cons, List.map_cons]
  | [_] => rfl
  | [] => rfl

/-- The sides of the image of a cycle. -/
theorem sides_map {W : Type*} (f : V → W) (w : List V) :
    sides (w.map f) = (sides w).map fun p => (f p.1, f p.2) := by
  rw [sides, sides, ← pairs_map, List.map_append, List.map_take]

/-- The first members of the pairs of a list are all of it but the last. -/
theorem map_fst_pairs : ∀ (a : V) (l : List V), (pairs (a :: l)).map Prod.fst =
    (a :: l).dropLast
  | a, b :: l => by simp [pairs_cons_cons, map_fst_pairs b l, List.dropLast_cons_of_ne_nil]
  | _, [] => rfl

/-- The second members of the pairs of a list are all of it but the first. -/
theorem map_snd_pairs : ∀ (a : V) (l : List V), (pairs (a :: l)).map Prod.snd = l
  | a, b :: l => by simp [pairs_cons_cons, map_snd_pairs b l]
  | _, [] => rfl

/-- The sides start at the vertices of the cycle in their order. -/
theorem map_fst_sides (w : List V) : (sides w).map Prod.fst = w := by
  cases w with
  | nil => rfl
  | cons a l =>
    rw [sides, show (a :: l) ++ (a :: l).take 1 = a :: (l ++ [a]) by simp, map_fst_pairs]
    exact List.dropLast_concat (l₁ := a :: l)

/-- The sides end at the vertices of the cycle, turned by one. -/
theorem map_snd_sides (a : V) (l : List V) : (sides (a :: l)).map Prod.snd = l ++ [a] := by
  rw [sides, show (a :: l) ++ (a :: l).take 1 = a :: (l ++ [a]) by simp, map_snd_pairs]

/-- A vertex of a cycle without repetitions starts one side only and ends one side only. -/
theorem sides_inj {w : List V} (h : w.Nodup) {p p' : V × V} (hp : p ∈ sides w)
    (hp' : p' ∈ sides w) (e : p.1 = p'.1 ∨ p.2 = p'.2) : p = p' := by
  cases w with
  | nil => exact absurd hp List.not_mem_nil
  | cons a l =>
    rcases e with e | e
    · exact List.inj_on_of_nodup_map (by rwa [map_fst_sides]) hp hp' e
    · refine List.inj_on_of_nodup_map ?_ hp hp' e
      rw [map_snd_sides]
      exact List.nodup_append_comm.1 (by simpa using h)

/-- A vertex of a cycle starts a side and ends a side. -/
theorem exists_mem_sides {w : List V} {i : V} (hi : i ∈ w) :
    (∃ j, (i, j) ∈ sides w) ∧ ∃ h, (h, i) ∈ sides w := by
  cases w with
  | nil => exact absurd hi List.not_mem_nil
  | cons a l =>
    constructor
    · rw [← map_fst_sides (a :: l), List.mem_map] at hi
      obtain ⟨⟨x, j⟩, hp, rfl⟩ := hi
      exact ⟨j, hp⟩
    · have : i ∈ l ++ [a] := by simpa [or_comm] using hi
      rw [← map_snd_sides a l, List.mem_map] at this
      obtain ⟨⟨h, x⟩, hp, rfl⟩ := this
      exact ⟨h, hp⟩

variable [DecidableEq V]

/-- The fan at `v` along a list: one triangle for each two consecutive members. -/
def fan (v : V) (l : List V) : Finset (Finset V) :=
  (pairs l).toFinset.image fun p => {v, p.1, p.2}

/-- The cone from `c` over a cycle. -/
def cone (c : V) (w : List V) : Finset (Finset V) :=
  (sides w).toFinset.image fun p => {c, p.1, p.2}

theorem fan_cons_cons (v a b : V) (l : List V) :
    fan v (a :: b :: l) = insert {v, a, b} (fan v (b :: l)) := by
  simp [fan, pairs_cons_cons]

theorem fan_singleton (v a : V) : fan v [a] = ∅ :=
  rfl

theorem fan_append_cons (v a : V) (l m : List V) :
    fan v (l ++ a :: m) = fan v (l ++ [a]) ∪ fan v (a :: m) := by
  rw [fan, pairs_append_cons, List.toFinset_append, Finset.image_union]
  rfl

/-- A triangle of a fan contains the apex and members of the list. -/
theorem mem_of_mem_fan {v : V} {l : List V} {t : Finset V} (h : t ∈ fan v l) :
    v ∈ t ∧ ∀ x ∈ t, x = v ∨ x ∈ l := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨h₁, h₂⟩ := mem_of_mem_pairs (List.mem_toFinset.1 hp)
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, true_and]
  rintro x (rfl | rfl | rfl) <;> simp [h₁, h₂]

/-- Two members of a list lie in one triangle of a fan only if they are a pair. -/
theorem mem_pairs_of_mem_fan {v x y : V} {l : List V} {t : Finset V} (h : t ∈ fan v l)
    (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v) :
    (x, y) ∈ pairs l ∨ (y, x) ∈ pairs l := by
  obtain ⟨⟨p, q⟩, hp, rfl⟩ := Finset.mem_image.1 h
  rw [List.mem_toFinset] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton, hxv, hyv, false_or] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

/-- A triangle of a cone contains the apex and members of the cycle. -/
theorem mem_of_mem_cone {c : V} {w : List V} {t : Finset V} (h : t ∈ cone c w) :
    c ∈ t ∧ ∀ x ∈ t, x = c ∨ x ∈ w := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨h₁, h₂⟩ := mem_of_mem_sides (List.mem_toFinset.1 hp)
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, true_and]
  rintro x (rfl | rfl | rfl) <;> simp [h₁, h₂]

/-- Turning a cycle keeps its cone. -/
theorem cone_rotate (c a : V) (l : List V) : cone c (l ++ [a]) = cone c (a :: l) := by
  refine congrArg (Finset.image _) ?_
  ext p
  simp [mem_sides_rotate a l]

theorem cone_cons_cons (c u v : V) (l : List V) :
    cone c (u :: v :: l) = insert {c, u, v} (fan c (v :: l ++ [u])) := by
  simp [cone, sides_cons_cons, fan]

/-- The image of a fan is the fan along the image. -/
theorem fan_image {W : Type*} [DecidableEq W] (f : V → W) (v : V) (l : List V) :
    (fan v l).image (Finset.image f) = fan (f v) (l.map f) := by
  ext t
  simp [fan, pairs_map]

theorem cone_glue (c u v : V) (l₁ l₂ : List V) :
    cone c (u :: l₂ ++ v :: l₁) = fan c (u :: l₂ ++ [v]) ∪ fan c (v :: l₁ ++ [u]) := by
  rw [cone, sides_glue, List.toFinset_append, Finset.image_union]
  rfl

/-- **The sweep.**  A fan at `v` along `q :: l` is flipped onto `q`: there remain the triangle
`v q z` at the last member `z` of `l` and the fan at `q` along `l`. -/
theorem reach_sweep {P : Set V} {v q : V} :
    ∀ {l : List V} (hl : l ≠ []) {R : Finset (Finset V)}, (v :: q :: l).Nodup →
      (∀ t ∈ R, v ∈ t → ∀ y ∈ l.dropLast, y ∉ t) → (∀ t ∈ R, q ∈ t → ∀ y ∈ l.tail, y ∉ t) →
      (∀ y ∈ l.dropLast, v ∉ P ∨ y ∉ P) → q ∉ P →
      Reach P (R ∪ fan v (q :: l)) (insert {v, q, l.getLast hl} (R ∪ fan q l))
  | [a], _, R, _, _, _, _, _ => by
    simp only [fan_cons_cons, fan_singleton, List.getLast_singleton, Finset.union_insert,
      Finset.union_empty]
    exact .refl
  | a :: b :: l, _, R, hnd, hv, hq, hP, hqP => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hvq, hva, hvb, hvl⟩, ⟨hqa, hqb, hql⟩, ⟨hab, hal⟩, hbl, hl⟩ := hnd
    have hR' : ∀ t ∈ insert {q, a, b} R, v ∈ t → t ∈ R := fun t ht hvt =>
      (Finset.mem_insert.1 ht).resolve_left fun e => by simp [e, hvq, hva, hvb] at hvt
    have key := reach_sweep (P := P) (v := v) (q := q) (l := b :: l) (by simp)
      (R := insert {q, a, b} R) (by simp [List.nodup_cons, hvq, hvb, hvl, hqb, hql, hbl, hl])
      (fun t ht hvt y hy => hv t (hR' t ht hvt) hvt y
        (by simp [List.dropLast_cons_of_ne_nil, hy]))
      (fun t ht hqt y hy => by
        rcases Finset.mem_insert.1 ht with rfl | ht
        · simp only [List.tail_cons] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hql (e ▸ hy), fun e => hal (e ▸ hy), fun e => hbl (e ▸ hy)⟩
        · exact hq t ht hqt y (by simp at hy ⊢; exact Or.inr hy))
      (fun y hy => hP y (by simp [List.dropLast_cons_of_ne_nil, hy])) hqP
    have e₃ : insert {v, q, (b :: l).getLast (by simp)} (insert {q, a, b} R ∪ fan q (b :: l)) =
        insert {v, q, (a :: b :: l).getLast (by simp)} (R ∪ fan q (a :: b :: l)) := by
      simp only [fan_cons_cons, List.getLast_cons_cons, Finset.union_insert, Finset.insert_union]
    rw [e₃] at key
    refine Relation.ReflTransGen.head (b := insert {q, a, b} R ∪ fan v (q :: b :: l)) ?_ key
    have e₁ : R ∪ fan v (q :: a :: b :: l) =
        insert {v, a, q} (insert {v, a, b} (R ∪ fan v (b :: l))) := by
      simp only [fan_cons_cons, Finset.union_insert]
      congr 1
      ext; simp; tauto
    have e₂ : insert {q, a, b} R ∪ fan v (q :: b :: l) =
        insert {v, q, b} (insert {a, q, b} (R ∪ fan v (b :: l))) := by
      simp only [fan_cons_cons, Finset.union_insert, Finset.insert_union]
      congr 2
      ext; simp; tauto
    rw [e₁, e₂]
    refine Step.flip ?_ ?_ ?_ (hP a (by simp)) (Or.inl hqP)
    · simp [List.nodup_cons, hva, hvq, hvb, Ne.symm hqa, hab, hqb]
    · intro t ht hvt hat
      rcases Finset.mem_union.1 ht with ht | ht
      · exact hv t ht hvt a (by simp) hat
      · rcases (mem_of_mem_fan ht).2 a hat with e | e
        · exact hva e.symm
        · simp_all
    · intro t ht hqt hbt
      rcases Finset.mem_union.1 ht with ht | ht
      · exact hq t ht hqt b (by simp) hbt
      · rcases (mem_of_mem_fan ht).2 q hqt with e | e
        · exact hvq e.symm
        · simp_all

end ShortProofs.TuraevViroExtended.DiscMoves
