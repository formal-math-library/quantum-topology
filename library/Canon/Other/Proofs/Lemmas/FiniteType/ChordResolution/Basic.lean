import Canon.Other.Proofs.Lemmas.FiniteType.Chord.FourTermTravel
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.MapFold

/-!
# Resolving trivalent vertices into chords

A closed diagram is recorded by the names of its edges along the skeleton together with the cyclic
triples of names at its internal vertices, every name being used twice. An edge from the skeleton
to a vertex is resolved by STU into two diagrams with one vertex less. The result, a combination of
chord diagrams, does not depend on the order of the resolutions modulo the four-term relations.

This is the construction of the inverse of the inclusion of chord diagrams into closed diagrams.
-/

noncomputable section

namespace Canon.FiniteType

namespace ChordResolution

variable {R : Type*} [CommRing R] {X : Skeleton} {n : ℕ}

/-- The names of edges met along each component of the skeleton. -/
abbrev Words (X : Skeleton) : Type :=
  X.Component → List ℕ

/-- The names of the three edges at an internal vertex, in their cyclic order. -/
abbrev Triple : Type :=
  ℕ × ℕ × ℕ

/-- A triple read from its second entry on. -/
def Triple.rot (t : Triple) : Triple :=
  (t.2.1, t.2.2, t.1)

/-- A triple read in the opposite cyclic order. -/
def Triple.flip (t : Triple) : Triple :=
  (t.1, t.2.2, t.2.1)

/-- A triple with all three names changed by a map. -/
def Triple.map (f : ℕ → ℕ) (t : Triple) : Triple :=
  (f t.1, f t.2.1, f t.2.2)

/-- The names in a triple. -/
def Triple.names (t : Triple) : Multiset ℕ :=
  ↑[t.1, t.2.1, t.2.2]

/-- Three rotations of a triple give it back. -/
@[simp]
theorem Triple.rot_rot_rot (t : Triple) : t.rot.rot.rot = t := rfl

/-- Rotation keeps the names of a triple. -/
@[simp]
theorem Triple.names_rot (t : Triple) : t.rot.names = t.names :=
  Multiset.coe_eq_coe.2 (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_]))

/-- The two triples differ by a rotation. -/
def Triple.IsRotation (t t' : Triple) : Prop :=
  t' = t ∨ t' = t.rot ∨ t' = t.rot.rot

/-- A triple is a rotation of itself. -/
theorem Triple.IsRotation.refl (t : Triple) : t.IsRotation t := .inl rfl

/-- Being a rotation is symmetric. -/
theorem Triple.IsRotation.symm {t t' : Triple} (h : t.IsRotation t') : t'.IsRotation t := by
  rcases h with rfl | rfl | rfl <;> simp [IsRotation]

/-- Being a rotation is transitive. -/
theorem Triple.IsRotation.trans {t t' t'' : Triple} (h : t.IsRotation t')
    (h' : t'.IsRotation t'') : t.IsRotation t'' := by
  rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;> simp [IsRotation]

/-- Triples that differ by a rotation have the same names. -/
theorem Triple.IsRotation.names {t t' : Triple} (h : t.IsRotation t') : t'.names = t.names := by
  rcases h with rfl | rfl | rfl <;> simp

/-- Renaming commutes with rotation. -/
theorem Triple.IsRotation.map {t t' : Triple} (h : t.IsRotation t') (f : ℕ → ℕ) :
    (t.map f).IsRotation (t'.map f) := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- The number of uses of a name along the skeleton. -/
def wordCount (W : Words X) (a : ℕ) : ℕ :=
  ∑ c, (W c).count a

/-- The names used at the internal vertices. -/
def vertexNames (V : Multiset Triple) : Multiset ℕ :=
  V.bind Triple.names

/-- The number of uses of a name. -/
def occ (W : Words X) (V : Multiset Triple) (a : ℕ) : ℕ :=
  wordCount W a + (vertexNames V).count a

/-- Every name that is used is used twice: the names are those of the edges of a diagram. -/
def IsState (W : Words X) (V : Multiset Triple) : Prop :=
  ∀ a, occ W V a = 0 ∨ occ W V a = 2

/-- Put the word `l` in place of the name `a` wherever it occurs along the skeleton. -/
def subst (a : ℕ) (l : List ℕ) (W : Words X) : Words X :=
  fun c => (W c).flatMap fun x => if x = a then l else [x]

/-- A vertex that can be resolved: `t` is one of the vertices read from an edge that ends on the
skeleton, and `V'` are the others. -/
def Attach (W : Words X) (V : Multiset Triple) (t : Triple) (V' : Multiset Triple) : Prop :=
  (∃ c, t.1 ∈ W c) ∧ ∃ t₀, V = t₀ ::ₘ V' ∧ t₀.IsRotation t

/-- A resolvable vertex leaves one vertex fewer. -/
theorem Attach.card {W : Words X} {V V' : Multiset Triple} {t : Triple}
    (h : Attach W V t V') : Multiset.card V = Multiset.card V' + 1 := by
  obtain ⟨-, t₀, rfl, -⟩ := h
  exact Multiset.card_cons t₀ V'

/-! ### Counting names -/

/-- A name is counted along the skeleton exactly when it occurs there. -/
theorem wordCount_pos {W : Words X} {a : ℕ} : 0 < wordCount W a ↔ ∃ c, a ∈ W c := by
  simp [wordCount, Nat.pos_iff_ne_zero, List.count_eq_zero]

/-- A name has count zero along the skeleton exactly when it occurs nowhere there. -/
theorem wordCount_eq_zero {W : Words X} {a : ℕ} : wordCount W a = 0 ↔ ∀ c, a ∉ W c := by
  simp [wordCount, List.count_eq_zero]

/-- The names at the vertices when one more vertex is added. -/
theorem vertexNames_cons (t : Triple) (V : Multiset Triple) :
    vertexNames (t ::ₘ V) = t.names + vertexNames V :=
  Multiset.cons_bind t V Triple.names

/-- The uses of a name when one more vertex is added. -/
theorem occ_cons (W : Words X) (t : Triple) (V : Multiset Triple) (a : ℕ) :
    occ W (t ::ₘ V) a = occ W V a + t.names.count a := by
  simp only [occ, vertexNames_cons, Multiset.count_add]
  omega

/-- The count of a name in a word after substitution. -/
theorem count_substWord (a : ℕ) (l : List ℕ) (x : ℕ) (u : List ℕ) :
    (u.flatMap fun y => if y = a then l else [y]).count x =
      (if x = a then 0 else u.count x) + u.count a * l.count x := by
  induction u with
  | nil => simp
  | cons y u ih =>
    rw [List.flatMap_cons, List.count_append, ih]
    by_cases hy : y = a
    · subst hy
      by_cases hx : x = y
      · subst hx; simp; ring
      · simp [hx, Ne.symm hx]; ring
    · by_cases hx : x = a
      · subst hx; simp [hy]
      · simp only [hy, hx, if_false, List.count_cons, List.count_nil, beq_iff_eq]
        ring

/-- The count of a name along the skeleton after substitution. -/
theorem wordCount_subst (a : ℕ) (l : List ℕ) (W : Words X) (x : ℕ) :
    wordCount (subst a l W) x =
      (if x = a then 0 else wordCount W x) + wordCount W a * l.count x := by
  simp only [wordCount, subst, count_substWord, Finset.sum_add_distrib, Finset.sum_mul]
  split <;> simp

/-- Rotating a vertex keeps a state. -/
theorem IsState.cons_rotate {W : Words X} {V : Multiset Triple} {t t' : Triple}
    (h : IsState W (t ::ₘ V)) (hr : t.IsRotation t') : IsState W (t' ::ₘ V) := fun a => by
  simpa [occ_cons, hr.names] using h a

/-- Reading a state from a resolvable vertex gives a state. -/
theorem Attach.isState {W : Words X} {V V' : Multiset Triple} {t : Triple}
    (h : Attach W V t V') (hW : IsState W V) : IsState W (t ::ₘ V') := by
  obtain ⟨-, t₀, rfl, hr⟩ := h
  exact hW.cons_rotate hr

/-- In a state whose first vertex starts with an edge to the skeleton, that edge is used once on
the skeleton and nowhere else. -/
theorem IsState.attached {W : Words X} {V : Multiset Triple} {t : Triple}
    (h : IsState W (t ::ₘ V)) (ha : ∃ c, t.1 ∈ W c) :
    wordCount W t.1 = 1 ∧ t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ (vertexNames V).count t.1 = 0 := by
  have h1 := h t.1
  have h2 := wordCount_pos.2 ha
  rw [occ_cons] at h1
  simp only [occ, Triple.names, Multiset.coe_count, List.count_cons, List.count_nil, beq_iff_eq,
    if_true] at h1
  refine ⟨?_, fun e => ?_, fun e => ?_, ?_⟩
  · omega
  · rw [if_pos e] at h1; omega
  · rw [if_pos e] at h1; omega
  · omega

/-- Resolving keeps every remaining name used twice. -/
theorem IsState.subst_pair {W : Words X} {V : Multiset Triple} {a b c : ℕ}
    (h : IsState W ((a, b, c) ::ₘ V)) (ha : ∃ i, a ∈ W i) {l : List ℕ}
    (hl : l.Perm [c, b]) : IsState (subst a l W) V := fun x => by
  obtain ⟨hW, hb, hc, hV⟩ := h.attached (t := (a, b, c)) ha
  dsimp only at hW hb hc hV
  have hx := h x
  rw [occ_cons] at hx
  simp only [occ, Triple.names, Multiset.coe_count, List.count_cons, List.count_nil,
    beq_iff_eq] at hx
  simp only [occ, wordCount_subst, hW, hl.count_eq, List.count_cons, List.count_nil, beq_iff_eq]
  by_cases hxa : x = a
  · subst hxa
    simp [hb, hc, hV]
  · by_cases hxb : b = x <;> by_cases hxc : c = x <;>
      simp only [hxa, Ne.symm hxa, hxb, hxc, if_false, if_true] at hx ⊢ <;> omega

/-- Substitutions for two names that do not meet commute. -/
theorem subst_comm {a a' : ℕ} {l l' : List ℕ} (hne : a ≠ a') (ha : a ∉ l') (ha' : a' ∉ l)
    (W : Words X) : subst a l (subst a' l' W) = subst a' l' (subst a l W) := by
  funext c
  simp only [subst, List.flatMap_assoc]
  refine List.flatMap_congr fun x _ => ?_
  have key : ∀ (b : ℕ) (k m : List ℕ), b ∉ k →
      k.flatMap (fun y => if y = b then m else [y]) = k := fun b k m hb => by
    induction k with
    | nil => rfl
    | cons y k ih =>
      rw [List.mem_cons, not_or] at hb
      simp [ih hb.2, Ne.symm hb.1]
  by_cases hx : x = a'
  · subst hx
    simp [Ne.symm hne, key a l' l ha]
  · by_cases hx' : x = a
    · subst hx'
      simp [hx, key a' l l' ha']
    · simp [hx, hx']

/-- Substitution keeps every other name. -/
theorem mem_subst_of_ne {a x : ℕ} {l : List ℕ} {W : Words X} {c : X.Component} (hx : x ∈ W c)
    (hne : x ≠ a) : x ∈ subst a l W c :=
  List.mem_flatMap.2 ⟨x, hx, by simp [hne]⟩

/-! ### The resolution -/

/-- The names used along the skeleton. -/
def wordNames (W : Words X) : Finset ℕ :=
  Finset.univ.biUnion fun c => (W c).toFinset

/-- A name on a component is among the names of the skeleton. -/
theorem mem_wordNames {W : Words X} {c : X.Component} {x : ℕ} (h : x ∈ W c) : x ∈ wordNames W :=
  Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, List.mem_toFinset.2 h⟩

variable (R n) in
/-- The class of the chord diagram drawn by names along the skeleton, zero if they draw none with
`n` chords. -/
def wordClass (W : Words X) : FramedChordSpace R X n :=
  ChordWord.classOf R n fun c => (W c).attach.map fun x =>
    (⟨x.1, mem_wordNames x.2⟩ : {x // x ∈ wordNames W})

variable (R n) in
open Classical in
/-- Resolution of `k` vertices, each step at some vertex with an edge to the skeleton; zero when
there is none. -/
def evalAux : ℕ → Words X → Multiset Triple → FramedChordSpace R X n
  | 0, W, _ => wordClass R n W
  | k + 1, W, V =>
    if h : ∃ p : Triple × Multiset Triple, Attach W V p.1 p.2 then
      evalAux k (subst h.choose.1.1 [h.choose.1.2.2, h.choose.1.2.1] W) h.choose.2 -
        evalAux k (subst h.choose.1.1 [h.choose.1.2.1, h.choose.1.2.2] W) h.choose.2
    else 0

variable (R n) in
/-- The combination of chord diagrams got by resolving all vertices. -/
def eval (W : Words X) (V : Multiset Triple) : FramedChordSpace R X n :=
  evalAux R n (Multiset.card V) W V

variable (R n) in
/-- The difference of the two resolutions at a vertex with an edge to the skeleton. -/
def step (W : Words X) (t : Triple) (V : Multiset Triple) : FramedChordSpace R X n :=
  eval R n (subst t.1 [t.2.2, t.2.1] W) V - eval R n (subst t.1 [t.2.1, t.2.2] W) V

/-- Without vertices the resolution is the class of the words. -/
theorem eval_zero (W : Words X) : eval R n W 0 = wordClass R n W := rfl

/-- With vertices but none next to the skeleton the resolution is zero. -/
theorem eval_of_not_attach {W : Words X} {V : Multiset Triple} (hV : V ≠ 0)
    (h : ¬∃ p : Triple × Multiset Triple, Attach W V p.1 p.2) : eval R n W V = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Multiset.card_eq_zero.not.2 hV)
  rw [eval, hk, evalAux, dif_neg h]

/-- The resolution is the step at one of the resolvable vertices. -/
theorem exists_eval_eq_step {W : Words X} {V : Multiset Triple}
    (h : ∃ p : Triple × Multiset Triple, Attach W V p.1 p.2) :
    ∃ p : Triple × Multiset Triple, Attach W V p.1 p.2 ∧ eval R n W V = step R n W p.1 p.2 := by
  refine ⟨h.choose, h.choose_spec, ?_⟩
  rw [eval, h.choose_spec.card, evalAux, dif_pos h]
  rfl

variable (R n X) in
/-- Up to `k` vertices the resolution does not depend on the vertex that is resolved first, nor on
the names of the edges. -/
structure Stable (k : ℕ) : Prop where
  eval_eq_step : ∀ (W : Words X) V t V', Multiset.card V ≤ k → IsState W V → Attach W V t V' →
    eval R n W V = step R n W t V'
  eval_rename : ∀ (W : Words X) V (f : ℕ → ℕ), Multiset.card V ≤ k → IsState W V →
    Set.InjOn f {a | occ W V a ≠ 0} →
    eval R n (fun c => (W c).map f) (V.map (Triple.map f)) = eval R n W V

end ChordResolution

end Canon.FiniteType
