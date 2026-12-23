/-
The stretches of glued closed lists between their near points.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.OrbitFan

/-!
# Stretches of glued lists

Closed lists are glued by a map of their members, and away from some marked points a member is
known from its image and sees the same two images beside it in every list.  A stretch runs
between members over marked points or points next to these with none such inside.  Two stretches
with a common point inside have the same images, forwards or backwards.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.IsGluedLists`, `nearSet`, `IsRun`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.IsGluedLists.exists_run`, `mapRun_eq`.
-/

open Set

namespace LowDimensionalTopology.Tower.Bundle

variable {W G N : Type*}

/-- A list closed up by its first member. -/
def closedList (l : List W) : List W :=
  l ++ l.take 1

/-- Lists glued along their images away from `P`. -/
structure IsGluedLists (π : W → G) (l : N → List W) (P : Set G) : Prop where
  nodup : ∀ t, (l t).Nodup
  three_le : ∀ t, 3 ≤ (l t).length
  head_mem : ∀ t a m, l t = a :: m → π a ∈ P
  ne : ∀ t a b, s(a, b) ∈ cyclicSides (l t) → π a ≠ π b
  unique : ∀ t, ∀ w ∈ l t, ∀ w' ∈ l t, π w = π w' → π w ∉ P → w = w'
  complete : ∀ t t', ∀ w ∈ l t, π w ∉ P → ∀ a b, s(a, b) ∈ cyclicSides (l t') → π a = π w →
    ∃ c, s(w, c) ∈ cyclicSides (l t) ∧ π c = π b
  back : ∀ t w a b, π w ∉ P → s(w, a) ∈ cyclicSides (l t) → s(w, b) ∈ cyclicSides (l t) →
    π a = π b → a = b

/-- The marked points and those next to them. -/
def nearSet (π : W → G) (l : N → List W) (P : Set G) : Set G :=
  P ∪ {g | ∃ t a b, s(a, b) ∈ cyclicSides (l t) ∧ π a = g ∧ π b ∈ P}

/-- A part of a closed list, forwards or backwards. -/
def IsPath (l : List W) (A : List W) : Prop :=
  A <:+: closedList l ∨ A <:+: (closedList l).reverse

/-- A part between near points with none inside. -/
structure IsRun (π : W → G) (l : N → List W) (P : Set G) (t : N) (a : W) (m : List W) (b : W) :
    Prop where
  path : IsPath (l t) (a :: (m ++ [b]))
  left_mem : π a ∈ nearSet π l P
  right_mem : π b ∈ nearSet π l P
  notMem : ∀ x ∈ m, π x ∉ nearSet π l P

theorem IsPath.reverse {l A : List W} (h : IsPath l A) : IsPath l A.reverse := by
  rcases h with h | h
  · exact .inr (List.reverse_infix.2 h)
  · left
    rw [← List.reverse_reverse (closedList l)]
    exact List.reverse_infix.2 h

theorem IsPath.of_infix {l A B : List W} (h : IsPath l A) (hB : B <:+: A) : IsPath l B :=
  h.imp hB.trans hB.trans

theorem IsPath.mem {l A : List W} (h : IsPath l A) {x : W} (hx : x ∈ A) : x ∈ l := by
  have : x ∈ closedList l := by
    rcases h with h | h
    exacts [h.subset hx, List.mem_reverse.1 (h.subset hx)]
  exact (List.mem_append.1 this).elim id List.mem_of_mem_take

theorem IsPath.side {l : List W} {u v : W} {A B : List W}
    (h : IsPath l (A ++ u :: v :: B)) : s(u, v) ∈ cyclicSides l := by
  rcases h.of_infix (B := [u, v]) ⟨A, B, by simp⟩ with ⟨S, T, e⟩ | ⟨S, T, e⟩
  · refine ⟨(u, v), ?_, rfl⟩
    rw [show l ++ l.take 1 = closedList l from rfl, ← e]
    simpa using mem_sidesFrom_append S u v T
  · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
    rw [show l ++ l.take 1 = (closedList l).reverse.reverse by simp [closedList], ← e]
    simpa using mem_sidesFrom_append T.reverse v u S.reverse

theorem IsRun.reverse {π : W → G} {l : N → List W} {P : Set G} {t : N} {a b : W} {m : List W}
    (h : IsRun π l P t a m b) : IsRun π l P t b m.reverse a where
  path := by simpa using h.path.reverse
  left_mem := h.right_mem
  right_mem := h.left_mem
  notMem x hx := h.notMem x (List.mem_reverse.1 hx)

namespace IsGluedLists

variable {π : W → G} {l : N → List W} {P : Set G} (h : IsGluedLists π l P)
include h

/-- The head of a list is no point off `P`, and the others are there once. -/
theorem append_inj {t : N} {x : W} {A B A' B' : List W} (hx : π x ∉ P)
    (e : closedList (l t) = A ++ x :: B) (e' : closedList (l t) = A' ++ x :: B') :
    A = A' ∧ B = B' := by
  obtain ⟨z, r, hl⟩ := List.exists_cons_of_ne_nil (l := l t) (by
    intro h0; have := h.three_le t; simp [h0] at this)
  have hzx : x ≠ z := fun e => hx (e ▸ h.head_mem t z r hl)
  have hnd : (r ++ [z]).Nodup := by
    have := h.nodup t
    rw [hl, List.nodup_cons] at this
    exact List.nodup_append.2 ⟨this.2, by simp, fun a ha b hb e =>
      this.1 ((List.mem_singleton.1 hb) ▸ e ▸ ha)⟩
  have hC : closedList (l t) = z :: (r ++ [z]) := by simp [closedList, hl]
  rw [hC] at e e'
  rcases A with _ | ⟨a, A⟩
  · simp at e; exact absurd e.1.symm hzx
  rcases A' with _ | ⟨a', A'⟩
  · simp at e'; exact absurd e'.1.symm hzx
  simp only [List.cons_append, List.cons.injEq] at e e'
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, e'⟩ := e'
  have hA : ∀ {A B : List W}, r ++ [z] = A ++ x :: B → x ∉ A := fun {A B} e hm => by
    rw [e] at hnd
    exact (List.nodup_append.1 hnd).2.2 x hm x List.mem_cons_self rfl
  have := hA e
  have := hA e'
  rw [e] at e'
  rcases List.append_eq_append_iff.1 e' with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · rcases c with _ | ⟨c, cs⟩
    · simp_all
    · simp at h2; simp [h1, h2.1] at *
  · rcases c with _ | ⟨c, cs⟩
    · simp_all
    · simp at h2; simp [h1, h2.1] at *

/-- A member off `P` has the two sides of the path through it. -/
theorem eq_or_eq_of_side {t : N} {u x v c : W} {A B : List W}
    (hp : IsPath (l t) (A ++ u :: x :: v :: B)) (hx : π x ∉ P)
    (hc : s(x, c) ∈ cyclicSides (l t)) : c = u ∨ c = v := by
  suffices key : ∀ {u v}, [u, x, v] <:+: closedList (l t) → c = u ∨ c = v by
    rcases hp.of_infix (B := [u, x, v]) ⟨A, B, by simp⟩ with h' | h'
    · exact key h'
    · exact (key (show [v, x, u] <:+: _ by
        simpa using List.reverse_infix.2 h')).symm
  intro u v ⟨S, T, e⟩
  obtain ⟨⟨p, q⟩, hpq, hs⟩ := hc
  obtain ⟨S', T', e'⟩ := sidesFrom_split hpq
  have hC : closedList (l t) = (S ++ [u]) ++ x :: v :: T := by rw [← e]; simp
  rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨-, h2⟩ := h.append_inj (t := t) hx hC (A' := S') (B' := c :: T') e'
    simp only [List.cons.injEq] at h2
    exact .inr h2.1.symm
  · obtain ⟨h1, -⟩ := h.append_inj (t := t) hx hC (A' := S' ++ [c]) (B' := T')
      (e'.trans (by simp))
    exact .inl (by simpa using (List.append_inj' h1 rfl).2.symm)

/-- No path turns back. -/
theorem ne_of_path {t : N} {u x v : W} {A B : List W}
    (hp : IsPath (l t) (A ++ u :: x :: v :: B)) : u ≠ v := by
  rintro rfl
  obtain ⟨S, T, e⟩ : ∃ S T, closedList (l t) = S ++ [u, x, u] ++ T := by
    rcases hp.of_infix (B := [u, x, u]) ⟨A, B, by simp⟩ with ⟨S, T, e⟩ | ⟨S, T, e⟩
    · exact ⟨S, T, e.symm⟩
    · exact ⟨T.reverse, S.reverse, by rw [← List.reverse_reverse (closedList (l t)), ← e]; simp⟩
  refine (hasSimpleSides_closed (h.nodup t) (h.three_le t)).2 u x ?_ ?_ <;>
    rw [show l t ++ (l t).take 1 = closedList (l t) from rfl, e]
  · simpa using mem_sidesFrom_append S u x (u :: T)
  · simpa using mem_sidesFrom_append (S ++ [u]) x u T

/-- Beside a point off `P` lie the same two images in all lists. -/
theorem map_next {t t' : N} {u x v u' x' v' : W} {A B A' B' : List W}
    (hp : IsPath (l t) (A ++ u :: x :: v :: B))
    (hp' : IsPath (l t') (A' ++ u' :: x' :: v' :: B')) (he : π x = π x') (hx : π x ∉ P) :
    (π u' = π u ∧ π v' = π v) ∨ (π u' = π v ∧ π v' = π u) := by
  have hsu : s(x', u') ∈ cyclicSides (l t') := by
    rw [Sym2.eq_swap]; exact hp'.side
  have hsv : s(x', v') ∈ cyclicSides (l t') :=
    IsPath.side (A := A' ++ [u']) (B := B') (by simpa using hp')
  have hxm : x ∈ l t := hp.mem (by simp)
  have key : ∀ c, s(x', c) ∈ cyclicSides (l t') → π c = π u ∨ π c = π v := fun c hc => by
    obtain ⟨d, hd, hdc⟩ := h.complete t t' x hxm hx x' c hc he.symm
    rcases h.eq_or_eq_of_side hp hx hd with rfl | rfl
    exacts [.inl hdc.symm, .inr hdc.symm]
  have hne : π u' ≠ π v' := fun e => by
    have huv : u' = v' := h.back t' x' u' v' (he ▸ hx) hsu hsv e
    exact h.ne_of_path hp' huv
  rcases key u' hsu with e₁ | e₁ <;> rcases key v' hsv with e₂ | e₂
  · exact absurd (e₁.trans e₂.symm) hne
  · exact .inl ⟨e₁, e₂⟩
  · exact .inr ⟨e₁, e₂⟩
  · exact absurd (e₁.trans e₂.symm) hne

/-- Two walks that begin alike end alike. -/
theorem walk_map_eq {t t' : N} : ∀ (m : List W) (m' : List W) (x y x' y' a a' : W),
    IsPath (l t) (x :: y :: m) → IsPath (l t') (x' :: y' :: m') →
    π x = π x' → π y = π y' → (y :: m).getLast? = some a → (y' :: m').getLast? = some a' →
    π a ∈ nearSet π l P → π a' ∈ nearSet π l P →
    (∀ z ∈ (y :: m).dropLast, π z ∉ nearSet π l P) →
    (∀ z ∈ (y' :: m').dropLast, π z ∉ nearSet π l P) → (y :: m).map π = (y' :: m').map π
  | [], m', x, y, x', y', a, a', _, _, _, hy, ha, _, hQ, _, _, hin' => by
    rcases m' with _ | ⟨z', m'⟩
    · simp [hy]
    · obtain rfl : y = a := by simpa using ha
      exact absurd (hy ▸ hQ) (hin' y' (by simp))
  | z :: m, [], x, y, x', y', a, a', _, _, _, hy, _, ha', _, hQ', hin, _ => by
    obtain rfl : y' = a' := by simpa using ha'
    exact absurd (hy ▸ hQ') (hin y (by simp))
  | z :: m, z' :: m', x, y, x', y', a, a', hp, hp', hx, hy, ha, ha', hQ, hQ', hin, hin' => by
    have hyP : π y ∉ P := fun hP => hin y (by simp) (.inl hP)
    rcases h.map_next (A := []) (A' := []) hp hp' hy hyP with ⟨-, hz⟩ | ⟨he, -⟩
    · have ih := walk_map_eq m m' y z y' z' a a' (hp.of_infix ⟨[x], [], by simp⟩)
        (hp'.of_infix ⟨[x'], [], by simp⟩) hy hz.symm (by simpa using ha) (by simpa using ha')
        hQ hQ' (fun w hw => hin w (by simp [hw])) fun w hw => hin' w (by simp [hw])
      rw [List.map_cons, List.map_cons, hy]
      exact congrArg _ ih
    · exfalso
      rw [← hx] at he
      have hs : s(y, x) ∈ cyclicSides (l t) := by
        rw [Sym2.eq_swap]; exact IsPath.side (A := []) hp
      have hs' : s(y, z) ∈ cyclicSides (l t) := IsPath.side (A := [x]) hp
      exact h.ne_of_path (A := []) hp (h.back t y x z hyP hs hs' he)

/-- **Two runs with a common point inside have the same images.** -/
theorem mapRun_eq {t t' : N} {a b a' b' x x' : W} {m m' : List W}
    (hr : IsRun π l P t a m b) (hr' : IsRun π l P t' a' m' b') (hx : x ∈ m) (hx' : x' ∈ m')
    (he : π x = π x') :
    (a' :: (m' ++ [b'])).map π = (a :: (m ++ [b])).map π ∨
      (a' :: (m' ++ [b'])).map π = ((a :: (m ++ [b])).map π).reverse := by
  obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hx
  obtain ⟨n₁, n₂, rfl⟩ := List.append_of_mem hx'
  -- one direction suffices
  have key : ∀ {a' b'} {n₁ n₂ : List W}, IsRun π l P t' a' (n₁ ++ x' :: n₂) b' →
      π ((a' :: n₁).getLast (by simp)) = π ((a :: m₁).getLast (by simp)) →
      π ((n₂ ++ [b']).head (by simp)) = π ((m₂ ++ [b]).head (by simp)) →
      (a' :: (n₁ ++ x' :: n₂ ++ [b'])).map π = (a :: (m₁ ++ x :: m₂ ++ [b])).map π := by
    intro a' b' n₁ n₂ hr' h₁ h₂
    obtain ⟨u, p, hu⟩ : ∃ u p, (a :: m₁).reverse = u :: p :=
      List.exists_cons_of_ne_nil (by simp)
    obtain ⟨u', p', hu'⟩ : ∃ u p, (a' :: n₁).reverse = u :: p :=
      List.exists_cons_of_ne_nil (by simp)
    obtain ⟨v, q, hv⟩ : ∃ v q, m₂ ++ [b] = v :: q := List.exists_cons_of_ne_nil (by simp)
    obtain ⟨v', q', hv'⟩ : ∃ v q, n₂ ++ [b'] = v :: q := List.exists_cons_of_ne_nil (by simp)
    have e₁ : (a :: m₁).getLast (by simp) = u := by
      rw [← List.head_reverse]; simp [hu]
      simp
    have e₁' : (a' :: n₁).getLast (by simp) = u' := by
      rw [← List.head_reverse]; simp [hu']
      simp
    rw [e₁, e₁'] at h₁
    simp only [hv, hv', List.head_cons] at h₂
    have hfw : (v :: q).map π = (v' :: q').map π := by
      refine h.walk_map_eq q q' x v x' v' b b' (hr.path.of_infix ⟨a :: m₁, [], by simp [← hv]⟩)
        (hr'.path.of_infix ⟨a' :: n₁, [], by simp [← hv']⟩) he h₂.symm (by simp [← hv])
        (by simp [← hv']) hr.right_mem hr'.right_mem ?_ ?_
      · rw [← hv, List.dropLast_concat]
        exact fun z hz => hr.notMem z (by simp [hz])
      · rw [← hv', List.dropLast_concat]
        exact fun z hz => hr'.notMem z (by simp [hz])
    have hbw : (u :: p).map π = (u' :: p').map π := by
      have hrev : ∀ {a b y : W} {k₁ k₂ : List W}, IsPath (l t) (a :: (k₁ ++ y :: k₂ ++ [b])) →
          IsPath (l t) (y :: (a :: k₁).reverse) := fun {a b y k₁ k₂} hp => by
        have := (hp.of_infix (B := (a :: k₁) ++ [y]) ⟨[], k₂ ++ [b], by simp⟩).reverse
        simpa using this
      have hrev' : IsPath (l t') (x' :: (a' :: n₁).reverse) := by
        have := (hr'.path.of_infix (B := (a' :: n₁) ++ [x']) ⟨[], n₂ ++ [b'], by simp⟩).reverse
        simpa using this
      refine h.walk_map_eq p p' x u x' u' a a' (hu ▸ hrev hr.path) (hu' ▸ hrev') he h₁.symm
        (by simp [← hu]) (by simp [← hu']) hr.left_mem hr'.left_mem ?_ ?_
      · rw [← hu, List.reverse_cons, List.dropLast_concat]
        exact fun z hz => hr.notMem z (by simp [List.mem_reverse.1 hz])
      · rw [← hu', List.reverse_cons, List.dropLast_concat]
        exact fun z hz => hr'.notMem z (by simp [List.mem_reverse.1 hz])
    have hl : (a :: m₁).map π = (a' :: n₁).map π := by
      have := congrArg List.reverse hbw
      rw [← hu, ← hu', ← List.map_reverse, ← List.map_reverse, List.reverse_reverse,
        List.reverse_reverse] at this
      exact this
    rw [← hv, ← hv'] at hfw
    rw [show a' :: (n₁ ++ x' :: n₂ ++ [b']) = (a' :: n₁) ++ x' :: (n₂ ++ [b']) by simp,
      show a :: (m₁ ++ x :: m₂ ++ [b]) = (a :: m₁) ++ x :: (m₂ ++ [b]) by simp,
      List.map_append, List.map_append, hl]
    simp [he, hfw]
  have hxP : π x ∉ P := fun hP => hr.notMem x (by simp) (.inl hP)
  have hp : IsPath (l t) ((a :: m₁).dropLast ++
      (a :: m₁).getLast (by simp) :: x :: (m₂ ++ [b]).head (by simp) :: (m₂ ++ [b]).tail) := by
    have e : ∀ (X R : List W) (u y : W), X ++ u :: y :: R = (X ++ [u]) ++ y :: R := by simp
    rw [List.cons_head_tail, e, List.dropLast_append_getLast]
    simpa using hr.path
  have hp' : IsPath (l t') ((a' :: n₁).dropLast ++
      (a' :: n₁).getLast (by simp) :: x' :: (n₂ ++ [b']).head (by simp) :: (n₂ ++ [b']).tail) := by
    have e : ∀ (X R : List W) (u y : W), X ++ u :: y :: R = (X ++ [u]) ++ y :: R := by simp
    rw [List.cons_head_tail, e, List.dropLast_append_getLast]
    simpa using hr'.path
  rcases h.map_next hp hp' he hxP with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl (key hr' h₁ h₂)
  · refine .inr ?_
    have := key (a' := b') (b' := a') (n₁ := n₂.reverse) (n₂ := n₁.reverse)
      (by simpa using hr'.reverse) ?_ ?_
    · rw [← this, ← List.map_reverse]
      simp
    · refine (congrArg π ?_).trans h₂
      rw [List.getLast_eq_head_reverse]; simp
    · refine (congrArg π ?_).trans h₁
      rw [List.getLast_eq_head_reverse]; simp

omit h in
/-- Every side is in a run. -/
theorem exists_run {t : N} {z : W × W} (hz : z ∈ sidesFrom (closedList (l t)))
    (hh : ∀ a m, l t = a :: m → π a ∈ P) :
    ∃ a m b, IsRun π l P t a m b ∧ z ∈ sidesFrom (a :: (m ++ [b])) := by
  classical
  obtain ⟨A, B, e⟩ := sidesFrom_split hz
  have hlast : ∀ R : List W, (∃ r ∈ R, π r ∈ nearSet π l P) → ∃ R₁ r R₂, R = R₁ ++ r :: R₂ ∧
      π r ∈ nearSet π l P ∧ ∀ w ∈ R₂, π w ∉ nearSet π l P := fun R => by
    induction R with
    | nil => simp
    | cons c R ih =>
      intro hR
      by_cases hex : ∃ r ∈ R, π r ∈ nearSet π l P
      · obtain ⟨R₁, r, R₂, rfl, h1, h2⟩ := ih hex
        exact ⟨c :: R₁, r, R₂, rfl, h1, h2⟩
      · refine ⟨[], c, R, rfl, ?_, fun w hw hwQ => hex ⟨w, hw, hwQ⟩⟩
        obtain ⟨r, hr, hrQ⟩ := hR
        rcases List.mem_cons.1 hr with rfl | hr
        exacts [hrQ, absurd ⟨r, hr, hrQ⟩ hex]
  obtain ⟨c, r, hl⟩ : ∃ c r, l t = c :: r := by
    rcases hl : l t with _ | ⟨c, r⟩
    · simp [closedList, hl, sidesFrom] at hz
    · exact ⟨c, r, rfl⟩
  have hC : closedList (l t) = c :: (r ++ [c]) := by simp [closedList, hl]
  have hc : π c ∈ nearSet π l P := .inl (hh c r hl)
  have hleft : ∃ w ∈ A ++ [z.1], π w ∈ nearSet π l P := by
    refine ⟨c, ?_, hc⟩
    rw [hC] at e
    rcases A with _ | ⟨a, A⟩ <;> simp at e <;> simp [e.1]
  have hright : ∃ w ∈ (z.2 :: B).reverse, π w ∈ nearSet π l P := by
    refine ⟨c, ?_, hc⟩
    rw [List.mem_reverse]
    have e' := congrArg List.getLast? e
    rw [hC] at e'
    rw [show c :: (r ++ [c]) = (c :: r) ++ [c] by simp, List.getLast?_concat,
      show A ++ z.1 :: z.2 :: B = (A ++ [z.1]) ++ z.2 :: B by simp,
      List.getLast?_append_of_ne_nil _ (by simp)] at e'
    exact List.mem_of_getLast? e'.symm
  obtain ⟨A₁, a, m₁, hA, ha, hm₁⟩ := hlast _ hleft
  obtain ⟨B₁, b, m₂, hB, hb, hm₂⟩ := hlast _ hright
  have hB' : z.2 :: B = m₂.reverse ++ b :: B₁.reverse := by
    have := congrArg List.reverse hB
    simpa using this
  have hsplit : closedList (l t) = A₁ ++ (a :: (m₁ ++ m₂.reverse ++ [b])) ++ B₁.reverse := by
    rw [e, show A ++ z.1 :: z.2 :: B = (A ++ [z.1]) ++ (z.2 :: B) by simp, hA, hB']
    simp
  refine ⟨a, m₁ ++ m₂.reverse, b, ⟨.inl ⟨_, _, hsplit.symm⟩, ha, hb, fun w hw => ?_⟩, ?_⟩
  · rcases List.mem_append.1 hw with hw | hw
    exacts [hm₁ w hw, hm₂ w (List.mem_reverse.1 hw)]
  · obtain ⟨p, hp⟩ : ∃ p, a :: m₁ = p ++ [z.1] := by
      rcases m₁.eq_nil_or_concat with rfl | ⟨k, w, rfl⟩
      · exact ⟨[], by simpa using (List.append_inj' (t₁ := [z.1]) (t₂ := [a]) hA rfl).2.symm⟩
      · have := (List.append_inj' (t₁ := [z.1]) (t₂ := [w]) (s₂ := A₁ ++ a :: k)
          (hA.trans (by simp)) rfl).2
        simp at this
        exact ⟨a :: k, by simp [this]⟩
    obtain ⟨q, hq⟩ : ∃ q, m₂.reverse ++ [b] = z.2 :: q := by
      rcases hr : m₂.reverse with _ | ⟨w, k⟩
      · rw [hr] at hB'; simp at hB'; exact ⟨[], by simp [hB'.1]⟩
      · rw [hr] at hB'; simp at hB'; exact ⟨k ++ [b], by simp [hB'.1]⟩
    rw [show a :: (m₁ ++ m₂.reverse ++ [b]) = (a :: m₁) ++ (m₂.reverse ++ [b]) by simp, hp, hq,
      List.append_assoc]
    exact mem_sidesFrom_append p z.1 z.2 q

end IsGluedLists

end LowDimensionalTopology.Tower.Bundle
