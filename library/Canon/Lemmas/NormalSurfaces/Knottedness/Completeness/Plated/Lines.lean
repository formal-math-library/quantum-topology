/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Refine
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapCircle
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.PlateShape

/-!
# The lines of a part with the shape of a plate

A line of marks between two faces of a part with the shape of a plate is one list of darts of the
first face, from the first segment to the last, each following the one before round the face. Seen
from the other face it is the same list backwards.

## Main definitions

* `PatternedComplex.lineFrom`: the line from a dart.

## Main results

* `Knottedness.exists_chainList`: the list of a relation that is one to one, from a start.
* `PatternedComplex.HasPlateShape.lineFrom_seg_reverse`: a line from its other face.
* `PatternedComplex.HasPlateShape.isRimStep_of_sector`: sectors are steps round a face.
-/

namespace NormalSurfaces.Knottedness

open Equiv

/-- The pairs of neighbours in a chain are related. -/
theorem rel_of_mem_zip_tail {α : Type*} {R : α → α → Prop} : ∀ {l : List α}, l.IsChain R →
    ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [], _, p, hp => by simp at hp
  | [_], _, p, hp => by simp at hp
  | a :: b :: l, h, p, hp => by
    rw [List.isChain_cons_cons] at h
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    exacts [h.1, rel_of_mem_zip_tail h.2 p (by simpa using hp)]

/-- Two chains from one start that cannot go on are one when successors are unique. -/
theorem eq_of_isChain {α : Type*} {R : α → α → Prop}
    (hr : ∀ x y y', R x y → R x y' → y = y') : ∀ {l l' : List α}, l.head? = l'.head? →
      l.IsChain R → l'.IsChain R → (∀ z ∈ l.getLast?, ∀ y, ¬ R z y) →
      (∀ z ∈ l'.getLast?, ∀ y, ¬ R z y) → l = l'
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | [a], [b], h, _, _, _, _ => by simpa using h
  | [a], b :: c :: l', h, _, h', hz, _ => by
    obtain rfl : a = b := by simpa using h
    exact absurd (List.isChain_cons_cons.1 h').1 (hz a (by simp) c)
  | a :: c :: l, [b], h, h', _, _, hz => by
    obtain rfl : a = b := by simpa using h
    exact absurd (List.isChain_cons_cons.1 h').1 (hz a (by simp) c)
  | a :: c :: l, b :: c' :: l', h, hl, hl', hz, hz' => by
    obtain rfl : a = b := by simpa using h
    rw [List.isChain_cons_cons] at hl hl'
    obtain rfl := hr _ _ _ hl.1 hl'.1
    rw [eq_of_isChain hr (by simp) hl.2 hl'.2 (by simpa using hz) (by simpa using hz')]

/-- **The list of a relation from a start.** When successors and predecessors are unique, what is
joined to a dart without predecessor is one chain from it to a dart without successor. -/
theorem exists_chainList {α : Type*} [Finite α] {R : α → α → Prop}
    (hr : ∀ x y y', R x y → R x y' → y = y') (hl : ∀ x x' y, R x y → R x' y → x = x') {a : α}
    (ha : ∀ x, ¬ R x a) :
    ∃ l : List α, l.Nodup ∧ l.head? = some a ∧ l.IsChain R ∧
      (∀ z ∈ l.getLast?, ∀ y, ¬ R z y) ∧ ∀ x, x ∈ l ↔ Relation.EqvGen R a x := by
  classical
  let f : α → α := fun x => if h : ∃ y, R x y then h.choose else x
  have hf : ∀ x, (∃ y, R x y) → R x (f x) := fun x h => by
    simpa [f, dif_pos h] using h.choose_spec
  have key : ∀ i d : ℕ, (∀ j, j < i + d + 1 → R (f^[j] a) (f^[j + 1] a)) →
      f^[i] a ≠ f^[i + d + 1] a := by
    intro i
    induction i with
    | zero => exact fun d h e => ha (f^[d] a) (by
        have := h d (by omega)
        rw [Nat.zero_add] at e
        rwa [← e] at this)
    | succ i ih =>
      intro d h e
      refine ih d (fun j hj => h j (by omega)) (hl _ _ _ (h i (by omega)) ?_)
      rw [e, show i + 1 + d + 1 = i + d + 1 + 1 by omega]
      exact h _ (by omega)
  have hstop : ∃ n, ∀ y, ¬ R (f^[n] a) y := by
    by_contra! hno
    have hall : ∀ j, R (f^[j] a) (f^[j + 1] a) := fun j => by
      rw [Function.iterate_succ_apply']
      exact hf _ (hno j)
    obtain ⟨i, j, hne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℕ => f^[m] a
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
      exact key i d (fun m _ => hall m) e
    · obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
      exact key j d (fun m _ => hall m) e.symm
  set n := Nat.find hstop
  have hn : ∀ y, ¬ R (f^[n] a) y := Nat.find_spec hstop
  have hstep : ∀ j, j < n → R (f^[j] a) (f^[j + 1] a) := fun j hj => by
    rw [Function.iterate_succ_apply']
    exact hf _ (by simpa using Nat.find_min hstop hj)
  have hinj : ∀ i j, i < j → j ≤ n → f^[i] a ≠ f^[j] a := fun i j hij hj => by
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    exact key i d fun m hm => hstep m (by omega)
  have hclosed : ∀ x y, R x y → ((∃ i ≤ n, f^[i] a = x) ↔ ∃ i ≤ n, f^[i] a = y) := by
    intro x y hxy
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hi.eq_or_lt with rfl | hlt
      · exact absurd hxy (hn y)
      · exact ⟨i + 1, hlt, hr _ _ _ (hstep i hlt) hxy⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact absurd hxy (ha x)
      | succ i => exact ⟨i, by omega, hl _ _ _ (hstep i (by omega)) hxy⟩
  have heqv : ∀ x y, Relation.EqvGen R x y →
      ((∃ i ≤ n, f^[i] a = x) ↔ ∃ i ≤ n, f^[i] a = y) := fun x y h => by
    induction h with
    | rel x y h => exact hclosed x y h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨(List.range (n + 1)).map (f^[·] a), ?_, by simp, ?_, ?_, fun x => ⟨?_, fun h => ?_⟩⟩
  · refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    simp only [List.mem_range] at hi hj
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (hinj i j h (by omega)), h, absurd e.symm (hinj j i h (by omega))]
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact hstep i (by omega)
  · intro z hz
    rw [List.getLast?_map, List.getLast?_range, if_neg (Nat.succ_ne_zero n),
      Nat.add_sub_cancel] at hz
    obtain rfl : f^[n] a = z := by simpa using hz
    exact hn
  · intro hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    clear heqv hclosed
    induction i with
    | zero => exact .refl _
    | succ i ih => exact .trans _ _ _ (ih (by omega)) (.rel _ _ (hstep i (by omega)))
  · obtain ⟨i, hi, e⟩ := (heqv a x h).1 ⟨0, Nat.zero_le _, rfl⟩
    exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), e⟩

namespace PatternedComplex

variable {X : PatternedComplex} {out : List (Fin X.size)} {lakes : Fin 3}
  {face : Fin X.size → Fin 4} {seg : Fin 4 → Fin 4 → Fin X.size}

/-- One dart follows a dart along a line. -/
theorem IsLineStep.left_unique {d d' y : Fin X.size} (h : X.IsLineStep out d y)
    (h' : X.IsLineStep out d' y) : d = d' := by
  obtain ⟨x, -, hxd, -, rfl, -⟩ := h
  obtain ⟨x', -, hxd', -, e, -⟩ := h'
  obtain rfl := X.boundaryMate.injective e
  exact hxd.unique hxd'

/-- One dart goes before a dart along a line. -/
theorem IsLineStep.right_unique {d y y' : Fin X.size} (h : X.IsLineStep out d y)
    (h' : X.IsLineStep out d y') : y = y' := by
  obtain ⟨x, hdx, -, -, rfl, -⟩ := h
  obtain ⟨x', hdx', -, -, rfl, -⟩ := h'
  rw [hdx.unique hdx']

/-- A line seen from the other face. -/
theorem IsLineStep.boundaryMate {d y : Fin X.size} (h : X.IsLineStep out d y) :
    X.IsLineStep out (X.boundaryMate y) (X.boundaryMate d) := by
  obtain ⟨x, hdx, hxd, hne, rfl, hd, hdm, hx, hxm⟩ := h
  rw [boundaryMate_boundaryMate]
  exact ⟨d, hxd, hdx, hne.symm, rfl, hx, hxm, hd, hdm⟩

variable (X out)

open scoped Classical in
/-- The line from a dart on in its face; the dart alone when a line comes before it. -/
noncomputable def lineFrom (e : Fin X.size) : List (Fin X.size) :=
  if h : ∀ y, ¬ X.IsLineStep out e y then
    (exists_chainList (R := fun x y => X.IsLineStep out y x)
      (fun _ _ _ h h' => h.left_unique h') (fun _ _ _ h h' => h.right_unique h') h).choose
  else [e]

variable {X out}

/-- The line from a dart without one before it. -/
theorem lineFrom_spec {e : Fin X.size} (h : ∀ y, ¬ X.IsLineStep out e y) :
    (X.lineFrom out e).Nodup ∧ (X.lineFrom out e).head? = some e ∧
      (X.lineFrom out e).IsChain (fun x y => X.IsLineStep out y x) ∧
      (∀ z ∈ (X.lineFrom out e).getLast?, ∀ y, ¬ X.IsLineStep out y z) ∧
      ∀ x, x ∈ X.lineFrom out e ↔
        Relation.EqvGen (fun x y => X.IsLineStep out y x) e x := by
  rw [lineFrom, dif_pos h]
  exact (exists_chainList (R := fun x y => X.IsLineStep out y x)
    (fun _ _ _ h h' => h.left_unique h') (fun _ _ _ h h' => h.right_unique h') h).choose_spec

/-- Where the rim or the chain is across, the line is one dart. -/
theorem lineFrom_eq_singleton {e : Fin X.size}
    (he : ¬ X.IsOffChain out e ∨ ¬ X.IsOffChain out (X.boundaryMate e)) :
    X.lineFrom out e = [e] ∧ ∀ y, ¬ X.IsLineStep out e y := by
  have h₁ : ∀ y, ¬ X.IsLineStep out e y := fun y hy => by
    obtain ⟨x, -, -, -, -, hd, hdm, -, -⟩ := hy
    exact he.elim (fun he => he hd) fun he => he hdm
  refine ⟨?_, h₁⟩
  obtain ⟨-, hhead, hchain, hlast, -⟩ := lineFrom_spec h₁
  refine eq_of_isChain (fun _ _ _ h h' => h.left_unique h') (by rw [hhead]; rfl) hchain
    (List.isChain_singleton e) hlast fun z hz y hy => ?_
  obtain rfl : e = z := by simpa using hz
  obtain ⟨x, -, -, -, rfl, -, -, hx, hxm⟩ := hy
  rw [boundaryMate_boundaryMate] at he
  exact he.elim (fun he => he hxm) fun he => he hx

namespace HasPlateShape

variable (h : X.HasPlateShape out lakes face seg)
include h

/-- Round a vertex one stays in a face from one mark to the next. -/
theorem sector_offChain {x y : Fin X.size} (hx : X.IsOffChain out (X.boundaryMate x))
    (hxy : X.Sector x y) : X.IsOffChain out y ∧ face y = face (X.boundaryMate x) := by
  obtain ⟨-, -, n, hn, rfl, hfree⟩ := hxy
  have hnext : ∀ {w}, X.IsOffChain out w →
      X.IsOffChain out (X.next w) ∧ face (X.next w) = face w := fun hw =>
    ⟨⟨by rw [next_apply, X.kind_next, hw.1],
      fun e => hw.2 (h.chain.next_mem_quadDarts_iff.1 e)⟩, h.face_next _ hw⟩
  suffices key : ∀ m, (∀ i, 0 < i → i ≤ m → X.mark ((X.turn ^ i) x) = false) →
      X.IsOffChain out ((X.turn ^ (m + 1)) x) ∧
        face ((X.turn ^ (m + 1)) x) = face (X.boundaryMate x) by
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ n => exact key n fun i hi hi' => hfree i hi (by omega)
  intro m
  induction m with
  | zero =>
    intro _
    rw [zero_add, pow_one, turn_apply]
    exact hnext hx
  | succ m ih =>
    intro hm
    obtain ⟨ho, hf⟩ := ih fun i hi hi' => hm i hi (by omega)
    obtain ⟨ho', hf'⟩ := h.face_mate _ ho (hm _ (by omega) le_rfl)
    rw [pow_succ' X.turn (m + 1), Perm.mul_apply, turn_apply]
    obtain ⟨ho'', hf''⟩ := hnext ho'
    exact ⟨ho'', hf''.trans (hf'.trans hf)⟩

/-- **A sector is a step round its face** when the rim off the chain is the marks. -/
theorem isRimStep_of_sector {rim : Fin X.size → Prop}
    (hrim : ∀ x, X.IsOffChain out x → (rim x ↔ X.mark x = true)) {e e' : Fin X.size}
    (he : X.IsOffChain out e) (hs : X.Sector (X.boundaryMate e) e') :
    X.IsRimStep rim e e' := by
  obtain ⟨hoff, -⟩ := h.sector_offChain (by rwa [boundaryMate_boundaryMate]) hs
  obtain ⟨-, hm', n, hn, rfl, hfree⟩ := hs
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hiter : ∀ j, (⇑X.turn)^[j] (X.next e) = (X.turn ^ (j + 1)) (X.boundaryMate e) := fun j => by
    rw [← Perm.coe_pow, pow_succ, Perm.mul_apply, turn_apply, boundaryMate_boundaryMate]
  have hin : ∀ j, j < n + 1 → X.IsOffChain out ((⇑X.turn)^[j] (X.next e)) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨by rw [Function.iterate_zero, id, next_apply, X.kind_next, he.1],
        fun e' => he.2 (h.chain.next_mem_quadDarts_iff.1 e')⟩
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have hu := hfree (j + 1) (by omega) (by omega)
      rw [← hiter] at hu
      obtain ⟨hmo, -⟩ := h.face_mate _ this hu
      rw [Function.iterate_succ_apply', turn_apply]
      exact ⟨by rw [next_apply, X.kind_next, hmo.1],
        fun e' => hmo.2 (h.chain.next_mem_quadDarts_iff.1 e')⟩
  refine ⟨n, hiter n, (hrim _ hoff).2 hm', fun m hm hr => ?_⟩
  have := (hrim _ (hin m (by omega))).1 hr
  rw [hiter, hfree (m + 1) (by omega) (by omega)] at this
  exact Bool.false_ne_true this

/-- Along a line the marks and the two faces stay. -/
theorem lineStep_spec {d y : Fin X.size} (hs : X.IsLineStep out d y) :
    X.IsOffChain out d ∧ X.IsOffChain out (X.boundaryMate d) ∧ X.mark d = true ∧
      X.IsOffChain out y ∧ X.IsOffChain out (X.boundaryMate y) ∧ X.mark y = true ∧
      face y = face d ∧ face (X.boundaryMate y) = face (X.boundaryMate d) ∧
      X.Sector (X.boundaryMate y) d := by
  obtain ⟨x, hdx, hxd, -, rfl, hd, hdm, hx, hxm⟩ := hs
  rw [boundaryMate_boundaryMate]
  exact ⟨hd, hdm, hxd.2.1, hxm, hx, (mark_boundaryMate x).trans hxd.1,
    (h.sector_offChain hxm hxd).2.symm, (h.sector_offChain hdm hdx).2, hxd⟩

/-- A first segment has no line before it. -/
theorem not_lineStep_seg {A B : Fin 4} (hAB : IsPlateLine lakes A B) (y : Fin X.size) :
    ¬ X.IsLineStep out (seg A B) y := by
  obtain ⟨a, ha⟩ : ∃ a, a ∈ out.head? := ⟨_, List.head?_eq_some_head h.chain.ne_nil⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? :=
    ⟨_, List.getLast?_eq_some_getLast h.chain.ne_nil⟩
  have hao := List.mem_of_mem_head? ha
  have hzo := List.mem_of_mem_getLast? hz
  have hl : lakes = 1 ∨ lakes = 2 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hAB
    revert h₁ h₂ h₃ h₄
    fin_cases lakes <;> fin_cases A <;> fin_cases B <;> simp
  have hl0 : lakes ≠ 0 := by rcases hl with rfl | rfl <;> decide
  -- what follows and what precedes it round its tail
  suffices ∃ u, X.Sector u (seg A B) ∧ (¬ X.IsOffChain out u ∨
      ∃ w, X.Sector (seg A B) w ∧ u ≠ w) by
    obtain ⟨u, hu, hor⟩ := this
    rintro ⟨x, hdx, hxd, -, -, -, -, hx, -⟩
    obtain rfl := hxd.left_unique hu
    rcases hor with hor | ⟨w, hw, hne⟩
    · exact hor hx
    · exact hne (hdx.unique hw)
  have hq : ∀ {x}, x ∈ X.quadDarts out → ¬ X.IsOffChain out x := fun hx e => e.2 hx
  obtain ⟨f₁, -, f₃, -⟩ := h.first hl0 a ha
  obtain ⟨l₁, -, l₃, -⟩ := h.last hl0 z hz
  have q₁ := hq (mem_quadDarts.2 ⟨a, hao, .inr (.inl rfl)⟩)
  have q₂ := hq (mem_quadDarts.2 ⟨a, hao, .inr (.inr (.inl rfl))⟩)
  have q₃ := hq (mem_quadDarts.2 ⟨z, hzo, .inl rfl⟩)
  have q₄ := hq (mem_quadDarts.2 ⟨z, hzo, .inr (.inr (.inr rfl))⟩)
  rcases hl with rfl | rfl
  · simp only [firstSide] at f₁ f₃
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hAB
    fin_cases A <;> fin_cases B <;> simp at h₁ h₂ h₃ h₄ ⊢
    exacts [⟨_, l₁, .inl q₃⟩, ⟨_, f₃, .inl q₂⟩, ⟨_, f₁, .inl q₁⟩, ⟨_, l₃, .inl q₄⟩]
  · obtain ⟨⟨b₁, b₂, b₃⟩, b₄, b₅, b₆⟩ := h.between rfl
    have hfc : ∀ {A B A' B' : Fin 4}, IsPlateLine 2 A B → IsPlateLine 2 A' B' → A ≠ A' →
        seg A B ≠ seg A' B' := fun hAB hAB' hne e => hne (by
      rw [← (h.seg_spec _ _ hAB).2.1.2, e, (h.seg_spec _ _ hAB').2.1.2])
    simp only [firstSide] at f₁ f₃
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hAB
    fin_cases A <;> fin_cases B <;> simp at h₁ h₂ h₃ h₄ ⊢
    exacts [⟨_, l₁, .inl q₃⟩,
      ⟨_, b₂, .inr ⟨_, b₃, hfc (by simp [IsPlateLine]) (by simp [IsPlateLine]) (by decide)⟩⟩,
      ⟨_, b₅, .inr ⟨_, b₆, hfc (by simp [IsPlateLine]) (by simp [IsPlateLine]) (by decide)⟩⟩,
      ⟨_, f₃, .inl q₂⟩,
      ⟨_, b₁, .inr ⟨_, b₂, hfc (by simp [IsPlateLine]) (by simp [IsPlateLine]) (by decide)⟩⟩,
      ⟨_, l₃, .inl q₄⟩,
      ⟨_, b₆, .inr ⟨_, b₄, hfc (by simp [IsPlateLine]) (by simp [IsPlateLine]) (by decide)⟩⟩,
      ⟨_, f₁, .inl q₁⟩,
      ⟨_, b₄, .inr ⟨_, b₅, hfc (by simp [IsPlateLine]) (by simp [IsPlateLine]) (by decide)⟩⟩,
      ⟨_, b₃, .inr ⟨_, b₁, hfc (by simp [IsPlateLine]) (by simp [IsPlateLine]) (by decide)⟩⟩]

omit h in
/-- A line between two faces read from the second. -/
theorem isPlateLine_symm {A B : Fin 4} (hAB : IsPlateLine lakes A B) : IsPlateLine lakes B A :=
  ⟨hAB.1.symm, fun e => hAB.2.1 ⟨e.2, e.1⟩, hAB.2.2.2, hAB.2.2.1⟩

/-- The darts of a line are the marks between its faces. -/
theorem mem_lineFrom_seg {A B : Fin 4} (hAB : IsPlateLine lakes A B) {d : Fin X.size} :
    d ∈ X.lineFrom out (seg A B) ↔ X.mark d = true ∧ X.IsOffChain out d ∧
      X.IsOffChain out (X.boundaryMate d) ∧ face d = A ∧ face (X.boundaryMate d) = B := by
  obtain ⟨-, -, -, -, hmem⟩ := lineFrom_spec (h.not_lineStep_seg hAB)
  obtain ⟨hm, ⟨ho, hA⟩, hom, hB⟩ := h.seg_spec A B hAB
  let P : Fin X.size → Prop := fun d => X.mark d = true ∧ X.IsOffChain out d ∧
    X.IsOffChain out (X.boundaryMate d) ∧ face d = A ∧ face (X.boundaryMate d) = B
  rw [hmem]
  refine ⟨fun hd => ?_, fun ⟨hdm, hdo, hdmo, hdA, hdB⟩ => ?_⟩
  · have key : ∀ u v, Relation.EqvGen (fun x y => X.IsLineStep out y x) u v → (P u ↔ P v) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := h.lineStep_spec huv
        simp only [P, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, true_and]
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key _ _ hd).1 ⟨hm, ho, hom, hA, hB⟩
  · obtain ⟨-, hline⟩ := h.mark_line d hdo hdmo hdm
    rw [hdA, hdB] at hline
    have key : ∀ u v, Relation.EqvGen (X.IsLineStep out) u v →
        Relation.EqvGen (fun x y => X.IsLineStep out y x) u v := by
      intro u v huv
      induction huv with
      | rel u v huv => exact .symm _ _ (.rel _ _ huv)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    exact .symm _ _ (key _ _ hline)

/-- A line ends at the first segment of the other face. -/
theorem getLast?_lineFrom_seg {A B : Fin 4} (hAB : IsPlateLine lakes A B) :
    (X.lineFrom out (seg A B)).getLast? = some (X.boundaryMate (seg B A)) := by
  have hBA : IsPlateLine lakes B A := isPlateLine_symm hAB
  obtain ⟨-, -, hchain, hlast, -⟩ := lineFrom_spec (h.not_lineStep_seg hAB)
  have hno : ∀ y, ¬ X.IsLineStep out y (X.boundaryMate (seg B A)) := fun y hy => by
    have := hy.boundaryMate
    rw [boundaryMate_boundaryMate] at this
    exact h.not_lineStep_seg hBA _ this
  obtain ⟨hm, ⟨ho, hA⟩, hom, hB⟩ := h.seg_spec B A hBA
  have hmem : X.boundaryMate (seg B A) ∈ X.lineFrom out (seg A B) :=
    (h.mem_lineFrom_seg hAB).2 ⟨(mark_boundaryMate _).trans hm, hom,
      by rwa [boundaryMate_boundaryMate], hB, by rwa [boundaryMate_boundaryMate]⟩
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hmem
  rw [List.getLast?_eq_getElem?]
  by_cases hlt : i + 1 < (X.lineFrom out (seg A B)).length
  · exact absurd (List.isChain_iff_getElem.1 hchain i hlt) (e ▸ hno _)
  · rw [show (X.lineFrom out (seg A B)).length - 1 = i by omega, List.getElem?_eq_getElem hi, e]

/-- **A line from its other face is the line backwards.** -/
theorem lineFrom_seg_reverse {A B : Fin 4} (hAB : IsPlateLine lakes A B) :
    X.lineFrom out (seg B A) = ((X.lineFrom out (seg A B)).reverse).map X.boundaryMate := by
  have hBA : IsPlateLine lakes B A := isPlateLine_symm hAB
  obtain ⟨-, hhead, hchain, -, -⟩ := lineFrom_spec (h.not_lineStep_seg hAB)
  obtain ⟨-, hhead', hchain', hlast', -⟩ := lineFrom_spec (h.not_lineStep_seg hBA)
  refine eq_of_isChain (fun _ _ _ h h' => h.left_unique h') ?_ hchain' ?_ hlast' fun z hz => ?_
  · simp [hhead', h.getLast?_lineFrom_seg hAB, boundaryMate_boundaryMate]
  · rw [List.isChain_map, List.isChain_reverse]
    exact hchain.imp fun _ _ hxy => hxy.boundaryMate
  · simp only [List.getLast?_map, List.getLast?_reverse, hhead, Option.map_some,
      Option.mem_def, Option.some.injEq] at hz
    subst hz
    intro y hy
    have := hy.boundaryMate
    rw [boundaryMate_boundaryMate] at this
    exact h.not_lineStep_seg hAB _ this

end HasPlateShape

end PatternedComplex

end NormalSurfaces.Knottedness
