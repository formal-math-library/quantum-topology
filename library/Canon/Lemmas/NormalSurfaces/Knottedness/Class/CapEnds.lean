/-
A cap with a closed chain separates its two ends.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cap
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CornerValue

/-!
# The ends of caps and heights

A closed outer chain of a cap runs between two faces, the ends, which share no marked edge. When
edges are open, a height without jumps is therefore false on the near end and true on the far one,
and constant round each lake and cap off the chain.

## Main definitions

* `PatternedComplex.IsEndHeight`.

## Main results

* `PatternedComplex.IsCap.exists_isEndHeight`.
* `PatternedComplex.IsOuterChain.eq_of_invariant`: what is kept along edges is one for the chain.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

/-- A member of a list is last or has one after it. -/
theorem exists_follower_or_getLast {α : Type*} : ∀ {l : List α} {x : α}, x ∈ l →
    (∃ y, (x, y) ∈ l.zip l.tail) ∨ x ∈ l.getLast?
  | [], _, h => by simp at h
  | [_], _, h => by simp_all
  | a :: b :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ⟨b, List.mem_cons_self⟩
    · rcases exists_follower_or_getLast h with ⟨y, hy⟩ | hy
      · exact .inl ⟨y, List.mem_cons_of_mem _ hy⟩
      · exact .inr (by simpa using hy)

/-- A member of a list is first or has one before it. -/
theorem exists_predecessor_or_head {α : Type*} : ∀ {l : List α} {x : α}, x ∈ l →
    (∃ y, (y, x) ∈ l.zip l.tail) ∨ x ∈ l.head?
  | [], _, h => by simp at h
  | [_], _, h => by simp_all
  | a :: b :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr rfl
    · rcases exists_predecessor_or_head h with ⟨y, hy⟩ | hy
      · exact .inl ⟨y, List.mem_cons_of_mem _ hy⟩
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact .inl ⟨a, by rw [← hy]; exact List.mem_cons_self⟩

/-- A value equal on neighbours in a list is one value on it. -/
theorem eq_of_mem_of_zip {α β : Type*} {f : α → β} : ∀ {l : List α},
    (∀ p ∈ l.zip l.tail, f p.1 = f p.2) → ∀ {x y}, x ∈ l → y ∈ l → f x = f y := by
  suffices ∀ {l : List α}, (∀ p ∈ l.zip l.tail, f p.1 = f p.2) →
      ∀ a ∈ l.head?, ∀ x ∈ l, f x = f a by
    intro l h x y hx hy
    obtain ⟨a, ha⟩ : ∃ a, a ∈ l.head? := by cases l <;> simp_all
    exact (this h a ha x hx).trans (this h a ha y hy).symm
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h b hb x hx
    obtain rfl : a = b := by simpa using hb
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · obtain ⟨c, hc⟩ : ∃ c, c ∈ l.head? := by cases l <;> simp_all
      obtain ⟨l', rfl⟩ : ∃ l', l = c :: l' := by cases l <;> simp_all
      exact (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) c rfl x hx).trans
        (h (a, c) List.mem_cons_self).symm

variable (C : PatternedComplex)

/-- The darts of the regions of a chain. -/
def quadDarts (out : List (Fin C.size)) : List (Fin C.size) :=
  out.flatMap fun o => [o, C.next o, C.next (C.next o), C.next (C.next (C.next o))]

/-- A height without jumps that is `false` at the near end of a chain and `true` at the far one and
is constant round all other regions without gluing. -/
structure IsEndHeight (out : List (Fin C.size)) (g : Fin C.size → Bool) : Prop where
  /-- One height at a corner. -/
  apply_rot : ∀ d, g (C.rot d) = g d
  /-- No jump. -/
  apply_next_glue : ∀ d, C.kind d = .glued → g (C.next (C.glue d)) = g d
  /-- Constant round the other regions without gluing. -/
  apply_next : ∀ d, C.kind d ≠ .glued → d ∉ C.quadDarts out → g (C.next d) = g d
  /-- The near end. -/
  near : ∀ o ∈ out, g o = false ∧ g (C.next o) = false
  /-- The far end. -/
  far : ∀ o ∈ out, g (C.next (C.next o)) = true ∧ g (C.next (C.next (C.next o))) = true

variable {C} {out : List (Fin C.size)}

/-- Membership of the regions of a chain. -/
theorem mem_quadDarts {x : Fin C.size} : x ∈ C.quadDarts out ↔ ∃ o ∈ out,
    x = o ∨ x = C.next o ∨ x = C.next (C.next o) ∨ x = C.next (C.next (C.next o)) := by
  simp [quadDarts]

/-- A value kept along rims and across the edges in the boundary is one for the whole chain. -/
theorem IsOuterChain.eq_of_invariant {closed : Bool} (h : C.IsOuterChain out closed) {β : Type*}
    {f : Fin C.size → β} (hnext : ∀ d, f (C.next d) = f d)
    (hmate : ∀ d, f (C.boundaryMate d) = f d) {o p : Fin C.size} (ho : o ∈ out) (hp : p ∈ out) :
    f o = f p := by
  refine eq_of_mem_of_zip (fun q hq => ?_) ho hp
  have := congrArg f (h.follows q hq).2
  rw [hmate, hnext, hnext, hnext, hnext] at this
  exact this

/-- In a closed chain each region follows one. -/
theorem IsOuterChain.exists_pred {closed : Bool} (h : C.IsOuterChain out closed)
    (hc : closed = true) {o : Fin C.size} (ho : o ∈ out) :
    ∃ p ∈ out, C.boundaryMate (C.next o) = C.next (C.next (C.next p)) := by
  rcases exists_predecessor_or_head ho with ⟨p, hp⟩ | ho'
  · exact ⟨p, (List.of_mem_zip hp).1, by rw [← (h.follows _ hp).2, boundaryMate_boundaryMate]⟩
  · obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? :=
      ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_mem ho)⟩
    have := h.ends o ho' z hz
    rw [if_pos hc] at this
    exact ⟨z, List.mem_of_mem_getLast? hz, by rw [← this.2, boundaryMate_boundaryMate]⟩

/-- In a closed chain each region is followed by one. -/
theorem IsOuterChain.exists_succ {closed : Bool} (h : C.IsOuterChain out closed)
    (hc : closed = true) {o : Fin C.size} (ho : o ∈ out) :
    ∃ q ∈ out, C.boundaryMate (C.next (C.next (C.next o))) = C.next q := by
  rcases exists_follower_or_getLast ho with ⟨q, hq⟩ | ho'
  · exact ⟨q, List.mem_of_mem_tail (List.of_mem_zip hq).2, (h.follows _ hq).2⟩
  · obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ho)
    have := h.ends a (by simp [hl]) o ho'
    rw [if_pos hc] at this
    exact ⟨a, by simp [hl], this.2⟩

/-- Faces have lakes with lakes. -/
theorem kind_lake_iff_of_faceSetoid {x y : Fin C.size} (h : C.faceSetoid x y) :
    (C.kind x = .lake ↔ C.kind y = .lake) := by
  induction h with
  | rel a b hab => exact iff_of_true hab.1 hab.2.1
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Along a rim one stays in a face. -/
theorem faceSetoid_next {x : Fin C.size} (hx : C.kind x = .lake) : C.faceSetoid x (C.next x) :=
  Relation.EqvGen.rel _ _ ⟨hx, by rwa [next_apply, C.kind_next], Or.inl rfl⟩

/-- Across an edge without mark one stays in a face. -/
theorem faceSetoid_boundaryMate {x : Fin C.size} (hx : C.kind x = .lake)
    (hm : C.kind (C.boundaryMate x) = .lake) (hu : C.mark x = false) :
    C.faceSetoid x (C.boundaryMate x) :=
  Relation.EqvGen.rel _ _ ⟨hx, hm, Or.inr ⟨hu, rfl⟩⟩

/-- The sides of a closed chain carry no mark. -/
theorem IsCap.mark_sides (h : C.IsCap out 0) {o : Fin C.size} (ho : o ∈ out) :
    C.mark (C.next o) = false ∧ C.mark (C.next (C.next (C.next o))) = false := by
  have hfirst : ∀ o ∈ out, C.mark (C.next o) = false := fun o ho => by
    obtain ⟨a, ha⟩ : ∃ a, a ∈ out.head? := ⟨_, List.head?_eq_some_head h.chain.ne_nil⟩
    have hcl := h.chain.ends a ha _ (List.getLast?_eq_some_getLast h.chain.ne_nil)
    simp only [decide_true, if_true] at hcl
    rcases exists_predecessor_or_head ho with ⟨p, hp⟩ | ho'
    · exact (h.chain.follows _ hp).1
    · obtain rfl : o = a := Option.mem_unique ho' ha
      exact hcl.1
  obtain ⟨q, hq, e⟩ := h.chain.exists_succ (decide_eq_true rfl) ho
  exact ⟨hfirst o ho, by rw [← mark_boundaryMate, e, hfirst q hq]⟩

/-- A closed chain lies in one face. -/
theorem IsCap.faceSetoid_of_mem_quadDarts (h : C.IsCap out 0) {a x : Fin C.size}
    (ha : a ∈ out.head?) (hx : x ∈ C.quadDarts out) : C.faceSetoid a x := by
  classical
  obtain ⟨b, l, hout⟩ := List.exists_cons_of_ne_nil h.chain.ne_nil
  obtain rfl : b = a := by simpa [hout] using ha
  have hk : ∀ o ∈ out, ∀ x, x = o ∨ x = C.next o ∨ x = C.next (C.next o) ∨
      x = C.next (C.next (C.next o)) → C.kind x = .lake := fun o ho x hx => by
    rcases hx with e | e | e | e <;> simp [e, C.kind_next, h.chain.kind o ho]
  have hkmate : ∀ x, C.kind x = .lake → C.kind (C.boundaryMate x) = .lake := h.mate_lake
  have hm3 : ∀ o ∈ out, C.mark (C.next (C.next (C.next o))) = false := fun o ho =>
    (h.mark_sides ho).2
  have key : ∀ o ∈ out, ∀ x, x = o ∨ x = C.next o ∨ x = C.next (C.next o) ∨
      x = C.next (C.next (C.next o)) → C.faceSetoid o x := fun o ho x hx => by
    have s₁ := faceSetoid_next (hk o ho o (.inl rfl))
    have s₂ := faceSetoid_next (hk o ho _ (.inr (.inl rfl)))
    have s₃ := faceSetoid_next (hk o ho _ (.inr (.inr (.inl rfl))))
    rcases hx with rfl | rfl | rfl | rfl
    exacts [Setoid.refl' _ _, s₁, Setoid.trans' _ s₁ s₂,
      Setoid.trans' _ s₁ (Setoid.trans' _ s₂ s₃)]
  obtain ⟨o, ho, hx⟩ := mem_quadDarts.1 hx
  have hao : (Quotient.mk C.faceSetoid b) = Quotient.mk C.faceSetoid o := by
    refine eq_of_mem_of_zip (f := Quotient.mk C.faceSetoid) (fun p hp => Quotient.sound ?_)
      (by simp [hout]) ho
    obtain ⟨h1, h2⟩ := List.of_mem_zip hp
    have h2' := List.mem_of_mem_tail h2
    refine Setoid.trans' _ (key _ h1 _ (.inr (.inr (.inr rfl)))) ?_
    refine Setoid.trans' _ (faceSetoid_boundaryMate (hk _ h1 _ (.inr (.inr (.inr rfl))))
      (hkmate _ (hk _ h1 _ (.inr (.inr (.inr rfl))))) (hm3 _ h1)) ?_
    rw [(h.chain.follows _ hp).2]
    exact Setoid.symm' _ (key _ h2' _ (.inr (.inl rfl)))
  exact Setoid.trans' _ (Quotient.exact hao) (key o ho x hx)

/-- A closed chain is a union of faces. -/
theorem IsCap.mem_quadDarts_iff_of_faceSetoid (h : C.IsCap out 0) {x y : Fin C.size}
    (hxy : C.faceSetoid x y) : x ∈ C.quadDarts out ↔ y ∈ C.quadDarts out := by
  have hback := fun o (ho : o ∈ out) => h.chain.exists_pred (decide_eq_true rfl) ho
  have hfwd := fun o (ho : o ∈ out) => h.chain.exists_succ (decide_eq_true rfl) ho
  have hn : ∀ x, x ∈ C.quadDarts out → C.next x ∈ C.quadDarts out := fun x hx => by
    obtain ⟨o, ho, hx⟩ := mem_quadDarts.1 hx
    refine mem_quadDarts.2 ⟨o, ho, ?_⟩
    rcases hx with rfl | rfl | rfl | rfl
    exacts [.inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl)),
      .inl (h.chain.rim o ho)]
  have hn' : ∀ x, C.next x ∈ C.quadDarts out → x ∈ C.quadDarts out := fun x hx => by
    obtain ⟨o, ho, hx⟩ := mem_quadDarts.1 hx
    refine mem_quadDarts.2 ⟨o, ho, ?_⟩
    rcases hx with hx | hx | hx | hx
    · exact .inr (.inr (.inr (C.next.injective (hx.trans (h.chain.rim o ho).symm))))
    · exact .inl (C.next.injective hx)
    · exact .inr (.inl (C.next.injective hx))
    · exact .inr (.inr (.inl (C.next.injective hx)))
  have hm : ∀ x ∈ C.quadDarts out, C.mark x = false →
      C.boundaryMate x ∈ C.quadDarts out := fun x hx hu => by
    obtain ⟨o, ho, hx⟩ := mem_quadDarts.1 hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact absurd hu (by rw [(h.chain.mark_ends _ ho).1]; decide)
    · obtain ⟨p, hp, e⟩ := hback o ho
      exact mem_quadDarts.2 ⟨p, hp, .inr (.inr (.inr e))⟩
    · exact absurd hu (by rw [(h.chain.mark_ends _ ho).2]; decide)
    · obtain ⟨q, hq, e⟩ := hfwd o ho
      exact mem_quadDarts.2 ⟨q, hq, .inr (.inl e)⟩
  induction hxy with
  | rel x y hxy =>
    rcases hxy.2.2 with rfl | ⟨hu, rfl⟩
    · exact ⟨hn x, hn' x⟩
    · refine ⟨fun hx => hm x hx hu, fun hx => ?_⟩
      have := hm _ hx (by rw [mark_boundaryMate, hu])
      rwa [boundaryMate_boundaryMate] at this
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **The two end faces of a cap** are apart, off the sides, and with them all of the lakes. -/
theorem IsCap.end_faces (h : C.IsCap out 0) {a : Fin C.size} (ha : a ∈ out.head?) :
    (∀ x, C.faceSetoid (C.boundaryMate a) x →
      ¬ C.faceSetoid (C.boundaryMate (C.next (C.next a))) x) ∧
    (∀ x, C.faceSetoid (C.boundaryMate a) x → x ∉ C.quadDarts out) ∧
    (∀ x, C.faceSetoid (C.boundaryMate (C.next (C.next a))) x → x ∉ C.quadDarts out) ∧
    ∀ x, C.kind x = .lake → x ∈ C.quadDarts out ∨ C.faceSetoid (C.boundaryMate a) x ∨
      C.faceSetoid (C.boundaryMate (C.next (C.next a))) x := by
  obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? :=
    ⟨_, List.getLast?_eq_some_getLast h.chain.ne_nil⟩
  obtain ⟨hpw, hall, -⟩ := h.faces a ha z hz
  simp [capFaces, -next_apply] at hpw hall
  have haQ : a ∈ C.quadDarts out :=
    mem_quadDarts.2 ⟨a, List.mem_of_mem_head? ha, .inl rfl⟩
  have hchain : ∀ x ∈ C.quadDarts out, C.faceSetoid a x := fun x hx =>
    h.faceSetoid_of_mem_quadDarts ha hx
  exact ⟨fun x hx hx' => hpw.2 (Setoid.trans' _ hx (Setoid.symm' _ hx')),
    fun x hx hq => hpw.1.1 (Setoid.trans' _ (hchain x hq) (Setoid.symm' _ hx)),
    fun x hx hq => hpw.1.2 (Setoid.trans' _ (hchain x hq) (Setoid.symm' _ hx)),
    fun x hx => (hall x hx).imp (fun e => (h.mem_quadDarts_iff_of_faceSetoid e).1 haQ) id⟩

/-- Off the sides a face and the face across agree on lying in the far end. -/
theorem IsCap.farEnd_boundaryMate_iff (h : C.IsCap out 0) {a : Fin C.size} (ha : a ∈ out.head?)
    {x : Fin C.size} (hxl : C.kind x = .lake) (hxq : x ∉ C.quadDarts out)
    (hmq : C.boundaryMate x ∉ C.quadDarts out) :
    C.faceSetoid (C.boundaryMate (C.next (C.next a))) (C.boundaryMate x) ↔
      C.faceSetoid (C.boundaryMate (C.next (C.next a))) x := by
  obtain ⟨-, -, -, hcases⟩ := h.end_faces ha
  have hml := h.mate_lake x hxl
  cases hu : C.mark x with
  | false =>
    have s := faceSetoid_boundaryMate hxl hml hu
    exact ⟨fun e => Setoid.trans' _ e (Setoid.symm' _ s), fun e => Setoid.trans' _ e s⟩
  | true =>
    constructor
    · intro e
      exact ((hcases x hxl).resolve_left hxq).resolve_left fun hn => h.apart a ha x hu hn e
    · intro e
      refine ((hcases _ hml).resolve_left hmq).resolve_left fun hn =>
        h.apart a ha (C.boundaryMate x) (by rw [mark_boundaryMate, hu]) hn ?_
      rwa [boundaryMate_boundaryMate]

/-- The near corners of the sides are neither in the far end nor far corners. -/
theorem IsCap.near_ne_far (h : C.IsCap out 0) {a : Fin C.size} (ha : a ∈ out.head?) {o : Fin C.size}
    (ho : o ∈ out) {y : Fin C.size} (hy : y = o ∨ y = C.next o) :
    ¬ (C.faceSetoid (C.boundaryMate (C.next (C.next a))) y ∨
      ∃ p ∈ out, y = C.next (C.next p) ∨ y = C.next (C.next (C.next p))) := by
  obtain ⟨hNF, -, hFQ, -⟩ := h.end_faces ha
  have key : ∀ p ∈ out, o ≠ C.next (C.next p) := fun p hp e =>
    hNF _ (h.ends a ha o ho).1 (e ▸ (h.ends a ha p hp).2)
  rintro (hF | ⟨p, hp, e⟩)
  · exact hFQ _ hF (mem_quadDarts.2 ⟨o, ho, hy.elim .inl fun e => .inr (.inl e)⟩)
  rcases hy with rfl | rfl <;> rcases e with e | e
  · exact key p hp e
  · have := (h.mark_sides hp).2
    rw [← e, (h.chain.mark_ends y ho).1] at this
    exact Bool.noConfusion this
  · have := (h.mark_sides ho).1
    rw [e, (h.chain.mark_ends p hp).2] at this
    exact Bool.noConfusion this
  · exact key p hp (C.next.injective e)

/-- **A closed chain of a cap has a height of its ends.** -/
theorem IsCap.exists_isEndHeight (h : C.IsCap out 0) (hcap : C.IsVertexCapped)
    (hopen : C.HasOpenSideEdges) : ∃ g, C.IsEndHeight out g := by
  classical
  obtain ⟨a, l, hout⟩ := List.exists_cons_of_ne_nil h.chain.ne_nil
  have ha : a ∈ out.head? := by simp [hout]
  have hk : ∀ o ∈ out, ∀ x, x = o ∨ x = C.next o ∨ x = C.next (C.next o) ∨
      x = C.next (C.next (C.next o)) → C.kind x = .lake := fun o ho x hx => by
    rcases hx with e | e | e | e <;> simp [e, C.kind_next, h.chain.kind o ho]
  have hklake : ∀ x ∈ C.quadDarts out, C.kind x = .lake := fun x hx => by
    obtain ⟨o, ho, hx⟩ := mem_quadDarts.1 hx
    exact hk o ho x hx
  have hkmate : ∀ x, C.kind x = .lake → C.kind (C.boundaryMate x) = .lake := h.mate_lake
  have hcaps : ∀ x, C.kind x ≠ .glued → C.kind x ≠ .lake →
      C.kind (C.next (C.boundaryMate x)) ≠ .lake := fun x _ hx e => hx (by
    rw [next_apply, C.kind_next] at e
    simpa [boundaryMate_boundaryMate] using hkmate _ e)
  have hback := fun o (ho : o ∈ out) => h.chain.exists_pred (decide_eq_true rfl) ho
  have hfwd := fun o (ho : o ∈ out) => h.chain.exists_succ (decide_eq_true rfl) ho
  set N : Fin C.size → Prop := fun x => C.faceSetoid (C.boundaryMate a) x with hN
  set F : Fin C.size → Prop :=
    fun x => C.faceSetoid (C.boundaryMate (C.next (C.next a))) x with hF
  have hNo : ∀ o ∈ out, N (C.boundaryMate o) ∧ F (C.boundaryMate (C.next (C.next o))) :=
    fun o ho => h.ends a ha o ho
  obtain ⟨hNF, hNQ, hFQ, -⟩ := h.end_faces ha
  have hclosed : ∀ {x y}, C.faceSetoid x y → (x ∈ C.quadDarts out ↔ y ∈ C.quadDarts out) :=
    h.mem_quadDarts_iff_of_faceSetoid
  have hFnext : ∀ x, C.kind x = .lake → (F (C.next x) ↔ F x) := fun x hx =>
    ⟨fun e => Setoid.trans' _ e (Setoid.symm' _ (faceSetoid_next hx)),
      fun e => Setoid.trans' _ e (faceSetoid_next hx)⟩
  let v : Fin C.size → Bool := fun x =>
    decide (F x ∨ ∃ o ∈ out, x = C.next (C.next o) ∨ x = C.next (C.next (C.next o)))
  have hnear : ∀ o ∈ out, v o = false ∧ v (C.next o) = false := fun o ho =>
    ⟨decide_eq_false (h.near_ne_far ha ho (.inl rfl)),
      decide_eq_false (h.near_ne_far ha ho (.inr rfl))⟩
  have hfar : ∀ o ∈ out, v (C.next (C.next o)) = true ∧
      v (C.next (C.next (C.next o))) = true := fun o ho =>
    ⟨decide_eq_true (.inr ⟨o, ho, .inl rfl⟩), decide_eq_true (.inr ⟨o, ho, .inr rfl⟩)⟩
  have hoff : ∀ x, x ∉ C.quadDarts out → v x = decide (F x) := fun x hx =>
    decide_eq_decide.2 ⟨fun e => e.resolve_right fun ⟨o, ho, e⟩ => hx (mem_quadDarts.2
      ⟨o, ho, e.elim (fun e => .inr (.inr (.inl e))) fun e => .inr (.inr (.inr e))⟩), .inl⟩
  have hnotlake : ∀ x, C.kind x ≠ .lake → v x = false := fun x hx => by
    rw [hoff x fun hq => hx (hklake x hq)]
    exact decide_eq_false fun e => hx ((kind_lake_iff_of_faceSetoid e).1
      (hkmate _ (hk a (by simp [hout]) _ (.inr (.inr (.inl rfl))))))
  have hv : ∀ x, C.kind x ≠ .glued → v (C.next (C.boundaryMate x)) = v x := by
    intro x hx
    by_cases hxl : C.kind x = .lake
    swap
    · rw [hnotlake x hxl, hnotlake _ (hcaps x hx hxl)]
    have hml := hkmate x hxl
    set m := C.boundaryMate x with hm
    have hNm : N m → v (C.next m) = false := fun e => by
      have e' : N (C.next m) := Setoid.trans' _ e (faceSetoid_next hml)
      rw [hoff _ (hNQ _ e')]
      exact decide_eq_false (hNF _ e')
    have hFm : F m → v (C.next m) = true := fun e =>
      decide_eq_true (.inl ((hFnext m hml).2 e))
    by_cases hxq : x ∈ C.quadDarts out
    · obtain ⟨o, ho, e⟩ := mem_quadDarts.1 hxq
      rcases e with e | e | e | e
      · rw [hNm (by rw [hm, e]; exact (hNo o ho).1), e, (hnear o ho).1]
      · obtain ⟨p, hp, e'⟩ := hback o ho
        rw [hm, e, e', h.chain.rim p hp, (hnear p hp).1, (hnear o ho).2]
      · rw [hFm (by rw [hm, e]; exact (hNo o ho).2), e, (hfar o ho).1]
      · obtain ⟨q, hq, e'⟩ := hfwd o ho
        rw [hm, e, e', (hfar q hq).1, (hfar o ho).2]
    · rw [hoff x hxq]
      by_cases hmq : m ∈ C.quadDarts out
      · obtain ⟨o, ho, e⟩ := mem_quadDarts.1 hmq
        have hx' : x = C.boundaryMate m := by rw [hm, boundaryMate_boundaryMate]
        rcases e with e | e | e | e
        · have : N x := by rw [hx', e]; exact (hNo o ho).1
          rw [e, (hnear o ho).2, decide_eq_false (hNF x this)]
        · obtain ⟨p, hp, e'⟩ := hback o ho
          exact absurd (mem_quadDarts.2 ⟨p, hp, .inr (.inr (.inr (by rw [hx', e, e'])))⟩) hxq
        · have : F x := by rw [hx', e]; exact (hNo o ho).2
          rw [e, (hfar o ho).2, decide_eq_true this]
        · obtain ⟨q, hq, e'⟩ := hfwd o ho
          exact absurd (mem_quadDarts.2 ⟨q, hq, .inr (.inl (by rw [hx', e, e']))⟩) hxq
      · have hm' : C.next m ∉ C.quadDarts out := fun e =>
          hmq ((hclosed (faceSetoid_next hml)).2 e)
        rw [hoff _ hm']
        exact decide_eq_decide.2 ((hFnext m hml).trans (h.farEnd_boundaryMate_iff ha hxl hxq hmq))
  obtain ⟨g, hrot, hglue, hgv⟩ := exists_cornerValue hcap hopen hv
  have hgl : ∀ x, C.kind x = .lake → g x = v x := fun x hx => hgv x (by simp [hx])
  refine ⟨g, hrot, hglue, fun d hd hdq => ?_, fun o ho => ?_, fun o ho => ?_⟩
  · rw [hgv d hd, hgv _ ((kind_next_ne_iff d).2 hd)]
    by_cases hl : C.kind d = .lake
    · have hnq : C.next d ∉ C.quadDarts out := fun e =>
        hdq ((hclosed (faceSetoid_next hl)).2 e)
      rw [hoff d hdq, hoff _ hnq]
      exact decide_eq_decide.2 (hFnext d hl)
    · rw [hnotlake d hl, hnotlake _ (by rwa [next_apply, C.kind_next])]
  · rw [hgl _ (hk o ho _ (.inl rfl)), hgl _ (hk o ho _ (.inr (.inl rfl)))]
    exact hnear o ho
  · rw [hgl _ (hk o ho _ (.inr (.inr (.inl rfl)))), hgl _ (hk o ho _ (.inr (.inr (.inr rfl))))]
    exact hfar o ho

end NormalSurfaces.Knottedness.PatternedComplex
