/-
A tangle inserted at the even places of a nested plat, under the closing map.
-/
import Canon.Lemmas.StrandChord.ClosedPlat.NestClosing

/-!
# A tangle in a nested plat

Let `c` edges be distributed over `m` strands by `strand`, the first and the last edge of every
strand running downwards, and let one returning edge, running upwards, close each strand.  Let
`π` send the strands to the pairs of a plat on `2 * m` places: above the tangle the first edge of
the strand `i` stands at the even place of the pair `π i` and its returning edge at the odd one,
and below the tangle its last edge and its returning edge stand there.

* `StrandChord.ClosedPlat.insertComp`, `StrandChord.ClosedPlat.insertUp`,
  `StrandChord.ClosedPlat.insertOrder`: the components, the directions and the cyclic orders of
  the edges of the closed link.
* `StrandChord.ClosedPlat.closures_insert`: a product of chords above the tangle, among its edges
  and below it closes on these edges as the nested plat does with the tangle, glued along its
  strands, at the even places.
-/

namespace StrandChord

namespace ClosedPlat

open ChordDiagram Plat CompletedChordAlgebra GradedCompletion

variable {c m : ℕ}

/-- The component of an edge of a closed tangle: that of its strand, and that of the strand that
a returning edge closes. -/
def insertComp (strand : Fin c → Fin m) : Fin (c + m) → Fin m :=
  Fin.addCases strand id

/-- The directions of the edges of a closed tangle: the returning edges run upwards. -/
def insertUp (up : Fin c → Bool) : Fin (c + m) → Bool :=
  Fin.addCases up fun _ => true

/-- The edges of a strand, in the order of their numbers. -/
def strandList (strand : Fin c → Fin m) (i : Fin m) : List (Fin c) :=
  (List.finRange c).filter fun e => strand e = i

/-- The edges of a component of a closed tangle: those of its strand and then the returning
edge. -/
def insertOrder (strand : Fin c → Fin m) (i : Fin m) : List (Fin (c + m)) :=
  (strandList strand i).map (Fin.castAdd m) ++ [Fin.natAdd c i]

/-- The edge at a place of the plat, `e i` standing at the even place of the pair `π i`. -/
def placeEdge (e : Fin m → Fin c) (π : Equiv.Perm (Fin m)) (a : Fin (2 * m)) : Fin (c + m) :=
  if isUp a then Fin.castAdd m (e (π.symm (slot a))) else Fin.natAdd c (π.symm (slot a))

/-- The place of the plat of an edge, if it has one. -/
def edgePlace (strand : Fin c → Fin m) (e : Fin m → Fin c) (π : Equiv.Perm (Fin m)) :
    Fin (c + m) → Option (Fin (2 * m)) :=
  Fin.addCases (fun x => if e (strand x) = x then some (even (π (strand x))) else none)
    fun i => some (odd (π i))

/-- The gluing of the edges of a tangle along its strands, the first edge on top. -/
def strandPiece (strand : Fin c → Fin m) : Fin c → Fin m × ℕ :=
  fun x => (strand x, c - x.val)

/-- The pieces above, in and below a tangle in a plat. -/
abbrev InsertPiece (c m : ℕ) : Type :=
  Fin (2 * m) ⊕ (Fin c ⊕ Fin (2 * m))

/-- The pieces of the edges of a closed tangle in a plat. -/
def edgePiece (first last : Fin m → Fin c) (π : Equiv.Perm (Fin m)) :
    InsertPiece c m → Fin (c + m) × ℕ :=
  Sum.elim (fun a => (placeEdge first π a, 2))
    (Sum.elim (fun x => (Fin.castAdd m x, 1)) fun a => (placeEdge last π a, 0))

/-- The pieces of the strands of a plat with a tangle at its even places. -/
def linePiece (strand : Fin c → Fin m) (π : Equiv.Perm (Fin m)) :
    InsertPiece c m → Fin (2 * m) × ℕ :=
  Sum.elim (fun a => (a, c + 1))
    (Sum.elim (fun x => (even (π (strand x)), c - x.val)) fun a => (a, 0))

/-- The turned pieces: the upward edges of the tangle. -/
def insertTurned (up : Fin c → Bool) : InsertPiece c m → Bool :=
  Sum.elim (fun _ => false) (Sum.elim up fun _ => false)

/-- The gluing of the edges along the strands numbers them without repetition. -/
theorem strandPiece_injective (strand : Fin c → Fin m) :
    Function.Injective (strandPiece strand) := by
  intro x y h
  have h2 : c - x.val = c - y.val := (Prod.mk.inj h).2
  exact Fin.ext (by omega)

/-- The place map at a place gives back the place. -/
theorem edgePlace_placeEdge {strand : Fin c → Fin m} {e : Fin m → Fin c}
    (he : ∀ i, strand (e i) = i) (π : Equiv.Perm (Fin m)) (x : Fin (c + m)) (a : Fin (2 * m)) :
    edgePlace strand e π x = some a ↔ placeEdge e π a = x := by
  obtain ⟨y, rfl⟩ | ⟨i, rfl⟩ :
      (∃ y, Fin.castAdd m y = x) ∨ ∃ i, Fin.natAdd c i = x := by
    induction x using Fin.addCases with
    | left y => exact Or.inl ⟨y, rfl⟩
    | right i => exact Or.inr ⟨i, rfl⟩
  · rw [edgePlace, Fin.addCases_left]
    constructor
    · intro h
      split_ifs at h with hy
      rw [← Option.some.inj h, placeEdge, if_pos (isUp_even _), slot_even,
        Equiv.symm_apply_apply, hy]
    · intro h
      rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha
      · rw [← even_slot ha, placeEdge, if_pos (isUp_even _), slot_even] at h
        obtain rfl := Fin.castAdd_injective _ _ h
        rw [he, if_pos rfl, Equiv.apply_symm_apply, even_slot ha]
      · rw [← odd_slot ha, placeEdge, if_neg (by simp), slot_odd] at h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
  · rw [edgePlace, Fin.addCases_right, Option.some.injEq]
    constructor
    · rintro rfl
      rw [placeEdge, if_neg (by simp), slot_odd, Equiv.symm_apply_apply]
    · intro h
      rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha
      · rw [← even_slot ha, placeEdge, if_pos (isUp_even _), slot_even] at h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      · rw [← odd_slot ha, placeEdge, if_neg (by simp), slot_odd] at h
        rw [← Fin.natAdd_injective _ _ h, Equiv.apply_symm_apply, odd_slot ha]

/-- Different places are at different edges. -/
theorem placeEdge_injective {strand : Fin c → Fin m} {e : Fin m → Fin c}
    (he : ∀ i, strand (e i) = i) (π : Equiv.Perm (Fin m)) :
    Function.Injective (placeEdge e π) := fun a b h =>
  Option.some_injective _ (((edgePlace_placeEdge he π _ a).mpr h).symm.trans
    ((edgePlace_placeEdge he π _ b).mpr rfl))

/-- The pieces of the edges are numbered without repetition. -/
theorem edgePiece_injective {strand : Fin c → Fin m} {first last : Fin m → Fin c}
    (hf : ∀ i, strand (first i) = i) (hl : ∀ i, strand (last i) = i)
    (π : Equiv.Perm (Fin m)) : Function.Injective (edgePiece first last π) := by
  rintro (a | a | a) (b | b | b) h <;>
    simp only [edgePiece, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one,
      and_false, and_true] at h
  · rw [placeEdge_injective hf π h]
  · rw [Fin.castAdd_injective _ _ h]
  · rw [placeEdge_injective hl π h]

/-- The pieces of the lines are numbered without repetition. -/
theorem linePiece_injective (strand : Fin c → Fin m) (π : Equiv.Perm (Fin m)) :
    Function.Injective (linePiece strand π) := by
  rintro (a | a | a) (b | b | b) h <;>
    simp only [linePiece, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h <;>
    obtain ⟨h1, h2⟩ := h
  · rw [h1]
  · omega
  · omega
  · omega
  · rw [Fin.ext (show a.val = b.val by omega)]
  · omega
  · omega
  · omega
  · rw [h1]

section Glue

variable {R : Type*} [CommRing R]

/-- The pieces above a tangle. -/
def onAbove (c m : ℕ) : InsertPiece c m → Option (Fin (2 * m)) :=
  Sum.elim some fun _ => none

/-- The pieces in a tangle. -/
def onTangle (c m : ℕ) : InsertPiece c m → Option (Fin c) :=
  Sum.elim (fun _ => none) (Sum.elim some fun _ => none)

/-- The pieces below a tangle. -/
def onBelow (c m : ℕ) : InsertPiece c m → Option (Fin (2 * m)) :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none) some)

/-- Three factors stacked by a gluing in which the pieces above, in and below the tangle follow
each other. -/
theorem glue_insertPiece {κ : Type*} [DecidableEq κ] {p : InsertPiece c m → κ × ℕ}
    (hp : Function.Injective p) (r : InsertPiece c m → Bool)
    (hA : ∀ a b, (p (.inl a)).1 = (p (.inr b)).1 → (p (.inr b)).2 < (p (.inl a)).2)
    (hB : ∀ a b, (p (.inr (.inl a))).1 = (p (.inr (.inr b))).1 →
      (p (.inr (.inr b))).2 < (p (.inr (.inl a))).2)
    (U Z : CompletedChordAlgebra R (Fin (2 * m))) (y : CompletedChordAlgebra R (Fin c)) :
    glue R p r (pull R (onAbove c m) U * (pull R (onTangle c m) y * pull R (onBelow c m) Z)) =
      glue R (fun a => p (.inl a)) (fun a => r (.inl a)) U *
        (glue R (fun a => p (.inr (.inl a))) (fun a => r (.inr (.inl a))) y *
          glue R (fun a => p (.inr (.inr a))) (fun a => r (.inr (.inr a))) Z) := by
  have hU : SupportedOn R (Set.range (Sum.inl : Fin (2 * m) → InsertPiece c m))
      (pull R (onAbove c m) U) := (supportedOn_pull _ U).mono (by
    rintro (a | a) ha
    · exact ⟨a, rfl⟩
    · exact absurd rfl ha)
  have hy : SupportedOn R (Set.range fun j : Fin c => (Sum.inr (Sum.inl j) : InsertPiece c m))
      (pull R (onTangle c m) y) := (supportedOn_pull _ y).mono (by
    rintro (a | a | a) ha
    · exact absurd rfl ha
    · exact ⟨a, rfl⟩
    · exact absurd rfl ha)
  have hZ : SupportedOn R
      (Set.range fun b : Fin (2 * m) => (Sum.inr (Sum.inr b) : InsertPiece c m))
      (pull R (onBelow c m) Z) := (supportedOn_pull _ Z).mono (by
    rintro (a | a | a) ha
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact ⟨a, rfl⟩)
  have hyZ : SupportedOn R (Set.range (Sum.inr : Fin c ⊕ Fin (2 * m) → InsertPiece c m))
      (pull R (onTangle c m) y * pull R (onBelow c m) Z) :=
    (hy.mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)).mul
      (hZ.mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩))
  rw [glue_mul_of_supportedOn hp (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      exact Or.inl (hA a b hab)) hU hyZ,
    glue_mul_of_supportedOn hp (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      exact Or.inl (hB a b hab)) hy hZ,
    glue_pull_of_injective (e := Sum.inl)
      (by rintro (c | c) i <;> simp [onAbove, eq_comm]) hp,
    glue_pull_of_injective (e := fun j => Sum.inr (Sum.inl j))
      (by rintro (c | c | c) i <;> simp [onTangle, eq_comm]) hp,
    glue_pull_of_injective (e := fun b => Sum.inr (Sum.inr b))
      (by rintro (c | c | c) i <;> simp [onBelow, eq_comm]) hp]

/-- Gluing each strand to one other strand at one place is the renaming. -/
theorem glue_eq_pull {κ : Type*} [DecidableEq κ] [Fintype κ] {ι : Type*} [DecidableEq ι]
    {e : ι → κ} {f : κ → Option ι} (hf : ∀ k i, f k = some i ↔ e i = k) (l : ℕ)
    (x : CompletedChordAlgebra R ι) :
    glue R (fun s => (e s, l)) (fun _ => false) x = pull R f x := by
  conv_rhs => rw [← glue_self R (fun _ => l) x]
  rw [pull_glue_of_injective hf fun a b hab => (Prod.mk.inj hab).1]

end Glue

/-- A list flattened with an element in front of its first member and one after its last. -/
theorem flatMap_between {α β : Type*} [DecidableEq α] (g : α → β) (T B : β) {l : List α}
    (hnd : l.Nodup) {a b : α} (ha : l.head? = some a) (hb : l.getLast? = some b) :
    (l.flatMap fun x => (if a = x then [T] else []) ++ g x :: if b = x then [B] else []) =
      T :: l.map g ++ [B] := by
  have key : ∀ t : List α, t.Nodup → t.getLast? = some b →
      (t.flatMap fun x => g x :: if b = x then [B] else []) = t.map g ++ [B] := by
    intro t
    induction t with
    | nil => intro _ h; simp at h
    | cons x t ih =>
      intro hnd hb
      rcases t with _ | ⟨y, t⟩
      · obtain rfl : x = b := by simpa using hb
        simp
      · have hbx : b ≠ x := by
          rintro rfl
          refine (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? ?_)
          rwa [List.getLast?_cons_cons] at hb
        rw [List.getLast?_cons_cons] at hb
        rw [List.flatMap_cons, ih (List.nodup_cons.mp hnd).2 hb, if_neg hbx]
        rfl
  obtain ⟨l, rfl⟩ : ∃ t, l = a :: t := List.head?_eq_some_iff.mp ha
  have h1 : ∀ x ∈ l, a ≠ x := fun x hx e => (List.nodup_cons.mp hnd).1 (e ▸ hx)
  rw [List.flatMap_cons, if_pos rfl, List.flatMap_congr (fun x hx => by
    rw [if_neg (h1 x hx), List.nil_append])]
  have := key (a :: l) hnd hb
  rw [List.flatMap_cons] at this
  exact congrArg (T :: ·) this

/-- The edges of a strand have increasing numbers. -/
theorem pairwise_strandList (strand : Fin c → Fin m) (i : Fin m) :
    (strandList strand i).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange c).filter _

/-- The strand of an edge of its list. -/
theorem mem_strandList {strand : Fin c → Fin m} {i : Fin m} {x : Fin c} :
    x ∈ strandList strand i ↔ strand x = i := by
  simp [strandList]

section Main

variable {R : Type*} [CommRing R]

/-- **The closing map of a tangle in a nested plat.**  A product of chords above the tangle,
among its edges and below it, on the edges of the closed tangle, closes as the nested plat with
the tangle, glued along its strands, at the even places. -/
theorem closures_insert {strand : Fin c → Fin m} {up : Fin c → Bool}
    {first last : Fin m → Fin c}
    (hhead : ∀ i, (strandList strand i).head? = some (first i))
    (hlast : ∀ i, (strandList strand i).getLast? = some (last i))
    (huf : ∀ i, up (first i) = false) (hul : ∀ i, up (last i) = false)
    (π : Equiv.Perm (Fin m)) (U Z : CompletedChordAlgebra R (Fin (2 * m)))
    (y : CompletedChordAlgebra R (Fin c)) (d : ℕ) :
    Space.toReduced R m (ChordAlgebra.closures R (insertComp strand) (insertOrder strand)
        (ChordAlgebra.glue R (fun e : Fin (c + m) => (e, 0)) (insertUp up)
          (component (ChordAlgebra.degreePart R (Fin (c + m))) d
            (pull R (edgePlace strand first π) U *
              pull R (Fin.addCases some fun _ => none) y *
              pull R (edgePlace strand last π) Z)))) =
      nestCloseC R m π.symm (U * pull R (fun a => (evenPlaces m a).map π.symm)
        (glue R (strandPiece strand) up y) * Z) d := by
  have hf : ∀ i, strand (first i) = i := fun i =>
    mem_strandList.mp (List.mem_of_mem_head? (hhead i))
  have hl : ∀ i, strand (last i) = i := fun i =>
    mem_strandList.mp (List.mem_of_getLast? (hlast i))
  have hq1 := edgePiece_injective hf hl π
  have hq2 := linePiece_injective strand π
  set X := pull R (onAbove c m) U * (pull R (onTangle c m) y * pull R (onBelow c m) Z) with hX
  have hA : pull R (edgePlace strand first π) U * pull R (Fin.addCases some fun _ => none) y *
      pull R (edgePlace strand last π) Z =
        glue R (edgePiece first last π) (fun _ => false) X := by
    rw [hX, glue_insertPiece hq1 _ (fun a b _ => by
        rcases b with b | b <;> simp [edgePiece]) (fun a b _ => by simp [edgePiece]), mul_assoc]
    exact (congrArg₂ (· * ·) (glue_eq_pull (edgePlace_placeEdge hf π) 2 U)
      (congrArg₂ (· * ·) (glue_eq_pull (fun x i => by
        induction x using Fin.addCases with
        | left x => simp [eq_comm]
        | right x => simp [Fin.ext_iff]; omega) 1 y)
        (glue_eq_pull (edgePlace_placeEdge hl π) 0 Z))).symm
  have hB : U * pull R (fun a => (evenPlaces m a).map π.symm) (glue R (strandPiece strand) up y) *
      Z = glue R (linePiece strand π) (insertTurned up) X := by
    rw [hX, glue_insertPiece hq2 _ (fun a b _ => by
        rcases b with b | b <;> simp [linePiece]) (fun a b _ => by simp [linePiece]), mul_assoc,
      pull_glue_of_injective (e := fun i => even (π i)) (fun a i => ?_)
        (strandPiece_injective strand)]
    · exact congrArg₂ (· * ·) (glue_self R (fun _ => c + 1) U).symm
        (congrArg₂ (· * ·) rfl (glue_self R (fun _ => 0) Z).symm)
    · unfold evenPlaces
      constructor
      · intro h
        split_ifs at h with ha
        · rw [Option.map_some, Option.some.injEq] at h
          rw [← h, Equiv.apply_symm_apply, even_slot ha]
        · simp at h
      · rintro rfl
        simp
  rw [nestCloseC_apply, hA, hB, component_glue, component_glue]
  generalize component (ChordAlgebra.degreePart R (InsertPiece c m)) d X = x
  refine congrArg (Space.toReduced R m) ?_
  rw [LinearMap.comp_apply]
  -- the pieces, turned on the upward edges and on the odd places
  let t : InsertPiece c m → Bool := fun a => insertUp up (edgePiece first last π a).1
  let sp1 : InsertPiece c m → Fin (c + m) × ℕ := fun a => ((edgePiece first last π a).1,
    if insertUp up (edgePiece first last π a).1 then 2 - (edgePiece first last π a).2
    else (edgePiece first last π a).2)
  let sp2 : InsertPiece c m → Fin (2 * m) × ℕ := fun a => ((linePiece strand π a).1,
    if pairTurned m (linePiece strand π a).1 then c + 1 - (linePiece strand π a).2
    else (linePiece strand π a).2)
  have hb1 : ∀ a, (edgePiece first last π a).2 ≤ 2 := by
    rintro (a | a | a) <;> simp [edgePiece]
  have hb2 : ∀ a, (linePiece strand π a).2 ≤ c + 1 := by
    rintro (a | a | a) <;> simp [linePiece]
    omega
  have hsp1 : Function.Injective sp1 := by
    intro a b hab
    have h1 : (edgePiece first last π a).1 = (edgePiece first last π b).1 := (Prod.mk.inj hab).1
    have h2 := (Prod.mk.inj hab).2
    rw [h1] at h2
    refine hq1 (Prod.ext h1 ?_)
    have := hb1 a
    have := hb1 b
    split_ifs at h2 <;> omega
  have hsp2 : Function.Injective sp2 := by
    intro a b hab
    have h1 : (linePiece strand π a).1 = (linePiece strand π b).1 := (Prod.mk.inj hab).1
    have h2 := (Prod.mk.inj hab).2
    rw [h1] at h2
    refine hq2 (Prod.ext h1 ?_)
    have := hb2 a
    have := hb2 b
    split_ifs at h2 <;> omega
  rw [ChordAlgebra.glue_glue R hq1 (fun _ _ h => (Prod.mk.inj h).1) _ _ hsp1 (fun _ => rfl)
      (fun a b h1 h2 => Or.inr ⟨h1, by
        have e : (edgePiece first last π a).1 = (edgePiece first last π b).1 := h1
        simp only [sp1, ← e] at h2
        split_ifs at h2 ⊢ <;> omega⟩) (t := t) (fun a => (Bool.false_xor _).symm) x,
    ChordAlgebra.glue_glue R hq2 (fun _ _ h => (Prod.mk.inj h).1) _ _ hsp2 (fun _ => rfl)
      (fun a b h1 h2 => Or.inr ⟨h1, by
        have e : (linePiece strand π a).1 = (linePiece strand π b).1 := h1
        simp only [sp2, ← e] at h2
        split_ifs at h2 ⊢ <;> omega⟩) (t := t) (fun a => by
          rcases a with a | a | a
          · rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha
            · rw [← even_slot ha]
              simp [t, edgePiece, linePiece, insertTurned, insertUp, placeEdge, pairTurned, huf]
            · rw [← odd_slot ha]
              simp [t, edgePiece, linePiece, insertTurned, insertUp, placeEdge, pairTurned]
          · simp [t, edgePiece, linePiece, insertTurned, insertUp, pairTurned]
          · rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha
            · rw [← even_slot ha]
              simp [t, edgePiece, linePiece, insertTurned, insertUp, placeEdge, pairTurned, hul]
            · rw [← odd_slot ha]
              simp [t, edgePiece, linePiece, insertTurned, insertUp, placeEdge, pairTurned]) x]
  -- the pieces of an edge and of a place, in their order
  let g1 : Fin (c + m) → List (InsertPiece c m) := Fin.addCases
    (fun x => (if first (strand x) = x then [.inl (even (π (strand x)))] else []) ++
      Sum.inr (Sum.inl x) :: if last (strand x) = x then [.inr (.inr (even (π (strand x))))]
        else [])
    fun i => [.inr (.inr (odd (π i))), .inl (odd (π i))]
  let g2 : Fin (2 * m) → List (InsertPiece c m) := fun a =>
    if isUp a then Sum.inl a :: (strandList strand (π.symm (slot a))).map (fun x => .inr (.inl x))
      ++ [.inr (.inr a)]
    else [.inr (.inr a), .inl a]
  have hg1 : ∀ a e, a ∈ g1 e ↔ (sp1 a).1 = e := by
    intro a e
    induction e using Fin.addCases with
    | left x =>
      rcases a with a | a | a
      · rw [show (sp1 (Sum.inl a)).1 = placeEdge first π a from rfl,
          ← edgePlace_placeEdge hf π]
        simp only [g1, Fin.addCases_left, edgePlace]
        split_ifs <;> simp [eq_comm]
      · simp only [g1, sp1, edgePiece, Fin.addCases_left]
        split_ifs <;> simp
      · rw [show (sp1 (Sum.inr (Sum.inr a))).1 = placeEdge last π a from rfl,
          ← edgePlace_placeEdge hl π]
        simp only [g1, Fin.addCases_left, edgePlace]
        split_ifs <;> simp [eq_comm]
    | right i =>
      rcases a with a | a | a
      · rw [show (sp1 (Sum.inl a)).1 = placeEdge first π a from rfl,
          ← edgePlace_placeEdge hf π]
        simp [g1, edgePlace, eq_comm]
      · simp [g1, sp1, edgePiece, Fin.ext_iff]
        omega
      · rw [show (sp1 (Sum.inr (Sum.inr a))).1 = placeEdge last π a from rfl,
          ← edgePlace_placeEdge hl π]
        simp [g1, edgePlace, eq_comm]
  have hd1 : ∀ e, (g1 e).Pairwise fun a b => (sp1 b).2 < (sp1 a).2 := by
    intro e
    induction e using Fin.addCases with
    | left x =>
      have h1 : first (strand x) = x → up x = false := fun h => h ▸ huf _
      have h2 : last (strand x) = x → up x = false := fun h => h ▸ hul _
      simp only [g1, Fin.addCases_left]
      split_ifs with ha hb <;>
        simp_all [sp1, edgePiece, placeEdge, insertUp]
    | right i =>
      simp [g1, sp1, edgePiece, placeEdge, insertUp]
  have hg2 : ∀ a s, a ∈ g2 s ↔ (sp2 a).1 = s := by
    intro a s
    rcases Nat.mod_two_eq_zero_or_one s.val with hs | hs
    · obtain ⟨j, rfl⟩ : ∃ j, even j = s := ⟨slot s, even_slot hs⟩
      rcases a with a | a | a <;>
        simp [g2, sp2, linePiece, mem_strandList, even_injective.eq_iff, Equiv.eq_symm_apply]
    · obtain ⟨j, rfl⟩ : ∃ j, odd j = s := ⟨slot s, odd_slot hs⟩
      rcases a with a | a | a <;> simp [g2, sp2, linePiece, even_ne_odd]
  have hd2 : ∀ s, (g2 s).Pairwise fun a b => (sp2 b).2 < (sp2 a).2 := by
    intro s
    rcases Nat.mod_two_eq_zero_or_one s.val with hs | hs
    · obtain ⟨j, rfl⟩ : ∃ j, even j = s := ⟨slot s, even_slot hs⟩
      simp only [g2, isUp_even, if_true, List.cons_append, List.pairwise_cons, List.pairwise_append,
        List.pairwise_map]
      refine ⟨fun b hb => ?_, ?_, by simp, fun a ha b hb => ?_⟩
      · rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hb
          simp [sp2, linePiece, pairTurned]
        · simp only [List.mem_singleton] at hb
          subst hb
          simp [sp2, linePiece, pairTurned]
      · refine (pairwise_strandList strand _).imp fun {x y} hxy => ?_
        simp [sp2, linePiece, pairTurned]
        omega
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
        simp only [List.mem_singleton] at hb
        subst hb
        simp [sp2, linePiece, pairTurned]
    · obtain ⟨j, rfl⟩ : ∃ j, odd j = s := ⟨slot s, odd_slot hs⟩
      simp [g2, sp2, linePiece, pairTurned]
  have hl1 : ∀ e i, e ∈ insertOrder strand i ↔ insertComp strand e = i := by
    intro e i
    induction e using Fin.addCases with
    | left x =>
      have h : ∀ j, Fin.castAdd m x ≠ Fin.natAdd c j := fun j h => by
        have := congrArg Fin.val h
        simp at this
        omega
      simp [insertOrder, insertComp, mem_strandList, h]
    | right j =>
      have h : ∀ x, Fin.castAdd m x ≠ Fin.natAdd c j := fun x h => by
        have := congrArg Fin.val h
        simp at this
        omega
      simp [insertOrder, insertComp, h, eq_comm]
  have hn1 : ∀ i, (insertOrder strand i).Nodup := by
    intro i
    refine List.Nodup.append ?_ (List.nodup_singleton _) ?_
    · exact ((List.nodup_finRange c).filter _).map (Fin.castAdd_injective _ _)
    · intro e he he'
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
      simp [Fin.ext_iff] at he'
      omega
  rw [ChordAlgebra.closures_glue_flatMap R hl1 hn1 hsp1 _ _ hg1 hd1,
    ChordAlgebra.closures_glue_flatMap R (mem_pairList_iff π.symm) (nodup_pairList π.symm) hsp2 _
      _ hg2 hd2]
  have hcomp : (fun a => insertComp strand (sp1 a).1) = fun a => π.symm (slot (sp2 a).1) := by
    funext a
    rcases a with a | a | a
    · rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha
      · rw [← even_slot ha]
        simp [sp1, sp2, edgePiece, linePiece, placeEdge, insertComp, hf]
      · rw [← odd_slot ha]
        simp [sp1, sp2, edgePiece, linePiece, placeEdge, insertComp]
    · simp [sp1, sp2, edgePiece, linePiece, insertComp]
    · rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha
      · rw [← even_slot ha]
        simp [sp1, sp2, edgePiece, linePiece, placeEdge, insertComp, hl]
      · rw [← odd_slot ha]
        simp [sp1, sp2, edgePiece, linePiece, placeEdge, insertComp]
  have hlists : (fun i => (insertOrder strand i).flatMap g1) =
      fun i => (pairList π.symm i).flatMap g2 := by
    funext i
    have h : ((strandList strand i).map (Fin.castAdd m)).flatMap g1 =
        Sum.inl (even (π i)) :: (strandList strand i).map (fun x => Sum.inr (Sum.inl x)) ++
          [Sum.inr (Sum.inr (even (π i)))] := by
      rw [List.flatMap_map]
      refine (List.flatMap_congr fun x hx => ?_).trans
        (flatMap_between _ _ _ ((List.nodup_finRange c).filter _) (hhead i) (hlast i))
      simp only [g1, Fin.addCases_left, mem_strandList.mp hx]
    rw [insertOrder, List.flatMap_append, h]
    simp [g1, g2, pairList]
  rw [hcomp, hlists]

end Main

end ClosedPlat

end StrandChord
