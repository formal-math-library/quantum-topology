import Canon.Lemmas.Tangle.Symmetric.Codes
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.Order.Units
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Numbers of colourings of strands in the symmetric category

The strands of a framed tangle in a space of high dimension are coloured by elements of a set on
which the signs act: a full turn of a strand changes the sign of its colour. The numbers of
colourings with given colours at the ends are multiplicative, and so they are known from those of
crossings and cups.

## Main definitions

* `TangleB.SymCat.Counts`: rules for numbers of colourings.

## Main results

* `TangleB.SymCat.Counts.count_cups`, `sends_cap`, `count_circles`: cups with turns, caps, circles.
* `TangleB.SymCat.Counts.count_arc`: an arc in front of a code.
-/

open CategoryTheory MonoidalCategory SymmetricStrands

namespace TangleB.SymCat

/-- Numbers of colourings: matrices of the morphisms between words, for colours in `S`. -/
structure Counts (S : Type) [MulAction ℤˣ S] where
  /-- The number of colourings with given colours of the lower and the upper ends. -/
  count {u v : List Bool} : (strands.obj u ⟶ strands.obj v) → List S → List S → ℕ
  length_eq {u v : List Bool} (f : strands.obj u ⟶ strands.obj v) {x y : List S} :
    count f x y ≠ 0 → x.length = u.length ∧ y.length = v.length
  count_id {u : List Bool} {x : List S} (hx : x.length = u.length) (y : List S)
    [Decidable (x = y)] : count (𝟙 (strands.obj u)) x y = if x = y then 1 else 0
  count_comp {u v w : List Bool} (f : strands.obj u ⟶ strands.obj v)
    (g : strands.obj v ⟶ strands.obj w) (x z : List S) :
    count (f ≫ g) x z = ∑ᶠ y, count f x y * count g y z
  count_whiskerLeft (s : Bool) {u v : List Bool} (f : strands.obj u ⟶ strands.obj v) (a b : S)
    (x y : List S) [Decidable (a = b)] :
    count (u := s :: u) (v := s :: v) (strands.X s ◁ f) (a :: x) (b :: y) =
      if a = b then count f x y else 0
  count_exch (s t : Bool) {u : List Bool} (a b : S) {x : List S} (hx : x.length = u.length)
    (y : List S) [Decidable (y = b :: a :: x)] :
    count (u := s :: t :: u) (v := t :: s :: u) (exch (strands.X s) (strands.X t) (strands.obj u))
      (a :: b :: x) y = if y = b :: a :: x then 1 else 0
  count_front {s t : Bool} (h : s ≠ t) {u : List Bool} {x : List S} (hx : x.length = u.length)
    (a b : S) (y : List S) [Decidable (b = (bif s then (1 : ℤˣ) else -1) • a ∧ y = x)] :
    count (u := u) (v := s :: t :: u) (front (strands.cup h) (strands.obj u)) x (a :: b :: y) =
      if b = (bif s then (1 : ℤˣ) else -1) • a ∧ y = x then 1 else 0

end TangleB.SymCat

namespace SymmetricStrands

/-- The place of a letter that is put into a word. -/
def Ins.pos {t : Bool} : {w u : List Bool} → Ins t w u → ℕ
  | _, _, .here _ => 0
  | _, _, .there _ i => i.pos + 1

theorem Ins.pos_le {t : Bool} {w u : List Bool} (i : Ins t w u) : i.pos ≤ w.length := by
  induction i with
  | here w => exact Nat.zero_le _
  | there a i ih => exact Nat.succ_le_succ ih

/-- The sign by which a cup whose first strand has the direction `s` changes colours. -/
def sign (s : Bool) : ℤˣ := bif s then 1 else -1

end SymmetricStrands

namespace TangleB.SymCat.Counts

variable {S : Type} [MulAction ℤˣ S] (C : Counts S)

/-- The colouring `x` of the lower ends belongs to only one colouring, with the colours `y` of the
upper ends. -/
def Sends {u v : List Bool} (f : strands.obj u ⟶ strands.obj v) (x y : List S) : Prop :=
  C.count f x y = 1 ∧ ∀ y', C.count f x y' ≠ 0 → y' = y

theorem count_eq_zero {u v : List Bool} (f : strands.obj u ⟶ strands.obj v) {x y : List S}
    (h : ¬(x.length = u.length ∧ y.length = v.length)) : C.count f x y = 0 :=
  of_not_not fun h' => h (C.length_eq f h')

theorem count_whiskerLeft_congr (s : Bool) {u v : List Bool} {f f' : strands.obj u ⟶ strands.obj v}
    (h : ∀ x y, C.count f x y = C.count f' x y) (x y : List S) :
    C.count (u := s :: u) (v := s :: v) (strands.X s ◁ f) x y =
      C.count (u := s :: u) (v := s :: v) (strands.X s ◁ f') x y := by
  classical
  match x, y with
  | [], _ => exact (C.count_eq_zero _ (by simp)).trans (C.count_eq_zero _ (by simp)).symm
  | _ :: _, [] => exact (C.count_eq_zero _ (by simp)).trans (C.count_eq_zero _ (by simp)).symm
  | _ :: _, _ :: _ => rw [C.count_whiskerLeft, C.count_whiskerLeft, h]

variable {C}

theorem sends_id {u : List Bool} {x : List S} (hx : x.length = u.length) :
    C.Sends (𝟙 (strands.obj u)) x x := by
  classical
  refine ⟨by rw [C.count_id hx, if_pos rfl], fun y hy => ?_⟩
  rw [C.count_id hx] at hy
  exact (of_not_not fun h => hy (if_neg h)).symm

theorem Sends.count_comp {u v w : List Bool} {f : strands.obj u ⟶ strands.obj v} {x y : List S}
    (h : C.Sends f x y) (g : strands.obj v ⟶ strands.obj w) (z : List S) :
    C.count (f ≫ g) x z = C.count g y z := by
  rw [C.count_comp, finsum_eq_single _ y fun y' hy' => ?_, h.1, one_mul]
  rw [of_not_not fun h' => hy' (h.2 y' h'), zero_mul]

theorem Sends.comp {u v w : List Bool} {f : strands.obj u ⟶ strands.obj v}
    {g : strands.obj v ⟶ strands.obj w} {x y z : List S} (hf : C.Sends f x y) (hg : C.Sends g y z) :
    C.Sends (f ≫ g) x z :=
  ⟨(hf.count_comp g z).trans hg.1, fun z' h => hg.2 z' (by rwa [← hf.count_comp])⟩

theorem exists_cons {s : Bool} {u v : List Bool} (f : strands.obj u ⟶ strands.obj (s :: v))
    {x y : List S} (h : C.count (v := s :: v) f x y ≠ 0) : ∃ a z, y = a :: z :=
  List.exists_cons_of_length_eq_add_one (C.length_eq (v := s :: v) f h).2

theorem Sends.whiskerLeft (s : Bool) {u v : List Bool} {f : strands.obj u ⟶ strands.obj v}
    {x y : List S} (h : C.Sends f x y) (a : S) :
    C.Sends (u := s :: u) (v := s :: v) (strands.X s ◁ f) (a :: x) (a :: y) := by
  classical
  refine ⟨by rw [C.count_whiskerLeft, if_pos rfl, h.1], fun z hz => ?_⟩
  obtain ⟨b, z, rfl⟩ := exists_cons (s := s) (u := s :: u) _ hz
  rw [C.count_whiskerLeft] at hz
  obtain ⟨rfl, hz'⟩ := ite_ne_right_iff.1 hz
  rw [h.2 z hz']

theorem sends_exch (s t : Bool) {u : List Bool} (a b : S) {x : List S} (hx : x.length = u.length) :
    C.Sends (u := s :: t :: u) (v := t :: s :: u)
      (exch (strands.X s) (strands.X t) (strands.obj u)) (a :: b :: x) (b :: a :: x) := by
  classical
  refine ⟨by rw [C.count_exch s t a b hx, if_pos rfl], fun y hy => ?_⟩
  rw [C.count_exch s t a b hx] at hy
  exact (ite_ne_right_iff.1 hy).1

/-- The colours of a letter that moves to its place. -/
theorem sends_ins {t : Bool} {w u : List Bool} (i : Ins t w u) (b : S) {y : List S}
    (hy : y.length = w.length) :
    C.Sends (u := t :: w) (strands.ins i) (b :: y) (y.insertIdx i.pos b) := by
  induction i generalizing y with
  | here w => exact sends_id (u := t :: w) (by simp [hy])
  | @there a w u i ih =>
    obtain _ | ⟨c, y⟩ := y
    · simp at hy
    have hy' : y.length = w.length := by simpa using hy
    exact (sends_exch t a b c hy').comp (u := t :: a :: w) (v := a :: t :: w) (w := a :: u)
      ((ih hy').whiskerLeft a c)

/-- If only the colouring `y` is sent to `z`, then the colourings of a composite are those with
`y` in between. -/
theorem count_comp_eq {u v w : List Bool} (f : strands.obj u ⟶ strands.obj v)
    {g : strands.obj v ⟶ strands.obj w} (x : List S) {y z : List S} (h : C.count g y z = 1)
    (h' : ∀ y', C.count g y' z ≠ 0 → y' = y) : C.count (f ≫ g) x z = C.count f x y := by
  rw [C.count_comp, finsum_eq_single _ y fun y' hy' => ?_, h, mul_one]
  rw [of_not_not fun h'' => hy' (h' y' h''), mul_zero]

theorem exists_cons_cons {s t : Bool} {u v : List Bool}
    (f : strands.obj u ⟶ strands.obj (s :: t :: v)) {x y : List S}
    (h : C.count (v := s :: t :: v) f x y ≠ 0) :
    ∃ a b z, y = a :: b :: z ∧ z.length = v.length := by
  have h' := (C.length_eq (v := s :: t :: v) f h).2
  match y, h' with
  | a :: b :: z, h' => exact ⟨a, b, z, rfl, by simpa using h'⟩

theorem count_comp_exch {s t : Bool} {u v : List Bool}
    (f : strands.obj v ⟶ strands.obj (s :: t :: u)) (x : List S) (a b : S) {y : List S}
    (hy : y.length = u.length) :
    C.count (u := v) (v := t :: s :: u) (f ≫ exch (strands.X s) (strands.X t) (strands.obj u)) x
      (b :: a :: y) = C.count (v := s :: t :: u) f x (a :: b :: y) := by
  refine count_comp_eq (v := s :: t :: u) (w := t :: s :: u) f x (sends_exch s t a b hy).1 ?_
  intro z hz
  have h' := (C.length_eq (u := s :: t :: u) (v := t :: s :: u) _ hz).1
  match z, h' with
  | c :: d :: z, h' =>
    have := (sends_exch s t c d (by simpa using h')).2 _ hz
    simp_all

theorem sign_smul_sign_smul (s : Bool) (a : S) : sign s • sign s • a = a := by
  rw [smul_smul, Int.units_mul_self, one_smul]

theorem count_cup {s t : Bool} (h : s ≠ t) {u : List Bool} {x : List S} (hx : x.length = u.length) :
    (∀ a : S, C.count (u := u) (v := s :: t :: u) (front (strands.cup h) (strands.obj u)) x
      (a :: sign s • a :: x) = 1) ∧
    ∀ y, C.count (u := u) (v := s :: t :: u) (front (strands.cup h) (strands.obj u)) x y ≠ 0 →
      ∃ a : S, y = a :: sign s • a :: x := by
  classical
  refine ⟨fun a => by rw [C.count_front h hx]; exact if_pos ⟨rfl, rfl⟩, fun y hy => ?_⟩
  obtain ⟨a, b, y, rfl, -⟩ := exists_cons_cons (s := s) (t := t) (u := u) _ hy
  rw [C.count_front h hx] at hy
  obtain ⟨⟨rfl, rfl⟩, -⟩ := ite_ne_right_iff.1 hy
  exact ⟨a, rfl⟩

/-- The colourings of a cup with turns. -/
theorem count_cups {s t : Bool} (h : s ≠ t) (e : Bool) {u : List Bool} {x : List S}
    (hx : x.length = u.length) :
    (∀ a : S, C.count (u := u) (v := s :: t :: u) (front (strands.cups h e) (strands.obj u)) x
      (a :: sign (xor s e) • a :: x) = 1) ∧
    ∀ y, C.count (u := u) (v := s :: t :: u) (front (strands.cups h e) (strands.obj u)) x y ≠ 0 →
      ∃ a : S, y = a :: sign (xor s e) • a :: x := by
  cases e with
  | false =>
    rw [Strands.cups, Strands.cups_false, Bool.xor_false]
    exact count_cup h hx
  | true =>
    have h1 := strands.cups_braiding h.symm false
    rw [Bool.not_false, Strands.cups, Strands.cups_false] at h1
    rw [← h1, ← Strands.front_exch_self]
    obtain ⟨h2, h3⟩ := count_cup (C := C) h.symm hx
    obtain rfl : t = !s := by revert h; cases s <;> cases t <;> simp
    rw [Bool.xor_true]
    refine ⟨fun a => ?_, fun y hy => ?_⟩
    · refine (count_comp_exch (s := !s) (t := s) _ x _ a hx).trans ?_
      have := h2 (sign (!s) • a)
      rwa [sign_smul_sign_smul] at this
    · obtain ⟨a, b, y, rfl, hy'⟩ := exists_cons_cons (s := s) (t := !s) (u := u) _ hy
      replace hy : C.count (u := u) (v := (!s) :: s :: u) _ x (b :: a :: y) ≠ 0 :=
        (count_comp_exch (s := !s) (t := s) _ x b a hy').symm.trans_ne hy
      obtain ⟨c, hc⟩ := h3 _ hy
      simp only [List.cons.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact ⟨_, by rw [sign_smul_sign_smul]⟩

/-- A cup with a morphism beside its first strand. -/
theorem count_cups_comp {s t : Bool} (h : s ≠ t) (e : Bool) {u v : List Bool}
    (g : strands.obj (t :: u) ⟶ strands.obj v) {x : List S} (hx : x.length = u.length) (a : S)
    (z : List S) :
    C.count (u := u) (v := s :: v) (front (strands.cups h e) (strands.obj u) ≫ strands.X s ◁ g) x
      (a :: z) = C.count (u := t :: u) g (sign (xor s e) • a :: x) z := by
  classical
  obtain ⟨h1, h2⟩ := count_cups (C := C) h e hx
  refine (C.count_comp (u := u) (v := s :: t :: u) (w := s :: v) _ _ x (a :: z)).trans ?_
  rw [finsum_eq_single _ (a :: sign (xor s e) • a :: x) fun y hy => ?_, h1, one_mul,
    C.count_whiskerLeft s (u := t :: u), if_pos rfl]
  by_contra h3
  obtain ⟨b, rfl⟩ := h2 y (left_ne_zero_of_mul h3)
  have h4 := right_ne_zero_of_mul h3
  rw [C.count_whiskerLeft s (u := t :: u)] at h4
  obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 h4
  exact hy rfl

/-- The colourings of a cap. -/
theorem count_cap {s t : Bool} (h : s ≠ t) {u : List Bool} {x : List S} (hx : x.length = u.length)
    (a b : S) (y : List S) :
    C.count (u := s :: t :: u) (v := u) (close (strands.cap h) (strands.obj u)) (a :: b :: x) y =
      C.count (𝟙 (strands.obj (t :: u))) (b :: x) (sign t • a :: y) := by
  have h1 := count_cups_comp (C := C) h.symm false (u := t :: u) (v := u)
    (close (strands.cap h) (strands.obj u)) (x := b :: x) (by simpa using hx) (sign t • a) y
  rw [Bool.xor_false, sign_smul_sign_smul, Strands.cups, Strands.cups_false] at h1
  rw [← h1]
  exact congrArg (fun f => C.count (u := t :: u) (v := t :: u) f (b :: x) (sign t • a :: y))
    (strands.front_close h.symm (strands.obj u))

theorem sends_cap {s t : Bool} (h : s ≠ t) {u : List Bool} {x : List S} (hx : x.length = u.length)
    (a : S) : C.Sends (u := s :: t :: u) (v := u) (close (strands.cap h) (strands.obj u))
      (a :: sign t • a :: x) x := by
  have h1 := sends_id (C := C) (u := t :: u) (x := sign t • a :: x) (by simpa using hx)
  refine ⟨(count_cap h hx _ _ _).trans h1.1, fun y hy => ?_⟩
  rw [count_cap h hx] at hy
  exact (List.cons.inj (h1.2 _ hy)).2

theorem eq_of_count_cap {s t : Bool} (h : s ≠ t) {u : List Bool} {x : List S}
    (hx : x.length = u.length) {a b : S} {y : List S}
    (hy : C.count (u := s :: t :: u) (v := u) (close (strands.cap h) (strands.obj u)) (a :: b :: x)
      y ≠ 0) : b = sign t • a := by
  rw [count_cap h hx] at hy
  exact (List.cons.inj ((sends_id (C := C) (u := t :: u) (x := b :: x) (by simpa using hx)).2 _
    hy)).1.symm

theorem count_comp_ins {t : Bool} {w u v : List Bool} (i : Ins t w u)
    (f : strands.obj v ⟶ strands.obj (t :: w)) (x : List S) (b : S) {y : List S}
    (hy : y.length = w.length) :
    C.count (u := v) (v := u) (f ≫ strands.ins i) x (y.insertIdx i.pos b) =
      C.count (v := t :: w) f x (b :: y) := by
  refine count_comp_eq (v := t :: w) f x (sends_ins i b hy).1 fun z hz => ?_
  obtain ⟨c, z, rfl⟩ := List.exists_cons_of_length_eq_add_one
    (C.length_eq (u := t :: w) _ hz).1
  have hz' : z.length = w.length := by simpa using (C.length_eq (u := t :: w) _ hz).1
  have h1 := (sends_ins i c hz').2 _ hz
  obtain rfl : y = z := by simpa using congrArg (List.eraseIdx · i.pos) h1
  have h2 := congrArg (·[i.pos]?) h1
  simp only [List.getElem?_insertIdx_self, hy, i.pos_le, if_true, Option.some.injEq] at h2
  rw [h2]

/-- The colourings of an arc in front of a code. -/
theorem count_arc {s t : Bool} (h : s ≠ t) (e : Bool) {w u : List Bool} (i : Ins t w u)
    (c : Code w) (a b : S) {y : List S} (hy : y.length = w.length)
    [Decidable (sign (xor s e) • a = b)] :
    C.count (u := []) (v := s :: u) (strands.val (.arc h e i c)) [] (a :: y.insertIdx i.pos b) =
      if sign (xor s e) • a = b then C.count (u := []) (strands.val c) [] y else 0 := by
  have h1 : strands.val (.arc h e i c) = front (strands.cups h e) (strands.obj []) ≫
      strands.X s ◁ (strands.X t ◁ strands.val c ≫ strands.ins i) := by
    rw [Strands.val, front_natural_assoc, MonoidalCategory.whiskerLeft_comp]
  rw [h1, count_cups_comp (C := C) (u := []) (v := u) h e _ (x := []) rfl]
  refine (count_comp_ins (v := [t]) i (strands.X t ◁ strands.val c) [sign (xor s e) • a] b
    hy).trans ?_
  exact C.count_whiskerLeft t (u := []) (v := w) (strands.val c) (sign (xor s e) • a) b [] y

theorem count_cups_comp' {s t : Bool} (h : s ≠ t) (e : Bool) {u v : List Bool}
    (g : strands.obj (s :: t :: u) ⟶ strands.obj v) {x : List S} (hx : x.length = u.length)
    (z : List S) :
    C.count (u := u) (v := v) (front (strands.cups h e) (strands.obj u) ≫ g) x z =
      ∑ᶠ a, C.count (u := s :: t :: u) g (a :: sign (xor s e) • a :: x) z := by
  obtain ⟨h1, h2⟩ := count_cups (C := C) h e hx
  refine (C.count_comp (u := u) (v := s :: t :: u) (w := v) _ _ x z).trans ?_
  have h3 : Function.Injective fun a : S => a :: sign (xor s e) • a :: x :=
    fun a b hab => (List.cons.inj hab).1
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ _ (Set.range fun a : S =>
    a :: sign (xor s e) • a :: x), finsum_mem_range h3]
  · exact finsum_congr fun a => by rw [h1, one_mul]
  · ext y
    simp only [Set.univ_inter, Function.mem_support, Set.mem_inter_iff, Set.mem_range,
      iff_and_self]
    intro hy
    obtain ⟨a, rfl⟩ := h2 y (left_ne_zero_of_mul hy)
    exact ⟨a, rfl⟩

/-- The colourings of a circle. -/
theorem count_circle [Finite S] (e : Bool) :
    C.count (u := []) (v := []) (strands.circle e) [] [] = Nat.card {a : S // sign e • a = a} := by
  classical
  have h1 := Strands.comp_front_close (U := 𝟙_ SymCat) (strands.cups Bool.false_ne_true e)
    (strands.cap Bool.false_ne_true) (𝟙 _)
  rw [Category.id_comp, Category.comp_id] at h1
  rw [Strands.circle, ← h1]
  refine (count_cups_comp' (C := C) (u := []) (v := []) Bool.false_ne_true e _ rfl []).trans ?_
  have h2 : ∀ a : S, C.count (u := [false, true]) (v := [])
      (close (strands.cap Bool.false_ne_true) (strands.obj [])) [a, sign (xor false e) • a] [] =
        if sign e • a = a then 1 else 0 := by
    intro a
    rw [Bool.false_xor]
    split_ifs with ha
    · have := (sends_cap (C := C) Bool.false_ne_true (u := []) (x := []) rfl a).1
      rwa [show sign true • a = sign e • a from (one_smul _ a).trans ha.symm] at this
    · by_contra h3
      exact ha ((eq_of_count_cap (C := C) Bool.false_ne_true (u := []) rfl h3).trans (one_smul _ a))
  refine (finsum_congr h2).trans ?_
  have := Fintype.ofFinite S
  rw [finsum_eq_sum_of_fintype, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem count_circles [Finite S] (m n : ℕ) :
    C.count (u := []) (v := []) (strands.circles m n) [] [] =
      Nat.card {a : S // sign false • a = a} ^ m * Nat.card {a : S // sign true • a = a} ^ n := by
  have key : ∀ (e : Bool) (f : 𝟙_ SymCat ⟶ 𝟙_ SymCat),
      C.count (u := []) (v := []) (strands.circle e ≫ f) [] [] =
        Nat.card {a : S // sign e • a = a} * C.count (u := []) (v := []) f [] [] := by
    intro e f
    refine (C.count_comp (u := []) (v := []) (w := []) _ _ [] []).trans ?_
    rw [finsum_eq_single _ [] fun y hy => ?_, count_circle]
    by_contra h
    exact hy (List.length_eq_zero_iff.1 (C.length_eq (u := []) (v := []) _
      (left_ne_zero_of_mul h)).2)
  induction m with
  | zero =>
    induction n with
    | zero => exact (sends_id (C := C) (u := []) (x := []) rfl).1
    | succ n ih => rw [Strands.circles_succ', key, ih, pow_succ']; ring
  | succ m ih => rw [Strands.circles_succ, key, ih, pow_succ', mul_assoc]

end TangleB.SymCat.Counts
