/-
Closures of virtual braids up to virtual moves.
-/
import Canon.Lemmas.Virtual.Word.Monoid
import Canon.Lemmas.Virtual.Word.Moves
import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Closures of virtual braids up to virtual moves

The closure of a virtual braid depends, up to isotopies and virtual moves, on its class modulo the
relations with virtual crossings alone.  It is the same for a product and for the product in the
other order, and a virtual crossing with one further strand can be left out.

## Main definitions and results

* `Virtual.DetourClass`: virtual link diagrams up to isotopies and virtual moves.
* `Virtual.WordMonoid`: words of virtual braids modulo the relations with virtual crossings alone.
* `Virtual.WordMonoid.closure`: the closure of a class of words.
* `Virtual.WordMonoid.closure_mul_comm`, `Virtual.WordMonoid.closure_lift_mul_letter`: its two
  properties.
-/

open Equiv Braid.BraidGroup

namespace Virtual

/-- Virtual link diagrams up to isotopies and virtual moves. -/
abbrev DetourClass : Type :=
  Quot fun X Y : OrientedDiagram => X.IsPlanarIsotopic Y ∨ X.IsVirtualMove Y

/-- Two diagrams are in one class exactly if such moves join them. -/
theorem mk_eq_mk_iff {X Y : OrientedDiagram} :
    (Quot.mk _ X : DetourClass) = Quot.mk _ Y ↔ X.DetourEquivalent Y :=
  Quot.eq

/-- The relations between the letters of virtual braids with virtual crossings alone: distant
letters commute, a virtual crossing is its own inverse, and a letter slides past two virtual
crossings. -/
inductive LetterRel (n : ℕ) :
    FreeMonoid (Fin (n - 1) × Option Bool) → FreeMonoid (Fin (n - 1) × Option Bool) → Prop
  | far (i j : Fin (n - 1)) (h : i.val + 1 < j.val) (x y : Option Bool) :
      LetterRel n (FreeMonoid.ofList [(i, x), (j, y)]) (FreeMonoid.ofList [(j, y), (i, x)])
  | cancel (i : Fin (n - 1)) : LetterRel n (FreeMonoid.ofList [(i, none), (i, none)]) 1
  | slide (i j : Fin (n - 1)) (h : i.val + 1 = j.val) (x : Option Bool) :
      LetterRel n (FreeMonoid.ofList [(i, none), (j, none), (i, x)])
        (FreeMonoid.ofList [(j, x), (i, none), (j, none)])

/-- The words of virtual braids modulo the relations with virtual crossings alone. -/
abbrev WordMonoid (n : ℕ) : Type :=
  PresentedMonoid (LetterRel n)

namespace WordMonoid

variable {n : ℕ}

/-- Related words have the same class. -/
theorem mk_eq_of_rel {a b : FreeMonoid (Fin (n - 1) × Option Bool)} (h : LetterRel n a b) :
    PresentedMonoid.mk (LetterRel n) a = PresentedMonoid.mk (LetterRel n) b :=
  (Con.eq (conGen (LetterRel n))).2 (ConGen.Rel.of _ _ h)

/-- The class of a letter. -/
def letter (i : Fin (n - 1)) (x : Option Bool) : WordMonoid n :=
  PresentedMonoid.mk (LetterRel n) (FreeMonoid.ofList [(i, x)])

/-- Distant letters commute. -/
theorem letter_comm (i j : Fin (n - 1)) (h : i.val + 1 < j.val) (x y : Option Bool) :
    letter i x * letter j y = letter j y * letter i x :=
  mk_eq_of_rel (LetterRel.far i j h x y)

/-- A virtual crossing is its own inverse. -/
theorem letter_mul_self (i : Fin (n - 1)) : letter i none * letter i none = 1 :=
  mk_eq_of_rel (LetterRel.cancel i)

/-- A letter slides past two virtual crossings. -/
theorem letter_slide (i j : Fin (n - 1)) (h : i.val + 1 = j.val) (x : Option Bool) :
    letter i none * letter j none * letter i x = letter j x * letter i none * letter j none :=
  mk_eq_of_rel (LetterRel.slide i j h x)

section Presentation

variable {M : Type*} [Monoid M]

/-- The relations of the adjacent transpositions, for the first `m` members of a sequence. -/
private structure IsCoxeter (p : ℕ → M) (m : ℕ) : Prop where
  sq : ∀ i, i < m → p i * p i = 1
  far : ∀ i j, i + 1 < j → j < m → p i * p j = p j * p i
  braid : ∀ i, i + 1 < m → p i * p (i + 1) * p i = p (i + 1) * p i * p (i + 1)

/-- The product of `p m`, `p (m - 1)` and so on, with `j` factors. -/
private def descend (p : ℕ → M) (m : ℕ) : ℕ → M
  | 0 => 1
  | j + 1 => descend p m j * p (m - j)

private theorem descend_succ (p : ℕ → M) (m j : ℕ) :
    descend p m (j + 1) = descend p m j * p (m - j) :=
  rfl

private theorem commute_descend {p : ℕ → M} {m : ℕ} (h : IsCoxeter p (m + 1)) {i : ℕ} (j : ℕ)
    (hj : i + j < m) : Commute (descend p m j) (p i) := by
  induction j with
  | zero => exact Commute.one_left _
  | succ j ih =>
    have h1 : Commute (p (m - j)) (p i) := (h.far i (m - j) (by omega) (by omega)).symm
    exact (ih (by omega)).mul_left h1

private theorem descend_mul {p : ℕ → M} {m : ℕ} (h : IsCoxeter p (m + 1)) {i : ℕ} (hi : i < m)
    (j : ℕ) (hj : m < i + j) (hm : j ≤ m + 1) :
    descend p m j * p (i + 1) = p i * descend p m j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h1 : m < i + j
    · have h2 : p (m - j) * p (i + 1) = p (i + 1) * p (m - j) :=
        h.far (m - j) (i + 1) (by omega) (by omega)
      rw [descend_succ, mul_assoc, h2, ← mul_assoc, ih h1 (by omega), mul_assoc]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain rfl : m = i + k + 1 := by omega
      have e1 : i + k + 1 - k = i + 1 := by omega
      have e2 : i + k + 1 - (k + 1) = i := by omega
      have hc : descend p (i + k + 1) k * p i = p i * descend p (i + k + 1) k :=
        (commute_descend h k (by omega)).eq
      rw [descend_succ, descend_succ, e1, e2]
      calc descend p (i + k + 1) k * p (i + 1) * p i * p (i + 1)
          = descend p (i + k + 1) k * (p (i + 1) * p i * p (i + 1)) := by simp only [mul_assoc]
        _ = descend p (i + k + 1) k * (p i * p (i + 1) * p i) := by rw [h.braid i (by omega)]
        _ = descend p (i + k + 1) k * p i * (p (i + 1) * p i) := by simp only [mul_assoc]
        _ = p i * (descend p (i + k + 1) k * p (i + 1) * p i) := by
          rw [hc]
          simp only [mul_assoc]

private theorem exists_normal {p : ℕ → M} {m : ℕ} (h : IsCoxeter p (m + 1)) (w : List ℕ)
    (hw : ∀ i ∈ w, i < m + 1) :
    ∃ u : List ℕ, (∀ i ∈ u, i < m) ∧
      ∃ j, j ≤ m + 1 ∧ (w.map p).prod = (u.map p).prod * descend p m j := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], by simp, 0, by omega, by simp [descend]⟩
  | append_singleton w i ih =>
    obtain ⟨u, hu, j, hj, e⟩ := ih fun k hk => hw k (List.mem_append_left _ hk)
    have hi : i < m + 1 := hw i (by simp)
    have e' : ((w ++ [i]).map p).prod = (u.map p).prod * (descend p m j * p i) := by
      simp [e, mul_assoc]
    have step : ∀ a, a < m → descend p m j * p i = p a * descend p m j →
        ∃ u : List ℕ, (∀ i ∈ u, i < m) ∧
          ∃ j, j ≤ m + 1 ∧ ((w ++ [i]).map p).prod = (u.map p).prod * descend p m j := by
      intro a ha ea
      refine ⟨u ++ [a], fun k hk => ?_, j, hj, ?_⟩
      · rcases List.mem_append.1 hk with hk | hk
        · exact hu k hk
        · rw [List.mem_singleton.1 hk]
          exact ha
      · rw [e', ea]
        simp [mul_assoc]
    rcases Nat.lt_trichotomy (i + j) m with h1 | h1 | h1
    · exact step i (by omega) (commute_descend h j h1).eq
    · exact ⟨u, hu, j + 1, by omega, by rw [e', descend_succ, show m - j = i by omega]⟩
    · by_cases h2 : i + j = m + 1
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        exact ⟨u, hu, k, by omega, by
          rw [e', descend_succ, show m - k = i by omega, mul_assoc (descend p m k), h.sq i hi,
            mul_one]⟩
      · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
        exact step a (by omega) (descend_mul h (by omega) j (by omega) hj)

private theorem prod_apply_last {p : ℕ → M × Perm ℕ} (hp : ∀ i, (p i).2 = Equiv.swap i (i + 1))
    {m : ℕ} (u : List ℕ) (hu : ∀ i ∈ u, i < m) : (u.map p).prod.2 (m + 1) = m + 1 := by
  induction u with
  | nil => simp
  | cons i u ih =>
    have hi : i < m := hu i (by simp)
    rw [List.map_cons, List.prod_cons, Prod.snd_mul, Perm.mul_apply,
      ih fun k hk => hu k (List.mem_cons_of_mem _ hk), hp]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

private theorem descend_apply {p : ℕ → M × Perm ℕ} (hp : ∀ i, (p i).2 = Equiv.swap i (i + 1))
    {m : ℕ} (j : ℕ) (hj : j ≤ m + 1) : (descend p m j).2 (m + 1 - j) = m + 1 := by
  induction j with
  | zero => simp [descend]
  | succ j ih =>
    rw [descend_succ, Prod.snd_mul, Perm.mul_apply, hp, show m + 1 - (j + 1) = m - j by omega,
      Equiv.swap_apply_left, show m - j + 1 = m + 1 - j by omega]
    exact ih (by omega)

private theorem prod_eq_of_snd_eq {p : ℕ → M × Perm ℕ}
    (hp : ∀ i, (p i).2 = Equiv.swap i (i + 1)) (m : ℕ) (h : IsCoxeter p m) (w w' : List ℕ)
    (hw : ∀ i ∈ w, i < m) (hw' : ∀ i ∈ w', i < m)
    (e : (w.map p).prod.2 = (w'.map p).prod.2) : (w.map p).prod = (w'.map p).prod := by
  induction m generalizing w w' with
  | zero =>
    have hnil : ∀ u : List ℕ, (∀ i ∈ u, i < 0) → u = [] := fun u hu => by
      cases u with
      | nil => rfl
      | cons i u => exact absurd (hu i (by simp)) (Nat.not_lt_zero i)
    rw [hnil w hw, hnil w' hw']
  | succ m ih =>
    obtain ⟨u, hu, j, hj, eu⟩ := exists_normal h w hw
    obtain ⟨u', hu', j', hj', eu'⟩ := exists_normal h w' hw'
    rw [eu, eu'] at e
    rw [eu, eu']
    have e0 : (u.map p).prod.2 * (descend p m j).2 = (u'.map p).prod.2 * (descend p m j').2 := e
    have hjj : j = j' := by
      have e1 : (u.map p).prod.2 ((descend p m j).2 (m + 1 - j)) =
          (u'.map p).prod.2 ((descend p m j').2 (m + 1 - j)) :=
        DFunLike.congr_fun e0 (m + 1 - j)
      rw [descend_apply hp j hj, prod_apply_last hp u hu] at e1
      have e2 : (u'.map p).prod.2 ((descend p m j').2 (m + 1 - j')) = m + 1 := by
        rw [descend_apply hp j' hj', prod_apply_last hp u' hu']
      have e3 : m + 1 - j = m + 1 - j' :=
        (descend p m j').2.injective ((u'.map p).prod.2.injective (e1.symm.trans e2.symm))
      omega
    subst hjj
    have h' : IsCoxeter p m :=
      ⟨fun i hi => h.sq i (by omega), fun i j hij hj => h.far i j hij (by omega),
        fun i hi => h.braid i (by omega)⟩
    rw [ih h' u u' hu hu' (mul_right_cancel e0)]

end Presentation

private theorem mul_swap_eq (f : Perm ℕ) (x y : ℕ) :
    f * Equiv.swap x y = Equiv.swap (f x) (f y) * f :=
  Equiv.ext fun z => f.injective.map_swap x y z

private theorem swap_far {i j : ℕ} (h : i + 1 < j) :
    Equiv.swap i (i + 1) * Equiv.swap j (j + 1) =
      Equiv.swap j (j + 1) * Equiv.swap i (i + 1) := by
  have e1 : Equiv.swap i (i + 1) j = j :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e2 : Equiv.swap i (i + 1) (j + 1) = j + 1 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [mul_swap_eq (Equiv.swap i (i + 1)) j (j + 1), e1, e2]

private theorem swap_braid (i : ℕ) :
    Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 1 + 1) * Equiv.swap i (i + 1) =
      Equiv.swap (i + 1) (i + 1 + 1) * Equiv.swap i (i + 1) *
        Equiv.swap (i + 1) (i + 1 + 1) := by
  have e1 : (Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 1 + 1)) i = i + 1 := by
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (show i ≠ i + 1 by omega)
      (show i ≠ i + 1 + 1 by omega), Equiv.swap_apply_left]
  have e2 : (Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 1 + 1)) (i + 1) = i + 1 + 1 := by
    rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
      (show i + 1 + 1 ≠ i by omega) (show i + 1 + 1 ≠ i + 1 by omega)]
  rw [mul_swap_eq (Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 1 + 1)) i (i + 1), e1, e2,
    mul_assoc]

/-- A virtual crossing together with its transposition. -/
private noncomputable def gen (n i : ℕ) : WordMonoid n × Perm ℕ :=
  (if h : i < n - 1 then letter ⟨i, h⟩ none else 1, Equiv.swap i (i + 1))

private theorem gen_eq {i : ℕ} (h : i < n - 1) :
    gen n i = (letter ⟨i, h⟩ none, Equiv.swap i (i + 1)) := by
  rw [gen, dif_pos h]

private theorem isCoxeter_gen (n : ℕ) : IsCoxeter (gen n) (n - 1) where
  sq i hi := by
    rw [gen_eq hi]
    exact Prod.ext (letter_mul_self ⟨i, hi⟩) (Equiv.swap_mul_self i (i + 1))
  far i j hij hj := by
    have hi : i < n - 1 := by omega
    rw [gen_eq hi, gen_eq hj]
    exact Prod.ext (letter_comm ⟨i, hi⟩ ⟨j, hj⟩ hij none none) (swap_far hij)
  braid i hi := by
    have hi' : i < n - 1 := by omega
    rw [gen_eq hi', gen_eq hi]
    exact Prod.ext (letter_slide ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl none) (swap_braid i)

/-- The permutations of the positions as permutations of the natural numbers. -/
private noncomputable def extend (n : ℕ) : Perm (Fin n) →* Perm ℕ :=
  Perm.viaEmbeddingHom Fin.valEmbedding

private theorem extend_swap (a b : Fin n) :
    extend n (Equiv.swap a b) = Equiv.swap a.val b.val := by
  refine Equiv.ext fun x => ?_
  by_cases hx : x < n
  · exact (Perm.viaEmbedding_apply (Equiv.swap a b) Fin.valEmbedding ⟨x, hx⟩).trans
      (Fin.val_injective.map_swap a b ⟨x, hx⟩)
  · have ha : x ≠ a.val := fun h => hx (h ▸ a.isLt)
    have hb : x ≠ b.val := fun h => hx (h ▸ b.isLt)
    refine (Perm.viaEmbedding_apply_of_notMem (Equiv.swap a b) Fin.valEmbedding x ?_).trans
      (Equiv.swap_apply_of_ne_of_ne ha hb).symm
    rintro ⟨y, rfl⟩
    exact hx y.isLt

/-- A word in the adjacent transpositions for a permutation. -/
private structure IsWord (w : List ℕ) (s : Perm (Fin n)) : Prop where
  lt : ∀ i ∈ w, i < n - 1
  eq : (w.map (gen n)).prod.2 = extend n s

private theorem isWord_nil : IsWord [] (1 : Perm (Fin n)) :=
  ⟨by simp, (map_one (extend n)).symm⟩

private theorem isWord_append {w w' : List ℕ} {s t : Perm (Fin n)} (h : IsWord w s)
    (h' : IsWord w' t) : IsWord (w ++ w') (s * t) :=
  ⟨fun i hi => (List.mem_append.1 hi).elim (h.lt i) (h'.lt i), by
    rw [List.map_append, List.prod_append, Prod.snd_mul, h.eq, h'.eq, map_mul]⟩

private theorem isWord_single {m : ℕ} (i : Fin m) :
    IsWord [i.val] (Equiv.swap i.castSucc i.succ) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [List.mem_singleton.1 hk]
    exact i.isLt
  · rw [List.map_cons, List.map_nil, List.prod_singleton]
    exact (extend_swap i.castSucc i.succ).symm

private theorem isWord_unique {w w' : List ℕ} {s : Perm (Fin n)} (h : IsWord w s)
    (h' : IsWord w' s) : (w.map (gen n)).prod = (w'.map (gen n)).prod :=
  prod_eq_of_snd_eq (fun _ => rfl) (n - 1) (isCoxeter_gen n) w w' h.lt h'.lt
    (h.eq.trans h'.eq.symm)

private theorem exists_isWord (s : Perm (Fin n)) : ∃ w : List ℕ, IsWord w s := by
  cases n with
  | zero =>
    rw [Subsingleton.elim s 1]
    exact ⟨[], isWord_nil⟩
  | succ m =>
    have hs : s ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ m]
      exact Submonoid.mem_top s
    induction hs using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨_, isWord_single i⟩
    | one => exact ⟨[], isWord_nil⟩
    | mul _ _ _ _ h h' =>
      obtain ⟨w, hw⟩ := h
      obtain ⟨w', hw'⟩ := h'
      exact ⟨_, isWord_append hw hw'⟩

/-- The permutations of the positions, as classes of words in the virtual crossings. -/
noncomputable def perm (n : ℕ) : Perm (Fin n) →* WordMonoid n where
  toFun s := ((exists_isWord s).choose.map (gen n)).prod.1
  map_one' :=
    (congrArg Prod.fst (isWord_unique (exists_isWord (1 : Perm (Fin n))).choose_spec
      isWord_nil)).trans rfl
  map_mul' s t :=
    (congrArg Prod.fst (isWord_unique (exists_isWord (s * t)).choose_spec
      (isWord_append (exists_isWord s).choose_spec (exists_isWord t).choose_spec))).trans (by
        rw [List.map_append, List.prod_append, Prod.fst_mul])

/-- An adjacent transposition is a virtual crossing. -/
theorem perm_swap (m : ℕ) (i : Fin m) :
    perm (m + 1) (Equiv.swap i.castSucc i.succ) = letter (n := m + 1) i none := by
  have e := congrArg Prod.fst (isWord_unique
    (exists_isWord (Equiv.swap i.castSucc i.succ)).choose_spec (isWord_single i))
  refine Eq.trans e ?_
  rw [List.map_cons, List.map_nil, List.prod_singleton]
  exact (congrArg Prod.fst (gen_eq (n := m + 1) (show i.val < m + 1 - 1 from i.isLt))).trans rfl

/-- Words with the same class have closures that virtual moves join. -/
theorem detourEquivalent_of_mk_eq {u v : BraidWord n}
    (h : PresentedMonoid.mk (LetterRel n) (FreeMonoid.ofList u) =
      PresentedMonoid.mk (LetterRel n) (FreeMonoid.ofList v)) :
    u.closure.DetourEquivalent v.closure := by
  let C : Con (FreeMonoid (Fin (n - 1) × Option Bool)) :=
    { r := fun a b => ∀ u v : BraidWord n, OrientedDiagram.DetourEquivalent
        (BraidWord.closure (u ++ a.toList ++ v)) (BraidWord.closure (u ++ b.toList ++ v))
      iseqv := ⟨fun _ _ _ => .refl _, fun h u v => .symm _ _ (h u v),
        fun h h' u v => .trans _ _ _ (h u v) (h' u v)⟩
      mul' := fun {a b c d} h h' u v => by
        have h1 := h u (c.toList ++ v)
        have h2 := h' (u ++ b.toList) v
        simp only [List.append_assoc, FreeMonoid.toList_mul] at h1 h2 ⊢
        exact .trans _ _ _ h1 h2 }
  have hle : conGen (LetterRel n) ≤ C := Con.conGen_le.2 fun a b hab => by
    refine BraidWord.detourEquivalent_append_append ?_
    cases hab with
    | far i j h x y => exact fun w => BraidWord.detourEquivalent_swap w i j (by omega) x y
    | cancel i =>
      intro w
      change OrientedDiagram.DetourEquivalent _ (BraidWord.closure (w ++ []))
      rw [List.append_nil]
      exact BraidWord.detourEquivalent_cancel w i
    | slide i j h x => exact fun w => BraidWord.detourEquivalent_slide_last w (by omega) x
  have h1 := hle ((Con.eq _).1 h) [] []
  simpa using h1

/-- The closure of a class of words, up to isotopies and virtual moves. -/
def closure (a : WordMonoid n) : DetourClass :=
  Con.liftOn a (fun u => Quot.mk _ (BraidWord.closure u.toList)) fun _ _ h =>
    mk_eq_mk_iff.2 (detourEquivalent_of_mk_eq ((Con.eq _).2 h))

/-- The closure of a word. -/
theorem closure_mk (u : BraidWord n) :
    closure (PresentedMonoid.mk (LetterRel n) (FreeMonoid.ofList u)) = Quot.mk _ u.closure :=
  rfl

/-- The closure of a product does not depend on the order of the factors. -/
theorem closure_mul_comm (a b : WordMonoid n) : closure (a * b) = closure (b * a) := by
  obtain ⟨u, rfl⟩ := PresentedMonoid.surjective_mk a
  obtain ⟨v, rfl⟩ := PresentedMonoid.surjective_mk b
  exact mk_eq_mk_iff.2 (BraidWord.detourEquivalent_append_comm u.toList v.toList)

/-- The words on one more strand. -/
def lift (n : ℕ) : WordMonoid n →* WordMonoid (n + 1) :=
  PresentedMonoid.lift (fun a => letter (a.1.castLE (Nat.sub_le_sub_right n.le_succ 1)) a.2)
    fun a b h => by
      cases h with
      | far i j h x y =>
        exact letter_comm (n := n + 1) (i.castLE (Nat.sub_le_sub_right n.le_succ 1))
          (j.castLE (Nat.sub_le_sub_right n.le_succ 1)) h x y
      | cancel i =>
        exact letter_mul_self (n := n + 1) (i.castLE (Nat.sub_le_sub_right n.le_succ 1))
      | slide i j h x =>
        exact letter_slide (n := n + 1) (i.castLE (Nat.sub_le_sub_right n.le_succ 1))
          (j.castLE (Nat.sub_le_sub_right n.le_succ 1)) h x

/-- The letters of the lifted word. -/
theorem lift_letter (i : Fin (n - 1)) (x : Option Bool) :
    lift n (letter i x) = letter (i.castLE (Nat.sub_le_sub_right n.le_succ 1)) x :=
  rfl

/-- **Virtual stabilisation.** -/
theorem closure_lift_mul_letter (a : WordMonoid n) {i : Fin (n + 1 - 1)} (hi : i.val + 1 = n) :
    closure (lift n a * letter i none) = closure a := by
  obtain ⟨u, rfl⟩ := PresentedMonoid.surjective_mk a
  have h : lift n (PresentedMonoid.mk _ u) = PresentedMonoid.mk (LetterRel (n + 1))
      (FreeMonoid.ofList (BraidWord.lift u.toList)) := by
    induction u using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul a u ih =>
      rw [map_mul, map_mul, ih]
      rfl
  rw [h]
  exact mk_eq_mk_iff.2 (BraidWord.detourEquivalent_stabilise u.toList i hi)

/-- The permutations of the positions, on one more strand. -/
theorem lift_perm {s : Perm (Fin n)} {t : Perm (Fin (n + 1))}
    (h : ∀ p : Fin n, t p.castSucc = (s p).castSucc) : lift n (perm n s) = perm (n + 1) t := by
  have key : ∀ {n : ℕ} {s : Perm (Fin n)} {t : Perm (Fin (n + 1))},
      (∀ p : Fin n, t p.castSucc = (s p).castSucc) →
        Perm.viaEmbeddingHom Fin.castSuccEmb s = t := fun {n s t} h => by
    refine Equiv.ext fun x => ?_
    induction x using Fin.lastCases with
    | last =>
      refine (Perm.viaEmbedding_apply_of_notMem s Fin.castSuccEmb _ ?_).trans ?_
      · rintro ⟨p, hp⟩
        exact Fin.castSucc_ne_last p hp
      · induction hx : t (Fin.last n) using Fin.lastCases with
        | last => rfl
        | cast q =>
          have h' := h (s.symm q)
          rw [apply_symm_apply, ← hx] at h'
          exact absurd (t.injective h') (Fin.castSucc_ne_last _)
    | cast p => exact (Perm.viaEmbedding_apply s Fin.castSuccEmb p).trans (h p).symm
  have hfg : (lift n).comp (perm n) =
      (perm (n + 1)).comp (Perm.viaEmbeddingHom Fin.castSuccEmb) := by
    cases n with
    | zero => exact MonoidHom.ext fun s => by rw [Subsingleton.elim s 1, map_one, map_one]
    | succ n =>
      refine MonoidHom.eq_of_eqOn_denseM (Perm.mclosure_swap_castSucc_succ n) ?_
      rintro _ ⟨i, rfl⟩
      change lift (n + 1) (perm (n + 1) (Equiv.swap i.castSucc i.succ)) =
        perm (n + 2) (Perm.viaEmbeddingHom Fin.castSuccEmb (Equiv.swap i.castSucc i.succ))
      refine (congrArg (lift (n + 1)) (perm_swap n i)).trans
        ((lift_letter (n := n + 1) i none).trans ?_)
      refine (perm_swap (n + 1) i.castSucc).symm.trans ?_
      refine congrArg (perm (n + 2)) (key fun p => ?_).symm
      exact ((Fin.castSucc_injective (n + 1)).map_swap i.castSucc i.succ p).symm
  rw [← key h]
  exact DFunLike.congr_fun hfg s

end WordMonoid

end Virtual
