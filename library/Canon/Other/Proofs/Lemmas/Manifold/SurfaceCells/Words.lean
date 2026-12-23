import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Ring
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Elimination

/-!
# The words of the corners of a site net

Each side between two deep cells, outside a chosen set of sides, is a generator and each corner
in the core a relation, the word of the ring of cells round it. Neighbouring cells then have a
value in the presented group that is multiplicative at every point of the core.
-/

noncomputable section

open Set

namespace Canon.SurfaceCells

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace SiteNet

variable (N : SiteNet V)

/-- A symmetric set of pairs of sites, whose sides are left out of the generators. -/
structure SideSet where
  /-- The pairs. -/
  rel : Fin N.n → Fin N.n → Prop
  symm : ∀ a b, rel a b → rel b a

/-- The corners in the core. -/
abbrev CoreCorner : Type _ := {p : V // N.IsCorner p ∧ p ∈ N.K}

/-- At the corner `p` the side between the cells of `a` and `b` ends, seen counterclockwise from
`a`. -/
def Sense (a b : Fin N.n) (p : V) : Prop :=
  ∃ (hd : N.Deep a) (l : Nb a), l.1 = b ∧ hd.local.IsStop l (hd.coord p)

variable {N} (T : N.SideSet)

/-- The generators: sides between deep cells outside the chosen set. -/
abbrev Arc : Type :=
  {e : Fin N.n × Fin N.n //
    e.1 < e.2 ∧ N.Adj e.1 e.2 ∧ N.Deep e.1 ∧ N.Deep e.2 ∧ ¬ T.rel e.1 e.2}

open scoped Classical in
/-- The word of one step from the cell of `a` to that of `b`. -/
def letter (a b : Fin N.n) : List (Arc T × Bool) :=
  if h : a < b ∧ N.Adj a b ∧ N.Deep a ∧ N.Deep b ∧ ¬ T.rel a b then [(⟨(a, b), h⟩, true)]
  else if h : b < a ∧ N.Adj b a ∧ N.Deep b ∧ N.Deep a ∧ ¬ T.rel b a then [(⟨(b, a), h⟩, false)]
  else []

lemma letter_swap (a b : Fin N.n) : letter T b a = FreeGroup.invRev (letter T a b) := by
  unfold letter
  split_ifs <;> first | rfl | grind

lemma finite_coreCorners : {p | N.IsCorner p ∧ p ∈ N.K}.Finite := by
  refine ((toFinite {i | N.Deep i}).biUnion fun i hi => hi.finite_corners).subset ?_
  intro p hp
  obtain ⟨i, -, -, -, -, -, hpi, -, -⟩ := id hp.1
  exact mem_biUnion (deep_of_mem_cell (near_of_mem hp.2 le_rfl) (by norm_num) hpi) ⟨hpi, hp.1⟩

instance : Finite N.CoreCorner := finite_coreCorners.to_subtype

lemma near_core (p : N.CoreCorner) : N.Near 6 (p : V) := near_of_mem p.2.2 (by norm_num)

lemma exists_oriented_ring (p : N.CoreCorner) :
    ∃ k s, N.IsRing p k s ∧ N.Sense (s 0) (s 1) p := by
  obtain ⟨a, -, -, -, -, -, ha, -, -⟩ := id p.2.1
  have hd : N.Deep a := deep_of_mem_cell (near_core p) (by norm_num) ha
  obtain ⟨x, y, hxy, hset⟩ := hd.exists_two_adj ha p.2.1
  obtain ⟨hx, hpx⟩ : N.Adj a x ∧ (p : V) ∈ N.cell x := hset.ge (Or.inl rfl)
  obtain ⟨hy, hpy⟩ : N.Adj a y ∧ (p : V) ∈ N.cell y := hset.ge (Or.inr rfl)
  obtain ⟨l, hl⟩ := hd.local.exists_isStop (i := hd.nb hx.1.symm ⟨ha, hpx⟩)
    (j := hd.nb hy.1.symm ⟨ha, hpy⟩) (hd.coord_mem ha).1
    (fun e => hxy (congrArg Subtype.val e)) (hd.coord_mem_edge (l := hd.nb _ _) ⟨ha, hpx⟩).2
    (hd.coord_mem_edge (l := hd.nb _ _) ⟨ha, hpy⟩).2
  have hpl := (hd.lift_mem_edge hl.1).2
  rw [(hd.coord_mem ha).2] at hpl
  have hside : hd.local.IsSide l := by
    obtain ⟨w, hw, hlt⟩ := hl.2.1
    exact ⟨_, hl.1, w, hw, fun e => hlt.ne' (by rw [e])⟩
  obtain ⟨k, s, hring, h0, h1⟩ :=
    exists_ring (near_core p) p.2.1 ha hpl ((hd.isSide_iff l).1 hside)
  subst h0
  exact ⟨k, s, hring, hd, l, h1.symm, hl⟩

/-- The length of the ring at a core corner. -/
def ringLength (p : N.CoreCorner) : ℕ := (exists_oriented_ring p).choose

/-- The ring at a core corner. -/
def ring (p : N.CoreCorner) : ℕ → Fin N.n := (exists_oriented_ring p).choose_spec.choose

lemma isRing (p : N.CoreCorner) : N.IsRing (p : V) (ringLength p) (ring p) :=
  (exists_oriented_ring p).choose_spec.choose_spec.1

lemma sense_ring_zero (p : N.CoreCorner) : N.Sense (ring p 0) (ring p 1) p :=
  (exists_oriented_ring p).choose_spec.choose_spec.2

/-- The first steps of the word of a corner. -/
def initialWord (p : N.CoreCorner) : ℕ → List (Arc T × Bool)
  | 0 => []
  | i + 1 => initialWord p i ++ letter T (ring p i) (ring p (i + 1))

/-- The word of a corner. -/
def word (p : N.CoreCorner) : List (Arc T × Bool) := initialWord T p (ringLength p)

/-- The group presented by the sides and the corners of the core. -/
abbrev CellGroup := SurfaceWord.WordGroup (word T)

/-- The value of a step between two cells. -/
def stepValue (a b : Fin N.n) : CellGroup T := PresentedGroup.mk _ (FreeGroup.mk (letter T a b))

lemma stepValue_swap (a b : Fin N.n) : stepValue T b a = (stepValue T a b)⁻¹ := by
  rw [stepValue, stepValue, letter_swap, ← map_inv, FreeGroup.inv_mk]

/-- The value of the first steps at a corner. -/
def initialValue (p : N.CoreCorner) (i : ℕ) : CellGroup T :=
  PresentedGroup.mk _ (FreeGroup.mk (initialWord T p i))

lemma initialValue_zero (p : N.CoreCorner) : initialValue T p 0 = 1 := map_one _

lemma initialValue_succ (p : N.CoreCorner) (i : ℕ) :
    initialValue T p (i + 1) = initialValue T p i * stepValue T (ring p i) (ring p (i + 1)) := by
  rw [initialValue, initialValue, stepValue, ← map_mul, FreeGroup.mul_mk, initialWord]

lemma initialValue_length (p : N.CoreCorner) : initialValue T p (ringLength p) = 1 :=
  PresentedGroup.one_of_mem ⟨p, rfl⟩

lemma initialValue_add (p : N.CoreCorner) (i : ℕ) :
    initialValue T p (i + ringLength p) = initialValue T p i := by
  induction i with
  | zero => rw [zero_add, initialValue_length, initialValue_zero]
  | succ i ih =>
    have h2 : ring p (i + ringLength p + 1) = ring p (i + 1) := by
      rw [Nat.add_right_comm, (isRing p).periodic]
    rw [Nat.add_right_comm, initialValue_succ, initialValue_succ, ih, (isRing p).periodic, h2]

lemma initialValue_congr (p : N.CoreCorner) {i j : ℕ} (h : ring p i = ring p j) :
    initialValue T p i = initialValue T p j := by
  have key : ∀ m i, initialValue T p (i + m * ringLength p) = initialValue T p i := fun m => by
    induction m with
    | zero => simp
    | succ m ih => intro i; rw [Nat.succ_mul, ← add_assoc, initialValue_add, ih]
  rw [(isRing p).eq_iff] at h
  rw [← Nat.mod_add_div i (ringLength p), ← Nat.mod_add_div j (ringLength p), mul_comm, key,
    mul_comm, key, h]

open scoped Classical in
/-- The value of passing from the cell of `a` to the cell of `b` at a point of the core in both. -/
def passValue (a b : Fin N.n) : CellGroup T :=
  if N.Adj a b then stepValue T a b
  else if h : ∃ (p : N.CoreCorner) (i j : ℕ), ring p i = a ∧ ring p j = b then
    (initialValue T h.choose h.choose_spec.choose)⁻¹ *
      initialValue T h.choose h.choose_spec.choose_spec.choose
  else 1

lemma passValue_of_adj {a b : Fin N.n} (h : N.Adj a b) : passValue T a b = stepValue T a b :=
  if_pos h

lemma passValue_self (a : Fin N.n) : passValue T a a = 1 := by
  have hn : ¬ N.Adj a a := fun h => h.1 rfl
  rw [passValue, if_neg hn]
  split_ifs with h
  · obtain ⟨hi, hj⟩ := h.choose_spec.choose_spec.choose_spec
    rw [initialValue_congr T _ (hi.trans hj.symm), inv_mul_cancel]
  · rfl

lemma passValue_ring (p : N.CoreCorner) (i j : ℕ) :
    passValue T (ring p i) (ring p j) = (initialValue T p i)⁻¹ * initialValue T p j := by
  by_cases hadj : N.Adj (ring p i) (ring p j)
  · rw [passValue_of_adj T hadj]
    obtain ⟨l, -, ⟨hl, hl'⟩ | ⟨hl, hl'⟩⟩ :=
      (isRing p).exists_step _ _ ((isRing p).mem_cell i) ((isRing p).mem_cell j) hadj
    · rw [← initialValue_congr T p hl, ← initialValue_congr T p hl', initialValue_succ, hl, hl']
      group
    · rw [← initialValue_congr T p hl, ← initialValue_congr T p hl', initialValue_succ, hl, hl',
        stepValue_swap]
      group
  by_cases he : ring p i = ring p j
  · rw [initialValue_congr T p he, he, passValue_self, inv_mul_cancel]
  rw [passValue, if_neg hadj]
  have hex : ∃ (q : N.CoreCorner) (i' j' : ℕ), ring q i' = ring p i ∧ ring q j' = ring p j :=
    ⟨p, i, j, rfl, rfl⟩
  rw [dif_pos hex]
  obtain ⟨hi, hj⟩ := hex.choose_spec.choose_spec.choose_spec
  generalize hex.choose_spec.choose = i', hex.choose_spec.choose_spec.choose = j' at hi hj ⊢
  generalize hex.choose = q at hi hj ⊢
  have hqi := hi ▸ (isRing q).mem_cell i'
  have hqj := hj ▸ (isRing q).mem_cell j'
  obtain rfl : q = p := Subtype.ext <| by_contra fun hne =>
    hadj ⟨he, q, ⟨hqi, hqj⟩, p, ⟨(isRing p).mem_cell i, (isRing p).mem_cell j⟩, hne⟩
  rw [initialValue_congr T q hi, initialValue_congr T q hj]

lemma passValue_swap_of_adj {a b : Fin N.n} (h : N.Adj a b) :
    passValue T b a = (passValue T a b)⁻¹ := by
  rw [passValue_of_adj T h, passValue_of_adj T h.symm, stepValue_swap]

/-- The values are multiplicative at every point of the core. -/
theorem passValue_mul {x : V} (hx : x ∈ N.K) {a b c : Fin N.n} (ha : x ∈ N.cell a)
    (hb : x ∈ N.cell b) (hc : x ∈ N.cell c) :
    passValue T a b * passValue T b c = passValue T a c := by
  by_cases hcor : N.IsCorner x
  · let p : N.CoreCorner := ⟨x, hcor, hx⟩
    obtain ⟨i, -, rfl⟩ := (isRing p).exists_index a ha
    obtain ⟨j, -, rfl⟩ := (isRing p).exists_index b hb
    obtain ⟨l, -, rfl⟩ := (isRing p).exists_index c hc
    rw [passValue_ring, passValue_ring, passValue_ring]
    group
  · rcases eq_or_ne a b with rfl | hab
    · rw [passValue_self, one_mul]
    rcases eq_or_ne b c with rfl | hbc
    · rw [passValue_self, mul_one]
    rcases eq_or_ne a c with rfl | hac
    · rw [passValue_self, passValue_swap_of_adj T
        ((deep_of_mem_cell (near_of_mem hx (r := 7) (by norm_num)) le_rfl ha).adj_of_not_isCorner
          hbc ⟨ha, hb⟩ hcor), mul_inv_cancel]
    exact absurd ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ hcor

open scoped Classical in
lemma countP_letter (a b : Fin N.n) (e : Arc T) :
    ((letter T a b).countP fun l => l.1 = e) =
      if (a = e.1.1 ∧ b = e.1.2) ∨ (b = e.1.1 ∧ a = e.1.2) then 1 else 0 := by
  obtain ⟨⟨x, y⟩, hlt, he⟩ := e
  unfold letter
  split_ifs with h₁ h₂ h₃ h₄ h₅
  all_goals simp only [List.countP_cons, List.countP_nil, Subtype.mk.injEq, Prod.mk.injEq,
    decide_eq_true_eq] at *
  all_goals grind [SideSet.symm, Adj.symm]

open scoped Classical in
/-- A generator occurs in the word of a corner once if the corner is an end of its side, and
otherwise not at all. -/
theorem countP_word (p : N.CoreCorner) (e : Arc T) :
    ((word T p).countP fun l => l.1 = e) =
      if (p : V) ∈ N.cell e.1.1 ∧ (p : V) ∈ N.cell e.1.2 then 1 else 0 := by
  have hsum : ∀ m, ((initialWord T p m).countP fun l => l.1 = e) = ((Finset.range m).filter
      fun i => (ring p i = e.1.1 ∧ ring p (i + 1) = e.1.2) ∨
        (ring p (i + 1) = e.1.1 ∧ ring p i = e.1.2)).card := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [initialWord, List.countP_append, ih, countP_letter, Finset.range_add_one,
        Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rw [add_zero]
  rw [word, hsum]
  split_ifs with h
  · obtain ⟨i, hi, hor⟩ := (isRing p).exists_step _ _ h.1 h.2 e.2.2.1
    refine Finset.card_eq_one.2 ⟨i, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun j hj => ?_⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi, hor.imp_right fun h => ⟨h.2, h.1⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine (isRing p).step_unique hj.1 hi ?_
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h3.trans h1.symm, h4.trans h2.symm⟩
      · exact Or.inr ⟨h4.trans h2.symm, h3.trans h1.symm⟩
      · exact Or.inr ⟨h3.trans h2.symm, h4.trans h1.symm⟩
      · exact Or.inl ⟨h4.trans h1.symm, h3.trans h2.symm⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hor
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact h (by rw [← h1, ← h2]; exact ⟨(isRing p).mem_cell _, (isRing p).mem_cell _⟩)

open scoped Classical in
/-- The occurrences of a generator in a set of corners are the ends of its side among them. -/
theorem letterCount_word (S : Finset N.CoreCorner) (e : Arc T) :
    SurfaceWord.letterCount (word T) S e =
      (S.filter fun p => p.1 ∈ N.cell e.1.1 ∧ p.1 ∈ N.cell e.1.2).card := by
  rw [SurfaceWord.letterCount, Finset.card_filter]
  exact Finset.sum_congr rfl fun p _ => countP_word T p e

end SiteNet

end Canon.SurfaceCells
