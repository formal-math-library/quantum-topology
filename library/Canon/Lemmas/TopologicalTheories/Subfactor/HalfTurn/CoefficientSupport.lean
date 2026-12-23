import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.StrandClicks

/-!
# The walks that a product of cells can reach

A table of the cells that need not vanish bounds the ends of an overlap and the walks that overlap
a given one. So the coefficients of the clicks are supported on pairs of walks that are found by
following the table.

## Main definitions

* `FarTopology.Subfactor.overlapEnds`, `FarTopology.Subfactor.linked`,
  `FarTopology.Subfactor.ampLinked`: what the table allows.
* `FarTopology.Subfactor.doublePairs`, `FarTopology.Subfactor.singlePairs`: the supports.

## Main results

* `FarTopology.Subfactor.overlap_cons_eq`: an overlap summed over the allowed ends.
* `FarTopology.Subfactor.mem_doublePairs`, `FarTopology.Subfactor.mem_singlePairs`.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open SmallIndexSubfactors

section Tables

variable {P Q : Type} [Fintype Q] [DecidableEq Q]

/-- The ends at which an overlap need not vanish. -/
def overlapEnds (nz : P → P → Q → Q → Bool) (o : Q) : List P → List P → Finset Q
  | [_, _], [_, _] => {o}
  | b :: a :: c :: r, b' :: a' :: c' :: r' =>
      Finset.univ.filter fun d =>
        ∃ k ∈ overlapEnds nz o (a :: c :: r) (a' :: c' :: r'), nz a b k d ∧ nz a' b' k d
  | _, _ => ∅

variable [Fintype P] [DecidableEq P]

/-- The walks that may overlap a given one. -/
def linked (adj : P → P → Prop) [DecidableRel adj] (nz : P → P → Q → Q → Bool) (o : Q)
    (start : List P) : List P → Finset (List P)
  | [_, _] => {start}
  | b :: a :: c :: r => (linked adj nz o start (a :: c :: r)).biUnion fun
    | [] => ∅
    | a' :: B => (Finset.univ.filter fun b' =>
        adj a' b' ∧ (overlapEnds nz o (b :: a :: c :: r) (b' :: a' :: B)).Nonempty).image
          (· :: a' :: B)
  | _ => ∅

/-- The walks of the upper row that may meet a given one of the lower row. -/
def ampLinked (nz : P → P → Q → Q → Bool) (start : List P) : List Q → Finset (List P)
  | [_] => {start}
  | d :: k :: t => (ampLinked nz start (k :: t)).biUnion fun
    | [] => ∅
    | a :: r => (Finset.univ.filter fun b => nz a b k d).image (· :: a :: r)
  | _ => ∅

variable {cl : P → P → Q → Q → ℂ} {nz : P → P → Q → Q → Bool} {o : Q}

omit [Fintype P] [DecidableEq P] in
/-- An overlap that does not vanish has an allowed end. -/
theorem mem_overlapEnds (hcl : ∀ a b c d, cl a b c d ≠ 0 → nz a b c d = true) :
    ∀ (A B : List P) (d : Q), overlap cl o A B d ≠ 0 → d ∈ overlapEnds nz o A B
  | b :: a :: c :: r, b' :: a' :: c' :: r', d, h => by
    simp only [overlap] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    simp only [overlapEnds, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨k, mem_overlapEnds hcl _ _ k (right_ne_zero_of_mul hk),
      hcl _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hk)), hcl _ _ _ _ fun h0 =>
        right_ne_zero_of_mul (left_ne_zero_of_mul hk) (by rw [h0, map_zero])⟩
  | [_, _], [_, _], d, h => by simpa [overlap, overlapEnds] using h
  | [], _, _, h => by simp [overlap] at h
  | [_], _, _, h => by simp [overlap] at h
  | [_, _], [], _, h => by simp [overlap] at h
  | [_, _], [_], _, h => by simp [overlap] at h
  | [_, _], _ :: _ :: _ :: _, _, h => by simp [overlap] at h
  | _ :: _ :: _ :: _, [], _, h => by simp [overlap] at h
  | _ :: _ :: _ :: _, [_], _, h => by simp [overlap] at h
  | _ :: _ :: _ :: _, [_, _], _, h => by simp [overlap] at h

omit [Fintype P] [DecidableEq P] in
/-- An overlap one step longer is a sum over the allowed ends. -/
theorem overlap_cons_eq (hcl : ∀ a b c d, cl a b c d ≠ 0 → nz a b c d = true)
    {b a c b' a' c' : P} {r r' : List P} {d : Q} (K : Finset Q)
    (hK : overlapEnds nz o (a :: c :: r) (a' :: c' :: r') = K) :
    overlap cl o (b :: a :: c :: r) (b' :: a' :: c' :: r') d =
      ∑ k ∈ K, cl a b k d * conj (cl a' b' k d) *
        overlap cl o (a :: c :: r) (a' :: c' :: r') k := by
  subst hK
  simp only [overlap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
  by_contra h
  exact hk (mem_overlapEnds hcl _ _ k (right_ne_zero_of_mul h))

end Tables

variable {G H : GradedShape} {cl : G.V → G.V → H.V → H.V → ℂ}
  {nz : G.V → G.V → H.V → H.V → Bool} {y₀ : G.V}
  (hy : ∀ b, G.adj G.base b ↔ b = y₀) (hcl : ∀ a b c d, cl a b c d ≠ 0 → nz a b c d = true)

include hy in
/-- A walk of length one goes to the neighbour of the base. -/
theorem eq_of_mem_walks_one {e : G.V} {B : List G.V} (hB : B ∈ walks G 1 e) :
    B = [y₀, G.base] := by
  obtain ⟨r, rfl, hr, -, hw⟩ := exists_tail_of_mem_walks hB
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hr
  simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hae, rfl⟩ := hw
  rw [(hy e).1 hae]

include hy hcl in
/-- A walk that overlaps a given one is linked to it. -/
theorem mem_linked {n : ℕ} {e f : G.V} {A B : List G.V} (hA : A ∈ walks G (n + 1) e)
    (hB : B ∈ walks G (n + 1) f) {d : H.V} (h : overlap cl H.base A B d ≠ 0) :
    B ∈ linked G.adj nz H.base [y₀, G.base] A := by
  induction n generalizing e f A B d with
  | zero =>
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks hA
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hr
    simp [linked, eq_of_mem_walks_one hy hB]
  | succ n ih =>
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and] at hA hB
    obtain ⟨a, ha⟩ := hA
    obtain ⟨a', ha'⟩ := hB
    split_ifs at ha with hab
    swap
    · simp at ha
    split_ifs at ha' with hab'
    swap
    · simp at ha'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks (n := n + 1) hA
    obtain ⟨r', rfl, hr', -, -⟩ := exists_tail_of_mem_walks (n := n + 1) hB
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
    obtain ⟨c', r', rfl⟩ := List.exists_cons_of_length_eq_add_one hr'
    have hd := mem_overlapEnds hcl _ _ d h
    simp only [overlap] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    simp only [linked, Finset.mem_biUnion]
    exact ⟨_, ih hA hB (right_ne_zero_of_mul hk),
      Finset.mem_image.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hab'.1, d, hd⟩, rfl⟩⟩

include hy hcl in
/-- A walk of the upper row that meets a given one of the lower row is linked to it. -/
theorem mem_ampLinked {n : ℕ} {c : H.V} {e : G.V} {t : List H.V} {A : List G.V}
    (ht : t ∈ walks H n c) (hA : A ∈ walks G (n + 1) e) (h : pathAmp cl t A ≠ 0) :
    A ∈ ampLinked nz [y₀, G.base] t := by
  induction n generalizing c e t A with
  | zero =>
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks ht
    obtain rfl := List.length_eq_zero_iff.1 hr
    simp [ampLinked, eq_of_mem_walks_one hy hA]
  | succ n ih =>
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and] at ht hA
    obtain ⟨k, hk⟩ := ht
    obtain ⟨a, ha⟩ := hA
    split_ifs at hk with hkc
    swap
    · simp at hk
    split_ifs at ha with hab
    swap
    · simp at ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨s, rfl, -, -, -⟩ := exists_tail_of_mem_walks ht
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks (n := n + 1) hA
    obtain ⟨b, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
    simp only [pathAmp] at h
    simp only [ampLinked, Finset.mem_biUnion]
    exact ⟨_, ih ht hA (left_ne_zero_of_mul h), Finset.mem_image.2 ⟨e, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hcl _ _ _ _ fun h0 => right_ne_zero_of_mul h (by rw [h0, map_zero])⟩,
      rfl⟩⟩

variable (S : VertShape G H) (m : ℝ)

/-- The pair of walks with one end read off a lifted walk and an extended one. -/
def pairOf (A B : List G.V) : List G.V × List G.V :=
  (B.tail.headD G.base :: A.dropLast.dropLast, B.tail)

variable (G) in
/-- The test that two lists are walks of length `n`. -/
abbrev IsPair (n : ℕ) (x : List G.V × List G.V) : Prop :=
  isWalk G x.1 = true ∧ x.1.length = n + 1 ∧ isWalk G x.2 = true ∧ x.2.length = n + 1

/-- The pairs of walks on which two clicks of the unit of a walk may be supported. -/
def doublePairs (nz : G.V → G.V → H.V → H.V → Bool) (y₀ : G.V) (n : ℕ) (P : List G.V) :
    Finset (List G.V × List G.V) :=
  ((linked G.adj nz H.base [y₀, G.base] (pen P :: P) ×ˢ
      linked G.adj nz H.base [y₀, G.base] (lift y₀ P)).filter fun x =>
        x.1.head? = x.2.head? ∧ IsPair G n (pairOf x.1 x.2) ∧
          (overlapEnds nz H.base (pen P :: P) x.1 ∩
            overlapEnds nz H.base x.2 (lift y₀ P)).Nonempty).image fun x => pairOf x.1 x.2

/-- The pairs of walks on which the click of the unit of a walk of the row `1` may be
supported. -/
def singlePairs (nz : G.V → G.V → H.V → H.V → Bool) (y₀ : G.V) (n : ℕ) (t : List H.V) :
    Finset (List G.V × List G.V) :=
  ((ampLinked nz [y₀, G.base] t ×ˢ ampLinked nz [y₀, G.base] t).filter fun x =>
      x.1.head? = x.2.head? ∧ IsPair G n (pairOf x.1 x.2)).image fun x => pairOf x.1 x.2

/-- Two lists that pass the test and come from two others are walks with one end. -/
theorem exists_end_of_isPair {n : ℕ} {A B : List G.V} (h : IsPair G n (pairOf A B)) :
    ∃ u, (pairOf A B).1 ∈ walks G n u ∧ (pairOf A B).2 ∈ walks G n u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨u, r, hu⟩ := List.exists_cons_of_length_eq_add_one h4
  simp only [pairOf] at hu h1 h2 h3 h4 ⊢
  rw [hu] at h1 h2 h3 h4 ⊢
  exact ⟨u, mem_walks_iff.2 ⟨rfl, h2, h1⟩, mem_walks_iff.2 ⟨rfl, h4, h3⟩⟩

/-- The pairs that support two clicks are walks with one end. -/
theorem exists_end_of_mem_doublePairs {nz : G.V → G.V → H.V → H.V → Bool} {y₀ : G.V} {n : ℕ}
    {P : List G.V} {x : List G.V × List G.V} (hx : x ∈ doublePairs nz y₀ n P) :
    ∃ u, x.1 ∈ walks G n u ∧ x.2 ∈ walks G n u := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  exact exists_end_of_isPair (Finset.mem_filter.1 hz).2.2.1

/-- The pairs that support one click are walks with one end. -/
theorem exists_end_of_mem_singlePairs {nz : G.V → G.V → H.V → H.V → Bool} {y₀ : G.V} {n : ℕ}
    {t : List H.V} {x : List G.V × List G.V} (hx : x ∈ singlePairs nz y₀ n t) :
    ∃ u, x.1 ∈ walks G n u ∧ x.2 ∈ walks G n u := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  exact exists_end_of_isPair (Finset.mem_filter.1 hz).2.2

/-- The lift and the extension of two walks with one end give them back. -/
theorem pairOf_lift {n : ℕ} {v : G.V} {p q : List G.V} (hp : p ∈ walks G n v)
    (hq : q ∈ walks G n v) : pairOf (lift y₀ p) (pen p :: q) = (p, q) := by
  obtain ⟨r, rfl, -, -, -⟩ := exists_tail_of_mem_walks hp
  obtain ⟨r', rfl, -, -, -⟩ := exists_tail_of_mem_walks hq
  simp [pairOf, lift]

/-- The lift and the extension of two walks are walks. -/
theorem lift_mem_walks {n : ℕ} (hn : 1 ≤ n) {v : G.V} {p q : List G.V} (hp : p ∈ walks G n v)
    (hq : q ∈ walks G n v) (hy : ∀ b, G.adj G.base b ↔ b = y₀) :
    lift y₀ p ∈ walks G (n + 1) (pen p) ∧ (pen p :: q) ∈ walks G (n + 1) (pen p) := by
  obtain ⟨r, rfl, hl, -, hw⟩ := exists_tail_of_mem_walks hp
  obtain ⟨r', rfl, hl', -, hw'⟩ := exists_tail_of_mem_walks hq
  obtain ⟨e, r, rfl⟩ : ∃ e s, r = e :: s := List.exists_cons_of_length_pos (by omega)
  simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq] at hw
  refine ⟨mem_walks_of_isWalk (v := e) (r := r ++ [y₀, G.base]) ?_ (by simp at hl ⊢; omega),
    mem_walks_of_isWalk (by simp [pen, isWalk, G.adj_symm hw.1, hw']) (by simp [hl'])⟩
  obtain ⟨hev, hwr⟩ := hw
  clear hl hp hev
  induction r generalizing e with
  | nil =>
    simp only [isWalk, decide_eq_true_eq] at hwr
    subst hwr
    have h := (hy y₀).2 rfl
    simp [isWalk, G.adj_symm h, h]
  | cons a r ih =>
    simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq] at hwr
    simp only [List.cons_append, isWalk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hwr.1, ih a hwr.2⟩

include hy hcl in
/-- **The support of two clicks.** -/
theorem mem_doublePairs {n : ℕ} (hn : 1 ≤ n) {v w : G.V} {P p q : List G.V}
    (hP : P ∈ walks G n w) (hp : p ∈ walks G n v) (hq : q ∈ walks G n v)
    (h : doubleCoef S m y₀ cl n P p q ≠ 0) : (p, q) ∈ doublePairs nz y₀ n P := by
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hd with hcond
  swap
  · simp at hd
  have h1 := left_ne_zero_of_mul (right_ne_zero_of_mul hd)
  have h2 := right_ne_zero_of_mul (right_ne_zero_of_mul hd)
  obtain ⟨hlp, heq⟩ := lift_mem_walks hn hp hq hy
  obtain ⟨hlP, hfP⟩ := lift_mem_walks hn hP hP hy
  have h2' : overlap cl H.base (lift y₀ P) (pen p :: q) d ≠ 0 := by
    intro h0
    have key : ∀ (A B : List G.V) (d : H.V),
        overlap cl H.base A B d = conj (overlap cl H.base B A d) := by
      intro A
      induction A with
      | nil => intro B d; rcases B with _ | ⟨x, _ | ⟨y, _ | ⟨z, B⟩⟩⟩ <;> simp [overlap]
      | cons b A ih =>
        intro B d
        rcases A with _ | ⟨a, _ | ⟨c, r⟩⟩
        · rcases B with _ | ⟨x, _ | ⟨y, _ | ⟨z, B⟩⟩⟩ <;> simp [overlap]
        · rcases B with _ | ⟨x, _ | ⟨y, _ | ⟨z, B⟩⟩⟩ <;> simp [overlap, apply_ite conj]
        · rcases B with _ | ⟨x, _ | ⟨y, _ | ⟨z, B⟩⟩⟩
          iterate 3 simp [overlap]
          simp only [overlap, map_sum, map_mul, Complex.conj_conj]
          exact Finset.sum_congr rfl fun k _ => by rw [← ih]; ring
    exact h2 (by rw [key, h0, map_zero])
  refine Finset.mem_image.2 ⟨(lift y₀ p, pen p :: q), Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨mem_linked hy hcl hfP hlp h1, mem_linked hy hcl hlP heq h2'⟩, ?_⟩,
    pairOf_lift hp hq⟩
  obtain ⟨-, hlen, hw⟩ := mem_walks_iff.1 hp
  simp only [pairOf_lift hp hq]
  exact ⟨(mem_walks_iff.1 hlp).1,
    ⟨hw, hlen, (mem_walks_iff.1 hq).2.2, (mem_walks_iff.1 hq).2.1⟩, d,
    Finset.mem_inter.2 ⟨mem_overlapEnds hcl _ _ d h1, mem_overlapEnds hcl _ _ d h2⟩⟩

include hy hcl in
/-- **The support of one click.** -/
theorem mem_singlePairs {n : ℕ} (hn : 1 ≤ n) {v : G.V} {c : H.V} {t : List H.V}
    {p q : List G.V} (ht : t ∈ walks H n c) (hp : p ∈ walks G n v) (hq : q ∈ walks G n v)
    (h : singleCoef S m y₀ cl n t p q ≠ 0) : (p, q) ∈ singlePairs nz y₀ n t := by
  rw [singleCoef] at h
  split_ifs at h
  swap
  · exact absurd rfl h
  obtain ⟨hlp, heq⟩ := lift_mem_walks hn hp hq hy
  have h2 := right_ne_zero_of_mul h
  refine Finset.mem_image.2 ⟨(lift y₀ p, pen p :: q), Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨mem_ampLinked hy hcl ht hlp (left_ne_zero_of_mul h2),
      mem_ampLinked hy hcl ht heq fun h0 => right_ne_zero_of_mul h2 (by rw [h0, map_zero])⟩, ?_⟩,
    pairOf_lift hp hq⟩
  obtain ⟨-, hlen, hw⟩ := mem_walks_iff.1 hp
  simp only [pairOf_lift hp hq]
  exact ⟨(mem_walks_iff.1 hlp).1,
    ⟨hw, hlen, (mem_walks_iff.1 hq).2.2, (mem_walks_iff.1 hq).2.1⟩⟩

end FarTopology.Subfactor

end
