import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.RowFrame

/-!
# The units of a row along the walks from the base

The products of the partial isometries of a frame along the walks from the base that end at one
vertex are orthonormal, and over all vertices they make a partition of the unit. So the trace of a
product of two elements of a level is a sum over pairs of walks with one end.

Walks are lists of vertices, the last vertex first.

## Main definitions

* `FarTopology.Subfactor.walks`: the walks of a length to a vertex.
* `FarTopology.Subfactor.word`: the product along a walk.

## Main results

* `FarTopology.Subfactor.sum_word_mul_star`: the partition of the unit.
* `FarTopology.Subfactor.tr_mul_eq_sum_walks`: the trace of a product.
-/

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

section Graph

variable (G : GradedShape)

/-- The walks of length `n` from the base to a vertex, the last vertex first. -/
def walks : ℕ → G.V → Finset (List G.V)
  | 0, v => if v = G.base then {[v]} else ∅
  | n + 1, v => Finset.univ.biUnion fun a =>
      if G.adj a v ∧ G.At a n then (walks n a).image (v :: ·) else ∅

/-- Whether a list of vertices, the last first, is a walk from the base. -/
def isWalk : List G.V → Bool
  | [] => false
  | [a] => decide (a = G.base)
  | b :: a :: p => decide (G.adj a b) && isWalk (a :: p)

variable {G}

/-- A walk of length `n` to `v` is a list of `n + 1` vertices with head `v`. -/
theorem exists_tail_of_mem_walks {n : ℕ} {v : G.V} {p : List G.V} (h : p ∈ walks G n v) :
    ∃ r, p = v :: r ∧ r.length = n ∧ G.At v n ∧ isWalk G p = true := by
  induction n generalizing v p with
  | zero =>
    simp only [walks] at h
    split_ifs at h with hv
    · rw [Finset.mem_singleton] at h
      subst h hv
      exact ⟨[], rfl, rfl, GradedShape.at_base, by simp [isWalk]⟩
    · simp at h
  | succ n ih =>
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    obtain ⟨a, ha⟩ := h
    split_ifs at ha with hav
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨r, rfl, hr, -, hw⟩ := ih hp
      exact ⟨a :: r, rfl, by simp [hr], hav.2.succ hav.1, by simp [isWalk, hav.1, hw]⟩
    · simp at ha

/-- A list that passes the test is a walk to its head. -/
theorem mem_walks_of_isWalk : ∀ {n : ℕ} {v : G.V} {r : List G.V}, isWalk G (v :: r) = true →
    r.length = n → v :: r ∈ walks G n v
  | 0, v, [], h, _ => by
    simp only [isWalk, decide_eq_true_eq] at h
    simp [walks, h]
  | n + 1, v, a :: r, h, hl => by
    simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hm := mem_walks_of_isWalk h.2 hl
    obtain ⟨-, -, -, ha, -⟩ := exists_tail_of_mem_walks hm
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨a, by rw [if_pos ⟨h.1, ha⟩]; exact Finset.mem_image_of_mem _ hm⟩
  | 0, _, _ :: _, _, hl => by simp at hl
  | _ + 1, _, [], _, hl => by simp at hl

/-- Membership of a walk is decided by the test. -/
theorem mem_walks_iff {n : ℕ} {v : G.V} {p : List G.V} :
    p ∈ walks G n v ↔ p.head? = some v ∧ p.length = n + 1 ∧ isWalk G p = true := by
  constructor
  · intro h
    obtain ⟨r, rfl, hr, -, hw⟩ := exists_tail_of_mem_walks h
    exact ⟨rfl, by simp [hr], hw⟩
  · rintro ⟨h1, h2, h3⟩
    rcases p with _ | ⟨a, r⟩
    · simp at h1
    · obtain rfl : a = v := by simpa using h1
      exact mem_walks_of_isWalk h3 (by simpa using h2)

/-- Walks of one length with different ends differ. -/
theorem eq_of_mem_walks {n : ℕ} {v w : G.V} {p : List G.V} (hv : p ∈ walks G n v)
    (hw : p ∈ walks G n w) : v = w :=
  Option.some_injective _ ((mem_walks_iff.1 hv).1.symm.trans (mem_walks_iff.1 hw).1)

end Graph

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {i : ℕ} {G : GradedShape} (F : RowFrame L i G)

/-- The product of the partial isometries along a walk. -/
def word : List G.V → 𝔄
  | [] => 1
  | [_] => 1
  | b :: a :: p => word (a :: p) * F.hop a b p.length

/-- The end of a word absorbs the projection, and the word lies in its level. -/
theorem word_mem {n : ℕ} {v : G.V} {p : List G.V} (h : p ∈ walks G n v) :
    word F p ∈ L.alg i (i + n) ∧ word F p * F.proj v n = word F p := by
  induction n generalizing v p with
  | zero =>
    simp only [walks] at h
    split_ifs at h with hv
    · rw [Finset.mem_singleton] at h
      subst h hv
      exact ⟨one_mem _, by rw [F.proj_base, mul_one]⟩
    · simp at h
  | succ n ih =>
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    obtain ⟨a, ha⟩ := h
    split_ifs at ha with hav
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks hp
      obtain ⟨h1, -⟩ := ih hp
      simp only [word, hr]
      exact ⟨mul_mem (mem_row_of_le (Nat.le_succ n) h1) (F.hop_mem a v n hav.1 hav.2),
        by rw [mul_assoc, F.hop_mul_proj hav.1 hav.2]⟩
    · simp at ha

/-- The adjoint of a word absorbs the projection at its end. -/
theorem proj_mul_star_word {n : ℕ} {v : G.V} {p : List G.V} (h : p ∈ walks G n v) :
    F.proj v n * star (word F p) = star (word F p) := by
  obtain ⟨r, -, -, hv, -⟩ := exists_tail_of_mem_walks h
  conv_rhs => rw [← (word_mem F h).2, star_mul, F.star_proj hv]

/-- **The words along the walks are orthonormal.** -/
theorem star_word_mul_word {n : ℕ} {v w : G.V} {p q : List G.V} (hp : p ∈ walks G n v)
    (hq : q ∈ walks G n w) :
    star (word F p) * word F q = if p = q then F.proj v n else 0 := by
  induction n generalizing v w p q with
  | zero =>
    simp only [walks] at hp hq
    split_ifs at hp hq with hv hw
    all_goals simp only [Finset.mem_singleton, Finset.notMem_empty] at hp hq
    subst hp hq hv hw
    simp [word, F.proj_base]
  | succ n ih =>
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp hq
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    split_ifs at ha with hav
    swap
    · simp at ha
    split_ifs at hb with hbw
    swap
    · simp at hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks hp
    obtain ⟨r', rfl, hr', -, -⟩ := exists_tail_of_mem_walks hq
    simp only [word, hr, hr']
    rw [star_mul, mul_assoc, ← mul_assoc (star (word F (a :: r))), ih hp hq]
    rcases eq_or_ne (a :: r) (b :: r') with h | h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rw [if_pos h, F.proj_mul_hop a w n hbw.1 hbw.2]
      rcases eq_or_ne v w with rfl | hvw
      · rw [if_pos rfl, F.star_hop_mul_hop a v n hav.1 hav.2]
      · rw [if_neg fun e => hvw (List.cons.inj e).1,
          F.star_hop_mul_hop_ne hav.1 hbw.1 hvw hav.2]
    · rw [if_neg h, if_neg fun e => h (List.cons.inj e).2, zero_mul, mul_zero]

/-- **The partition of the unit of a level.** -/
theorem sum_word_mul_star : ∀ n, ∑ v, ∑ p ∈ walks G n v, word F p * star (word F p) = 1
  | 0 => by
    rw [Finset.sum_eq_single G.base (fun v _ hv => by simp [walks, hv]) (by simp)]
    simp [walks, word]
  | n + 1 => by
    have hd : ∀ v, ∀ a ∈ (Finset.univ : Finset G.V), ∀ b ∈ (Finset.univ : Finset G.V), a ≠ b →
        Disjoint (if G.adj a v ∧ G.At a n then (walks G n a).image (v :: ·) else ∅)
          (if G.adj b v ∧ G.At b n then (walks G n b).image (v :: ·) else ∅) := by
      intro v a _ b _ hab
      rw [Finset.disjoint_left]
      intro l hl hl'
      split_ifs at hl hl' <;> simp only [Finset.notMem_empty, Finset.mem_image] at hl hl'
      obtain ⟨p, hp, rfl⟩ := hl
      obtain ⟨q, hq, h⟩ := hl'
      obtain rfl : q = p := (List.cons.inj h).2
      exact hab (eq_of_mem_walks hp hq)
    calc ∑ v, ∑ p ∈ walks G (n + 1) v, word F p * star (word F p)
        = ∑ v, ∑ a, ∑ p ∈ walks G n a, word F p *
            ((if G.adj a v then F.hop a v n * star (F.hop a v n) else 0) * star (word F p)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [walks, Finset.sum_biUnion (fun a ha b hb => hd v a ha b hb)]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hat : G.At a n
          · by_cases hav : G.adj a v
            · rw [if_pos ⟨hav, hat⟩, Finset.sum_image (fun p _ q _ h => (List.cons.inj h).2)]
              refine Finset.sum_congr rfl fun p hp => ?_
              obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks hp
              rw [if_pos hav]
              simp only [word, hr, star_mul, mul_assoc]
            · simp [hav]
          · rw [if_neg fun h => hat h.2, Finset.sum_empty, Finset.sum_eq_zero]
            intro p hp
            obtain ⟨r, -, -, h, -⟩ := exists_tail_of_mem_walks hp
            exact absurd h hat
      _ = ∑ a, ∑ p ∈ walks G n a, word F p * (F.proj a n * star (word F p)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨r, -, -, h, -⟩ := exists_tail_of_mem_walks hp
          rw [← Finset.mul_sum, ← Finset.sum_mul, F.sum_hop a n h]
      _ = 1 := by
          rw [← sum_word_mul_star n]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p hp => ?_
          rw [proj_mul_star_word F hp]

/-- The corner of an element between two walks. -/
theorem star_word_mul_mul_word {n : ℕ} {x : 𝔄} (hx : x ∈ L.alg i (i + n)) {v w : G.V}
    {p q : List G.V} (hp : p ∈ walks G n v) (hq : q ∈ walks G n w) :
    star (word F p) * x * word F q =
      if v = w then (L.tr (x * (word F q * star (word F p))) / L.tr (F.proj v n)) • F.proj v n
      else 0 := by
  obtain ⟨r, -, -, hv, -⟩ := exists_tail_of_mem_walks hp
  obtain ⟨r', -, -, hw, -⟩ := exists_tail_of_mem_walks hq
  have hm := mul_mem (mul_mem (star_mem (word_mem F hp).1) hx) (word_mem F hq).1
  have hl : F.proj v n * (star (word F p) * x * word F q) = star (word F p) * x * word F q := by
    rw [← mul_assoc, ← mul_assoc, proj_mul_star_word F hp]
  have hr : star (word F p) * x * word F q * F.proj w n = star (word F p) * x * word F q := by
    rw [mul_assoc, (word_mem F hq).2]
  split_ifs with h
  · subst h
    conv_lhs => rw [F.eq_smul_proj hv hm hl hr, mul_assoc, L.tr_mul_comm, mul_assoc x]
  · exact F.eq_zero_of_ne h hv hw hm hl hr

/-- **The trace of a product over pairs of walks with one end.** -/
theorem tr_mul_eq_sum_walks {n : ℕ} (x : 𝔄) {y : 𝔄} (hy : y ∈ L.alg i (i + n)) :
    L.tr (x * y) = ∑ v, ∑ p ∈ walks G n v, ∑ q ∈ walks G n v,
      L.tr (x * (word F p * star (word F q))) * L.tr (y * (word F q * star (word F p))) /
        L.tr (F.proj v n) := by
  have key : ∀ (v w : G.V), ∀ p ∈ walks G n v, ∀ q ∈ walks G n w,
      L.tr (x * (word F p * star (word F p)) * (y * (word F q * star (word F q)))) =
        if v = w then L.tr (x * (word F p * star (word F q))) *
          L.tr (y * (word F q * star (word F p))) / L.tr (F.proj v n) else 0 := by
    intro v w p hp q hq
    rw [show x * (word F p * star (word F p)) * (y * (word F q * star (word F q))) =
        x * word F p * ((star (word F p) * y * word F q) * star (word F q)) by
      simp only [mul_assoc], star_word_mul_mul_word F hy hp hq]
    split_ifs with h
    · rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc (x * word F p),
        mul_assoc x (word F p) (F.proj v n), (word_mem F hp).2, mul_assoc]
      ring
    · simp
  calc L.tr (x * y)
      = L.tr (x * (∑ v, ∑ p ∈ walks G n v, word F p * star (word F p)) *
          (y * ∑ w, ∑ q ∈ walks G n w, word F q * star (word F q))) := by
        rw [sum_word_mul_star, mul_one, mul_one]
    _ = ∑ v, ∑ p ∈ walks G n v, ∑ w, ∑ q ∈ walks G n w,
          L.tr (x * (word F p * star (word F p)) * (y * (word F q * star (word F q)))) := by
        simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
        calc _ = ∑ v, ∑ w, ∑ p ∈ walks G n v, ∑ q ∈ walks G n w, _ :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
          _ = ∑ w, ∑ v, ∑ p ∈ walks G n v, ∑ q ∈ walks G n w, _ := Finset.sum_comm
          _ = ∑ w, ∑ v, ∑ q ∈ walks G n w, ∑ p ∈ walks G n v, _ :=
              Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_eq_single v (fun w _ hw => Finset.sum_eq_zero fun q hq => by
          rw [key v w p hp q hq, if_neg hw.symm]) (by simp)]
        exact Finset.sum_congr rfl fun q hq => by rw [key v v p hp q hq, if_pos rfl]

end FarTopology.Subfactor

end
