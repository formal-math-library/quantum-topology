import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CapSlide
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.DoubledTurn
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableCups

/-!
# The cups and caps of a cable in a glued series

Glued with turns at all positions, the regrouping of the cups of the doubled strands of a cable
is the regrouping at one cup on the two copies of each doubled strand, and the inverse regrouping
at the top is the one at one cap. The same holds with one more letter on top, between the inner
copy of the outermost strand and the single strand next to it, which becomes the crossing of that
strand with the copy between the regroupings of the braid.

## Main definitions

* `Canon.FiniteType.CupTree.cupRegroupInv`: the inverse regrouping of the cups.
* `Canon.FiniteType.CupTree.doubledTurns`: a series on the copies of each doubled strand.

## Main results

* `Canon.FiniteType.CupTree.glue_cupRegroup`: the bottom of the cable.
* `Canon.FiniteType.CupTree.glue_letter_cupRegroupInv`: the top of the cable with a letter.
-/

noncomputable section

namespace Canon.FiniteType.CupTree

open HorizontalChordAlgebra GradedCompletion StrandBlocks FiniteType.Gluing ChordSeries
  BraidWord CableFormula

variable {R : Type*} [CommRing R] {n N l : ℕ} {Φ : FreeSeries R (Fin 2)}

attribute [local simp] mem_insideFrom leftStrand_mem_leftBetween rightStrand_mem_rightBetween
  rightStrand_notMem_leftBetween leftStrand_notMem_rightBetween

/-- The braided strands of two neighbouring places, the inner one first. -/
def rightPair {k : ℕ} (h : k + 1 < N) : Fin 2 ↪ Fin (N + N) :=
  ⟨![rightStrand ⟨k + 1, h⟩, rightStrand ⟨k, by omega⟩], fun i j => by
    fin_cases i <;> fin_cases j <;> simp [rightStrand_inj]⟩

theorem rightPair_apply {k : ℕ} (h : k + 1 < N) (a : Fin 2) :
    rightPair h a = rightStrand ⟨k + 1 - a, by omega⟩ := by
  fin_cases a <;> rfl

/-- A series of two strands on the braided strands of two neighbouring places. -/
def turnAt (u : ChordSeries R 2) (N k : ℕ) : ChordSeries R (N + N) :=
  if h : k + 1 < N then extendStrands (rightPair h) u else 1

/-- A series of two strands on the copies of each doubled strand of a list. -/
def doubledTurns (u : ChordSeries R 2) (N : ℕ) (s : Fin n → ℕ) (P : List (Fin n)) :
    ChordSeries R (N + N) :=
  (P.map fun p => if s p = 2 then turnAt u N (blockStart s p) else 1).prod

variable (Φ) in
/-- The inverse regrouping of the cups of a block. -/
def cupFactorInv (N : ℕ) (s : Fin n → ℕ) (p : Fin n) : gradedCompletion (degree R (N + N)) :=
  let st := blockStart s p
  let e := st + s p
  assoc (rightBetween N st (st + 1)) (leftBetween N e N ∪ rightBetween N (st + 1) N)
      (leftBetween N (st + 1) e) Φ *
    assoc (rightBetween N st (st + 1)) (rightBetween N (st + 1) e) (insideFrom N e) Φ *
    assoc (leftBetween N st (st + 1)) (leftBetween N (st + 1) e)
      (leftBetween N e N ∪ rightBetween N st N) Φ

variable (Φ) in
/-- The inverse regroupings of the cups of all blocks, those of the outer positions on top. -/
def cupRegroupInv (N : ℕ) (s : Fin n → ℕ) : gradedCompletion (degree R (N + N)) :=
  ((List.finRange n).map (cupFactorInv Φ N s)).prod

theorem leftBetween_singleton {k : ℕ} (h : k < N) :
    leftBetween N k (k + 1) = {leftStrand ⟨k, h⟩} := by
  ext z
  induction z using strand_cases with
  | hl x =>
    simp only [leftStrand_mem_leftBetween, Finset.mem_singleton, leftStrand_inj]
    rw [Fin.ext_iff]
    simp only
    omega
  | hr x => simp [rightStrand_ne_leftStrand]

theorem rightBetween_singleton {k : ℕ} (h : k < N) :
    rightBetween N k (k + 1) = {rightStrand ⟨k, h⟩} := by
  ext z
  induction z using strand_cases with
  | hr x =>
    simp only [rightStrand_mem_rightBetween, Finset.mem_singleton, rightStrand_inj]
    rw [Fin.ext_iff]
    simp only
    omega
  | hl x => simp [leftStrand_ne_rightStrand]

/-- The turns inside a number, a permutation renaming the braided strands. -/
def innerTurns (N e : ℕ) (σ : Equiv.Perm (Fin N)) : List (Fin (N + N) × Fin (N + N)) :=
  ((List.finRange N).filter fun k : Fin N => decide (e ≤ (k : ℕ))).map fun k =>
    (rightStrand (σ k), leftStrand k)

theorem mem_innerTurns {e : ℕ} {σ : Equiv.Perm (Fin N)} {x : Fin (N + N) × Fin (N + N)} :
    x ∈ innerTurns N e σ ↔ ∃ k : Fin N, e ≤ k ∧ (rightStrand (σ k), leftStrand k) = x := by
  simp [innerTurns]

theorem nodup_innerTurns (e : ℕ) (σ : Equiv.Perm (Fin N)) :
    ((innerTurns N e σ).flatMap fun x => [x.1, x.2]).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_innerTurns.1 hx
    simp [rightStrand_ne_leftStrand]
  · rw [innerTurns, List.pairwise_map]
    refine ((List.nodup_finRange N).filter _).imp fun {i j} h => ?_
    simp [List.disjoint_left, rightStrand_inj, leftStrand_inj, rightStrand_ne_leftStrand,
      leftStrand_ne_rightStrand, h]

theorem pairsSet_innerTurns (e : ℕ) (σ : Equiv.Perm (Fin N)) :
    pairsSet (innerTurns N e σ) = (insideFrom N e).map (rightPerm σ).toEmbedding := by
  ext z
  simp only [mem_pairsSet, mem_innerTurns, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨-, ⟨k, hk, rfl⟩, rfl | rfl⟩
    · exact ⟨rightStrand k, by simp [hk, k.isLt], rightPerm_rightStrand σ k⟩
    · exact ⟨leftStrand k, by simp [hk, k.isLt], rightPerm_leftStrand σ k⟩
  · rintro ⟨y, hy, rfl⟩
    induction y using strand_cases with
    | hl k => exact ⟨_, ⟨k, by simpa using hy, rfl⟩, .inr (rightPerm_leftStrand σ k)⟩
    | hr k => exact ⟨_, ⟨k, by simpa using hy, rfl⟩, .inl (rightPerm_rightStrand σ k)⟩

theorem pairsSet_map_swap {m : ℕ} (P : List (Fin m × Fin m)) :
    pairsSet (P.map Prod.swap) = pairsSet P := by
  ext z
  simp only [mem_pairsSet, List.mem_map]
  constructor
  · rintro ⟨-, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, h.symm⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, ⟨x, hx, rfl⟩, h.symm⟩

theorem nodup_map_swap {m : ℕ} {P : List (Fin m × Fin m)}
    (h : (P.flatMap fun x => [x.1, x.2]).Nodup) :
    ((P.map Prod.swap).flatMap fun x => [x.1, x.2]).Nodup := by
  rw [List.flatMap_map]
  exact (List.Perm.flatMap_left P fun x _ => List.Perm.swap x.1 x.2 []).nodup_iff.2 h

variable [Algebra ℚ R] (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The inverse regrouping of the cups of a block. -/
theorem cupFactorInv_mul_cupFactor {s : Fin n → ℕ} (p : Fin n) (hp : 1 ≤ s p) :
    cupFactorInv Φ N s p * cupFactor Φ N s p = 1 ∧
      cupFactor Φ N s p * cupFactorInv Φ N s p = 1 := by
  simp only [cupFactor, cupFactorInv]
  set st := blockStart s p
  have dl : ∀ {a b a' b' : ℕ}, Disjoint (leftBetween N a b) (rightBetween N a' b') :=
    fun {a b a' b'} =>
    disjoint_leftBetween_rightBetween a b a' b'
  have d₁ : Disjoint (leftBetween N (st + s p) N ∪ rightBetween N st N)
      (leftBetween N (st + 1) (st + s p)) :=
    Finset.disjoint_union_left.2 ⟨disjoint_leftBetween (by omega), dl.symm⟩
  have d₂ : Disjoint (leftBetween N (st + s p) N ∪ rightBetween N st N)
      (leftBetween N st (st + 1)) :=
    Finset.disjoint_union_left.2 ⟨disjoint_leftBetween (by omega), dl.symm⟩
  have d₃ : Disjoint (leftBetween N (st + 1) (st + s p)) (leftBetween N st (st + 1)) :=
    disjoint_leftBetween (by omega)
  have d₄ : Disjoint (insideFrom N (st + s p)) (rightBetween N (st + 1) (st + s p)) :=
    Finset.disjoint_union_left.2 ⟨dl, disjoint_rightBetween (by omega)⟩
  have d₅ : Disjoint (insideFrom N (st + s p)) (rightBetween N st (st + 1)) :=
    Finset.disjoint_union_left.2 ⟨dl, disjoint_rightBetween (by omega)⟩
  have d₆ : Disjoint (rightBetween N (st + 1) (st + s p)) (rightBetween N st (st + 1)) :=
    disjoint_rightBetween (by omega)
  have d₇ : Disjoint (leftBetween N (st + 1) (st + s p))
      (leftBetween N (st + s p) N ∪ rightBetween N (st + 1) N) :=
    Finset.disjoint_union_right.2 ⟨disjoint_leftBetween (by omega), dl⟩
  have d₈ : Disjoint (leftBetween N (st + s p) N ∪ rightBetween N (st + 1) N)
      (rightBetween N st (st + 1)) :=
    Finset.disjoint_union_left.2 ⟨dl, disjoint_rightBetween (by omega)⟩
  constructor
  · simp only [mul_assoc]
    rw [← mul_assoc (assoc (leftBetween N st (st + 1)) _ _ Φ),
      assoc_mul_rev hΦ d₃.symm d₂.symm d₁.symm, one_mul,
      ← mul_assoc (assoc (rightBetween N st (st + 1)) (rightBetween N (st + 1) (st + s p)) _ Φ),
      assoc_mul_rev hΦ d₆.symm d₅.symm d₄.symm, one_mul,
      assoc_mul_rev hΦ d₈.symm dl.symm d₇.symm]
  · simp only [mul_assoc]
    rw [← mul_assoc (assoc (leftBetween N (st + 1) (st + s p)) _ _ Φ),
      assoc_mul_rev hΦ d₇ dl d₈, one_mul,
      ← mul_assoc (assoc (insideFrom N (st + s p)) _ _ Φ),
      assoc_mul_rev hΦ d₄ d₅ d₆, one_mul, assoc_mul_rev hΦ d₁ d₂ d₃]

/-- The inverse regrouping is inverse. -/
theorem cupRegroupInv_mul_cupRegroup {s : Fin n → ℕ} (hs : ∀ q, 1 ≤ s q) :
    cupRegroupInv Φ N s * cupRegroup Φ N s = 1 ∧
      cupRegroup Φ N s * cupRegroupInv Φ N s = 1 := by
  rw [cupRegroup, cupRegroupInv]
  induction List.finRange n with
  | nil => simp
  | cons p K ih =>
    obtain ⟨h₁, h₂⟩ := cupFactorInv_mul_cupFactor (N := N) hΦ p (hs p)
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    constructor
    · rw [mul_assoc, ← mul_assoc ((K.map _).prod), ih.1, one_mul, h₁]
    · rw [mul_assoc, ← mul_assoc (cupFactor Φ N s p), h₂, one_mul, ih.2]

omit hΦ [Algebra ℚ R] in
/-- The sets of a doubled block by its strands. -/
theorem insideFrom_union_rightBetween {k : ℕ} (h : k + 1 < N) :
    leftBetween N (k + 2) N ∪ rightBetween N k N =
        insideFrom N (k + 2) ∪ {rightStrand ⟨k + 1, h⟩, rightStrand ⟨k, by omega⟩} ∧
      leftBetween N (k + 2) N ∪ rightBetween N (k + 1) N =
        insideFrom N (k + 2) ∪ {rightStrand ⟨k + 1, h⟩} := by
  constructor <;> ext z <;> induction z using strand_cases <;>
    simp [rightStrand_inj, leftStrand_ne_rightStrand] <;>
    (try simp only [Fin.ext_iff]) <;> omega

omit hΦ [Algebra ℚ R] in
/-- A series on two neighbouring braided strands commutes with the regroupings further in. -/
theorem commute_turnAt_cupFactor {s : Fin n → ℕ} {p : Fin n} {k : ℕ} (hk : k + 2 ≤ blockStart s p)
    (u : ChordSeries R 2) :
    Commute (turnAt u N k) (toChordSeries (cupFactor Φ N s p)) ∧
      Commute (turnAt u N k) (toChordSeries (cupFactorInv Φ N s p)) := by
  unfold turnAt
  split_ifs with h
  · simp only [cupFactor, cupFactorInv, map_mul]
    refine ⟨((?_ : Commute _ _).mul_right ?_).mul_right ?_,
      ((?_ : Commute _ _).mul_right ?_).mul_right ?_⟩
    all_goals
      refine commute_extendStrands_assoc _ (i := none) (fun a => ?_) u Φ
      have := a.isLt
      simp only [rightPair_apply, StrandBlocks.blockMap, Finset.mem_union, mem_insideFrom,
        rightStrand_mem_rightBetween, rightStrand_notMem_leftBetween, false_or]
      split_ifs <;> first | omega | rfl
  · exact ⟨Commute.one_left _, Commute.one_left _⟩

omit hΦ [Algebra ℚ R] in
/-- Series on separate pairs of neighbouring strands commute. -/
theorem commute_turnAt {j k : ℕ} (hjk : j + 2 ≤ k) (u v : ChordSeries R 2) :
    Commute (turnAt u N j) (turnAt v N k) := by
  unfold turnAt
  split_ifs
  · refine commute_extendStrands_of_disjoint _ _ (fun a b => ?_) u v
    have := a.isLt
    have := b.isLt
    simp [rightPair_apply, rightStrand_inj]
    omega
  all_goals first | exact Commute.one_left _ | exact Commute.one_right _

section Cups

variable {q : Fin l → List (Fin (N + N) × Bool)} (hq : IsGluing q)
  {s : Fin n → ℕ} (hs : ∀ p, s p = 1 ∨ s p = 2) (hN : ∑ p, s p = N)
include hs hN

/-- The regrouping of the cups of a block at the bottom. -/
theorem join_cupFactor (hcup : ∀ k, IsTurn q (leftStrand k, false) (rightStrand k, true))
    (p : Fin n) (Z : ChordSeries R (N + N)) :
    join hq (Z * toChordSeries (cupFactor Φ N s p)) =
      join hq (Z * if s p = 2 then turnAt (cupTurn Φ) N (blockStart s p) else 1) := by
  rcases hs p with hp | hp
  · rw [if_neg (by omega), cupFactor]
    simp [hp, leftBetween_of_le, rightBetween_of_le, assoc_empty_left hΦ, assoc_empty_middle hΦ]
  have h : blockStart s p + 1 < N := by
    have := blockStart_add_le_of_sum hN p
    omega
  rw [if_pos hp, cupFactor, turnAt, dif_pos h]
  rw [hp]
  generalize blockStart s p = k at h
  rw [(insideFrom_union_rightBetween h).1, (insideFrom_union_rightBetween h).2,
    leftBetween_singleton (by omega : k < N), rightBetween_singleton (by omega : k < N),
    show k + 2 = k + 1 + 1 from rfl, leftBetween_singleton h, rightBetween_singleton h]
  set P := (innerTurns N (k + 1 + 1) 1).map Prod.swap
  have hP : pairsSet P = insideFrom N (k + 1 + 1) := by
    rw [pairsSet_map_swap, pairsSet_innerTurns, rightPerm_one, Equiv.Perm.one_def,
      Equiv.refl_toEmbedding, Finset.map_refl]
  rw [← hP]
  refine join_doubledCup hΦ hq ?_ (hcup _) (hcup _) P (nodup_map_swap (nodup_innerTurns _ _)) ?_ ?_
    _ rfl Z
  · simp [leftStrand_inj, rightStrand_inj, leftStrand_ne_rightStrand]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, -, rfl⟩ := mem_innerTurns.1 hy
    exact hcup j
  · simp [hP]

/-- The regroupings of the cups at the bottom. -/
theorem join_cupRegroup (hcup : ∀ k, IsTurn q (leftStrand k, false) (rightStrand k, true))
    (Y : ChordSeries R (N + N)) :
    join hq (Y * toChordSeries (cupRegroup Φ N s)) =
      join hq (Y * doubledTurns (cupTurn Φ) N s (List.finRange n).reverse) := by
  have hdesc : (List.finRange n).reverse.Pairwise fun p q =>
      blockStart s q + s q ≤ blockStart s p :=
    (List.pairwise_reverse.2 (List.pairwise_lt_finRange n)).imp fun h => blockStart_add_le s h
  rw [cupRegroup, doubledTurns]
  generalize (List.finRange n).reverse = K at hdesc ⊢
  induction K generalizing Y with
  | nil => simp
  | cons p K ih =>
    obtain ⟨hp, hK⟩ := List.pairwise_cons.1 hdesc
    have hc : Commute (toChordSeries (cupFactor Φ N s p))
        (K.map fun q => if s q = 2 then turnAt (cupTurn Φ) N (blockStart s q) else 1).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hx
      have := hp q hq'
      split_ifs with h2
      · exact (commute_turnAt_cupFactor (by omega) _).1.symm
      · exact Commute.one_right _
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [← mul_assoc, ih _ hK, mul_assoc, hc.eq, ← mul_assoc, join_cupFactor hΦ hq hs hN hcup,
      mul_assoc]
    refine congrArg (fun x => join hq (Y * x))
      (Commute.eq (Commute.list_prod_left _ _ fun x hx => ?_))
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hx
    have := hp q hq'
    by_cases h₂ : s q = 2
    · by_cases h₁ : s p = 2
      · rw [if_pos h₁, if_pos h₂]
        exact commute_turnAt (by omega) _ _
      · rw [if_neg h₁]
        exact Commute.one_right _
    · rw [if_neg h₂]
      exact Commute.one_left _

/-- **The bottom of a cable.** Glued with cups at all positions, the regroupings of the cups are
the regrouping at one cup on the copies of each doubled strand. -/
theorem glue_cupRegroup {k : ℕ} {p : Fin k → List (Fin (N + N) × Bool)} (hp : IsGluing p)
    (hcup : ∀ a, IsCup p (leftStrand a) (rightStrand a)) (Y : ChordSeries R (N + N)) (d : ℕ) :
    FramedChordSpace.glue hp (component R (N + N) d (Y * toChordSeries (cupRegroup Φ N s))) =
      FramedChordSpace.glue hp (component R (N + N) d
        (Y * doubledTurns (cupTurn Φ) N s (List.finRange n).reverse)) :=
  glue_eq_of_join_of_turns hp (s := fun a => (leftStrand a, false))
    (t := fun a => (rightStrand a, true)) hcup (fun a b h => by simp at h)
    (fun q hq hturn => join_cupRegroup hΦ hq hs hN hturn Y) d

/-- The inverse regrouping of the cups of a block at the top, the braided strands renamed. -/
theorem join_cupFactorInv {σ : Equiv.Perm (Fin N)}
    (hcap : ∀ k, IsTurn q (rightStrand (σ k), true) (leftStrand k, false)) (p : Fin n)
    (Z : ChordSeries R (N + N)) :
    join hq (permuteStrands (rightPerm σ) (toChordSeries (cupFactorInv Φ N s p)) * Z) =
      join hq (permuteStrands (rightPerm σ)
        (if s p = 2 then turnAt (capTurn Φ) N (blockStart s p) else 1) * Z) := by
  rcases hs p with hp | hp
  · rw [if_neg (by omega), cupFactorInv]
    simp [hp, leftBetween_of_le, rightBetween_of_le, assoc_empty_middle hΦ, assoc_empty_right hΦ]
  have h : blockStart s p + 1 < N := by
    have := blockStart_add_le_of_sum hN p
    omega
  rw [if_pos hp, cupFactorInv, turnAt, dif_pos h]
  rw [hp]
  generalize blockStart s p = k at h
  rw [(insideFrom_union_rightBetween h).1, (insideFrom_union_rightBetween h).2,
    leftBetween_singleton (by omega : k < N), rightBetween_singleton (by omega : k < N),
    show k + 2 = k + 1 + 1 from rfl, leftBetween_singleton h, rightBetween_singleton h,
    permuteStrands_toChordSeries]
  simp only [map_mul (relabel _), relabel_assoc, Finset.map_union, Finset.map_insert,
    Finset.map_singleton, Equiv.coe_toEmbedding, rightPerm_rightStrand, rightPerm_leftStrand,
    ← pairsSet_innerTurns]
  rw [show permuteStrands (rightPerm σ) (extendStrands (rightPair h) (capTurn Φ)) =
    extendStrands ((rightPair h).trans (rightPerm σ).toEmbedding) (capTurn Φ) from
      extendStrands_extendStrands _ _ _ (fun _ => rfl) _]
  refine join_doubledCap hΦ hq ?_ (hcap _) (hcap _) _ (nodup_innerTurns _ _) ?_ ?_ _ ?_ Z
  · simp [leftStrand_inj, rightStrand_inj, leftStrand_ne_rightStrand]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_innerTurns.1 hx
    exact hcap j
  · intro z hz
    obtain ⟨y, hy, rfl⟩ : ∃ y, y ∉ insideFrom N (k + 1 + 1) ∧ rightPerm σ y = z := by
      refine ⟨(rightPerm σ).symm z, fun hy => ?_, Equiv.apply_symm_apply _ _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
      · simp only [← rightPerm_rightStrand σ, Equiv.symm_apply_apply,
          show ∀ j, (rightPerm σ).symm (leftStrand j) = leftStrand j from fun j =>
            (Equiv.symm_apply_eq _).2 (rightPerm_leftStrand σ j).symm] at hy
        simp at hy
    rw [pairsSet_innerTurns]
    simpa [Finset.mem_map'] using hy
  · funext a
    fin_cases a <;> simp [rightPair_apply, rightPerm_rightStrand]

/-- The inverse regroupings of the cups of blocks in their order, at the top. -/
theorem join_cupFactorInv_list {σ : Equiv.Perm (Fin N)}
    (hcap : ∀ k, IsTurn q (rightStrand (σ k), true) (leftStrand k, false)) :
    ∀ K : List (Fin n), K.Pairwise (fun p r => blockStart s p + s p ≤ blockStart s r) →
      ∀ Z : ChordSeries R (N + N),
        join hq (permuteStrands (rightPerm σ)
            (toChordSeries (K.map (cupFactorInv Φ N s)).prod) * Z) =
          join hq (permuteStrands (rightPerm σ) (doubledTurns (capTurn Φ) N s K) * Z)
  | [], _, Z => by simp [doubledTurns]
  | p :: K, hasc, Z => by
    obtain ⟨hp, hK⟩ := List.pairwise_cons.1 hasc
    have hc : Commute (if s p = 2 then turnAt (capTurn Φ) N (blockStart s p) else 1)
        (toChordSeries (K.map (cupFactorInv Φ N s)).prod) := by
      rw [map_list_prod]
      refine Commute.list_prod_right _ _ fun x hx => ?_
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have := hp r hr
      by_cases h : s p = 2
      · rw [if_pos h]
        exact (commute_turnAt_cupFactor (by omega) _).2
      · rw [if_neg h]
        exact Commute.one_left _
    have hc' : Commute (if s p = 2 then turnAt (capTurn Φ) N (blockStart s p) else 1)
        (doubledTurns (capTurn Φ) N s K) := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      have := hp r hr
      by_cases h₂ : s r = 2
      · by_cases h₁ : s p = 2
        · rw [if_pos h₁, if_pos h₂]
          exact commute_turnAt (by omega) _ _
        · rw [if_neg h₁]
          exact Commute.one_left _
      · rw [if_neg h₂]
        exact Commute.one_right _
    simp only [doubledTurns, List.map_cons, List.prod_cons, map_mul toChordSeries]
    rw [map_mul (permuteStrands _), mul_assoc, join_cupFactorInv hΦ hq hs hN hcap, ← mul_assoc,
      (hc.map (permuteStrands (rightPerm σ))).eq, mul_assoc, join_cupFactorInv_list hcap K hK,
      ← mul_assoc, ← map_mul (permuteStrands _), ← hc'.eq]
    rfl

end Cups

end Canon.FiniteType.CupTree

end
