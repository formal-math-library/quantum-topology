import Canon.Other.Proofs.Lemmas.FiniteType.Zigzag.Doubled
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.TwistClosure
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableLetter

/-!
# The value of a word on nested cups in the comb of the braided strands

In nested cups the strands can be regrouped so that the returning strands stand singly outside the
comb of the braided ones, which is bracketed from the outer one. Conjugated by these regroupings,
the value that a Drinfeld series gives to a letter is the crossing of two single strands beside
the block of the outer braided strands.

## Main definitions

* `Canon.FiniteType.CupTree.combSeries`: the regroupings from nested cups to the comb.
* `Canon.FiniteType.StrandBlocks.placeCrossing`: the crossing of a letter in the comb.
* `Canon.FiniteType.StrandBlocks.placeValue`: the series of a word in the comb.
* `Canon.FiniteType.CupTree.rightPlaces`: the braided strands as the places of the comb.

## Main results

* `Canon.FiniteType.CupTree.letterValue_toChordSeries`: the value of a letter on horizontal
  chords.
* `Canon.FiniteType.CupTree.relabel_combSeries_mul_letterSeries`: the conjugation.
* `Canon.FiniteType.CupTree.permuteStrands_combSeries_mul_braidValue`: the value of a word.
-/

noncomputable section

namespace Canon.FiniteType

open HorizontalChordAlgebra GradedCompletion StrandBlocks

variable {R : Type*} [CommRing R] {N M n : ℕ} {Φ : FreeSeries R (Fin 2)}

/-- An associator on clusters is the associator of their blocks. -/
theorem ChordSeries.onClusters_toChordSeries_assoc (f : Fin N → Fin 4)
    {A B C : Finset (Fin N)} (hA : ∀ s, s ∈ A ↔ f s = 0) (hB : ∀ s, s ∈ B ↔ f s = 1)
    (hC : ∀ s, s ∈ C ↔ f s = 2) :
    ChordSeries.onClusters f (toChordSeries (onThreeStrands Φ)) =
      toChordSeries (assoc A B C Φ) := by
  rw [ChordSeries.onClusters, AlgHom.comp_apply,
    extendStrands_toChordSeries _ ![some 0, some 1, some 2, none] (by decide),
    pullStrands_toChordSeries f _ (fun _ => rfl), strandMapSeries_strandMapSeries, assoc]
  refine congrArg (fun g => toChordSeries (strandMapSeries g _)) (funext fun s => ?_)
  simp only [StrandBlocks.blockMap, hA, hB, hC, Option.bind_some]
  generalize f s = t
  fin_cases t <;> rfl

/-- Permuting the strands of horizontal series renames them. -/
theorem permuteStrands_toChordSeries (σ : Equiv.Perm (Fin N))
    (x : gradedCompletion (degree R N)) :
    ChordSeries.permuteStrands σ (toChordSeries x) = toChordSeries (relabel σ x) :=
  extendStrands_toChordSeries σ.toEmbedding _ (fun a i => by
    simp only [Option.some.injEq, Equiv.coe_toEmbedding, Equiv.symm_apply_eq]
    exact eq_comm) x

/-- The strands over a set in an embedding are its image. -/
theorem StrandBlocks.preimage_eq_map {ι : Fin M ↪ Fin N} {f : Fin N → Option (Fin M)}
    (hf : ∀ a i, f a = some i ↔ ι i = a) (A : Finset (Fin M)) : preimage f A = A.map ι := by
  ext a
  simp [mem_preimage, hf]

variable [Algebra ℚ R]

/-- The half-twist of two strands with exponent minus one is the exponential of minus half their
chord. -/
theorem toChordSeries_halfBraid_singleton_neg {i j : Fin N} (h : i ≠ j) :
    toChordSeries (halfBraid (R := R) {i} {j} (-1)) = ChordSeries.expNegHalfChord i j :=
  left_inv_eq_right_inv (a := ChordSeries.expHalfChord i j)
    (by rw [← DoubledZigzag.toChordSeries_halfBraid_singleton h, ← map_mul, halfBraid_neg_mul,
      map_one])
    (ChordSeries.expHalfChord_mul_expNegHalfChord i j)

namespace StrandBlocks

variable (Φ) in
/-- The series of a letter in the comb bracketed from the first place, the strands named by their
places below it. -/
def placeCrossing (i : Fin (n - 1)) (c : ℤ) : gradedCompletion (degree R n) :=
  blockCrossing (Finset.Iio (BraidGroup.left i)) {BraidGroup.right i} {BraidGroup.left i} c Φ

/-- It is the crossing of the representation with its two strands renamed. -/
theorem relabel_swap_crossing_eq_placeCrossing (i : Fin (n - 1)) (c : ℤ) :
    relabel (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)) (crossing Φ i c) =
      placeCrossing Φ i c := by
  rw [relabel_swap_crossing, placeCrossing, blockCrossing, halfBraid_comm {BraidGroup.left i}]

variable (Φ) in
/-- The series of a word in the comb, the first letter at the bottom. -/
def placeValue : BraidWord n → gradedCompletion (degree R n)
  | [] => 1
  | a :: l => relabel (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)) (placeValue l) *
      placeCrossing Φ a.1 (if a.2 then 1 else -1)

/-- The series of a concatenation. -/
theorem placeValue_append : ∀ u v : BraidWord n,
    placeValue Φ (u ++ v) =
      relabel (BraidGroup.toPerm (BraidGroup.ofWord u)) (placeValue Φ v) * placeValue Φ u
  | [], v => by simp [placeValue]
  | (i, b) :: u, v => by
    simp only [List.cons_append, placeValue, placeValue_append u v, map_mul, relabel_relabel,
      mul_assoc, BraidGroup.ofWord_cons]
    cases b <;> simp [Equiv.swap_inv]

end StrandBlocks

namespace CupTree

/-- The returning strands inside a position. -/
def leftAbove (k : Fin n) : Finset (Fin (n + n)) :=
  (Finset.Ioi k).map (Fin.castAddEmb n)

/-- The braided strands inside a position. -/
def rightAbove (k : Fin n) : Finset (Fin (n + n)) :=
  (Finset.Ioi k).map (Fin.natAddEmb n)

/-- The braided strands outside a position. -/
def rightBelow (k : Fin n) : Finset (Fin (n + n)) :=
  (Finset.Iio k).map (Fin.natAddEmb n)

/-- All strands inside a position. -/
def inside (k : Fin n) : Finset (Fin (n + n)) :=
  leftAbove k ∪ rightAbove k

omit [Algebra ℚ R] in
theorem mem_leftAbove {k : Fin n} {s : Fin (n + n)} :
    s ∈ leftAbove k ↔ ∃ q, k < q ∧ leftStrand q = s := by
  simp [leftAbove, leftStrand]

omit [Algebra ℚ R] in
theorem mem_rightAbove {k : Fin n} {s : Fin (n + n)} :
    s ∈ rightAbove k ↔ ∃ q, k < q ∧ rightStrand q = s := by
  simp only [rightAbove, Finset.mem_map, Finset.mem_Ioi]
  rfl

omit [Algebra ℚ R] in
theorem mem_rightBelow {k : Fin n} {s : Fin (n + n)} :
    s ∈ rightBelow k ↔ ∃ q, q < k ∧ rightStrand q = s := by
  simp only [rightBelow, Finset.mem_map, Finset.mem_Iio]
  rfl

omit [Algebra ℚ R] in
theorem leftStrand_inj {p q : Fin n} : leftStrand p = leftStrand q ↔ p = q :=
  Fin.castAdd_inj

omit [Algebra ℚ R] in
theorem rightStrand_inj {p q : Fin n} : rightStrand p = rightStrand q ↔ p = q :=
  Fin.natAdd_inj n

omit [Algebra ℚ R] in
theorem rightStrand_ne_leftStrand (p q : Fin n) : rightStrand p ≠ leftStrand q :=
  (leftStrand_ne_rightStrand q p).symm

omit [Algebra ℚ R] in
theorem leftStrand_mem_leftAbove {k q : Fin n} : leftStrand q ∈ leftAbove k ↔ k < q := by
  simp [mem_leftAbove, leftStrand_inj]

omit [Algebra ℚ R] in
theorem rightStrand_mem_rightAbove {k q : Fin n} : rightStrand q ∈ rightAbove k ↔ k < q := by
  simp [mem_rightAbove, rightStrand_inj]

omit [Algebra ℚ R] in
theorem rightStrand_notMem_leftAbove {k q : Fin n} : rightStrand q ∉ leftAbove k := by
  simp [mem_leftAbove, leftStrand_ne_rightStrand]

omit [Algebra ℚ R] in
theorem leftStrand_notMem_rightAbove {k q : Fin n} : leftStrand q ∉ rightAbove k := by
  simp [mem_rightAbove, rightStrand_ne_leftStrand]

omit [Algebra ℚ R] in
/-- The cluster of a returning strand by its position. -/
theorem blockMap_leftStrand {α : Type*} {m : ℕ} (l₀ l₁ r₀ r₁ rest : α) (q : Fin (m + 2)) :
    blockMap l₀ l₁ r₀ r₁ rest
        (leftStrand q) = if q = 0 then l₀ else if q = 1 then l₁ else rest := by
  simp only [blockMap, leftStrand, Fin.addCases_left]
  induction q using Fin.cases with
  | zero => rfl
  | succ q =>
    induction q using Fin.cases with
    | zero => rfl
    | succ q =>
      rw [if_neg (Fin.succ_ne_zero _), if_neg (show q.succ.succ ≠ 1 from
        fun h => Fin.succ_ne_zero q (Fin.succ_injective _ h))]
      rfl

omit [Algebra ℚ R] in
/-- The cluster of a braided strand by its position. -/
theorem blockMap_rightStrand {α : Type*} {m : ℕ} (l₀ l₁ r₀ r₁ rest : α) (q : Fin (m + 2)) :
    blockMap l₀ l₁ r₀ r₁ rest (rightStrand q) =
      if q = 0 then r₀ else if q = 1 then r₁ else rest := by
  simp only [blockMap, rightStrand, Fin.addCases_right]
  induction q using Fin.cases with
  | zero => rfl
  | succ q =>
    induction q using Fin.cases with
    | zero => rfl
    | succ q =>
      rw [if_neg (Fin.succ_ne_zero _), if_neg (show q.succ.succ ≠ 1 from
        fun h => Fin.succ_ne_zero q (Fin.succ_injective _ h))]
      rfl

omit [Algebra ℚ R] in
theorem rightStrand_mem_rightBelow {k q : Fin n} : rightStrand q ∈ rightBelow k ↔ q < k := by
  simp [mem_rightBelow, rightStrand_inj]

omit [Algebra ℚ R] in
theorem leftStrand_mem_inside {k q : Fin n} : leftStrand q ∈ inside k ↔ k < q := by
  simp [inside, leftStrand_mem_leftAbove, leftStrand_notMem_rightAbove]

omit [Algebra ℚ R] in
theorem rightStrand_mem_inside {k q : Fin n} : rightStrand q ∈ inside k ↔ k < q := by
  simp [inside, rightStrand_mem_rightAbove, rightStrand_notMem_leftAbove]

omit [Algebra ℚ R] in
theorem leftStrand_notMem_rightBelow {k q : Fin n} : leftStrand q ∉ rightBelow k := by
  simp [mem_rightBelow, rightStrand_ne_leftStrand]

omit [Algebra ℚ R] in
/-- The strands inside a position are apart from the braided strands outside it. -/
theorem disjoint_inside_rightBelow (k : Fin n) : Disjoint (inside k) (rightBelow k) := by
  refine Finset.disjoint_left.2 fun s h h' => ?_
  obtain ⟨q, hq, rfl⟩ := mem_rightBelow.1 h'
  exact (rightStrand_mem_inside.1 h).not_gt hq

variable (Φ) in
/-- The series of a letter on horizontal chords: two regroupings, half a chord between the two
braided strands, and two regroupings back. -/
def letterSeries (i : Fin (n - 1)) (c : ℤ) : gradedCompletion (degree R (n + n)) :=
  let p := rightStrand (BraidGroup.left i)
  let q := rightStrand (BraidGroup.right i)
  let b := leftStrand (BraidGroup.right i)
  let X := inside (BraidGroup.right i)
  assoc {q} (X ∪ {p}) {b} Φ * assoc {q} {p} X Φ * halfBraid {p} {q} c * assoc X {q} {p} Φ *
    assoc {b} (X ∪ {q}) {p} Φ

/-- The braided strands as the places of the comb. -/
def rightPlaces : Fin (n + n) → Option (Fin n) :=
  Fin.addCases (fun _ => none) some

omit [Algebra ℚ R] in
theorem rightPlaces_eq_some (s : Fin (n + n)) (q : Fin n) :
    rightPlaces s = some q ↔ Fin.natAddEmb n q = s := by
  induction s using strand_cases with
  | hl k => simpa [rightPlaces, leftStrand, rightStrand, -Fin.natAdd_eq_addNat] using
      (leftStrand_ne_rightStrand k q).symm
  | hr k => simp [rightPlaces, rightStrand, eq_comm, -Fin.natAdd_eq_addNat]

/-- A letter of the comb on the braided strands. -/
theorem strandMapSeries_rightPlaces_placeCrossing (i : Fin (n - 1)) (c : ℤ) :
    strandMapSeries rightPlaces (placeCrossing Φ i c) =
      blockCrossing (rightBelow (BraidGroup.left i)) {rightStrand (BraidGroup.right i)}
        {rightStrand (BraidGroup.left i)} c Φ := by
  have hd : Disjoint ({BraidGroup.right i} : Finset (Fin n)) {BraidGroup.left i} := by
    simp [Fin.ext_iff, BraidGroup.left, BraidGroup.right]
  simp only [placeCrossing, blockCrossing, map_mul, strandMapSeries_assoc,
    strandMapSeries_halfBraid _ hd, preimage_eq_map rightPlaces_eq_some, Finset.map_singleton,
    rightBelow]
  rfl

variable (Φ) in
/-- The regroupings at a position: the braided strand joins the comb of those outside it and the
returning strand is left outside of both. -/
def combFactor (k : Fin n) : gradedCompletion (degree R (n + n)) :=
  assoc (inside k) {rightStrand k} (rightBelow k) Φ *
    assoc {leftStrand k} (inside k ∪ {rightStrand k}) (rightBelow k) Φ

variable (Φ) in
/-- The regroupings from nested cups to the returning strands singly outside the comb of the
braided ones, those of the inner positions on top. -/
def combSeries (n : ℕ) : gradedCompletion (degree R (n + n)) :=
  ((List.finRange n).reverse.map (combFactor Φ)).prod

/-- The inner strands among all, backwards. -/
def innerPreimage (n : ℕ) : Fin ((n + 1) + (n + 1)) → Option (Fin (n + n)) :=
  Fin.addCases (Fin.cases none fun q => some (leftStrand q))
    (Fin.cases none fun q => some (rightStrand q))

omit [Algebra ℚ R] in
theorem innerPreimage_eq_some (a : Fin ((n + 1) + (n + 1))) (t : Fin (n + n)) :
    innerPreimage n a = some t ↔ innerEmb n t = a := by
  induction a using strand_cases with
  | hl k =>
    induction k using Fin.cases with
    | zero =>
      simp only [innerPreimage, leftStrand, Fin.addCases_left, Fin.cases_zero, reduceCtorEq,
        false_iff]
      exact fun h => ((range_innerEmb_iff _).2 (.inl rfl)) ⟨t, h⟩
    | succ q =>
      rw [← innerEmb_leftStrand, (innerEmb n).injective.eq_iff, innerEmb_leftStrand]
      simp [innerPreimage, leftStrand, eq_comm]
  | hr k =>
    induction k using Fin.cases with
    | zero =>
      simp only [innerPreimage, rightStrand, Fin.addCases_right, Fin.cases_zero, reduceCtorEq,
        false_iff]
      exact fun h => ((range_innerEmb_iff _).2 (.inr rfl)) ⟨t, h⟩
    | succ q =>
      rw [← innerEmb_rightStrand, (innerEmb n).injective.eq_iff, innerEmb_rightStrand]
      simp [innerPreimage, rightStrand, eq_comm, -Fin.natAdd_eq_addNat]

omit [Algebra ℚ R] in
theorem map_innerEmb_leftAbove (k : Fin n) :
    (leftAbove k).map (innerEmb n) = leftAbove k.succ := by
  rw [leftAbove, leftAbove, ← Fin.map_succEmb_Ioi, Finset.map_map, Finset.map_map]
  exact congrArg (fun e => Finset.map e _) (DFunLike.ext _ _ innerEmb_leftStrand)

omit [Algebra ℚ R] in
theorem map_innerEmb_rightAbove (k : Fin n) :
    (rightAbove k).map (innerEmb n) = rightAbove k.succ := by
  rw [rightAbove, rightAbove, ← Fin.map_succEmb_Ioi, Finset.map_map, Finset.map_map]
  exact congrArg (fun e => Finset.map e _) (DFunLike.ext _ _ innerEmb_rightStrand)

/-- The value of a letter is the series of the letter. -/
theorem letterValue_toChordSeries (b : Bool) :
    ∀ {n : ℕ} (i : Fin (n - 1)),
      letterValue (toChordSeries (onThreeStrands Φ)) i b =
        toChordSeries (letterSeries Φ i (if b then 1 else -1))
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i => by
    induction i using Fin.cases with
    | zero =>
      have h0 : BraidGroup.left (n := m + 2) (0 : Fin (m + 1)) = 0 := rfl
      have h1 : BraidGroup.right (n := m + 2) (0 : Fin (m + 1)) = 1 := rfl
      have hne : rightStrand (0 : Fin (m + 2)) ≠ rightStrand 1 := fun h => by
        simpa using rightStrand_inj.1 h
      show outerValue _ b = _
      rw [outerValue, letterSeries]
      simp only [h0, h1, map_mul, inside]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
        ?_) ?_
      rotate_left 2
      · cases b
        · exact (toChordSeries_halfBraid_singleton_neg hne).symm
        · exact (DoubledZigzag.toChordSeries_halfBraid_singleton hne).symm
      all_goals
        refine ChordSeries.onClusters_toChordSeries_assoc _ (fun s => ?_) (fun s => ?_)
          (fun s => ?_) <;>
        · induction s using strand_cases with
          | hl q =>
            simp only [Finset.mem_union, Finset.mem_singleton, leftStrand_inj,
              leftStrand_ne_rightStrand, leftStrand_mem_leftAbove, leftStrand_notMem_rightAbove,
              blockMap_leftStrand, or_false]
            split_ifs with e₀ e₁ <;> simp_all
            all_goals simp only [Fin.lt_def, Fin.ext_iff, Fin.val_one, Fin.val_zero] at *
            all_goals omega
          | hr q =>
            simp only [Finset.mem_union, Finset.mem_singleton, rightStrand_inj,
              rightStrand_ne_leftStrand, rightStrand_mem_rightAbove, rightStrand_notMem_leftAbove,
              blockMap_rightStrand, false_or]
            split_ifs with e₀ e₁ <;> simp_all
            all_goals simp only [Fin.lt_def, Fin.ext_iff, Fin.val_one, Fin.val_zero] at *
            all_goals omega
    | succ j =>
      have hl : BraidGroup.left (n := m + 2) j.succ = (BraidGroup.left (n := m + 1) j).succ :=
        Fin.ext (by simp [BraidGroup.left])
      have hr : BraidGroup.right (n := m + 2) j.succ = (BraidGroup.right (n := m + 1) j).succ :=
        Fin.ext (by simp [BraidGroup.right])
      have hd : Disjoint ({rightStrand (BraidGroup.left (n := m + 1) j)} : Finset _)
          {rightStrand (BraidGroup.right (n := m + 1) j)} := by
        rw [Finset.disjoint_singleton, ne_eq, rightStrand_inj]
        exact fun h => by simpa [BraidGroup.left, BraidGroup.right] using congrArg Fin.val h
      show ChordSeries.extendStrands (innerEmb (m + 1)) (letterValue _ j b) = _
      rw [letterValue_toChordSeries b (n := m + 1) j,
        extendStrands_toChordSeries _ _ innerPreimage_eq_some]
      simp only [letterSeries, inside, map_mul, strandMapSeries_assoc,
          strandMapSeries_halfBraid _ hd,
        preimage_eq_map innerPreimage_eq_some, Finset.map_union, Finset.map_singleton,
        innerEmb_leftStrand, innerEmb_rightStrand, map_innerEmb_leftAbove,
        map_innerEmb_rightAbove, hl, hr]

section Conjugation

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- Two regroupings in a row turn the exchange of their braided strands into the crossing of
these strands beside the outer ones. -/
theorem regroup_crossing {a b X p q W : Finset (Fin N)} (hab : Disjoint a b) (haX : Disjoint a X)
    (hap : Disjoint a p) (haq : Disjoint a q) (haW : Disjoint a W) (hbX : Disjoint b X)
    (hbp : Disjoint b p) (hbq : Disjoint b q) (hbW : Disjoint b W) (hXp : Disjoint X p)
    (hXq : Disjoint X q) (hXW : Disjoint X W) (hpq : Disjoint p q) (hpW : Disjoint p W)
    (hqW : Disjoint q W) (c : ℤ) :
    assoc X p (W ∪ q) Φ * assoc b (X ∪ p) (W ∪ q) Φ *
          (assoc (b ∪ X ∪ p) q W Φ * assoc a (b ∪ X ∪ p ∪ q) W Φ) *
        (assoc q (X ∪ p) b Φ * assoc q p X Φ * halfBraid p q c * assoc X q p Φ *
          assoc b (X ∪ q) p Φ) =
      blockCrossing W q p c Φ *
        (assoc X q (W ∪ p) Φ * assoc b (X ∪ q) (W ∪ p) Φ *
          (assoc (b ∪ X ∪ q) p W Φ * assoc a (b ∪ X ∪ q ∪ p) W Φ)) := by
  let H : Finset (Fin N) → gradedCompletion (degree R N) := fun P =>
    assoc X P W Φ * assoc b (X ∪ P) W Φ * assoc a (b ∪ X ∪ P) W Φ
  have key : ∀ {p q : Finset (Fin N)}, Disjoint a p → Disjoint a q → Disjoint b p →
      Disjoint b q → Disjoint X p → Disjoint X q → Disjoint p q → Disjoint p W → Disjoint q W →
      assoc W p q Φ * (assoc X q (W ∪ p) Φ * assoc b (X ∪ q) (W ∪ p) Φ *
          (assoc (b ∪ X ∪ q) p W Φ * assoc a (b ∪ X ∪ q ∪ p) W Φ)) =
        H (q ∪ p) * (assoc X q p Φ * assoc b (X ∪ q) p Φ) := by
    intro p q hap haq hbp hbq hXp hXq hpq hpW hqW
    have P₁ := assoc_pentagon hΦ hXq hXp hXW hpq.symm hpW
    have P₂ := assoc_pentagon hΦ (show Disjoint b (X ∪ q) by simp [hbX, hbq]) hbp hbW
      (show Disjoint (X ∪ q) p by simp [hXp, hpq.symm]) hpW
    have c₁ : Commute (assoc X q p Φ) (assoc b (X ∪ q ∪ p) W Φ) :=
      commute_assoc_of_mem (assoc_mem_seriesInside (S := X ∪ q ∪ p)
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)
        (.inr (.inl subset_rfl)) (by simp [hbX, hbq, hbp]) hbW (by simp [hXW, hqW, hpW])
    have hin : ∀ {u : Finset (Fin N)}, u ⊆ b ∪ X ∪ q ∪ p → ∀ {v w : Finset (Fin N)},
        v ⊆ b ∪ X ∪ q ∪ p → w ⊆ b ∪ X ∪ q ∪ p →
          Commute (assoc u v w Φ) (assoc a (b ∪ X ∪ q ∪ p) W Φ) := fun hu _ _ hv hw =>
      commute_assoc_of_mem (assoc_mem_seriesInside hu hv hw) (.inr (.inl subset_rfl))
        (by simp [hab, haX, haq, hap]) haW (by simp [hbW, hXW, hqW, hpW])
    obtain ⟨hsb, hsX, hsq, hsp⟩ : b ⊆ b ∪ X ∪ q ∪ p ∧ X ⊆ b ∪ X ∪ q ∪ p ∧ q ⊆ b ∪ X ∪ q ∪ p ∧
        p ⊆ b ∪ X ∪ q ∪ p := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x hx <;> simp [hx]
    calc _ = assoc W p q Φ * assoc X q (p ∪ W) Φ *
          (assoc b (X ∪ q) (p ∪ W) Φ * assoc (b ∪ (X ∪ q)) p W Φ) *
            assoc a (b ∪ X ∪ q ∪ p) W Φ := by
          simp only [mul_assoc, Finset.union_comm W p, Finset.union_assoc]
      _ = assoc W p q Φ * (assoc X q (p ∪ W) Φ * assoc (X ∪ q) p W Φ) *
          assoc b (X ∪ q ∪ p) W Φ * (assoc b (X ∪ q) p Φ * assoc a (b ∪ X ∪ q ∪ p) W Φ) := by
          rw [← P₂]
          simp only [mul_assoc]
      _ = assoc W p q Φ * assoc q p W Φ * assoc X (q ∪ p) W Φ *
          (assoc X q p Φ * assoc b (X ∪ q ∪ p) W Φ) *
            (assoc b (X ∪ q) p Φ * assoc a (b ∪ X ∪ q ∪ p) W Φ) := by
          rw [← P₁]
          simp only [mul_assoc]
      _ = assoc X (q ∪ p) W Φ * assoc b (X ∪ q ∪ p) W Φ *
          (assoc X q p Φ * (assoc b (X ∪ q) p Φ * assoc a (b ∪ X ∪ q ∪ p) W Φ)) := by
          rw [assoc_mul_rev hΦ hpW.symm hqW.symm hpq, one_mul, c₁.eq]
          simp only [mul_assoc]
      _ = _ := by
          rw [(hin hsb (Finset.union_subset hsX hsq) hsp).eq, ← mul_assoc (assoc X q p Φ),
            (hin hsX hsq hsp).eq]
          simp only [H, Finset.union_assoc, mul_assoc]
  have hE : Commute (halfBraid (R := R) p q c) (H (p ∪ q)) := by
    have hin : halfBraid p q c ∈ seriesInside (R := R) (p ∪ q) :=
      halfBraid_mem_seriesInside Finset.subset_union_left Finset.subset_union_right c
    exact ((commute_assoc_of_mem hin (.inr (.inl subset_rfl)) (by simp [hXp, hXq]) hXW
        (by simp [hpW, hqW])).mul_right
      (commute_assoc_of_mem hin (.inr (.inl Finset.subset_union_right))
        (by simp [hbX, hbp, hbq]) hbW (by simp [hXW, hpW, hqW]))).mul_right
      (commute_assoc_of_mem hin (.inr (.inl Finset.subset_union_right))
        (by simp [hab, haX, hap, haq]) haW (by simp [hbW, hXW, hpW, hqW]))
  have hT : assoc X p q Φ * assoc b (X ∪ p) q Φ * (assoc q (X ∪ p) b Φ * assoc q p X Φ) = 1 := by
    rw [mul_assoc, ← mul_assoc (assoc b _ _ Φ),
      assoc_mul_rev hΦ (by simp [hbX, hbp]) hbq (by simp [hXq, hpq]), one_mul,
      assoc_mul_rev hΦ hXp hXq hpq]
  have hq := key hap haq hbp hbq hXp hXq hpq hpW hqW
  have hp := key haq hap hbq hbp hXq hXp hpq.symm hqW hpW
  have hp' : assoc X p (W ∪ q) Φ * assoc b (X ∪ p) (W ∪ q) Φ *
      (assoc (b ∪ X ∪ p) q W Φ * assoc a (b ∪ X ∪ p ∪ q) W Φ) =
        assoc p q W Φ * (H (p ∪ q) * (assoc X p q Φ * assoc b (X ∪ p) q Φ)) := by
    rw [← hp, ← mul_assoc (assoc p q W Φ), assoc_mul_rev hΦ hpq hpW hqW, one_mul]
  rw [hp', blockCrossing, halfBraid_comm q p]
  calc _ = assoc p q W Φ * (H (p ∪ q) *
        (assoc X p q Φ * assoc b (X ∪ p) q Φ * (assoc q (X ∪ p) b Φ * assoc q p X Φ)) *
          halfBraid p q c * (assoc X q p Φ * assoc b (X ∪ q) p Φ)) := by simp only [mul_assoc]
    _ = assoc p q W Φ * (halfBraid p q c *
        (H (q ∪ p) * (assoc X q p Φ * assoc b (X ∪ q) p Φ))) := by
        rw [hT, mul_one, ← hE.eq, Finset.union_comm p q]
        simp only [mul_assoc]
    _ = _ := by
        rw [← hq]
        simp only [mul_assoc]

omit hΦ [Algebra ℚ R] in
/-- The positions split at two neighbours. -/
theorem finRange_split (i : Fin (n - 1)) :
    ∃ pre suf : List (Fin n), List.finRange n =
        pre ++ BraidGroup.left i :: BraidGroup.right i :: suf ∧
      (∀ k ∈ pre, k < BraidGroup.left i) ∧ ∀ k ∈ suf, BraidGroup.right i < k := by
  have hi := i.isLt
  refine ⟨(List.finRange n).take i, (List.finRange n).drop (i + 1 + 1), ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · conv_lhs => rw [← List.take_append_drop i (List.finRange n)]
    rw [List.drop_eq_getElem_cons (by simp; omega),
      List.drop_eq_getElem_cons (i := (i : ℕ) + 1) (by simp; omega)]
    simp [BraidGroup.left, BraidGroup.right]
  · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hk
    simp at hj ⊢
    simp [Fin.lt_def, BraidGroup.left]
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hk
    simp [Fin.lt_def, BraidGroup.right]
    omega

omit hΦ [Algebra ℚ R] in
/-- An exchange of braided strands keeps a set of braided strands that has both or neither. -/
theorem map_rightPerm_rightAbove (π : Equiv.Perm (Fin n)) (k : Fin n)
    (h : ∀ q, k < π q ↔ k < q) :
    (rightAbove k).map (rightPerm π).toEmbedding = rightAbove k := by
  ext s
  simp only [Finset.mem_map_equiv, mem_rightAbove]
  constructor
  · rintro ⟨q, hq, hs⟩
    refine ⟨π q, (h q).2 hq, ?_⟩
    rw [← rightPerm_rightStrand, hs, Equiv.apply_symm_apply]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨π.symm q, by rwa [← h, Equiv.apply_symm_apply], ?_⟩
    rw [Equiv.eq_symm_apply, rightPerm_rightStrand, Equiv.apply_symm_apply]

omit hΦ [Algebra ℚ R] in
/-- A permutation of the braided strands keeps the returning ones. -/
theorem map_rightPerm_leftAbove (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (leftAbove k).map (rightPerm π).toEmbedding = leftAbove k := by
  refine (Finset.map_map _ _ _).trans (congrArg (fun e => Finset.map e _) ?_)
  exact DFunLike.ext _ _ (rightPerm_leftStrand π)

omit hΦ [Algebra ℚ R] in
/-- An exchange of braided strands keeps the outer ones if it keeps their positions. -/
theorem map_rightPerm_rightBelow (π : Equiv.Perm (Fin n)) (k : Fin n)
    (h : ∀ q, π q < k ↔ q < k) :
    (rightBelow k).map (rightPerm π).toEmbedding = rightBelow k := by
  ext s
  simp only [Finset.mem_map_equiv, mem_rightBelow]
  constructor
  · rintro ⟨q, hq, hs⟩
    refine ⟨π q, (h q).2 hq, ?_⟩
    rw [← rightPerm_rightStrand, hs, Equiv.apply_symm_apply]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨π.symm q, by rwa [← h, Equiv.apply_symm_apply], ?_⟩
    rw [Equiv.eq_symm_apply, rightPerm_rightStrand, Equiv.apply_symm_apply]

omit hΦ [Algebra ℚ R] in
/-- The regroupings of another position do not see an exchange of neighbours. -/
theorem relabel_swap_combFactor (i : Fin (n - 1)) {k : Fin n}
    (hl : k ≠ BraidGroup.left i) (hr : k ≠ BraidGroup.right i) :
    relabel (rightPerm (Equiv.swap (BraidGroup.left i) (BraidGroup.right i))) (combFactor Φ k) =
      combFactor Φ k := by
  have h : ∀ q, (k < Equiv.swap (BraidGroup.left i) (BraidGroup.right i) q ↔ k < q) ∧
      (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) q < k ↔ q < k) := fun q => by
    rw [Equiv.swap_apply_def]
    constructor <;> split_ifs <;>
      simp only [ne_eq, Fin.ext_iff, Fin.lt_def, BraidGroup.left, BraidGroup.right] at * <;> omega
  simp only [combFactor, inside, map_mul, relabel_assoc, Finset.map_union, Finset.map_singleton,
    Equiv.coe_toEmbedding, rightPerm_leftStrand, rightPerm_rightStrand,
    Equiv.swap_apply_of_ne_of_ne hl hr, map_rightPerm_leftAbove,
    map_rightPerm_rightAbove _ _ fun q => (h q).1, map_rightPerm_rightBelow _ _ fun q => (h q).2]

/-- The regroupings at two neighbouring positions turn the series of their letter into the
crossing of its braided strands. -/
theorem relabel_combFactor_mul_letterSeries (i : Fin (n - 1)) (c : ℤ) :
    relabel (rightPerm (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)))
          (combFactor Φ (BraidGroup.right i) * combFactor Φ (BraidGroup.left i)) *
        letterSeries Φ i c =
      strandMapSeries rightPlaces (placeCrossing Φ i c) *
        (combFactor Φ (BraidGroup.right i) * combFactor Φ (BraidGroup.left i)) := by
  set l := BraidGroup.left i with hldef
  set r := BraidGroup.right i with hrdef
  have hlr : l < r := by simp [hldef, hrdef, Fin.lt_def, BraidGroup.left, BraidGroup.right]
  have hsucc : ∀ q, l < q ↔ r ≤ q := fun q => by
    simp [hldef, hrdef, Fin.lt_def, Fin.le_def, BraidGroup.left, BraidGroup.right]
  have hsucc' : ∀ q, q < r ↔ q ≤ l := fun q => by
    rw [← not_le, ← hsucc, not_lt]
  have hin : inside l = {leftStrand r} ∪ inside r ∪ {rightStrand r} := by
    ext s
    simp only [inside, Finset.mem_union, Finset.mem_singleton, mem_leftAbove, mem_rightAbove,
      hsucc, le_iff_lt_or_eq]
    aesop
  have hbelow : rightBelow r = rightBelow l ∪ {rightStrand l} := by
    ext s
    simp only [Finset.mem_union, Finset.mem_singleton, mem_rightBelow, hsucc', le_iff_lt_or_eq]
    aesop
  have hne : l ≠ r := hlr.ne
  have hXW : Disjoint (inside r) (rightBelow l) :=
    (disjoint_inside_rightBelow r).mono_right (by rw [hbelow]; exact Finset.subset_union_left)
  set S := relabel (R := R) (rightPerm (Equiv.swap l r))
  have hmap : (rightBelow l).map (rightPerm (Equiv.swap l r)).toEmbedding = rightBelow l ∧
      (inside r).map (rightPerm (Equiv.swap l r)).toEmbedding = inside r := by
    refine ⟨map_rightPerm_rightBelow _ _ fun q => ?_, ?_⟩
    · rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;>
        simp only [hldef, hrdef, Fin.lt_def, BraidGroup.left, BraidGroup.right,
            Fin.ext_iff] at * <;>
        omega
    · rw [inside, Finset.map_union, map_rightPerm_leftAbove,
          map_rightPerm_rightAbove _ _ fun q => ?_]
      rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;>
        simp only [hldef, hrdef, Fin.lt_def, BraidGroup.left, BraidGroup.right,
            Fin.ext_iff] at * <;>
        omega
  have key := regroup_crossing hΦ (a := {leftStrand l}) (b := {leftStrand r}) (X := inside r)
    (p := {rightStrand l}) (q := {rightStrand r}) (W := rightBelow l)
    (by simp [leftStrand_inj, hne]) (by simp [leftStrand_mem_inside, hlr.le])
    (by simp [leftStrand_ne_rightStrand]) (by simp [leftStrand_ne_rightStrand])
    (by simp [leftStrand_notMem_rightBelow]) (by simp [leftStrand_mem_inside])
    (by simp [leftStrand_ne_rightStrand]) (by simp [leftStrand_ne_rightStrand])
    (by simp [leftStrand_notMem_rightBelow]) (by simp [rightStrand_mem_inside, hlr.le])
    (by simp [rightStrand_mem_inside]) hXW (by simp [rightStrand_inj, hne])
    (by simp [rightStrand_mem_rightBelow]) (by simp [rightStrand_mem_rightBelow, hlr.le]) c
  simp only [S, combFactor, map_mul, relabel_assoc, hin, hbelow, Finset.map_union,
    Finset.map_singleton, Equiv.coe_toEmbedding, rightPerm_leftStrand, rightPerm_rightStrand,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hmap.1, hmap.2, letterSeries,
    strandMapSeries_rightPlaces_placeCrossing, ← hldef, ← hrdef]
  exact key

/-- The regroupings to the comb turn the series of a letter into the crossing of its braided
strands. -/
theorem relabel_combSeries_mul_letterSeries (i : Fin (n - 1)) (c : ℤ) :
    relabel (rightPerm (Equiv.swap (BraidGroup.left i) (BraidGroup.right i))) (combSeries Φ n) *
        letterSeries Φ i c =
      strandMapSeries rightPlaces (placeCrossing Φ i c) * combSeries Φ n := by
  obtain ⟨pre, suf, hL, hpre, hsuf⟩ := finRange_split i
  set l := BraidGroup.left i with hldef
  set r := BraidGroup.right i with hrdef
  have hlr : l < r := by simp [hldef, hrdef, Fin.lt_def, BraidGroup.left, BraidGroup.right]
  set S := relabel (R := R) (rightPerm (Equiv.swap l r))
  have fixed : ∀ K : List (Fin n), (∀ k ∈ K, k ≠ l ∧ k ≠ r) →
      S (K.map (combFactor Φ)).prod = (K.map (combFactor Φ)).prod := fun K hK => by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun k hk =>
      relabel_swap_combFactor i (hK k hk).1 (hK k hk).2)
  have commTop : Commute (strandMapSeries rightPlaces (placeCrossing Φ i c))
      (suf.reverse.map (combFactor Φ)).prod := by
    rw [strandMapSeries_rightPlaces_placeCrossing]
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have hrk := hsuf k (List.mem_reverse.1 hk)
    have hp : {rightStrand l} ⊆ rightBelow k := by
      simp [rightStrand_mem_rightBelow, hlr.trans hrk]
    have hq : {rightStrand r} ⊆ rightBelow k := by simp [rightStrand_mem_rightBelow, hrk]
    have hW : rightBelow l ⊆ rightBelow k := fun s hs => by
      obtain ⟨q, hq, rfl⟩ := mem_rightBelow.1 hs
      exact rightStrand_mem_rightBelow.2 (hq.trans (hlr.trans hrk))
    have hm : blockCrossing (rightBelow l) {rightStrand r} {rightStrand l} c Φ ∈ seriesInside (R :=
        R) (rightBelow k) :=
      mul_mem (mul_mem (assoc_mem_seriesInside hp hq hW) (halfBraid_mem_seriesInside hq hp c))
        (assoc_mem_seriesInside hW hp hq)
    exact (commute_assoc_of_mem hm (.inr (.inr subset_rfl)) (by simp [rightStrand_mem_inside])
        (disjoint_inside_rightBelow k) (by simp [rightStrand_mem_rightBelow])).mul_right
      (commute_assoc_of_mem hm (.inr (.inr subset_rfl))
        (by simp [leftStrand_mem_inside, leftStrand_ne_rightStrand])
        (by simp [leftStrand_notMem_rightBelow])
        (by simp [disjoint_inside_rightBelow, rightStrand_mem_rightBelow]))
  have commBottom : Commute (pre.reverse.map (combFactor Φ)).prod (letterSeries Φ i c) := by
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have hkl := hpre k (List.mem_reverse.1 hk)
    have hp : {rightStrand l} ⊆ inside k := by simp [rightStrand_mem_inside, hkl]
    have hq : {rightStrand r} ⊆ inside k := by simp [rightStrand_mem_inside, hkl.trans hlr]
    have hb : {leftStrand r} ⊆ inside k := by simp [leftStrand_mem_inside, hkl.trans hlr]
    have hX : inside r ⊆ inside k := fun s hs => by
      induction s using strand_cases with
      | hl q => exact leftStrand_mem_inside.2 ((hkl.trans hlr).trans (leftStrand_mem_inside.1 hs))
      | hr q => exact rightStrand_mem_inside.2 ((hkl.trans hlr).trans (rightStrand_mem_inside.1 hs))
    have hm : letterSeries Φ i c ∈ seriesInside (R := R) (inside k) :=
      mul_mem (mul_mem (mul_mem (mul_mem
        (assoc_mem_seriesInside hq (Finset.union_subset hX hp) hb)
        (assoc_mem_seriesInside hq hp hX)) (halfBraid_mem_seriesInside hp hq c))
        (assoc_mem_seriesInside hX hq hp))
        (assoc_mem_seriesInside hb (Finset.union_subset hX hq) hp)
    exact ((commute_assoc_of_mem hm (.inl subset_rfl) (by simp [rightStrand_mem_inside])
        (disjoint_inside_rightBelow k) (by simp [rightStrand_mem_rightBelow])).mul_right
      (commute_assoc_of_mem hm (.inr (.inl Finset.subset_union_left))
        (by simp [leftStrand_mem_inside, leftStrand_ne_rightStrand])
        (by simp [leftStrand_notMem_rightBelow])
        (by simp [disjoint_inside_rightBelow, rightStrand_mem_rightBelow]))).symm
  rw [combSeries, hL]
  simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  rw [map_mul, map_mul, map_mul,
    fixed pre.reverse fun k hk => ⟨(hpre k (List.mem_reverse.1 hk)).ne,
      ((hpre k (List.mem_reverse.1 hk)).trans hlr).ne⟩,
    fixed suf.reverse fun k hk => ⟨(hlr.trans (hsuf k (List.mem_reverse.1 hk))).ne',
      (hsuf k (List.mem_reverse.1 hk)).ne'⟩]
  have hmid : S (combFactor Φ r) * S (combFactor Φ l) * letterSeries Φ i c =
      strandMapSeries rightPlaces (placeCrossing Φ i c) * (combFactor Φ r * combFactor Φ l) := by
    rw [← map_mul]
    exact relabel_combFactor_mul_letterSeries hΦ i c
  calc _ = (suf.reverse.map (combFactor Φ)).prod * (S (combFactor Φ r) * S (combFactor Φ l) *
        ((pre.reverse.map (combFactor Φ)).prod * letterSeries Φ i c)) := by simp only [mul_assoc]
    _ = (suf.reverse.map (combFactor Φ)).prod * (strandMapSeries rightPlaces (placeCrossing Φ i c) *
        (combFactor Φ r * combFactor Φ l) * (pre.reverse.map (combFactor Φ)).prod) := by
        rw [commBottom.eq, ← mul_assoc _ (letterSeries Φ i c), hmid]
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← commTop.eq]
        simp only [mul_assoc]

omit hΦ [Algebra ℚ R] in
/-- A permutation of the places moves the braided strands. -/
theorem relabel_rightPerm_strandMapSeries (π : Equiv.Perm (Fin n))
    (x : gradedCompletion (degree R n)) :
    relabel (rightPerm π) (strandMapSeries rightPlaces x) =
      strandMapSeries rightPlaces (relabel π x) := by
  rw [relabel, relabel, strandMapSeries_strandMapSeries, strandMapSeries_strandMapSeries]
  refine congrArg (fun f => strandMapSeries f x) (funext fun s => ?_)
  obtain ⟨t, rfl⟩ := (rightPerm π).surjective s
  simp only [Option.bind_some, Equiv.symm_apply_apply]
  induction t using strand_cases with
  | hl q =>
    rw [rightPerm_leftStrand]
    simp [rightPlaces, leftStrand]
  | hr q =>
    rw [rightPerm_rightStrand]
    simp [rightPlaces, rightStrand, -Fin.natAdd_eq_addNat]

/-- The value of a word on nested cups, regrouped, is its series in the comb of the braided
strands. -/
theorem permuteStrands_combSeries_mul_braidValue :
    ∀ w : BraidWord n,
      ChordSeries.permuteStrands (rightPerm (BraidGroup.toPerm (BraidGroup.ofWord w)))
          (toChordSeries (combSeries Φ n)) * braidValue (toChordSeries (onThreeStrands Φ)) w =
        toChordSeries (strandMapSeries rightPlaces (placeValue Φ w) * combSeries Φ n)
  | [] => by
    simp only [BraidGroup.ofWord_nil, map_one, rightPerm_one, braidValue, placeValue, one_mul,
      mul_one, permuteStrands_toChordSeries, relabel_one]
  | (i, b) :: w => by
    have hperm : BraidGroup.toPerm (BraidGroup.ofWord ((i, b) :: w)) =
        Equiv.swap (BraidGroup.left i) (BraidGroup.right i) *
          BraidGroup.toPerm (BraidGroup.ofWord w) := by
      cases b <;> simp [Equiv.swap_inv]
    have ih := permuteStrands_combSeries_mul_braidValue w
    rw [permuteStrands_toChordSeries] at ih ⊢
    rw [braidValue, letterValue_toChordSeries, hperm, rightPerm_mul, ← relabel_relabel,
      ← permuteStrands_toChordSeries, ← mul_assoc, ← map_mul (ChordSeries.permuteStrands _), ih,
      permuteStrands_toChordSeries, map_mul (relabel _), ← map_mul toChordSeries, mul_assoc,
      relabel_combSeries_mul_letterSeries hΦ, ← mul_assoc, relabel_rightPerm_strandMapSeries,
      ← map_mul (strandMapSeries rightPlaces)]
    rfl

end Conjugation

end CupTree

end Canon.FiniteType

end
