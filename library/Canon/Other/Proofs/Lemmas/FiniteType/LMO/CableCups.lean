import Canon.Other.Proofs.Lemmas.Algebra.ListProdMul
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableValue

/-!
# The value of a cable on nested cups

On nested cups a block cable of one or two strands for each strand is, up to a regrouping of the
cups of every doubled strand, the original braid with every strand, braided or returning, replaced
by its block.

## Main definitions

* `Canon.FiniteType.CupTree.cablePlaces`: the strand under a strand of the cable.
* `Canon.FiniteType.CupTree.cupRegroup`: the regroupings of the cups of the doubled strands.

## Main results

* `Canon.FiniteType.CupTree.permuteStrands_cupRegroup_mul_braidValue`: the value of the cable.
-/

noncomputable section

namespace Canon.FiniteType.CupTree

open HorizontalChordAlgebra GradedCompletion StrandBlocks BraidWord CableFormula

variable {R : Type*} [CommRing R] {n N M m : ℕ} {Φ : FreeSeries R (Fin 2)}

/-- The returning strands of a stretch of places. -/
def leftBetween (N a b : ℕ) : Finset (Fin (N + N)) :=
  (placesBetween N a b).map (Fin.castAddEmb N)

/-- The braided strands of a stretch of places. -/
def rightBetween (N a b : ℕ) : Finset (Fin (N + N)) :=
  (placesBetween N a b).map (Fin.natAddEmb N)

/-- The strands inside a number. -/
def insideFrom (N a : ℕ) : Finset (Fin (N + N)) :=
  leftBetween N a N ∪ rightBetween N a N

/-- The strand over whose block a strand of the cable on nested cups lies. -/
def cablePlaces (N : ℕ) (s : Fin n → ℕ) : Fin (N + N) → Option (Fin (n + n)) :=
  Fin.addCases (fun x => (blockPlace N s x).map leftStrand)
    fun x => (blockPlace N s x).map rightStrand

theorem cablePlaces_leftStrand (s : Fin n → ℕ) (x : Fin N) :
    cablePlaces N s (leftStrand x) = (blockPlace N s x).map leftStrand := by
  simp [cablePlaces, leftStrand]

theorem cablePlaces_rightStrand (s : Fin n → ℕ) (x : Fin N) :
    cablePlaces N s (rightStrand x) = (blockPlace N s x).map rightStrand := by
  simp [cablePlaces, rightStrand, -Fin.natAdd_eq_addNat]

theorem leftStrand_mem_leftBetween {a b : ℕ} {x : Fin N} :
    leftStrand x ∈ leftBetween N a b ↔ a ≤ x ∧ (x : ℕ) < b := by
  simp [leftBetween, leftStrand, mem_placesBetween]

theorem rightStrand_mem_rightBetween {a b : ℕ} {x : Fin N} :
    rightStrand x ∈ rightBetween N a b ↔ a ≤ x ∧ (x : ℕ) < b := by
  simp [rightBetween, rightStrand, mem_placesBetween, -Fin.natAdd_eq_addNat]

theorem rightStrand_notMem_leftBetween {a b : ℕ} {x : Fin N} :
    rightStrand x ∉ leftBetween N a b := fun h => by
  obtain ⟨y, -, e⟩ := Finset.mem_map.1 h
  exact leftStrand_ne_rightStrand y x e

theorem leftStrand_notMem_rightBetween {a b : ℕ} {x : Fin N} :
    leftStrand x ∉ rightBetween N a b := fun h => by
  obtain ⟨y, -, e⟩ := Finset.mem_map.1 h
  exact leftStrand_ne_rightStrand x y e.symm

theorem mem_insideFrom {a : ℕ} {z : Fin (N + N)} :
    z ∈ insideFrom N a ↔ z ∈ leftBetween N a N ∨ z ∈ rightBetween N a N :=
  Finset.mem_union

attribute [local simp] mem_insideFrom leftStrand_mem_leftBetween rightStrand_mem_rightBetween
  rightStrand_notMem_leftBetween leftStrand_notMem_rightBetween

/-- Every strand of the cable lies over a strand. -/
theorem exists_cablePlaces {s : Fin n → ℕ} (hN : ∑ p, s p = N) (a : Fin (N + N)) :
    ∃ b, cablePlaces N s a = some b := by
  induction a using strand_cases with
  | hl x =>
    obtain ⟨p, hp⟩ := exists_block s (show (x : ℕ) < ∑ p, s p by rw [hN]; exact x.isLt)
    exact ⟨leftStrand p, by rw [cablePlaces_leftStrand, blockPlace_eq_some.2 hp, Option.map_some]⟩
  | hr x =>
    obtain ⟨p, hp⟩ := exists_block s (show (x : ℕ) < ∑ p, s p by rw [hN]; exact x.isLt)
    exact ⟨rightStrand p,
      by rw [cablePlaces_rightStrand, blockPlace_eq_some.2 hp, Option.map_some]⟩

/-- The cable of a permutation of the strands carries blocks to blocks. -/
theorem cablePlaces_rightPerm {s s' : Fin n → ℕ} {π : Equiv.Perm (Fin n)}
    {πc : Equiv.Perm (Fin N)} (h : ∀ y, blockPlace N s (πc y) = (blockPlace N s' y).map π)
    (hs : ∀ y, blockPlace N s y = blockPlace N s' y) (a : Fin (N + N)) :
    cablePlaces N s (rightPerm πc a) = (cablePlaces N s' a).map (rightPerm π) := by
  induction a using strand_cases with
  | hl x =>
    rw [rightPerm_leftStrand, cablePlaces_leftStrand, cablePlaces_leftStrand, hs, Option.map_map]
    exact congrArg (fun g => Option.map g _) (funext fun q => (rightPerm_leftStrand π q).symm)
  | hr x =>
    rw [rightPerm_rightStrand, cablePlaces_rightStrand, cablePlaces_rightStrand, h,
      Option.map_map, Option.map_map]
    exact congrArg (fun g => Option.map g _) (funext fun q => (rightPerm_rightStrand π q).symm)

/-- The strands over returning strands. -/
theorem preimage_cablePlaces_left (s : Fin n → ℕ) (A : Finset (Fin n)) :
    preimage (cablePlaces N s) (A.map (Fin.castAddEmb n)) =
      (preimage (blockPlace N s) A).map (Fin.castAddEmb N) := by
  ext a
  induction a using strand_cases with
  | hl x =>
    simp only [mem_preimage, cablePlaces_leftStrand, Finset.mem_map, Fin.castAddEmb_apply]
    simp [leftStrand, Option.map_eq_some_iff]
  | hr x =>
    simp only [mem_preimage, cablePlaces_rightStrand, Finset.mem_map, Fin.castAddEmb_apply,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨b, ⟨q, -, rfl⟩, r, -, e⟩
      exact absurd e (leftStrand_ne_rightStrand q r).symm
    · rintro ⟨y, -, e⟩
      exact absurd e (leftStrand_ne_rightStrand y x)

/-- The strands over braided strands. -/
theorem preimage_cablePlaces_right (s : Fin n → ℕ) (A : Finset (Fin n)) :
    preimage (cablePlaces N s) (A.map (Fin.natAddEmb n)) =
      (preimage (blockPlace N s) A).map (Fin.natAddEmb N) := by
  ext a
  induction a using strand_cases with
  | hr x =>
    simp only [mem_preimage, cablePlaces_rightStrand, Finset.mem_map, Fin.natAddEmb_apply]
    simp [rightStrand, Option.map_eq_some_iff, -Fin.natAdd_eq_addNat]
  | hl x =>
    simp only [mem_preimage, cablePlaces_leftStrand, Finset.mem_map, Fin.natAddEmb_apply,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨b, ⟨q, -, rfl⟩, r, -, e⟩
      exact absurd e (leftStrand_ne_rightStrand r q)
    · rintro ⟨y, -, e⟩
      exact absurd e (leftStrand_ne_rightStrand x y).symm

theorem preimage_union (f : Fin M → Option (Fin m)) (A B : Finset (Fin m)) :
    preimage f (A ∪ B) = preimage f A ∪ preimage f B := by
  ext c
  simp [mem_preimage, or_and_right, exists_or]

/-- The strands over the places after a place. -/
theorem preimage_blockPlace_Ioi {s : Fin n → ℕ} (hN : ∑ q, s q = N) (p : Fin n) :
    preimage (blockPlace N s) (Finset.Ioi p) =
      placesBetween N (blockStart s p + s p) N := by
  ext x
  simp only [mem_preimage, Finset.mem_Ioi, blockPlace_eq_some, mem_placesBetween]
  constructor
  · rintro ⟨q, hq, h⟩
    have := blockStart_add_le s hq
    exact ⟨by omega, x.isLt⟩
  · intro hx
    obtain ⟨q, hq⟩ := exists_block s (show (x : ℕ) < ∑ q, s q by rw [hN]; exact x.isLt)
    refine ⟨q, ?_, hq⟩
    by_contra hpq
    rcases (not_lt.1 hpq).lt_or_eq with h | h
    · have := blockStart_add_le s h; omega
    · subst h; omega

variable (Φ) in
/-- The regrouping of the returning strands of a block. -/
def leftFactor (N : ℕ) (s : Fin n → ℕ) (p : Fin n) : gradedCompletion (degree R (N + N)) :=
  assoc (leftBetween N (blockStart s p + s p) N ∪ rightBetween N 0 N)
    (leftBetween N (blockStart s p + 1) (blockStart s p + s p))
    (leftBetween N (blockStart s p) (blockStart s p + 1)) Φ

variable (Φ) in
/-- The regrouping of the cups of a block: the two outer ones against the inner ones and the
further ones inside. -/
def cupFactor (N : ℕ) (s : Fin n → ℕ) (p : Fin n) : gradedCompletion (degree R (N + N)) :=
  let st := blockStart s p
  let e := st + s p
  assoc (leftBetween N e N ∪ rightBetween N st N) (leftBetween N (st + 1) e)
      (leftBetween N st (st + 1)) Φ *
    assoc (insideFrom N e) (rightBetween N (st + 1) e) (rightBetween N st (st + 1)) Φ *
    assoc (leftBetween N (st + 1) e) (leftBetween N e N ∪ rightBetween N (st + 1) N)
      (rightBetween N st (st + 1)) Φ

variable (Φ) in
/-- The regroupings of the returning strands of all blocks. -/
def leftRegroup (N : ℕ) (s : Fin n → ℕ) : gradedCompletion (degree R (N + N)) :=
  ((List.finRange n).reverse.map (leftFactor Φ N s)).prod

variable (Φ) in
/-- The regroupings of the cups of all blocks, those of the inner positions on top. -/
def cupRegroup (N : ℕ) (s : Fin n → ℕ) : gradedCompletion (degree R (N + N)) :=
  ((List.finRange n).reverse.map (cupFactor Φ N s)).prod

variable (Φ) in
/-- The regroupings to the comb at the position of a number. -/
def combAt (N k : ℕ) : gradedCompletion (degree R (N + N)) :=
  if h : k < N then combFactor Φ ⟨k, h⟩ else 1

/-- The regroupings to the comb at a position by numbers. -/
theorem combAt_eq {k : ℕ} (h : k < N) :
    combAt Φ N k = assoc (insideFrom N (k + 1)) (rightBetween N k (k + 1)) (rightBetween N 0 k) Φ *
      assoc (leftBetween N k (k + 1)) (insideFrom N (k + 1) ∪ rightBetween N k (k + 1))
        (rightBetween N 0 k) Φ := by
  have h₁ : inside (⟨k, h⟩ : Fin N) = insideFrom N (k + 1) := by
    have e : Finset.Ioi (⟨k, h⟩ : Fin N) = placesBetween N (k + 1) N := by
      ext x
      simp only [Finset.mem_Ioi, Fin.lt_def, mem_placesBetween]
      exact ⟨fun hx => ⟨by omega, x.isLt⟩, fun hx => by omega⟩
    rw [inside, leftAbove, rightAbove, e]
    rfl
  have h₂ : rightBelow (⟨k, h⟩ : Fin N) = rightBetween N 0 k := by
    rw [rightBelow, rightBetween]
    congr 1
    ext x
    simp [mem_placesBetween, Fin.lt_def]
  have h₃ : placesBetween N k (k + 1) = {⟨k, h⟩} := by
    ext x
    simp only [mem_placesBetween, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [combAt, dif_pos h, combFactor, h₁, h₂]
  simp only [leftBetween, rightBetween, h₃, Finset.map_singleton]
  rfl

/-- The numbers below the total, block by block. -/
theorem range_sum_eq_flatMap : ∀ {n : ℕ} (s : Fin n → ℕ),
    List.range (∑ p, s p) =
      (List.finRange n).flatMap fun p => List.range' (blockStart s p) (s p)
  | 0, s => by simp
  | n + 1, s => by
    have h : ∀ p : Fin n, blockStart s p.castSucc = blockStart (fun q => s q.castSucc) p :=
      fun p => by rw [blockStart, blockStart, ← Fin.map_castSuccEmb_Iio, Finset.sum_map]; rfl
    have hl : blockStart s (Fin.last n) = ∑ q : Fin n, s q.castSucc := by
      rw [blockStart, Fin.Iio_last_eq_map, Finset.sum_map]
      rfl
    rw [Fin.sum_univ_castSucc, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
      List.range_add, range_sum_eq_flatMap fun q : Fin n => s q.castSucc]
    simp [h, hl, List.range'_eq_map_range]

/-- The regroupings to the comb, block by block. -/
theorem combSeries_eq_prod {s : Fin n → ℕ} (hN : ∑ p, s p = N) :
    combSeries Φ N = ((List.finRange n).reverse.map fun p =>
      ((List.range' (blockStart s p) (s p)).reverse.map (combAt Φ N)).prod).prod := by
  have h : combSeries Φ N = ((List.range N).reverse.map (combAt Φ N)).prod := by
    rw [combSeries, ← List.map_coe_finRange_eq_range, ← List.map_reverse, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun k _ => by simp [combAt])
  rw [h, ← hN, range_sum_eq_flatMap s, List.reverse_flatMap, List.map_flatMap, List.flatMap_def,
    List.prod_flatten, List.map_map, hN]
  rfl

variable [Algebra ℚ R] (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The regroupings to the comb at two positions are, between the regroupings of the doubled
strands, those of one position with both strands and the regrouping of the cups. -/
theorem assoc_mul_comb_pair {a b c d C W : Finset (Fin m)} (hab : Disjoint a b)
    (hac : Disjoint a c) (had : Disjoint a d) (haC : Disjoint a C) (haW : Disjoint a W)
    (hbc : Disjoint b c) (hbd : Disjoint b d) (hbC : Disjoint b C) (hbW : Disjoint b W)
    (hcd : Disjoint c d) (hcC : Disjoint c C) (hcW : Disjoint c W) (hdC : Disjoint d C)
    (hdW : Disjoint d W) (hCW : Disjoint C W) :
    assoc (C ∪ (c ∪ d) ∪ W) b a Φ * assoc W d c Φ *
        (assoc C c (d ∪ W) Φ * assoc b (C ∪ c) (d ∪ W) Φ *
          (assoc (b ∪ (C ∪ c)) d W Φ * assoc a (b ∪ (C ∪ (c ∪ d))) W Φ)) =
      assoc C (c ∪ d) W Φ * assoc (a ∪ b) (C ∪ (c ∪ d)) W Φ *
        (assoc (C ∪ (c ∪ d)) b a Φ * assoc C c d Φ * assoc b (C ∪ c) d Φ) := by
  set X := C ∪ (c ∪ d) with hX
  have hXe : C ∪ c ∪ d = X := Finset.union_assoc ..
  have haX : Disjoint a X := by simp [hX, haC, hac, had]
  have hbX : Disjoint b X := by simp [hX, hbC, hbc, hbd]
  have hXW : Disjoint X W := by simp [hX, hCW, hcW, hdW]
  have mem : ∀ {A B D S : Finset (Fin m)}, A ⊆ S → B ⊆ S → D ⊆ S →
      assoc A B D Φ ∈ seriesInside (R := R) S := fun h₁ h₂ h₃ => assoc_mem_seriesInside h₁ h₂ h₃
  have p₁ : assoc b (C ∪ c) (d ∪ W) Φ * assoc (b ∪ (C ∪ c)) d W Φ =
      assoc (C ∪ c) d W Φ * assoc b X W Φ * assoc b (C ∪ c) d Φ := by
    rw [← assoc_pentagon hΦ (by simp [hbC, hbc]) hbd hbW (by simp [hdC.symm, hcd]) hdW, hXe]
  have p₂ : assoc W d c Φ * (assoc C c (d ∪ W) Φ * assoc (C ∪ c) d W Φ) =
      assoc C (c ∪ d) W Φ * assoc C c d Φ := by
    rw [← assoc_pentagon hΦ hcC.symm hdC.symm hCW hcd hdW, ← mul_assoc, ← mul_assoc,
      assoc_mul_rev hΦ hdW.symm hcW.symm hcd.symm, one_mul]
  have p₃ : assoc (X ∪ W) b a Φ * (assoc b X W Φ * assoc a (b ∪ X) W Φ) =
      assoc (a ∪ b) X W Φ * assoc X b a Φ := by
    have h := assoc_pentagon hΦ hab haX haW hbX hXW
    calc _ = assoc (X ∪ W) b a Φ * (assoc b X W Φ * assoc a (b ∪ X) W Φ *
          (assoc a b X Φ * assoc X b a Φ)) := by
          rw [assoc_mul_rev hΦ hab haX hbX, mul_one]
      _ = assoc (X ∪ W) b a Φ * (assoc a b (X ∪ W) Φ * assoc (a ∪ b) X W Φ * assoc X b a Φ) := by
          rw [← mul_assoc _ (assoc a b X Φ), h]
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc,
            assoc_mul_rev hΦ (by simp [hbX.symm, hbW.symm]) (by simp [haX.symm, haW.symm])
              hab.symm, one_mul]
  have hdis : Disjoint b (C ∪ c) := by simp [hbC, hbc]
  have c₁ : Commute (assoc C c d Φ) (assoc b X W Φ) :=
    commute_assoc_of_mem (mem (S := X) Finset.subset_union_left
      (Finset.subset_union_left.trans Finset.subset_union_right)
      (Finset.subset_union_right.trans Finset.subset_union_right))
      (.inr (.inl subset_rfl)) hbX hbW hXW
  have c₂ : Commute (assoc C c d Φ * assoc b (C ∪ c) d Φ) (assoc a (b ∪ X) W Φ) :=
    commute_assoc_of_mem (mul_mem
        (mem (S := b ∪ X) (Finset.subset_union_left.trans Finset.subset_union_right)
          ((Finset.subset_union_left.trans Finset.subset_union_right).trans
            Finset.subset_union_right)
          ((Finset.subset_union_right.trans Finset.subset_union_right).trans
            Finset.subset_union_right))
        (mem (S := b ∪ X) Finset.subset_union_left
          (hXe ▸ Finset.subset_union_left.trans Finset.subset_union_right)
          ((Finset.subset_union_right.trans Finset.subset_union_right).trans
            Finset.subset_union_right)))
      (.inr (.inl subset_rfl)) (by simp [hab, haX]) haW (by simp [hbW, hXW])
  have c₃ : Commute (assoc C (c ∪ d) W Φ) (assoc (X ∪ W) b a Φ) :=
    commute_assoc_of_mem (mem (S := X ∪ W) (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)
      (.inl subset_rfl) (by simp [hbX.symm, hbW.symm]) (by simp [haX.symm, haW.symm]) hab.symm
  calc _ = assoc (X ∪ W) b a Φ * (assoc W d c Φ * (assoc C c (d ∪ W) Φ *
        (assoc b (C ∪ c) (d ∪ W) Φ * assoc (b ∪ (C ∪ c)) d W Φ) * assoc a (b ∪ X) W Φ)) := by
        simp only [mul_assoc]
    _ = assoc (X ∪ W) b a Φ * (assoc W d c Φ * (assoc C c (d ∪ W) Φ * assoc (C ∪ c) d W Φ) *
        assoc b X W Φ * assoc b (C ∪ c) d Φ * assoc a (b ∪ X) W Φ) := by
        rw [p₁]; simp only [mul_assoc]
    _ = assoc (X ∪ W) b a Φ * (assoc C (c ∪ d) W Φ * assoc b X W Φ *
        ((assoc C c d Φ * assoc b (C ∪ c) d Φ) * assoc a (b ∪ X) W Φ)) := by
        rw [p₂, mul_assoc (assoc C (c ∪ d) W Φ) (assoc C c d Φ), c₁.eq]
        simp only [mul_assoc]
    _ = assoc (X ∪ W) b a Φ * assoc C (c ∪ d) W Φ * (assoc b X W Φ * assoc a (b ∪ X) W Φ) *
        (assoc C c d Φ * assoc b (C ∪ c) d Φ) := by
        rw [c₂.eq]; simp only [mul_assoc]
    _ = assoc C (c ∪ d) W Φ * (assoc (X ∪ W) b a Φ * (assoc b X W Φ * assoc a (b ∪ X) W Φ)) *
        (assoc C c d Φ * assoc b (C ∪ c) d Φ) := by
        rw [← c₃.eq]; simp only [mul_assoc]
    _ = _ := by
        rw [p₃]; simp only [mul_assoc]

omit hΦ [Algebra ℚ R] in
/-- The regrouping of the strands of a block among the braided strands. -/
theorem strandMapSeries_rightPlaces_blockFactor (s : Fin n → ℕ) (p : Fin n) :
    strandMapSeries rightPlaces (blockFactor Φ N s p) =
      assoc (rightBetween N 0 (blockStart s p))
        (rightBetween N (blockStart s p) (blockStart s p + 1))
        (rightBetween N (blockStart s p + 1) (blockStart s p + s p)) Φ := by
  simp only [blockFactor, strandMapSeries_assoc, preimage_eq_map rightPlaces_eq_some]
  rfl

omit hΦ [Algebra ℚ R] in
/-- The regroupings to the comb at a strand, every strand replaced by its block. -/
theorem strandMapSeries_cablePlaces_combFactor {s : Fin n → ℕ} (hN : ∑ q, s q = N) (p : Fin n) :
    strandMapSeries (cablePlaces N s) (combFactor Φ p) =
      assoc (insideFrom N (blockStart s p + s p))
          (rightBetween N (blockStart s p) (blockStart s p + s p))
          (rightBetween N 0 (blockStart s p)) Φ *
        assoc (leftBetween N (blockStart s p) (blockStart s p + s p))
          (insideFrom N (blockStart s p + s p) ∪
            rightBetween N (blockStart s p) (blockStart s p + s p))
          (rightBetween N 0 (blockStart s p)) Φ := by
  have e₁ : ({rightStrand p} : Finset (Fin (n + n))) = ({p} : Finset (Fin n)).map
      (Fin.natAddEmb n) := (Finset.map_singleton (Fin.natAddEmb n) p).symm
  have e₂ : ({leftStrand p} : Finset (Fin (n + n))) = ({p} : Finset (Fin n)).map
      (Fin.castAddEmb n) := (Finset.map_singleton (Fin.castAddEmb n) p).symm
  simp only [combFactor, inside, leftAbove, rightAbove, rightBelow, e₁, e₂, map_mul,
    strandMapSeries_assoc, preimage_union, preimage_cablePlaces_left, preimage_cablePlaces_right,
    preimage_blockPlace_singleton, preimage_blockPlace_Iio hN, preimage_blockPlace_Ioi hN,
    insideFrom, leftBetween, rightBetween]

omit hΦ [Algebra ℚ R] in
theorem disjoint_leftBetween {a b a' b' : ℕ} (h : b ≤ a' ∨ b' ≤ a) :
    Disjoint (leftBetween N a b) (leftBetween N a' b') :=
  Finset.disjoint_map _ |>.2 (disjoint_placesBetween h)

omit hΦ [Algebra ℚ R] in
theorem disjoint_rightBetween {a b a' b' : ℕ} (h : b ≤ a' ∨ b' ≤ a) :
    Disjoint (rightBetween N a b) (rightBetween N a' b') :=
  Finset.disjoint_map _ |>.2 (disjoint_placesBetween h)

omit hΦ [Algebra ℚ R] in
theorem disjoint_leftBetween_rightBetween (a b a' b' : ℕ) :
    Disjoint (leftBetween N a b) (rightBetween N a' b') :=
  Finset.disjoint_left.2 fun z hz hz' => by
    induction z using strand_cases with
    | hl x => exact leftStrand_notMem_rightBetween hz'
    | hr x => exact rightStrand_notMem_leftBetween hz

omit hΦ [Algebra ℚ R] in
theorem leftBetween_of_le {a b : ℕ} (h : b ≤ a) : leftBetween N a b = ∅ := by
  simp [leftBetween, placesBetween_of_le h]

omit hΦ [Algebra ℚ R] in
theorem rightBetween_of_le {a b : ℕ} (h : b ≤ a) : rightBetween N a b = ∅ := by
  simp [rightBetween, placesBetween_of_le h]

/-- The regroupings at a block: those of the comb at its positions are those at the strand and the
regrouping of its cups. -/
theorem leftFactor_mul_blockFactor_mul_comb {s : Fin n → ℕ} (hs : ∀ q, s q = 1 ∨ s q = 2)
    (hN : ∑ q, s q = N) (p : Fin n) :
    leftFactor Φ N s p * (strandMapSeries rightPlaces (blockFactor Φ N s p) *
        ((List.range' (blockStart s p) (s p)).reverse.map (combAt Φ N)).prod) =
      strandMapSeries (cablePlaces N s) (combFactor Φ p) * cupFactor Φ N s p := by
  rw [strandMapSeries_rightPlaces_blockFactor, strandMapSeries_cablePlaces_combFactor hN,
    leftFactor, cupFactor]
  have hle : blockStart s p + s p ≤ N := (add_le_sum s p).trans hN.le
  generalize blockStart s p = k at hle ⊢
  rcases hs p with hp | hp <;> rw [hp] at hle ⊢
  · simp only [List.range'_one, List.reverse_singleton, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, leftBetween_of_le le_rfl,
      rightBetween_of_le le_rfl, assoc_empty_left hΦ, assoc_empty_middle hΦ, assoc_empty_right hΦ,
      one_mul, combAt_eq (show k < N by omega)]
  · simp only [List.range'_succ, List.range'_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, combAt_eq (show k < N by omega),
      combAt_eq (show k + 1 < N by omega), show k + 1 + 1 = k + 2 from rfl]
    have hd : rightBetween N 0 (k + 1) = rightBetween N k (k + 1) ∪ rightBetween N 0 k := by
      ext z
      induction z using strand_cases <;>
        simp
      omega
    have hab : leftBetween N k (k + 2) =
        leftBetween N k (k + 1) ∪ leftBetween N (k + 1) (k + 2) := by
      ext z
      induction z using strand_cases <;>
        simp
      omega
    have hcd : rightBetween N k (k + 2) =
        rightBetween N (k + 1) (k + 2) ∪ rightBetween N k (k + 1) := by
      ext z
      induction z using strand_cases <;>
        simp
      omega
    have hX : leftBetween N (k + 2) N ∪ rightBetween N k N = insideFrom N (k + 2) ∪
        (rightBetween N (k + 1) (k + 2) ∪ rightBetween N k (k + 1)) := by
      ext z
      induction z using strand_cases <;>
        simp
      omega
    have hXW : leftBetween N (k + 2) N ∪ rightBetween N 0 N = insideFrom N (k + 2) ∪
        (rightBetween N (k + 1) (k + 2) ∪ rightBetween N k (k + 1)) ∪ rightBetween N 0 k := by
      ext z
      induction z using strand_cases <;>
        simp
      omega
    have hCc : leftBetween N (k + 2) N ∪ rightBetween N (k + 1) N =
        insideFrom N (k + 2) ∪ rightBetween N (k + 1) (k + 2) := by
      ext z
      induction z using strand_cases <;>
        simp
      omega
    have hin : insideFrom N (k + 1) = leftBetween N (k + 1) (k + 2) ∪
        (insideFrom N (k + 2) ∪ rightBetween N (k + 1) (k + 2)) := by
      ext z
      induction z using strand_cases <;>
        simp <;>
        omega
    simp only [hd, hab, hcd, hX, hXW, hCc, hin]
    simp only [Finset.union_assoc (leftBetween N (k + 1) (k + 2))]
    simp only [Finset.union_assoc (insideFrom N (k + 2)) (rightBetween N (k + 1) (k + 2))
      (rightBetween N k (k + 1))]
    rw [← mul_assoc]
    have hl := fun {a b : ℕ} => disjoint_leftBetween_rightBetween (N := N) a b
    have hr := fun {a b a' b' : ℕ} =>
      (disjoint_leftBetween_rightBetween (N := N) a' b' a b).symm
    refine assoc_mul_comb_pair hΦ (disjoint_leftBetween (by omega)) (hl _ _) (hl _ _) ?_ (hl _ _)
      (hl _ _) (hl _ _) ?_ (hl _ _) (disjoint_rightBetween (by omega)) ?_
      (disjoint_rightBetween (by omega)) ?_ (disjoint_rightBetween (by omega)) ?_ <;>
      simp only [insideFrom, Finset.disjoint_union_left, Finset.disjoint_union_right, hl, hr,
        and_true, true_and] <;>
      first
        | exact disjoint_leftBetween (by omega)
        | exact disjoint_rightBetween (by omega)

section Commute

variable {s : Fin n → ℕ} {p q : Fin n}

omit hΦ [Algebra ℚ R] in
/-- A block ends by the last strand. -/
theorem blockStart_add_le_of_sum (hN : ∑ q, s q = N) (p : Fin n) : blockStart s p + s p ≤ N :=
  (add_le_sum s p).trans hN.le

omit hΦ [Algebra ℚ R] in
/-- The regrouping of a block commutes with that of a block further in. -/
theorem commute_blockFactor (h : blockStart s q + s q ≤ blockStart s p) (hq : 1 ≤ s q) :
    Commute (strandMapSeries rightPlaces (blockFactor Φ N s q))
      (strandMapSeries rightPlaces (blockFactor Φ N s p)) := by
  rw [strandMapSeries_rightPlaces_blockFactor, strandMapSeries_rightPlaces_blockFactor]
  refine commute_assoc_of_mem (assoc_mem_seriesInside ?_ ?_ ?_) (.inl subset_rfl)
    (disjoint_rightBetween (by omega)) (disjoint_rightBetween (by omega))
    (disjoint_rightBetween (by omega))
  all_goals
    intro z hz
    induction z using strand_cases <;>
      simp at hz ⊢
    omega

omit hΦ [Algebra ℚ R] in
/-- The regroupings to the comb at a block commute with those of a block further out. -/
theorem commute_combBlock (hN : ∑ q, s q = N) (h : blockStart s q + s q ≤ blockStart s p)
    (hq : 1 ≤ s q) :
    Commute (((List.range' (blockStart s p) (s p)).reverse.map (combAt Φ N)).prod)
        (leftFactor Φ N s q) ∧
      Commute (((List.range' (blockStart s p) (s p)).reverse.map (combAt Φ N)).prod)
        (strandMapSeries rightPlaces (blockFactor Φ N s q)) := by
  have hk : ∀ x ∈ (List.range' (blockStart s p) (s p)).reverse.map (combAt Φ N),
      ∃ k, blockStart s q + s q ≤ k ∧ k < N ∧ combAt Φ N k = x := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have := blockStart_add_le_of_sum hN p
    simp only [List.mem_reverse, List.mem_range'_1] at hk
    exact ⟨k, by omega, by omega, rfl⟩
  constructor <;> refine Commute.list_prod_left _ _ fun x hx => ?_ <;>
    obtain ⟨k, hk, hkN, rfl⟩ := hk x hx <;> rw [combAt_eq hkN]
  · refine commute_assoc_of_mem (mul_mem (assoc_mem_seriesInside ?_ ?_ ?_)
      (assoc_mem_seriesInside ?_ ?_ ?_)) (.inl subset_rfl) ?_ ?_ (disjoint_leftBetween (by omega))
    rotate_right 2
    · exact Finset.disjoint_union_left.2
        ⟨disjoint_leftBetween (by omega), (disjoint_leftBetween_rightBetween _ _ _ _).symm⟩
    · exact Finset.disjoint_union_left.2
        ⟨disjoint_leftBetween (by omega), (disjoint_leftBetween_rightBetween _ _ _ _).symm⟩
    all_goals
      intro z hz
      induction z using strand_cases <;>
        simp at hz ⊢ <;>
        omega
  · rw [strandMapSeries_rightPlaces_blockFactor]
    refine (Commute.mul_right ?_ ?_).symm <;>
      refine commute_assoc_of_mem (assoc_mem_seriesInside ?_ ?_ ?_)
        (.inr (.inr (subset_rfl : rightBetween N 0 k ⊆ _))) ?_ ?_ ?_
    all_goals first
      | exact disjoint_leftBetween_rightBetween _ _ _ _
      | (refine Finset.disjoint_left.2 fun z hz hz' => ?_
         induction z using strand_cases <;>
           simp at hz hz'
         omega)
      | (intro z hz
         induction z using strand_cases <;>
           simp at hz ⊢
         omega)

omit hΦ [Algebra ℚ R] in
/-- The regrouping of a block commutes with that of the returning strands of a block. -/
theorem commute_blockFactor_leftFactor (hq : 1 ≤ s q) :
    Commute (strandMapSeries rightPlaces (blockFactor Φ N s p)) (leftFactor Φ N s q) := by
  rw [strandMapSeries_rightPlaces_blockFactor, leftFactor]
  refine commute_assoc_of_mem (assoc_mem_seriesInside ?_ ?_ ?_) (.inl subset_rfl) ?_ ?_
    (disjoint_leftBetween (by omega))
  rotate_right 2
  · exact Finset.disjoint_union_left.2
      ⟨disjoint_leftBetween (by omega), (disjoint_leftBetween_rightBetween _ _ _ _).symm⟩
  · exact Finset.disjoint_union_left.2
      ⟨disjoint_leftBetween (by omega), (disjoint_leftBetween_rightBetween _ _ _ _).symm⟩
  all_goals
    intro z hz
    induction z using strand_cases <;>
      simp at hz ⊢

omit hΦ [Algebra ℚ R] in
/-- The regrouping of the cups of a block commutes with the regroupings at a strand further out. -/
theorem commute_cupFactor (hN : ∑ q, s q = N) (h : blockStart s q + s q ≤ blockStart s p) :
    Commute (cupFactor Φ N s p) (strandMapSeries (cablePlaces N s) (combFactor Φ q)) := by
  have := blockStart_add_le_of_sum hN p
  have hm : cupFactor Φ N s p ∈ seriesInside (R := R) (insideFrom N (blockStart s q + s q)) := by
    refine mul_mem (mul_mem ?_ ?_) ?_ <;> refine assoc_mem_seriesInside ?_ ?_ ?_
    all_goals
      intro z hz
      induction z using strand_cases <;>
        simp at hz ⊢ <;>
        omega
  rw [strandMapSeries_cablePlaces_combFactor hN]
  refine (commute_assoc_of_mem hm (.inl subset_rfl) ?_ ?_
    (disjoint_rightBetween (by omega))).mul_right
    (commute_assoc_of_mem hm (.inr (.inl Finset.subset_union_left)) ?_
      (disjoint_leftBetween_rightBetween _ _ _ _) ?_)
  all_goals
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    induction z using strand_cases <;>
      simp at hz hz'
    omega

end Commute

/-- The regroupings of the returning strands and of the blocks turn the regroupings to the comb
into those of the braid, every strand replaced by its block, and those of the cups. -/
theorem leftRegroup_mul_comb {s : Fin n → ℕ} (hs : ∀ q, s q = 1 ∨ s q = 2)
    (hN : ∑ q, s q = N) :
    leftRegroup Φ N s * (strandMapSeries rightPlaces (blockRegroup Φ N s) * combSeries Φ N) =
      strandMapSeries (cablePlaces N s) (combSeries Φ n) * cupRegroup Φ N s := by
  have hdesc : (List.finRange n).reverse.Pairwise fun p q =>
      blockStart s q + s q ≤ blockStart s p :=
    (List.pairwise_reverse.2 (List.pairwise_lt_finRange n)).imp fun h => blockStart_add_le s h
  have h1 : ∀ q, 1 ≤ s q := fun q => by rcases hs q with h | h <;> omega
  have hcomb : ∀ p q, blockStart s q + s q ≤ blockStart s p →
      Commute (((List.range' (blockStart s p) (s p)).reverse.map (combAt Φ N)).prod)
          (leftFactor Φ N s q) ∧
        Commute (((List.range' (blockStart s p) (s p)).reverse.map (combAt Φ N)).prod)
          (strandMapSeries rightPlaces (blockFactor Φ N s q)) := fun p q h =>
    commute_combBlock (Φ := Φ) hN h (h1 q)
  have hleft : ∀ p q, Commute (strandMapSeries rightPlaces (blockFactor Φ N s p))
      (leftFactor Φ N s q) := fun p q => commute_blockFactor_leftFactor (h1 q)
  have hcup : ∀ p q, blockStart s q + s q ≤ blockStart s p →
      Commute (cupFactor Φ N s p) (strandMapSeries (cablePlaces N s) (combFactor Φ q)) :=
    fun p q h => commute_cupFactor hN h
  have hP : strandMapSeries rightPlaces (blockRegroup Φ N s) =
      ((List.finRange n).reverse.map fun p =>
        strandMapSeries rightPlaces (blockFactor Φ N s p)).prod := by
    rw [blockRegroup, map_list_prod, List.map_map]
    refine ((((List.reverse_perm (List.finRange n)).map
      (fun p => strandMapSeries rightPlaces (blockFactor Φ N s p))).prod_eq' ?_)).symm
    exact List.pairwise_map.2 (hdesc.imp fun h => (commute_blockFactor h (h1 _)).symm)
  rw [leftRegroup, cupRegroup, hP, combSeries_eq_prod hN, combSeries, map_list_prod, List.map_map,
    ← List.prod_map_mul_of_pairwise _ _ _ (hdesc.imp fun h => (hcomb _ _ h).2),
    ← List.prod_map_mul_of_pairwise _ _ _ (hdesc.imp fun {i j} h =>
      (hleft i j).mul_left (hcomb i j h).1),
    ← List.prod_map_mul_of_pairwise (_ ∘ _) _ _ (hdesc.imp fun h => hcup _ _ h)]
  exact congrArg List.prod
    (List.map_congr_left fun p _ => leftFactor_mul_blockFactor_mul_comb hΦ hs hN p)

omit hΦ [Algebra ℚ R] in
/-- Renaming the braided strands fixes the regroupings of the returning ones. -/
theorem relabel_rightPerm_leftRegroup (s : Fin n → ℕ) (π : Equiv.Perm (Fin N)) :
    relabel (rightPerm π) (leftRegroup Φ N s) = leftRegroup Φ N s := by
  rw [leftRegroup, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  have hl : ∀ a b, (leftBetween N a b).map (rightPerm π).toEmbedding = leftBetween N a b :=
    fun a b => by
      ext z
      induction z using strand_cases with
      | hl x =>
        simp only [Finset.mem_map_equiv]
        rw [show (rightPerm π).symm (leftStrand x) = leftStrand x from
          (Equiv.symm_apply_eq _).2 (rightPerm_leftStrand π x).symm]
      | hr x =>
        simp only [Finset.mem_map_equiv]
        rw [show (rightPerm π).symm (rightStrand x) = rightStrand (π.symm x) from
          (Equiv.symm_apply_eq _).2 (by rw [rightPerm_rightStrand, Equiv.apply_symm_apply])]
        simp
  have hr : (rightBetween N 0 N).map (rightPerm π).toEmbedding = rightBetween N 0 N := by
    ext z
    induction z using strand_cases with
    | hl x =>
      simp only [Finset.mem_map_equiv]
      rw [show (rightPerm π).symm (leftStrand x) = leftStrand x from
        (Equiv.symm_apply_eq _).2 (rightPerm_leftStrand π x).symm]
    | hr x =>
      simp only [Finset.mem_map_equiv]
      rw [show (rightPerm π).symm (rightStrand x) = rightStrand (π.symm x) from
        (Equiv.symm_apply_eq _).2 (by rw [rightPerm_rightStrand, Equiv.apply_symm_apply])]
      simp
  simp only [Function.comp_apply, leftFactor, relabel_assoc, Finset.map_union, hl, hr]

omit hΦ [Algebra ℚ R] in
/-- Putting blocks for the places and reading them among the braided strands commute. -/
theorem strandMapSeries_rightPlaces_blockPlace (s : Fin n → ℕ)
    (x : gradedCompletion (degree R n)) :
    strandMapSeries (rightPlaces (n := N)) (strandMapSeries (blockPlace N s) x) =
      strandMapSeries (cablePlaces N s) (strandMapSeries rightPlaces x) := by
  rw [strandMapSeries_strandMapSeries, strandMapSeries_strandMapSeries]
  refine congrArg (fun g => strandMapSeries g x) (funext fun a => ?_)
  induction a using strand_cases with
  | hl y =>
    rw [cablePlaces_leftStrand]
    cases blockPlace N s y <;> simp [rightPlaces, leftStrand]
  | hr y =>
    rw [cablePlaces_rightStrand]
    cases h : blockPlace N s y <;> simp [rightPlaces, rightStrand, h, -Fin.natAdd_eq_addNat]

/-- The regroupings at a position are invertible. -/
theorem isUnit_combFactor (k : Fin n) : IsUnit (combFactor Φ k) := by
  have hu : ∀ {A B C : Finset (Fin (n + n))}, Disjoint A B → Disjoint A C → Disjoint B C →
      IsUnit (assoc A B C Φ) := fun h₁ h₂ h₃ =>
    ⟨⟨_, _, assoc_mul_rev hΦ h₁ h₂ h₃, assoc_mul_rev hΦ h₃.symm h₂.symm h₁.symm⟩, rfl⟩
  exact (hu (by simp [rightStrand_mem_inside]) (disjoint_inside_rightBelow k)
    (by simp [rightStrand_mem_rightBelow])).mul
    (hu (by simp [leftStrand_mem_inside, leftStrand_ne_rightStrand])
      (by simp [leftStrand_notMem_rightBelow])
      (by simp [disjoint_inside_rightBelow, rightStrand_mem_rightBelow]))

/-- The regroupings to the comb are invertible. -/
theorem isUnit_combSeries (n : ℕ) : IsUnit (combSeries Φ n) := by
  refine List.prod_induction IsUnit (fun a b => IsUnit.mul) isUnit_one fun x hx => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  exact isUnit_combFactor hΦ k

/-- **The value of a cable on nested cups.** If a braid carries blocks of one or two strands to
blocks of the same sizes, the value of its block cable is, between the regroupings of the cups,
the value of the braid with every strand replaced by its block. -/
theorem permuteStrands_cupRegroup_mul_braidValue {s : Fin n → ℕ}
    (hs : ∀ q, s q = 1 ∨ s q = 2) (hN : ∑ q, s q = N) {w : BraidWord n}
    (hw : s ∘ BraidGroup.toPerm (BraidGroup.ofWord w) = s) {f : Fin (N + N) → Fin (n + n)}
    (hf : ∀ a, cablePlaces N s a = some (f a)) :
    ChordSeries.permuteStrands
          (rightPerm (BraidGroup.toPerm (BraidGroup.ofWord (toWord N (blockLetters w s)))))
          (toChordSeries (cupRegroup Φ N s)) *
        braidValue (toChordSeries (onThreeStrands Φ)) (toWord N (blockLetters w s)) =
      ChordSeries.pullStrands f (braidValue (toChordSeries (onThreeStrands Φ)) w) *
        toChordSeries (cupRegroup Φ N s) := by
  set π := BraidGroup.toPerm (BraidGroup.ofWord w) with hπ
  set πc := BraidGroup.toPerm (BraidGroup.ofWord (toWord N (blockLetters w s))) with hπc
  set W := toWord N (blockLetters w s)
  set T := relabel (R := R) (rightPerm πc)
  have hF : ∀ x, relabel (rightPerm πc) (strandMapSeries (cablePlaces N s) x) =
      strandMapSeries (cablePlaces N s) (relabel (R := R) (rightPerm π) x) :=
    relabel_strandMapSeries_of_map (cablePlaces_rightPerm (s' := s) (fun y => by
      rw [hπc, blockPlace_toPerm_blockLetters w s hs hN y, ← hπ, hw]) fun _ => rfl)
  have hcable := congrArg (strandMapSeries (rightPlaces (n := N)))
    (relabel_blockRegroup_mul_placeValue hΦ w s hs hN)
  rw [map_mul, map_mul, ← hπc, ← hπ, hw, ← relabel_rightPerm_strandMapSeries,
    strandMapSeries_rightPlaces_blockPlace] at hcable
  have hbig := permuteStrands_combSeries_mul_braidValue hΦ W
  have hsmall := congrArg (ChordSeries.pullStrands f)
    (permuteStrands_combSeries_mul_braidValue hΦ w)
  rw [permuteStrands_toChordSeries, map_mul, pullStrands_toChordSeries f _ hf,
    pullStrands_toChordSeries f _ hf, ← hπ] at hsmall
  rw [permuteStrands_toChordSeries] at hbig ⊢
  have hL : Commute (leftRegroup Φ N s)
      (strandMapSeries (cablePlaces N s) (strandMapSeries rightPlaces (placeValue Φ w))) := by
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    have : 1 ≤ s p := by rcases hs p with h | h <;> omega
    rw [← strandMapSeries_rightPlaces_blockPlace]
    refine (commute_assoc_of_mem (S := rightBetween N 0 N) (strandMapSeries_mem_seriesInside _
      (fun c hc => ?_) _) (.inl Finset.subset_union_right) ?_ ?_
      (disjoint_leftBetween (by omega))).symm
    · induction c using strand_cases with
      | hl y => exact absurd (by simp [rightPlaces, leftStrand]) hc
      | hr y => exact rightStrand_mem_rightBetween.2 ⟨Nat.zero_le _, y.isLt⟩
    all_goals
      exact Finset.disjoint_union_left.2
        ⟨disjoint_leftBetween (by omega), (disjoint_leftBetween_rightBetween _ _ _ _).symm⟩
  have key : toChordSeries (strandMapSeries (cablePlaces N s) (relabel (rightPerm π)
        (combSeries Φ n))) *
      (toChordSeries (T (cupRegroup Φ N s)) *
        braidValue (toChordSeries (onThreeStrands Φ)) W) =
      toChordSeries (strandMapSeries (cablePlaces N s)
        (strandMapSeries rightPlaces (placeValue Φ w) * combSeries Φ n) *
          cupRegroup Φ N s) := by
    rw [← hF, ← mul_assoc, ← map_mul toChordSeries, ← map_mul T, ← leftRegroup_mul_comb hΦ hs hN,
      map_mul T, map_mul T, relabel_rightPerm_leftRegroup, map_mul toChordSeries,
      map_mul toChordSeries, mul_assoc, mul_assoc, hbig, ← map_mul toChordSeries,
      ← map_mul toChordSeries, ← mul_assoc (T _), hcable]
    refine congrArg toChordSeries ?_
    rw [mul_assoc, ← mul_assoc, hL.eq, mul_assoc, leftRegroup_mul_comb hΦ hs hN, map_mul,
      mul_assoc]
  rw [map_mul toChordSeries, ← hsmall, mul_assoc] at key
  exact (((isUnit_combSeries hΦ n).map (relabel (rightPerm π))).map
    (strandMapSeries (cablePlaces N s)) |>.map toChordSeries).mul_left_cancel key

end Canon.FiniteType.CupTree

end
