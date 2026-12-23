/-
The test of validity of vertical codes.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Computable

/-!
# Validity of vertical codes

The conditions on the base, the cones and the circles of a code and on the numbers of its ends
and mirrors are decided by a primitive recursive test: coprimality is the existence of an inverse
below the order.

## Main definitions

* `LowDimensionalTopology.Fibred.VerticalCode.validTest`.

## Main results

* `LowDimensionalTopology.Fibred.VerticalCode.validTest_iff`,
  `LowDimensionalTopology.Fibred.VerticalCode.primrec_validTest`.
-/

open LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

/-- An inverse below the order. -/
def unitTest (a : ℕ) (b : ℤ) : Bool :=
  (List.range a).any fun k => decide ((b * k - 1) % (a : ℤ) = 0)

/-- **An inverse below the order exists exactly at coprime numbers**, for orders from two on. -/
theorem unitTest_iff {a : ℕ} (ha : 2 ≤ a) (b : ℤ) :
    unitTest a b = true ↔ IsCoprime (a : ℤ) b := by
  simp only [unitTest, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, -, hk⟩
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hk
    exact ⟨-q, k, by linear_combination hq⟩
  · rintro ⟨x, y, hxy⟩
    have h0 : (0 : ℤ) ≤ y % a := Int.emod_nonneg _ (by omega)
    have h1 := Int.emod_lt_of_pos y (b := (a : ℤ)) (by omega)
    refine ⟨(y % a).toNat, by omega, Int.emod_eq_zero_of_dvd ⟨-x - b * (y / a), ?_⟩⟩
    rw [Int.toNat_of_nonneg h0]
    have := Int.emod_add_mul_ediv y (a : ℤ)
    linear_combination b * this + hxy

/-- The list has no repetition. -/
def distinctTest (l : List ℕ) : Bool :=
  (List.range l.length).all fun k => decide (l.idxOf (l.getD k 0) = k)

/-- The test of repetitions is right. -/
theorem distinctTest_iff (l : List ℕ) : distinctTest l = true ↔ l.Nodup := by
  simp only [distinctTest, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h => List.nodup_iff_injective_getElem.2 fun a b hab => Fin.ext ?_, fun h k hk => ?_⟩
  · have ha := h a a.2
    have hb := h b b.2
    rw [List.getD_eq_getElem _ _ a.2] at ha
    rw [List.getD_eq_getElem _ _ b.2] at hb
    rw [← ha, ← hb]
    exact congrArg (fun x => l.idxOf x) hab
  · rw [List.getD_eq_getElem _ _ hk]
    exact h.idxOf_getElem k hk

namespace VerticalCode

variable (c : VerticalCode)

/-- The product of the orders. -/
def orderProd : ℕ := c.2.1.foldr (fun p m => p.1 * m) 1

/-- The cones are singular and their invariants coprime. -/
def conesTest : Bool :=
  (List.range c.numCones).all fun i =>
    decide (2 ≤ (c.coneData i).1) && unitTest (c.coneData i).1 (c.coneData i).2

/-- The base is large. -/
def largeTest : Bool :=
  (c.1.1 || decide (c.1.2 ≠ 1) || decide (2 ≤ c.numCones + c.numCircles)) &&
    (!(c.1.1 && decide (c.1.2 = 0)) || decide (3 ≤ c.numCones + c.numCircles)) &&
    (!(c.1.1 && decide (c.1.2 = 0) && decide (c.numCircles = 1) && decide (c.numCones = 2)) ||
      (List.range c.numCones).any fun i => decide (3 ≤ (c.coneData i).1))

/-- A circle has a chain. -/
def chainTest : Bool :=
  (List.range c.numCircles).any fun j =>
    !(circleMirror (c.circle j)).isSome && decide (0 < circleLen (c.circle j))

/-- The chain of a solid torus is long enough. -/
def solidTest : Bool :=
  !(c.1.1 && decide (c.1.2 = 0) && decide (c.numCircles = 1) && decide (c.numCones ≤ 1)) ||
    decide (3 ≤ c.orderProd * circleLen (c.circle 0))

/-- **The test of validity.** -/
def validTest : Bool :=
  decide (0 < c.numCircles) && c.conesTest && (c.1.1 || decide (0 < c.1.2)) &&
    (c.largeTest || c.chainTest) && c.solidTest &&
    ((List.range c.numCircles).all fun j => decide (c.circle j ≠ Sum.inr [])) &&
    distinctTest c.allEnds && distinctTest c.allMirrors

variable {c}

/-- The product of the orders is that over the cones. -/
theorem orderProd_eq : c.orderProd = ∏ i, c.orders i := by
  have h : c.2.1.map Prod.fst = List.ofFn c.orders := by
    refine List.ext_getElem (by rw [List.length_map, List.length_ofFn]; rfl) fun i h1 h2 => ?_
    simp only [List.length_map] at h1
    simp [orders, coneData, List.getElem?_eq_getElem h1]
  rw [← List.prod_ofFn, ← h, orderProd, List.prod_eq_foldr, List.foldr_map]

/-- A mirror has one reflection. -/
theorem len_eq_one_of_full (j : Fin c.numCircles) (h : c.full j = true) : c.len j = 1 := by
  unfold full at h
  rcases hc : c.circle j with ⟨a, o⟩ | l <;> rw [hc] at h <;>
    simp [circleMirror, len, hc, circleLen] at h ⊢
  simp [h]

/-- The test of largeness, for coprime cones and crosscaps. -/
theorem largeTest_iff (hn : 0 < c.numCircles) (h2 : ∀ i, 2 ≤ c.orders i)
    (hε : c.1.1 = false → 0 < c.1.2) :
    c.largeTest = true ↔ IsLarge c.1.1 c.1.2 c.numCircles c.orders := by
  simp only [largeTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨h1, h3⟩, h4⟩
    refine ⟨hn, h2, hε, fun he hg => ?_, fun he hg => ?_, fun he hg hn1 hr => ?_⟩
    · simpa [he, hg] using h1
    · simpa [he, hg] using h3
    · obtain ⟨i, hi, h3i⟩ := by simpa [he, hg, hn1, hr] using h4
      exact ⟨⟨i, by omega⟩, h3i⟩
  · intro hL
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hne
      simp only [not_or, Bool.not_eq_true] at hne
      exact hne.2 (hL.projective hne.1.1 (not_not.1 hne.1.2))
    · by_cases h : c.1.1 = true ∧ c.1.2 = 0
      · exact Or.inr (hL.sphere h.1 h.2)
      · rcases not_and_or.1 h with h' | h'
        exacts [Or.inl (Or.inl (by simpa using h')), Or.inl (Or.inr h')]
    · by_cases h : c.1.1 = true ∧ c.1.2 = 0 ∧ c.numCircles = 1 ∧ c.numCones = 2
      · obtain ⟨i, hi⟩ := hL.notTwoTwo h.1 h.2.1 h.2.2.1 h.2.2.2
        exact Or.inr ⟨i, i.isLt, hi⟩
      · refine Or.inl ?_
        simp only [not_and_or, Bool.not_eq_true] at h
        tauto

/-- **The test of validity is right.** -/
theorem validTest_iff : c.validTest = true ↔ c.IsValid := by
  simp only [validTest, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, distinctTest_iff,
    List.all_eq_true, List.mem_range, and_assoc]
  have hchain : c.chainTest = true ↔ ∃ j, Chained c.full c.len j := by
    simp only [chainTest, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, Chained, full, len]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩, fun ⟨j, h⟩ => ⟨j, j.isLt, h⟩⟩
  have hcones : c.conesTest = true ↔
      (∀ i, 2 ≤ c.orders i) ∧ ∀ i, IsCoprime (c.orders i : ℤ) (c.invariants i) := by
    simp only [conesTest, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨fun i => (h i i.isLt).1, fun i => (unitTest_iff (h i i.isLt).1 _).1
      (h i i.isLt).2⟩, fun h i hi => ⟨h.1 ⟨i, hi⟩, (unitTest_iff (h.1 ⟨i, hi⟩) _).2
      (h.2 ⟨i, hi⟩)⟩⟩
  have hsolid : c.solidTest = true ↔ (c.1.1 = true → c.1.2 = 0 → c.numCircles = 1 →
      c.numCones ≤ 1 → ∀ j : Fin c.numCircles, 3 ≤ (∏ i, c.orders i) * c.len j) := by
    simp only [solidTest, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq, orderProd_eq]
    constructor
    · intro h he hg hn hr j
      have hj : (j : ℕ) = 0 := by omega
      rw [len, hj]
      simpa [he, hg, hn, hr] using h
    · intro h
      by_cases hs : c.1.1 = true ∧ c.1.2 = 0 ∧ c.numCircles = 1 ∧ c.numCones ≤ 1
      · refine Or.inr ?_
        simpa [len] using h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 ⟨0, by omega⟩
      · refine Or.inl ?_
        simp only [not_and_or, Bool.not_eq_true] at hs
        tauto
  have hε : (c.1.1 = true ∨ 0 < c.1.2) ↔ (c.1.1 = false → 0 < c.1.2) := by
    cases c.1.1 <;> simp
  have hne : (∀ j < c.numCircles, c.circle j ≠ Sum.inr []) ↔ ∀ x ∈ c.2.2, x ≠ Sum.inr [] := by
    refine ⟨fun h x hx => ?_, fun h j hj => h _ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simpa [circle, List.getElem?_eq_getElem hj] using h j hj
    · rw [circle, List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
  rw [hcones, hsolid, hchain, hε, hne, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨h1, h2, h3, h4, len_eq_one_of_full, h5.imp_left (largeTest_iff h1 h2 h4).1, h6⟩,
      h7, h8, h9⟩
  · rintro ⟨hs, h7, h8, h9⟩
    exact ⟨hs.bordered, hs.two_le, hs.coprime, hs.crosscap,
      hs.large_or_chained.imp_left (largeTest_iff hs.bordered hs.two_le hs.crosscap).2,
      hs.solid, h7, h8, h9⟩

end VerticalCode

section Computability

open Primrec

/-- The test for an inverse is primitive recursive. -/
theorem primrec_unitTest : Primrec₂ unitTest := by
  have h : Primrec₂ fun (p : ℕ × ℤ) (k : ℕ) => (p.2 * k - 1) % (p.1 : ℤ) :=
    primrec_emod_nat.comp (int_sub.comp (NormalSurfaces.Conjugacy.primrec_int_mul.comp
      (snd.comp fst) (primrec_natCast.comp snd)) (Primrec.const 1)) (fst.comp fst)
  exact NormalSurfaces.primrec_list_any (list_range.comp fst)
    (Primrec.eq.comp h (Primrec.const 0)).decide.to₂

/-- The test of repetitions is primitive recursive. -/
theorem primrec_distinctTest : Primrec distinctTest := by
  have h : Primrec₂ fun (l : List ℕ) (k : ℕ) => l.idxOf (l.getD k 0) :=
    list_idxOf.comp ((list_getD 0).comp fst snd) fst
  exact NormalSurfaces.primrec_list_all (list_range.comp list_length)
    (Primrec.eq.comp h snd).decide.to₂

namespace VerticalCode

/-- The test of the cones is primitive recursive. -/
theorem primrec_conesTest : Primrec conesTest :=
  NormalSurfaces.primrec_list_all (list_range.comp (list_length.comp (fst.comp snd)))
    (Primrec.and.comp
      (Primrec.nat_le.comp (Primrec.const 2) (fst.comp primrec_coneData)).decide
      (primrec_unitTest.comp (fst.comp primrec_coneData) (snd.comp primrec_coneData))).to₂

/-- The test of largeness is primitive recursive. -/
theorem primrec_largeTest : Primrec largeTest := by
  have hε : Primrec fun c : VerticalCode => c.1.1 := fst.comp fst
  have hg : Primrec fun c : VerticalCode => c.1.2 := snd.comp fst
  have hr : Primrec fun c : VerticalCode => c.numCones := list_length.comp (fst.comp snd)
  have hn : Primrec fun c : VerticalCode => c.numCircles := list_length.comp (snd.comp snd)
  have hsum : Primrec fun c : VerticalCode => c.numCones + c.numCircles := nat_add.comp hr hn
  have hg0 : Primrec fun c : VerticalCode => c.1.1 && decide (c.1.2 = 0) :=
    Primrec.and.comp hε (Primrec.eq.comp hg (Primrec.const 0)).decide
  exact Primrec.and.comp (Primrec.and.comp
    (Primrec.or.comp (Primrec.or.comp hε (Primrec.eq.comp hg (Primrec.const 1)).not.decide)
      (Primrec.nat_le.comp (Primrec.const 2) hsum).decide)
    (Primrec.or.comp (Primrec.not.comp hg0) (Primrec.nat_le.comp (Primrec.const 3) hsum).decide))
    (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp (Primrec.and.comp hg0
      (Primrec.eq.comp hn (Primrec.const 1)).decide) (Primrec.eq.comp hr (Primrec.const 2)).decide))
      (NormalSurfaces.primrec_list_any (list_range.comp hr)
        (Primrec.nat_le.comp (Primrec.const 3) (fst.comp primrec_coneData)).decide.to₂))

/-- The test of chains is primitive recursive. -/
theorem primrec_chainTest : Primrec chainTest :=
  NormalSurfaces.primrec_list_any (list_range.comp (list_length.comp (snd.comp snd)))
    (Primrec.and.comp
      (Primrec.not.comp (option_isSome.comp (primrec_circleMirror.comp primrec_circle)))
      (Primrec.nat_lt.comp (Primrec.const 0)
        (primrec_circleLen.comp primrec_circle)).decide).to₂

/-- The test of solid tori is primitive recursive. -/
theorem primrec_solidTest : Primrec solidTest := by
  have hprod : Primrec orderProd :=
    list_foldr (fst.comp snd) (Primrec.const 1)
      (nat_mul.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂
  exact Primrec.or.comp
    (Primrec.not.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (fst.comp fst)
      (Primrec.eq.comp (snd.comp fst) (Primrec.const 0)).decide)
      (Primrec.eq.comp (list_length.comp (snd.comp snd)) (Primrec.const 1)).decide)
      (Primrec.nat_le.comp (list_length.comp (fst.comp snd)) (Primrec.const 1)).decide))
    (Primrec.nat_le.comp (Primrec.const 3) (nat_mul.comp hprod
      (primrec_circleLen.comp (primrec_circle.comp Primrec.id (Primrec.const 0))))).decide

/-- **The test of validity is primitive recursive.** -/
theorem primrec_validTest : Primrec validTest := by
  have hn : Primrec fun c : VerticalCode => c.numCircles := list_length.comp (snd.comp snd)
  have hne : Primrec fun c : VerticalCode =>
      (List.range c.numCircles).all fun j => decide (c.circle j ≠ Sum.inr []) :=
    NormalSurfaces.primrec_list_all (list_range.comp hn)
      (Primrec.eq.comp primrec_circle (Primrec.const _)).not.decide.to₂
  have hends : Primrec allEnds :=
    list_flatMap (snd.comp snd) (primrec_circleEnds.comp snd).to₂
  have hmirrors : Primrec allMirrors :=
    listFilterMap (snd.comp snd) (primrec_circleMirror.comp snd).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) hn).decide
      primrec_conesTest)
      (Primrec.or.comp (fst.comp fst)
        (Primrec.nat_lt.comp (Primrec.const 0) (snd.comp fst)).decide))
    (Primrec.or.comp primrec_largeTest primrec_chainTest)) primrec_solidTest) hne)
    (primrec_distinctTest.comp hends)) (primrec_distinctTest.comp hmirrors)

end VerticalCode

end Computability

end LowDimensionalTopology.Fibred
