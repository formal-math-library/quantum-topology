/-
A listed complex of tetrahedra cut along flat discs, as a list.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutProgram

/-!
# The cut complex, listed

The listed corners of the cells are their corners, so the chains of faces of the listed cells
list the cut complex.

## Main definitions and results

* `NormalSurfaces.Retriangulate.IsLabelledNumbers.isTetrahedronList_cutList`.
* `NormalSurfaces.Retriangulate.IsLabelledNumbers.nonempty_homeomorph_cutList`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function NormalSurface TetrahedralGluing

namespace NormalSurfaces.Retriangulate

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}

/-- The number of a side of a cell: corners first, then the cutting functions. -/
def sideCode {t : Fin (tetraList d).length} {p : Position x t} :
    Fin 4 ⊕ PositionSide p → ℕ
  | .inl a => a
  | .inr q => 4 + (2 * q.1.1.val + q.1.2.toNat)

/-- Sides have different numbers. -/
theorem sideCode_injective {t : Fin (tetraList d).length} (p : Position x t) :
    Injective (sideCode (p := p)) := by
  rintro (a | ⟨⟨k, s⟩, hs⟩) (a' | ⟨⟨k', s'⟩, hs'⟩) h <;> simp only [sideCode] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · have := Bool.toNat_le s
    have := Bool.toNat_le s'
    obtain rfl : k = k' := Fin.ext (by omega)
    obtain rfl : s = s' := by
      cases s <;> cases s' <;> first | rfl | simp at h
    rfl

section Numbers

variable {t : Fin (tetraList d).length} {p : Position x t} {pl : List ℕ}

/-- The weights on numbers are the weights. -/
theorem discWeight_eq_weightNat (k : Fin 7) (b : Fin 4) :
    discWeight x t k b = ((weightNat (coordinateList x) t k b).1 : ℝ) -
      (weightNat (coordinateList x) t k b).2 := by
  have hthird : ∀ a b : Fin 4, thirdNat a b = (thirdCorner a b : ℕ) := by decide
  unfold discWeight weightNat
  by_cases hk : k.val < 4
  · rw [dif_pos hk, if_pos hk]
    unfold edgeGaps gapsNat
    by_cases hkb : (⟨k.val, hk⟩ : Fin 4) = b
    · subst hkb; simp
    · rw [dif_neg hkb, if_neg fun e => hkb (Fin.ext e), edgeCount, hthird ⟨k, hk⟩ b]
      push_cast
      rw [← arcListSum_eq x (t, _) ⟨k.val, hk⟩, ← arcListSum_eq x (t, _) b, sub_zero]
  · rw [dif_neg hk, if_neg hk]
    have hc : coordAt (coordinateList x) t b = x (t, b.castLE (by norm_num)) :=
      coordAt_coordinateList x t (b.castLE (by norm_num))
    have hsq : coordAt (coordinateList x) t k = x (t, k.castLE (by norm_num)) :=
      coordAt_coordinateList x t (k.castLE (by norm_num))
    by_cases hn : IsNearSide ⟨k.val - 4, by omega⟩ b
    · rw [if_pos hn, if_pos]
      · simp [triangles, hc]
      · rcases hn with rfl | h
        · exact Or.inl rfl
        · simp only at h
          omega
    · rw [if_neg hn, if_neg]
      · rw [show squares x t ⟨k.val - 4, by omega⟩ = x (t, k.castLE (by norm_num)) from
          congrArg (fun i => x (t, i)) (Fin.ext (show k.val - 4 + 4 = k.val by omega)), hc, hsq]
        simp [triangles]
      · rintro (h | h)
        · exact hn (Or.inl (Fin.ext h))
        · exact hn (Or.inr (show b.val = k.val - 4 + 1 by omega))

/-- Four times a cutting value is the difference of the numbers. -/
theorem positionCuts_eq (hpl : ∀ k : Fin 7, pl.getD k 0 = p k) (q : PositionSide p) (b : Fin 4) :
    4 * positionCuts p q b =
      ((cutNat (coordinateList x) t pl (2 * q.1.1.val + q.1.2.toNat) b).1 : ℝ) -
        (cutNat (coordinateList x) t pl (2 * q.1.1.val + q.1.2.toNat) b).2 := by
  obtain ⟨⟨k, s⟩, hs⟩ := q
  have hdiv : (2 * k.val + s.toNat) / 2 = k := by have := Bool.toNat_le s; omega
  simp only [positionCuts, cutNat, hdiv, hpl, discWeight_eq_weightNat]
  cases s
  · simp only [Bool.toNat_false, add_zero, Nat.mul_mod_right, zero_ne_one, if_false,
      Bool.false_eq_true]
    push_cast
    ring
  · simp only [Bool.toNat_true, show (2 * k.val + 1) % 2 = 1 by omega, if_true]
    push_cast
    ring

/-- The listed cutting functions are those of the position. -/
theorem mem_cutsOf (hpl : ∀ k : Fin 7, pl.getD k 0 = p k) {i : ℕ} :
    i ∈ cutsOf (coordinateList x) t pl ↔
      ∃ q : PositionSide p, 2 * q.1.1.val + q.1.2.toNat = i := by
  have hc : ∀ k : Fin 7, coordAt (coordinateList x) t k = x (t, k.castLE (by norm_num)) :=
    fun k => coordAt_coordinateList x t (k.castLE (by norm_num))
  simp only [cutsOf, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, h⟩
    have hk : i / 2 < 7 := by omega
    rw [show i / 2 = (⟨i / 2, hk⟩ : Fin 7).val from rfl, hpl, hc] at h
    rcases Nat.mod_two_eq_zero_or_one i with he | he <;> simp only [he] at h
    · exact ⟨⟨(⟨i / 2, hk⟩, false), by simpa using h⟩, by simp; omega⟩
    · exact ⟨⟨(⟨i / 2, hk⟩, true), by simpa using h⟩, by simp; omega⟩
  · rintro ⟨⟨⟨k, s⟩, hs⟩, rfl⟩
    have hdiv : (2 * k.val + s.toNat) / 2 = k := by have := Bool.toNat_le s; omega
    refine ⟨show 2 * k.val + s.toNat < 14 by
      have := Bool.toNat_le s; have := k.isLt; omega, ?_⟩
    simp only [hdiv, hpl, hc]
    cases s
    · simpa using hs
    · simpa [show (2 * k.val + 1) % 2 = 1 by omega] using hs

/-- The number of a side of a position among the listed functions. -/
private def sideNat (q : PositionSide p) : ℕ := 2 * q.1.1.val + q.1.2.toNat

/-- The numbers of the sides are different. -/
private theorem sideNat_injective (p : Position x t) : Injective (sideNat (p := p)) :=
  fun q q' h => Sum.inr_injective
    (sideCode_injective p (show 4 + sideNat q = 4 + sideNat q' by rw [h]))

/-- A cutting value is positive when the first number is the larger one. -/
private theorem cut_pos_iff (hpl : ∀ k : Fin 7, pl.getD k 0 = p k) (q : PositionSide p)
    (b : Fin 4) : 0 < positionCuts p q b ↔ (cutNat (coordinateList x) t pl (sideNat q) b).2 <
      (cutNat (coordinateList x) t pl (sideNat q) b).1 := by
  unfold sideNat
  rw [← Nat.cast_lt (α := ℝ)]
  constructor <;> intro h <;> linarith [positionCuts_eq hpl q b]

/-- A cutting value is negative when the second number is the larger one. -/
private theorem cut_neg_iff (hpl : ∀ k : Fin 7, pl.getD k 0 = p k) (q : PositionSide p)
    (b : Fin 4) : positionCuts p q b < 0 ↔ (cutNat (coordinateList x) t pl (sideNat q) b).1 <
      (cutNat (coordinateList x) t pl (sideNat q) b).2 := by
  unfold sideNat
  rw [← Nat.cast_lt (α := ℝ)]
  constructor <;> intro h <;> linarith [positionCuts_eq hpl q b]

/-- Four times a cutting value, by the number of its side. -/
private theorem four_mul_cut (hpl : ∀ k : Fin 7, pl.getD k 0 = p k) (q : PositionSide p)
    (b : Fin 4) : 4 * positionCuts p q b =
      ((cutNat (coordinateList x) t pl (sideNat q) b).1 : ℝ) -
        (cutNat (coordinateList x) t pl (sideNat q) b).2 :=
  positionCuts_eq hpl q b

/-- The weights of a zero on an edge. -/
private theorem crossWeights_eq_edgeZero (hpl : ∀ k : Fin 7, pl.getD k 0 = p k)
    (q : PositionSide p) {a b : Fin 4} (ha : positionCuts p q a < 0)
    (hb : 0 < positionCuts p q b) (c : Fin 4) :
    ((crossWeights (coordinateList x) t pl (sideNat q) a b).getD c 0 : ℝ) =
      4 * (positionCuts p q b - positionCuts p q a) * edgeZero (positionCuts p q) a b c := by
  set C := cutNat (coordinateList x) t pl
  have hab : a ≠ b := by rintro rfl; linarith
  obtain ⟨h1, h2, h3⟩ := edgeZero_apply (l := positionCuts p q) hab
  have hd : positionCuts p q b - positionCuts p q a ≠ 0 := by linarith
  rw [crossWeights, List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  rcases eq_or_ne c a with rfl | hca
  · rw [if_pos rfl, h1, Nat.cast_sub ((cut_pos_iff hpl q b).1 hb).le, ← four_mul_cut hpl q b]
    field_simp
  · rw [if_neg fun e => hca (Fin.ext e)]
    rcases eq_or_ne c b with rfl | hcb
    · rw [if_pos rfl, h2, Nat.cast_sub ((cut_neg_iff hpl q a).1 ha).le,
        show ((C (sideNat q) a).2 : ℝ) - (C (sideNat q) a).1 = -(4 * positionCuts p q a) by
          linarith [four_mul_cut hpl q a]]
      field_simp
    · rw [if_neg fun e => hcb (Fin.ext e), h3 c hca hcb]
      simp

/-- The test of a crossing. -/
private theorem isCrossing_iff (hpl : ∀ k : Fin 7, pl.getD k 0 = p k) (q : PositionSide p)
    (a b : Fin 4) : isCrossing (coordinateList x) t pl (sideNat q) a b = true ↔
      positionCuts p q a < 0 ∧ 0 < positionCuts p q b ∧ ∀ k, k ≠ q →
        0 < cutForm (positionCuts p) (.inr k) (edgeZero (positionCuts p q) a b) := by
  set L := positionCuts p
  set C := cutNat (coordinateList x) t pl
  simp only [isCrossing, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, Bool.or_eq_true]
  rw [cut_neg_iff hpl q a, cut_pos_iff hpl q b]
  refine and_congr_right fun ha' => and_congr_right fun hb' => ?_
  have ha := (cut_neg_iff hpl q a).2 ha'
  have hb := (cut_pos_iff hpl q b).2 hb'
  have key : ∀ k,
      ((sumBelow 4 fun c => (crossWeights (coordinateList x) t pl (sideNat q) a b).getD c 0 *
        (C (sideNat k) c).2) < sumBelow 4 fun c =>
        (crossWeights (coordinateList x) t pl (sideNat q) a b).getD c 0 * (C (sideNat k) c).1) ↔
          0 < cutForm L (.inr k) (edgeZero (L q) a b) := by
    intro k
    rw [← Nat.cast_lt (α := ℝ), sumBelow_eq_univ, sumBelow_eq_univ, Nat.cast_sum, Nat.cast_sum]
    simp only [Nat.cast_mul, crossWeights_eq_edgeZero hpl q ha hb]
    have e : 4 * cutForm L (.inr k) (edgeZero (L q) a b) * (4 * (L q b - L q a)) =
        ∑ c, 4 * (L q b - L q a) * edgeZero (L q) a b c * (C (sideNat k) c).1 -
        ∑ c, 4 * (L q b - L q a) * edgeZero (L q) a b c * ((C (sideNat k) c).2 : ℝ) := by
      rw [← Finset.sum_sub_distrib, cutForm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_sub, ← four_mul_cut hpl k c]
      ring
    have hd : 0 < 4 * (L q b - L q a) := by linarith
    constructor <;> intro h
    · by_contra hn
      nlinarith
    · nlinarith
  constructor
  · exact fun h k hk => (key k).1 ((h (sideNat k) ((mem_cutsOf hpl).2 ⟨k, rfl⟩)).resolve_left
      fun e => hk (sideNat_injective p e))
  · intro h i hi
    obtain ⟨k, rfl⟩ := (mem_cutsOf hpl).1 hi
    rcases eq_or_ne k q with rfl | hk
    · exact Or.inl rfl
    · exact Or.inr ((key k).2 (h k hk))

/-- The labels passing a test list the faces they name. -/
private theorem filter_range_toFinset (A : Finset (Fin 4)) (f : ℕ → Bool)
    (hf : ∀ c : Fin 4, f c = true ↔ c ∈ A) :
    ((List.range 4).filter f).toFinset = (A.image .inl).image (sideCode (p := p)) ∧
      ((List.range 4).filter f).length = A.card := by
  have e : ((List.range 4).filter f).toFinset = A.image fun c : Fin 4 => (c : ℕ) := by
    ext z
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image]
    exact ⟨fun ⟨hz, h⟩ => ⟨⟨z, hz⟩, (hf ⟨z, hz⟩).1 h, rfl⟩,
      fun ⟨c, hc, h⟩ => h ▸ ⟨c.isLt, (hf c).2 hc⟩⟩
  refine ⟨by rw [e, Finset.image_image]; rfl, ?_⟩
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), e,
    Finset.card_image_of_injective _ Fin.val_injective]

end Numbers

namespace IsLabelledNumbers

variable (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4),
  cornerLabel (tetraList d) t b = V t b)
include hV

/-- The key of weights is the point they give. -/
theorem keyPoint_weightKey {t : Fin (tetraList d).length} {w : List ℕ} {y : Fin 4 → ℝ} {D : ℝ}
    (hD : 0 < D) (hy : ∑ b, y b = 1) (hw : ∀ b : Fin 4, (w.getD b 0 : ℝ) = D * y b) :
    keyPoint (d.1 + 1) (weightKey (tetraList d) (d.1 + 1) t w) = placeMap V t y ∧
      0 < sumBelow 4 fun b => w.getD b 0 := by
  have hsum : ((sumBelow 4 fun b => w.getD b 0 : ℕ) : ℝ) = D := by
    rw [sumBelow_eq_univ, Nat.cast_sum]
    simp only [hw]
    rw [← Finset.mul_sum, hy, mul_one]
  have hpos : 0 < sumBelow 4 fun b => w.getD b 0 := by exact_mod_cast hsum ▸ hD
  refine ⟨funext fun v => ?_, hpos⟩
  rw [weightKey, keyPoint_reduceKey hpos, hsum, sumBelow_eq_univ, Nat.cast_sum,
    div_eq_iff hD.ne']
  simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_mul, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hV]
  by_cases hv : V t b = v
  · simp only [hv, if_true, hw]
    ring
  · rw [if_neg fun e => hv (Fin.ext e), if_neg (fun e => hv e.symm)]
    simp

/-- The listed corners of a cell are its corners. -/
theorem isListedCell {t : Fin (tetraList d).length} (p : Position x t) {pl : List ℕ}
    (hpl : ∀ k : Fin 7, pl.getD k 0 = p k) :
    IsListedCell positionSides positionPoint (fun p => placeMap V p.1) (keyPoint (d.1 + 1))
        (fun p => sideCode (p := p.2)) ⟨t, p⟩
        (cellCorners (tetraList d) (d.1 + 1) (coordinateList x) t pl) ∧
      ∀ c ∈ cellCorners (tetraList d) (d.1 + 1) (coordinateList x) t pl,
        ∃ f D, 0 < D ∧ c.1 = reduceKey ((List.range (d.1 + 1)).map f) D := by
  classical
  set L := positionCuts p
  have hpos := cut_pos_iff hpl
  have hcuts : ∀ {i}, i ∈ cutsOf (coordinateList x) t pl ↔ ∃ q : PositionSide p, sideNat q = i :=
    mem_cutsOf hpl
  have hvertex : ∀ (a : Fin 4) (ha : ∀ i, 0 < L i a),
      IsCornerEntry positionSides positionPoint (fun p => placeMap V p.1) (keyPoint (d.1 + 1))
        (fun p => sideCode (p := p.2)) ⟨t, p⟩ (.inl ⟨a, ha⟩)
        (weightKey (tetraList d) (d.1 + 1) t
            ((List.range 4).map fun b => if b = a.val then 1 else 0),
          (List.range 4).filter fun b => !(b == a.val)) ∧
      ∃ f D, 0 < D ∧ weightKey (tetraList d) (d.1 + 1) t
          ((List.range 4).map fun b => if b = a.val then 1 else 0) =
        reduceKey ((List.range (d.1 + 1)).map f) D := by
    intro a ha
    obtain ⟨hkey, hD⟩ := keyPoint_weightKey hV (t := t) (y := Pi.single a 1) (D := 1)
      (w := (List.range 4).map fun b => if b = a.val then 1 else 0) one_pos (by simp) fun b => by
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp [Pi.single_apply, Fin.ext_iff]
    obtain ⟨hfs, hcard⟩ := filter_range_toFinset (p := p) (Finset.univ.erase a)
      (fun b => !(b == a.val))
      fun c => by simp [Fin.ext_iff]
    exact ⟨⟨hkey, by rw [hcard]; simp, List.nodup_range.filter _, hfs⟩, _, _, hD, rfl⟩
  have hedge : ∀ (q : PositionSide p) (a b : Fin 4) (ha : L q a < 0) (hb : 0 < L q b)
      (hk : ∀ k, k ≠ q → 0 < cutForm L (.inr k) (edgeZero (L q) a b)),
      IsCornerEntry positionSides positionPoint (fun p => placeMap V p.1) (keyPoint (d.1 + 1))
        (fun p => sideCode (p := p.2)) ⟨t, p⟩ (.inr ⟨(q, a, b), ha, hb, hk⟩)
        (weightKey (tetraList d) (d.1 + 1) t (crossWeights (coordinateList x) t pl (sideNat q) a b),
          (4 + sideNat q) :: (List.range 4).filter fun c => !(c == a.val) && !(c == b.val)) ∧
      ∃ f D, 0 < D ∧ weightKey (tetraList d) (d.1 + 1) t
          (crossWeights (coordinateList x) t pl (sideNat q) a b) =
        reduceKey ((List.range (d.1 + 1)).map f) D := by
    intro q a b ha hb hk
    have hab : a ≠ b := by rintro rfl; linarith
    obtain ⟨hkey, hD⟩ := keyPoint_weightKey hV (t := t) (y := edgeZero (L q) a b)
      (D := 4 * (L q b - L q a)) (by linarith) (cutPoint_mem (.inr ⟨(q, a, b), ha, hb, hk⟩))
      (crossWeights_eq_edgeZero hpl q ha hb)
    obtain ⟨hfs, hcard⟩ := filter_range_toFinset (p := p) ((Finset.univ.erase a).erase b)
      (fun c => !(c == a.val) && !(c == b.val)) fun c => by
        simp [Fin.ext_iff, and_comm]
    refine ⟨⟨hkey, ?_, List.nodup_cons.2 ⟨fun h => ?_, List.nodup_range.filter _⟩, ?_⟩,
      _, _, hD, rfl⟩
    · rw [List.length_cons, hcard, Finset.card_erase_of_mem (by simp [hab.symm])]
      simp
    · have := List.mem_range.1 (List.mem_filter.1 h).1
      omega
    · simp [positionSides, cutSides, hfs, Finset.image_insert, sideCode, sideNat]
  simp only [cellCorners, vertexCorners, edgeCorners, List.mem_map, List.mem_append,
    List.mem_filter, List.mem_flatMap, List.all_eq_true, decide_eq_true_iff, List.mem_range,
    IsListedCell]
  constructor
  · refine ⟨?_, fun j => ?_⟩
    · rintro c ⟨c', ⟨a, ⟨ha, hall⟩, rfl⟩ | ⟨i, hi, a, ha, b, ⟨hb, hcr⟩, rfl⟩, rfl⟩
      · exact ⟨.inl ⟨⟨a, ha⟩, fun q => (hpos q _).2 (hall _ (hcuts.2 ⟨q, rfl⟩))⟩,
          (hvertex ⟨a, ha⟩ _).1⟩
      · obtain ⟨q, rfl⟩ := hcuts.1 hi
        obtain ⟨h1, h2, h3⟩ := (isCrossing_iff hpl q ⟨a, ha⟩ ⟨b, hb⟩).1 hcr
        exact ⟨_, (hedge q ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 h3).1⟩
    · rcases j with ⟨a, ha⟩ | ⟨⟨q, a, b⟩, ha, hb, hk⟩
      · refine ⟨_, ⟨_, Or.inl ⟨a, ⟨a.isLt, fun i hi => ?_⟩, rfl⟩, rfl⟩, (hvertex a ha).1⟩
        obtain ⟨q, rfl⟩ := hcuts.1 hi
        exact (hpos q a).1 (ha q)
      · exact ⟨_, ⟨_, Or.inr ⟨sideNat q, hcuts.2 ⟨q, rfl⟩, a, a.isLt, b,
          ⟨b.isLt, (isCrossing_iff hpl q a b).2 ⟨ha, hb, hk⟩⟩, rfl⟩, rfl⟩, (hedge q a b ha hb hk).1⟩
  · rintro c ⟨c', ⟨a, ⟨ha, hall⟩, rfl⟩ | ⟨i, hi, a, ha, b, ⟨hb, hcr⟩, rfl⟩, rfl⟩
    · exact (hvertex ⟨a, ha⟩ fun q => (hpos q _).2 (hall _ (hcuts.2 ⟨q, rfl⟩))).2
    · obtain ⟨q, rfl⟩ := hcuts.1 hi
      obtain ⟨h1, h2, h3⟩ := (isCrossing_iff hpl q ⟨a, ha⟩ ⟨b, hb⟩).1 hcr
      exact (hedge q ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 h3).2

/-- The listed cells are the cells. -/
theorem isCellListing :
    IsCellListing positionSides positionPoint (fun p => placeMap V p.1)
      (cutCells d (coordinateList x)) (keyPoint (d.1 + 1))
      (fun p : Σ t, Position x t => sideCode (p := p.2)) := by
  classical
  have hpos : ∀ {t : Fin (tetraList d).length} {pl : List ℕ},
      pl ∈ positionList (coordinateList x) t →
        ∃ p : Position x t, ∀ k : Fin 7, pl.getD k 0 = p k := by
    intro t pl h
    obtain ⟨-, h⟩ := List.mem_filter.1 h
    rw [allBelow_iff] at h
    refine ⟨fun k => ⟨pl.getD k 0, Nat.lt_succ_of_le ?_⟩, fun k => rfl⟩
    rw [← coordAt_coordinateList x t (k.castLE (by norm_num))]
    exact of_decide_eq_true (h k k.isLt)
  have hcell : ∀ cell ∈ cutCells d (coordinateList x), ∃ (t : Fin (tetraList d).length)
      (pl : List ℕ) (p : Position x t), (∀ k : Fin 7, pl.getD k 0 = p k) ∧
        cell = cellCorners (tetraList d) (d.1 + 1) (coordinateList x) t pl := by
    intro cell h
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
    obtain ⟨pl, hpl, rfl⟩ := List.mem_map.1 h
    obtain ⟨p, hp⟩ := hpos (t := ⟨t, List.mem_range.1 ht⟩) hpl
    exact ⟨_, pl, p, hp, rfl⟩
  refine ⟨fun p => sideCode_injective p.2, fun cell h => ?_, fun ⟨t, p⟩ => ?_,
    fun key hkey key' hkey' he => ?_⟩
  · obtain ⟨t, pl, p, hp, rfl⟩ := hcell cell h
    exact ⟨⟨t, p⟩, (isListedCell hV p hp).1⟩
  · set pl := List.ofFn fun k => (p k : ℕ) with hpldef
    have hp : ∀ k : Fin 7, pl.getD k 0 = p k := fun k => by
      rw [hpldef, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have hc : ∀ k : Fin 7, coordAt (coordinateList x) t k = x (t, k.castLE (by norm_num)) :=
      fun k => coordAt_coordinateList x t (k.castLE (by norm_num))
    refine ⟨_, List.mem_flatMap.2 ⟨t, List.mem_range.2 t.isLt, List.mem_map.2 ⟨pl,
      List.mem_filter.2 ⟨mem_boxList.2 ⟨List.length_ofFn, fun v hv => ?_⟩, ?_⟩, rfl⟩⟩,
      (isListedCell hV p hp).1⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
      rw [sumBelow_eq_univ]
      simp only [hc]
      exact (Nat.lt_succ_iff.1 (p k).isLt).trans (Finset.single_le_sum
        (f := fun k : Fin 7 => x (t, k.castLE (by norm_num))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k))
    · rw [allBelow_iff]
      intro k hk
      refine decide_eq_true ?_
      rw [hp ⟨k, hk⟩, hc ⟨k, hk⟩]
      exact Nat.lt_succ_iff.1 (p _).isLt
  · simp only [mem_ofPred_eq, allKeys, List.mem_flatMap, List.mem_map] at hkey hkey'
    obtain ⟨cell, hm, c, hc, rfl⟩ := hkey
    obtain ⟨cell', hm', c', hc', rfl⟩ := hkey'
    obtain ⟨t, pl, p, hp, rfl⟩ := hcell cell hm
    obtain ⟨t', pl', p', hp', rfl⟩ := hcell cell' hm'
    obtain ⟨f, D, hD, e⟩ := (isListedCell hV p hp).2 c hc
    obtain ⟨f', D', hD', e'⟩ := (isListedCell hV p' hp').2 c' hc'
    rw [e, e'] at he ⊢
    exact reduceKey_eq_of_keyPoint_eq hD hD' f f' he

/-- **The cut list is a list of tetrahedra.** -/
theorem isTetrahedronList_cutList (h : IsLabelledNumbers V x) :
    Manifold3.IsTetrahedronList (cutList d (coordinateList x)) := by
  classical
  exact (isCellListing hV).isTetrahedronList_chainList h.isCellFamily

/-- **Its space is what the open bands leave of the tetrahedra.** -/
theorem nonempty_homeomorph_cutList (h : IsLabelledNumbers V x) :
    Nonempty (Manifold3.tetrahedraSpace (cutList d (coordinateList x)) ≃ₜ ↥(cutComplement V x)) :=
  by
  classical
  obtain ⟨e⟩ := (isCellListing hV).nonempty_homeomorph h.isCellFamily
  exact ⟨e.trans (Homeomorph.setCongr iUnion_cell)⟩

end IsLabelledNumbers

end NormalSurfaces.Retriangulate
