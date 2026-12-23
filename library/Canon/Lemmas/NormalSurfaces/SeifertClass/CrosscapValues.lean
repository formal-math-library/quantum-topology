/-
The values of the boundary circles and of the letters of the band model.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapStrip
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.Opposite

/-!
# Reading curves in the band model

A value of segments of curves that is trivial on the core and is a generator across each band
reads the central circle as the product of the squares and the holes, the circle of a hole as an
inverse generator, and the middle of the strip across a letter as that letter.

## Main definitions and statements

* `NormalSurfaces.SeifertClass.Crosscap.BandValue`: a value of segments.
* `NormalSurfaces.SeifertClass.Crosscap.BandValue.val_central`.
* `NormalSurfaces.SeifertClass.Crosscap.BandValue.val_hole`.
* `NormalSurfaces.SeifertClass.Crosscap.BandValue.isConj_val_middle`.

This file contains lemmas and auxiliary definitions only.
-/

open Real Set Metric Function Topology unitInterval MulOpposite

noncomputable section

namespace NormalSurfaces.SeifertClass.Crosscap

variable {g m : ℕ} {B : Type*} [TopologicalSpace B] {f : closedBall (0 : ℂ) 1 → B}

/-- A value of the segments of curves in `O` that is trivial in the core and reads the crossing of
a band as its generator. -/
structure BandValue (f : closedBall (0 : ℂ) 1 → B) (g m : ℕ) (O : Set B) where
  /-- The value of the segment between two parameters. -/
  val : C(ℝ, O) → ℝ → ℝ → (FreeGroup (Fin g ⊕ Fin m))ᵐᵒᵖ
  /-- The rule of Chasles. -/
  mul : ∀ F a b c, val F a b * val F b c = val F a c
  /-- The value does not depend on the parameter. -/
  comp : ∀ (F F' : C(ℝ, O)) (φ : C(ℝ, ℝ)) {a b : ℝ}, (∀ t ∈ uIcc a b, F t = F' (φ t)) →
    val F a b = val F' (φ a) (φ b)
  /-- The value is trivial in the core. -/
  core : ∀ (F : C(ℝ, O)) (a b : ℝ), a ≤ b →
    (∀ t ∈ Icc a b, (F t : B) ∈ Crosscap.core f g m) → val F a b = 1
  /-- The value is that of the homotopy class with fixed ends. -/
  homotopy : ∀ (F G : C(ℝ, O)) (Q : C(I × ℝ, O)) (a b : ℝ), (∀ t, Q (0, t) = F t) →
    (∀ t, Q (1, t) = G t) → (∀ u, Q (u, a) = F a) → (∀ u, Q (u, b) = F b) →
      val F a b = val G a b
  /-- The lines across the bands. -/
  line : Fin g ⊕ Fin m → I → C(ℝ, O)
  /-- The lines lie in their bands. -/
  coe_line : ∀ i s t, (line i s t : B) = bandFun f g m i (s, projIcc 0 1 zero_le_one t)
  /-- A line crosses its band. -/
  across : ∀ i s, val (line i s) 0 1 = op (FreeGroup.of i)

namespace BandValue

variable {O : Set B} (Z : BandValue f g m O)

/-- A segment run backwards has the inverse value. -/
theorem val_symm (F : C(ℝ, O)) (a b : ℝ) : Z.val F b a = (Z.val F a b)⁻¹ := by
  have h1 := Z.mul F a a a
  have h2 := Z.mul F a b a
  rw [mul_eq_left.1 h1] at h2
  exact eq_inv_of_mul_eq_one_right h2

/-- A segment in a band has the value of the segment of a line of that band. -/
theorem band (F : C(ℝ, O)) (a b : ℝ) (hab : a ≤ b) (i : Fin g ⊕ Fin m) (s : I) (φ : C(ℝ, ℝ))
    (h : ∀ t ∈ Icc a b, φ t ∈ Icc (0 : ℝ) 1 ∧
      ∀ h : φ t ∈ Icc (0 : ℝ) 1, (F t : B) = bandFun f g m i (s, ⟨φ t, h⟩)) :
    Z.val F a b = Z.val (Z.line i s) (φ a) (φ b) :=
  Z.comp F (Z.line i s) φ fun t ht => by
    rw [uIcc_of_le hab] at ht
    obtain ⟨h1, h2⟩ := h t ht
    refine Subtype.ext ?_
    rw [h2 h1, Z.coe_line, projIcc_of_mem _ h1]

variable (hg : 0 < g)

include hg

omit hg in
/-- A product over a reversed range, read backwards. -/
theorem unop_prod_rev (n : ℕ) (φ : Fin n → FreeGroup (Fin g ⊕ Fin m)) :
    unop ((List.range n).map fun i =>
      if h : i < n then op (φ (⟨i, h⟩ : Fin n).rev) else 1).prod =
      ((List.finRange n).map φ).prod := by
  rw [unop_list_prod, List.map_map]
  refine congrArg List.prod (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
  have hi : i < n := by simpa using h₂
  simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, Function.comp_apply,
    List.length_map, List.length_range, List.getElem_finRange]
  rw [dif_pos (by omega), MulOpposite.unop_op]
  refine congrArg φ (Fin.ext ?_)
  simp only [Fin.val_rev, Fin.val_cast]
  omega

omit hg [TopologicalSpace B] in
/-- A point of the central circle near a vertex and off the columns is in the core. -/
theorem mem_core_of_central {t : ℝ} {x : B} (hx : x = f (point g (1 / 4) t))
    (hv : ∃ v : ℕ, v ≤ 2 * g ∧ |t - (v : ℝ)| ≤ 1 / 4) (ht : t ∈ Icc (0 : ℝ) (2 * g))
    (hl : ∀ l : Fin m, holeRadius m ≤ |t - holeCentre m l|) : x ∈ Crosscap.core f g m := by
  obtain ⟨v, hv, hv'⟩ := hv
  exact ⟨(1 / 4, t), ⟨⟨⟨le_rfl, by norm_num⟩, ht⟩, ⟨⟨v, by omega⟩, hv'⟩, fun l => Or.inl (hl l)⟩,
    hx.symm⟩

omit [TopologicalSpace B] in
/-- Next to a column, off it, the central circle is in the core. -/
theorem mem_core_of_cut {i : ℕ} (him : i < m) (t : ℝ)
    (ht : t ∈ Icc ((i : ℝ) * spacing m + spacing m / 2)
      (((i : ℝ) + 1) * spacing m + spacing m / 2))
    {x : B} (hx : x = f (point g (1 / 4) t))
    (htk : holeRadius m ≤ |t - holeCentre m (⟨i, him⟩ : Fin m).rev|) :
    x ∈ Crosscap.core f g m := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  obtain ⟨hh, -, hh4⟩ := spacing_bounds m
  have hρh : holeRadius m = spacing m / 3 := rfl
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hcentre : ∀ l : Fin m, holeCentre m l = ((m - (l : ℕ) : ℕ) : ℝ) * spacing m := fun l => by
    rw [holeCentre, Nat.cast_sub l.isLt.le]
  obtain ⟨hb1, hb2⟩ := holeCentre_bounds (⟨i, him⟩ : Fin m).rev
  set k := (⟨i, him⟩ : Fin m).rev with hk
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have him' : (i : ℝ) + 1 ≤ m := by exact_mod_cast him
  refine mem_core_of_central (f := f) (g := g) (m := m) hx
    ⟨0, by omega, abs_le.2 ⟨?_, ?_⟩⟩ ⟨by nlinarith [ht.1], ?_⟩ fun l => ?_
  · simp only [Nat.cast_zero, sub_zero]
    nlinarith [ht.1]
  · simp only [Nat.cast_zero, sub_zero]
    nlinarith [ht.2]
  · nlinarith [ht.2]
  · rcases eq_or_ne l k with rfl | hne
    · exact htk
    rw [hcentre, le_abs]
    have hne' : m - (l : ℕ) ≠ i + 1 := fun e => hne (Fin.ext (by
      simp [hk, Fin.val_rev]; omega))
    rcases (by omega : m - (l : ℕ) ≤ i ∨ i + 2 ≤ m - (l : ℕ)) with h | h
    · have : ((m - (l : ℕ) : ℕ) : ℝ) ≤ i := by exact_mod_cast h
      exact Or.inl (by nlinarith [ht.1])
    · have : (i : ℝ) + 2 ≤ ((m - (l : ℕ) : ℕ) : ℝ) := by exact_mod_cast h
      exact Or.inr (by nlinarith [ht.2])

omit hg in
/-- Across a column the central circle reads its generator. -/
theorem val_column (F : C(ℝ, O)) (hF : ∀ t, (F t : B) = f (point g (1 / 4) t)) (k : Fin m) :
    Z.val F (holeCentre m k - holeRadius m) (holeCentre m k + holeRadius m) =
      op (FreeGroup.of (Sum.inr k)) := by
  obtain ⟨hρ, -⟩ := holeRadius_bounds m
  rw [Z.band F _ _ (by linarith) (Sum.inr k) 0
    ⟨fun t => ((t - holeCentre m k) / holeRadius m + 1) / 2, by fun_prop⟩ fun t ht => ?_]
  · simp only [ContinuousMap.coe_mk]
    rw [show ((holeCentre m k - holeRadius m - holeCentre m k) / holeRadius m + 1) / 2 =
      (0 : ℝ) by field_simp; ring,
      show ((holeCentre m k + holeRadius m - holeCentre m k) / holeRadius m + 1) / 2 =
      (1 : ℝ) by field_simp; ring]
    exact Z.across _ _
  · refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
    · simp only [ContinuousMap.coe_mk]
      have : -1 ≤ (t - holeCentre m k) / holeRadius m := by
        rw [le_div_iff₀ hρ]; linarith [ht.1]
      linarith
    · simp only [ContinuousMap.coe_mk]
      have : (t - holeCentre m k) / holeRadius m ≤ 1 := by
        rw [div_le_one hρ]; linarith [ht.2]
      linarith
    · rw [hF]
      show f (point g (1 / 4) t) = f (point g _ _)
      congr 2
      · simp [bandCoord, columnRadius]
      · simp only [bandCoord, columnParam, ContinuousMap.coe_mk]
        field_simp
        ring

/-- The central circle reads the columns one after another up to the parameter `1/4`. -/
theorem val_columns (F : C(ℝ, O)) (hF : ∀ t, (F t : B) = f (point g (1 / 4) t)) :
    Z.val F 0 (1 / 4) = ((List.range m).map fun i =>
      if h : i < m then op (FreeGroup.of (Sum.inr (⟨i, h⟩ : Fin m).rev)) else 1).prod := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  obtain ⟨hh, -, hh4⟩ := spacing_bounds m
  have hρh : holeRadius m = spacing m / 3 := rfl
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hFcore := fun t => mem_core_of_central (f := f) (g := g) (m := m) (hF t)
  let cut : ℕ → ℝ := fun i => (i : ℝ) * spacing m + spacing m / 2
  let hp : ℕ → (FreeGroup (Fin g ⊕ Fin m))ᵐᵒᵖ := fun i =>
    if h : i < m then op (FreeGroup.of (Sum.inr (⟨i, h⟩ : Fin m).rev)) else 1
  have hcentre : ∀ l : Fin m, holeCentre m l = ((m - (l : ℕ) : ℕ) : ℝ) * spacing m := fun l => by
    rw [holeCentre, Nat.cast_sub l.isLt.le]
  have hcol : ∀ i ≤ m, Z.val F 0 (cut i) = ((List.range i).map hp).prod := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [List.range_zero, List.map_nil, List.prod_nil]
      refine Z.core F _ _ (by simp only [cut, Nat.cast_zero]; linarith) fun t ht => ?_
      simp only [cut, Nat.cast_zero, zero_mul, zero_add] at ht
      refine hFcore t ⟨0, by omega, abs_le.2 ⟨?_, ?_⟩⟩ ⟨ht.1, ?_⟩ fun l => ?_
      · simp only [Nat.cast_zero, sub_zero]
        linarith [ht.1]
      · simp only [Nat.cast_zero, sub_zero]
        linarith [ht.2, spacing_bounds m]
      · linarith [ht.2, spacing_bounds m]
      · have h1 : (1 : ℝ) ≤ ((m - (l : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast (by have := l.isLt; omega : 1 ≤ m - (l : ℕ))
        rw [hcentre, le_abs]
        exact Or.inr (by nlinarith [ht.2])
    | succ i ih =>
      intro hi
      have him : i < m := hi
      rw [List.range_succ, List.map_append, List.prod_append, ← ih him.le, List.map_singleton,
        List.prod_singleton, ← Z.mul F 0 (cut i) (cut (i + 1))]
      congr 1
      set k : Fin m := (⟨i, him⟩ : Fin m).rev with hk
      have huk : holeCentre m k = ((i : ℝ) + 1) * spacing m := by
        rw [hcentre, hk]
        congr 1
        rw [show m - (((⟨i, him⟩ : Fin m).rev : Fin m) : ℕ) = i + 1 by
          simp [Fin.val_rev]; omega]
        push_cast
        rfl
      obtain ⟨hb1, hb2⟩ := holeCentre_bounds k
      have hoff : ∀ t ∈ Icc (cut i) (cut (i + 1)),
          holeRadius m ≤ |t - holeCentre m k| → (F t : B) ∈ Crosscap.core f g m := fun t ht =>
        mem_core_of_cut hg him t (by simpa [cut] using ht) (hF t)
      have hu1 : cut i ≤ holeCentre m k - holeRadius m := by
        simp only [cut]; linarith [huk]
      have hu2 : holeCentre m k + holeRadius m ≤ cut (i + 1) := by
        simp only [cut, Nat.cast_add, Nat.cast_one]; linarith [huk]
      have h1 : Z.val F (cut i) (holeCentre m k - holeRadius m) = 1 :=
        Z.core F _ _ hu1 fun t ht => hoff t ⟨ht.1, by linarith [ht.2]⟩
          (le_abs.2 (Or.inr (by linarith [ht.2])))
      have h3 : Z.val F (holeCentre m k + holeRadius m) (cut (i + 1)) = 1 :=
        Z.core F _ _ hu2 fun t ht => hoff t ⟨by linarith [ht.1], ht.2⟩
          (le_abs.2 (Or.inl (by linarith [ht.1])))
      have h2 := Z.val_column F hF k
      rw [← Z.mul F (cut i) (holeCentre m k - holeRadius m),
        ← Z.mul F (holeCentre m k - holeRadius m) (holeCentre m k + holeRadius m), h1, h2, h3,
        one_mul, mul_one]
      simp only [hp, dif_pos him, ← hk]
  have hgap : Z.val F (cut m) (1 / 4) = 1 := by
    refine Z.core F _ _ (by simp only [cut]; nlinarith) fun t ht => ?_
    simp only [cut] at ht
    refine hFcore t ⟨0, by omega, ?_⟩ ⟨by nlinarith [ht.1], by linarith [ht.2]⟩ fun l => ?_
    · rw [abs_le, Nat.cast_zero, sub_zero]
      constructor <;> nlinarith [ht.1, ht.2]
    · have : ((m - (l : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m l
      rw [hcentre, le_abs]
      exact Or.inl (by nlinarith [ht.1])
  rw [← Z.mul F 0 (cut m), hgap, mul_one, hcol m le_rfl]

/-- Past the columns the central circle reads each letter twice. -/
theorem val_letters (F : C(ℝ, O)) (hF : ∀ t, (F t : B) = f (point g (1 / 4) t)) :
    Z.val F (1 / 4) (2 * g) = ((List.range g).map fun i =>
      if h : i < g then op (FreeGroup.of (Sum.inl (⟨i, h⟩ : Fin g).rev) ^ 2) else 1).prod := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  obtain ⟨hh, -, hh4⟩ := spacing_bounds m
  have hρh : holeRadius m = spacing m / 3 := rfl
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hFcore := fun t => mem_core_of_central (f := f) (g := g) (m := m) (hF t)
  let last : ℕ → ℝ := fun i => min (2 * (i : ℝ) + 1 / 4) (2 * g)
  let ha : ℕ → (FreeGroup (Fin g ⊕ Fin m))ᵐᵒᵖ := fun i =>
    if h : i < g then op (FreeGroup.of (Sum.inl (⟨i, h⟩ : Fin g).rev) ^ 2) else 1
  have hoffa : ∀ t : ℝ, 1 / 4 ≤ t → ∀ l : Fin m, holeRadius m ≤ |t - holeCentre m l| :=
    fun t ht l => le_abs.2 (Or.inl (by linarith [(holeCentre_bounds l).2]))
  have hletters : ∀ i ≤ g, Z.val F (1 / 4) (last i) = ((List.range i).map ha).prod := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : last 0 = 1 / 4 := by
        simp only [last, Nat.cast_zero, mul_zero, zero_add]
        exact min_eq_left (by linarith)
      rw [h0]
      simp only [List.range_zero, List.map_nil, List.prod_nil]
      refine Z.core F _ _ le_rfl fun t ht => hFcore t ⟨0, by omega, ?_⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (hoffa t ht.1)
      rw [abs_le, Nat.cast_zero, sub_zero]
      constructor <;> linarith [ht.1, ht.2]
    | succ i ih =>
      intro hi
      have hig : i < g := hi
      rw [List.range_succ, List.map_append, List.prod_append, ← ih hig.le, List.map_singleton,
        List.prod_singleton, ← Z.mul F (1 / 4) (last i) (last (i + 1))]
      congr 1
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hig' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hig
      have hlast : last i = 2 * (i : ℝ) + 1 / 4 := min_eq_left (by linarith)
      rw [hlast]
      have hmid : Z.val F (2 * (i : ℝ) + 3 / 4) (2 * (i : ℝ) + 5 / 4) = 1 := by
        refine Z.core F _ _ (by linarith) fun t ht => hFcore t ⟨2 * i + 1, by omega, ?_⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (hoffa t (by linarith [ht.1]))
        rw [abs_le]
        push_cast
        constructor <;> linarith [ht.1, ht.2]
      have hend : Z.val F (2 * (i : ℝ) + 7 / 4) (last (i + 1)) = 1 := by
        refine Z.core F _ _ (le_min (by push_cast; linarith) (by linarith)) fun t ht =>
          hFcore t ⟨2 * i + 2, by omega, ?_⟩
            ⟨by linarith [ht.1], ht.2.trans (min_le_right _ _)⟩ (hoffa t (by linarith [ht.1]))
        have h := ht.2.trans (min_le_left _ _)
        rw [abs_le]
        push_cast at h ⊢
        constructor <;> linarith [ht.1]
      have hside : ∀ (a : Fin 2) (s : I), bandRadius (s, 0) = 1 / 4 → sideOf s = a →
          Z.val F (2 * (i : ℝ) + (a : ℕ) + 1 / 4) (2 * (i : ℝ) + (a : ℕ) + 3 / 4) =
            op (FreeGroup.of (Sum.inl (⟨i, hig⟩ : Fin g).rev)) := by
        intro a s hs hsa
        rw [Z.band F _ _ (by linarith) (Sum.inl (⟨i, hig⟩ : Fin g).rev) s
          ⟨fun t => 2 * (t - (2 * (i : ℝ) + (a : ℕ)) - 1 / 4), by fun_prop⟩ fun t ht => ?_]
        · simp only [ContinuousMap.coe_mk]
          rw [show 2 * (2 * (i : ℝ) + (a : ℕ) + 1 / 4 - (2 * (i : ℝ) + (a : ℕ)) - 1 / 4) =
              (0 : ℝ) by ring,
            show 2 * (2 * (i : ℝ) + (a : ℕ) + 3 / 4 - (2 * (i : ℝ) + (a : ℕ)) - 1 / 4) =
              (1 : ℝ) by ring]
          exact Z.across _ _
        · simp only [ContinuousMap.coe_mk]
          refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => ?_⟩
          rw [hF]
          show f (point g (1 / 4) t) = f (point g _ _)
          congr 2
          · exact hs.symm
          · simp only [bandCoord, bandProportion, Fin.rev_rev, hsa]
            ring
      have hA := hside 0 0 (by norm_num [bandRadius]) (by simp [sideOf])
      have hB' := hside 1 1 (by norm_num [bandRadius]) (by norm_num [sideOf])
      simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one] at hA hB'
      rw [show 2 * (i : ℝ) + 1 + 1 / 4 = 2 * (i : ℝ) + 5 / 4 by ring,
        show 2 * (i : ℝ) + 1 + 3 / 4 = 2 * (i : ℝ) + 7 / 4 by ring] at hB'
      rw [← Z.mul F (2 * (i : ℝ) + 1 / 4) (2 * (i : ℝ) + 3 / 4),
        ← Z.mul F (2 * (i : ℝ) + 3 / 4) (2 * (i : ℝ) + 5 / 4),
        ← Z.mul F (2 * (i : ℝ) + 5 / 4) (2 * (i : ℝ) + 7 / 4), hA, hmid, hB', hend, one_mul,
        mul_one]
      simp only [ha, dif_pos hig, pow_two, op_mul]
  rw [← hletters g le_rfl, show last g = 2 * g from min_eq_right (by linarith)]

/-- **The central circle** reads the columns and then each letter twice. -/
theorem val_central (F : C(ℝ, O)) (hF : ∀ t, (F t : B) = f (point g (1 / 4) t)) :
    unop (Z.val F 0 (2 * g)) = ((List.finRange g).map fun i =>
        (FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin m)) ^ 2).prod *
      ((List.finRange m).map fun j =>
        (FreeGroup.of (Sum.inr j) : FreeGroup (Fin g ⊕ Fin m))).prod := by
  rw [← Z.mul F 0 (1 / 4), Z.val_columns hg F hF, Z.val_letters hg F hF, unop_mul,
    unop_prod_rev g (fun i => (FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin m)) ^ 2),
    unop_prod_rev m (fun j => (FreeGroup.of (Sum.inr j) : FreeGroup (Fin g ⊕ Fin m)))]

/-- **The circle of a hole** runs backwards through its column. -/
theorem val_hole (k : Fin m) (F : C(ℝ, O)) (hF : ∀ θ, (F θ : B) =
      f (point g (1 / 2 + holeRadius m * cos θ) (holeCentre m k + holeRadius m * sin θ))) :
    Z.val F 0 (2 * π) = (op (FreeGroup.of (Sum.inr k)))⁻¹ := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  obtain ⟨hu, hu'⟩ := holeCentre_bounds k
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hsin : ∀ θ : ℝ, |holeRadius m * sin θ| ≤ holeRadius m := fun θ => by
    rw [abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (abs_sin_le_one θ)
  have hchord : ∀ θ : ℝ,
      chordHalf (holeRadius m) (holeRadius m * sin θ) = holeRadius m * |cos θ| := fun θ => by
    have e : holeRadius m ^ 2 - (holeRadius m * sin θ) ^ 2 = (holeRadius m * cos θ) ^ 2 := by
      linear_combination (-(holeRadius m ^ 2)) * sin_sq_add_cos_sq θ
    rw [chordHalf, e, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hρ]
  have hupper : ∀ θ, 0 ≤ cos θ → (F θ : B) ∈ Crosscap.core f g m := by
    intro θ hθ
    have h1 := cos_le_one θ
    have h2 := abs_le.1 (hsin θ)
    refine ⟨(1 / 2 + holeRadius m * cos θ, holeCentre m k + holeRadius m * sin θ),
      ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨0, ?_⟩, fun l => ?_⟩,
        (hF θ).symm⟩
    · simp only [Fin.val_zero, Nat.cast_zero, sub_zero, abs_le]
      constructor <;> linarith
    · rcases eq_or_ne k l with rfl | hne
      · refine Or.inr (le_of_eq ?_)
        simp only [add_sub_cancel_left, hchord, abs_of_nonneg hθ]
      · refine Or.inl (le_abs.2 ?_)
        have h3 := holeCentre_separated hne
        rcases abs_cases (holeCentre m k - holeCentre m l) with ⟨e, -⟩ | ⟨e, -⟩
        · exact Or.inl (by simp only; linarith)
        · exact Or.inr (by simp only; linarith)
  have hpi := pi_pos
  have h1 : Z.val F 0 (π / 2) = 1 := Z.core F _ _ (by linarith) fun θ hθ =>
    hupper θ (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
  have h3 : Z.val F (3 * π / 2) (2 * π) = 1 := Z.core F _ _ (by linarith) fun θ hθ => by
    refine hupper θ ?_
    rw [← cos_sub_two_pi θ]
    exact cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h2 : Z.val F (π / 2) (3 * π / 2) = (op (FreeGroup.of (Sum.inr k)))⁻¹ := by
    rw [Z.band F _ _ (by linarith) (Sum.inr k) 1 ⟨fun θ => (1 + sin θ) / 2, by fun_prop⟩
      fun θ hθ => ?_]
    · simp only [ContinuousMap.coe_mk, sin_pi_div_two]
      rw [show sin (3 * π / 2) = -1 by
        rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]]
      norm_num
      rw [Z.val_symm, Z.across]
    · simp only [ContinuousMap.coe_mk]
      refine ⟨⟨by linarith [neg_one_le_sin θ], by linarith [sin_le_one θ]⟩, fun h => ?_⟩
      rw [hF]
      show f (point g _ _) = f (point g _ _)
      have hcos := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
      have hpar : columnParam m k (1, ⟨(1 + sin θ) / 2, h⟩) =
          holeCentre m k + holeRadius m * sin θ := by
        simp only [columnParam]
        ring
      congr 2
      · simp only [bandCoord, columnRadius, hpar, add_sub_cancel_left, hchord,
          abs_of_nonpos hcos, Icc.coe_one]
        ring
      · exact hpar.symm
  rw [← Z.mul F 0 (π / 2), ← Z.mul F (π / 2) (3 * π / 2), h1, h2, h3, one_mul, mul_one]

/-- Half a crossing of the rim reads as half a line across its band. -/
theorem val_rim_half (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w)
    (j : Fin g) (a : Fin 2) (R : C(ℝ, O)) {x y : ℝ}
    (hx : 2 * ((j.rev : ℕ) : ℝ) + (a : ℕ) + 1 / 4 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 2 * ((j.rev : ℕ) : ℝ) + (a : ℕ) + 3 / 4)
    (hR : ∀ t ∈ Icc x y, (R t : B) = f (point g 1 t)) :
    Z.val R x y = Z.val (Z.line (Sum.inl j) ⟨1 / 2, by norm_num, by norm_num⟩)
      (2 * (x - (2 * ((j.rev : ℕ) : ℝ) + (a : ℕ)) - 1 / 4))
      (2 * (y - (2 * ((j.rev : ℕ) : ℝ) + (a : ℕ)) - 1 / 4)) := by
  set i : Fin g := j.rev with hi
  let s₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hs₀ : sideOf s₀ = 0 := by simp [sideOf, s₀]
  refine Z.band R x y hxy _ _
    ⟨fun t => 2 * (t - (2 * ((i : ℕ) : ℝ) + (a : ℕ)) - 1 / 4), by fun_prop⟩ fun t ht => ?_
  refine ⟨⟨by simp only [ContinuousMap.coe_mk]; linarith [ht.1],
    by simp only [ContinuousMap.coe_mk]; linarith [ht.2]⟩, fun h => ?_⟩
  have hs : t - (2 * ((i : ℕ) : ℝ) + (a : ℕ)) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hR t ht]
  simp only [bandFun, bandCoord, ← hi, hs₀, bandRadius, bandProportion, s₀,
    ContinuousMap.coe_mk]
  rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, abs_zero, mul_zero, sub_zero,
    show (1 : ℝ) / 4 + 2 * (t - (2 * ((i : ℕ) : ℝ) + (a : ℕ)) - 1 / 4) / 2 =
      t - (2 * ((i : ℕ) : ℝ) + (a : ℕ)) by ring]
  conv_lhs => rw [show t = 2 * ((i : ℕ) : ℝ) + (a : ℕ) +
    (t - (2 * ((i : ℕ) : ℝ) + (a : ℕ))) by ring]
  exact (apply_point_side_eq_iff hg hfib ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩ hs hs).2
    ⟨rfl, rfl, rfl, Or.inr rfl⟩

/-- **The middle of the strip** across a letter reads that letter. -/
theorem isConj_val_middle (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w)
    (hf : Continuous f) (hO : (⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ ⊆ O) (j : Fin g)
    (F : C(ℝ, O)) (hF : ∀ t ∈ Icc (0 : ℝ) 1, (F t : B) = stripFun f g j.rev (t, 0)) :
    IsConj (unop (Z.val F 0 1)) (FreeGroup.of (Sum.inl j)) := by
  set i : Fin g := j.rev with hi
  have hi1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  let φ : C(ℝ, ℝ) := ⟨fun t => 2 * ((i : ℕ) : ℝ) + 1 - cos (π * t) / 2, by fun_prop⟩
  let clamp : C(ℝ, ℝ) := ⟨fun s => projIcc (2 * ((i : ℕ) : ℝ) + 1 / 2)
    (2 * ((i : ℕ) : ℝ) + 3 / 2) (by linarith) s,
    continuous_subtype_val.comp (continuous_projIcc (h := by linarith))⟩
  have hclamp : ∀ s, clamp s ∈ Icc (1 / 4 : ℝ) (2 * g) := fun s => by
    obtain ⟨h1, h2⟩ := (projIcc (2 * ((i : ℕ) : ℝ) + 1 / 2)
      (2 * ((i : ℕ) : ℝ) + 3 / 2) (by linarith) s).2
    constructor <;> simp only [clamp, ContinuousMap.coe_mk] <;> linarith
  have hclamp' : ∀ {s : ℝ}, s ∈ Icc (2 * ((i : ℕ) : ℝ) + 1 / 2) (2 * ((i : ℕ) : ℝ) + 3 / 2) →
      clamp s = s := fun hs => by simp only [clamp, ContinuousMap.coe_mk, projIcc_of_mem _ hs]
  have hφ : ∀ t, φ t ∈ Icc (2 * ((i : ℕ) : ℝ) + 1 / 2) (2 * ((i : ℕ) : ℝ) + 3 / 2) := fun t => by
    constructor <;> simp only [φ, ContinuousMap.coe_mk] <;>
      linarith [cos_le_one (π * t), neg_one_le_cos (π * t)]
  have hmem : ∀ r ∈ Icc (1 / 4 : ℝ) 1, ∀ s, f (point g r (clamp s)) ∈ O := fun r hr s =>
    hO (apply_point_mem_compl_balls hg hfib hr (hclamp s))
  have hr : ∀ (u : I) (t : ℝ), 1 - (1 - (u : ℝ)) * |sin (π * t)| / 2 ∈ Icc (1 / 4 : ℝ) 1 :=
    fun u t => by
      have := abs_sin_le_one (π * t)
      have := abs_nonneg (sin (π * t))
      have := u.2.1
      have := u.2.2
      constructor <;> nlinarith
  have hc := continuous_apply_point (g := g) hf
  -- the rim, and the pushes of the middle circle to it
  let R : C(ℝ, ↥O) := ⟨fun s => ⟨_, hmem 1 ⟨by norm_num, le_rfl⟩ s⟩,
    (hc.comp (continuous_const.prodMk clamp.continuous)).subtype_mk _⟩
  let Q : C(I × ℝ, ↥O) := ⟨fun z => ⟨_, hmem _ (hr z.1 z.2) (φ z.2)⟩,
    (hc.comp ((by fun_prop : Continuous fun z : I × ℝ =>
        1 - (1 - (z.1 : ℝ)) * |sin (π * z.2)| / 2).prodMk
      (clamp.continuous.comp (φ.continuous.comp continuous_snd)))).subtype_mk _⟩
  let G : C(ℝ, ↥O) := Q.comp ⟨fun t => ((0 : I), t), by fun_prop⟩
  have h1 : Z.val F 0 1 = Z.val G 0 1 :=
    Z.comp F G (ContinuousMap.id ℝ) fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      refine Subtype.ext ?_
      show (F t : B) = f (point g _ (clamp (φ t)))
      rw [hF t ht, stripFun_middle _ ht, hclamp' (hφ t)]
      have hsin : 0 ≤ sin (π * t) := sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg pi_pos.le ht.1) (mul_le_of_le_one_right pi_pos.le ht.2)
      simp only [φ, ContinuousMap.coe_mk, Icc.coe_zero, sub_zero, one_mul, ContinuousMap.id_apply,
        abs_of_nonneg hsin]
  have h2 : Z.val G 0 1 = Z.val R (φ 0) (φ 1) := by
    refine (Z.homotopy G (R.comp φ) Q 0 1 (fun t => rfl) (fun t => ?_) (fun u => ?_)
      fun u => ?_).trans (Z.comp _ R φ fun t _ => rfl)
    all_goals
      refine Subtype.ext ?_
      simp [Q, G, R]
  -- the rim crosses one band twice by halves
  let s₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hside : ∀ (a : Fin 2) (x y : ℝ),
      2 * ((i : ℕ) : ℝ) + (a : ℕ) + 1 / 4 ≤ x → x ≤ y →
      y ≤ 2 * ((i : ℕ) : ℝ) + (a : ℕ) + 3 / 4 → 2 * ((i : ℕ) : ℝ) + 1 / 2 ≤ x →
      y ≤ 2 * ((i : ℕ) : ℝ) + 3 / 2 →
      Z.val R x y = Z.val (Z.line (Sum.inl j) s₀)
        (2 * (x - (2 * ((i : ℕ) : ℝ) + (a : ℕ)) - 1 / 4))
        (2 * (y - (2 * ((i : ℕ) : ℝ) + (a : ℕ)) - 1 / 4)) := by
    intro a x y hx hxy hy hx' hy'
    exact Z.val_rim_half hg hfib j a R hx hxy hy fun t ht => congrArg (fun u => f (point g 1 u))
      (hclamp' ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hmid : Z.val R (2 * ((i : ℕ) : ℝ) + 3 / 4) (2 * ((i : ℕ) : ℝ) + 5 / 4) = 1 := by
    refine Z.core R _ _ (by linarith) fun t ht => ⟨(1, t), ⟨⟨⟨by norm_num, le_rfl⟩,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ⟨⟨2 * (i : ℕ) + 1, by omega⟩, ?_⟩, fun l => ?_⟩,
      ?_⟩
    · rw [abs_le]
      push_cast
      constructor <;> linarith [ht.1, ht.2]
    · exact Or.inl (le_abs.2 (Or.inl (by
        linarith [ht.1, (holeCentre_bounds l).2, (holeRadius_bounds m).1])))
    · show f (point g 1 t) = f (point g 1 (clamp t))
      rw [hclamp' ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hA : Z.val R (2 * ((i : ℕ) : ℝ) + 1 / 2) (2 * ((i : ℕ) : ℝ) + 3 / 4) =
      Z.val (Z.line (Sum.inl j) s₀) (1 / 2) 1 := by
    rw [hside 0 _ _ (by simp; linarith) (by linarith) (by simp) le_rfl (by linarith)]
    congr 1 <;> simp <;> ring
  have hA' : Z.val R (2 * ((i : ℕ) : ℝ) + 5 / 4) (2 * ((i : ℕ) : ℝ) + 3 / 2) =
      Z.val (Z.line (Sum.inl j) s₀) 0 (1 / 2) := by
    rw [hside 1 _ _ (by simp; linarith) (by linarith) (by simp; linarith) (by linarith) le_rfl]
    congr 1 <;> simp <;> ring
  have hfull := congrArg unop ((Z.mul (Z.line (Sum.inl j) s₀) 0 (1 / 2) 1).trans (Z.across _ _))
  rw [unop_mul, MulOpposite.unop_op] at hfull
  rw [h1, h2, show φ 0 = 2 * ((i : ℕ) : ℝ) + 1 / 2 by simp [φ]; ring,
    show φ 1 = 2 * ((i : ℕ) : ℝ) + 3 / 2 by simp [φ]; ring,
    ← Z.mul R _ (2 * ((i : ℕ) : ℝ) + 3 / 4),
    ← Z.mul R (2 * ((i : ℕ) : ℝ) + 3 / 4) (2 * ((i : ℕ) : ℝ) + 5 / 4), hA, hmid, hA', one_mul,
    unop_mul, ← hfull]
  exact isConj_iff.2 ⟨unop (Z.val (Z.line (Sum.inl j) s₀) (1 / 2) 1), by group⟩

end BandValue

end NormalSurfaces.SeifertClass.Crosscap
