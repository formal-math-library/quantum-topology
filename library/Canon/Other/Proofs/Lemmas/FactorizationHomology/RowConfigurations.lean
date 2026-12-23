import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Configurations of discs in a row

Smaller discs in a row inside one disc have real centres and real positive factors. They are
composed, split and renumbered to such configurations, and two of them with the same order are
joined by moving the centres and factors straight.

## Main definitions

* `Canon.DiscConfiguration.comp`: configurations inside configurations.
* `Canon.DiscConfiguration.IsRow`: real centres and positive factors.
* `Canon.DiscConfiguration.rowOf`: equal discs in a row in the order of a permutation.
* `Canon.DiscMotion.lineMap`: the straight motion between two rows of one order.

## Main results

* `Canon.DiscConfiguration.comp_precomp`, `Canon.DiscConfiguration.IsRow.comp`
-/

open Set
open scoped unitInterval

noncomputable section

namespace Canon

/-- A permutation which fixes the first number renumbers the others. -/
theorem exists_fixFirst_eq {r : ℕ} {π : Equiv.Perm (Fin (r + 1))} (h : π 0 = 0) :
    ∃ τ, fixFirst τ = π := by
  have hne (i : Fin r) : π i.succ ≠ 0 := fun e => Fin.succ_ne_zero i (π.injective (e.trans h.symm))
  refine ⟨Equiv.ofBijective (fun i => (π i.succ).pred (hne i)) (Finite.injective_iff_bijective.1
    fun i j e => Fin.succ_injective _ (π.injective (Fin.pred_inj.1 e))), Equiv.ext fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [h]

namespace DiscConfiguration

variable {q s r : ℕ}

/-- Configurations inside configurations. -/
def comp (c : DiscConfiguration s r) (d : DiscConfiguration q s) : DiscConfiguration q r where
  target i := c.target (d.target i)
  centre i := c.centre (d.target i) + c.scale (d.target i) * d.centre i
  scale i := c.scale (d.target i) * d.scale i
  scale_ne_zero i := mul_ne_zero (c.scale_ne_zero _) (d.scale_ne_zero i)
  inside i := by
    refine le_trans ?_ (c.inside (d.target i))
    have := norm_add_le (c.centre (d.target i)) (c.scale (d.target i) * d.centre i)
    rw [norm_mul] at this ⊢
    nlinarith [d.inside i, norm_nonneg (c.scale (d.target i))]
  separated i j hij ht := by
    rw [norm_mul, norm_mul]
    by_cases h : d.target i = d.target j
    · rw [h, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (d.separated i j hij h) (norm_nonneg _)
    · have h₁ := c.separated _ _ h ht
      have h₂ := norm_le_norm_add_norm_sub' (c.centre (d.target i) - c.centre (d.target j))
        (c.centre (d.target i) + c.scale (d.target i) * d.centre i -
          (c.centre (d.target j) + c.scale (d.target j) * d.centre j))
      rw [show c.centre (d.target i) - c.centre (d.target j) -
          (c.centre (d.target i) + c.scale (d.target i) * d.centre i -
            (c.centre (d.target j) + c.scale (d.target j) * d.centre j)) =
        c.scale (d.target j) * d.centre j - c.scale (d.target i) * d.centre i by ring] at h₂
      have h₃ := norm_sub_le (c.scale (d.target j) * d.centre j)
        (c.scale (d.target i) * d.centre i)
      rw [norm_mul, norm_mul] at h₃
      nlinarith [d.inside i, d.inside j, norm_nonneg (c.scale (d.target i)),
        norm_nonneg (c.scale (d.target j))]

theorem comp_precomp {M : Type*} [TopologicalSpace M] {o : SurfaceOrientation M}
    (c : DiscConfiguration s r) (d : DiscConfiguration q s) (e : DiscEmbeddings o r) :
    (c.comp d).precomp e = d.precomp (c.precomp e) :=
  DiscEmbeddings.ext fun i z => congrArg e.1 (Prod.ext rfl (Subtype.ext (by
    simp [toFun, comp]
    ring)))

/-- Real centres and real positive factors. -/
structure IsRow (c : DiscConfiguration s r) : Prop where
  /-- The centres are real. -/
  im_centre : ∀ i, (c.centre i).im = 0
  /-- The factors are real. -/
  im_scale : ∀ i, (c.scale i).im = 0
  /-- The factors are positive. -/
  re_scale_pos : ∀ i, 0 < (c.scale i).re

/-- The centres of discs in one disc increase along an order. -/
def IsSortedBy (c : DiscConfiguration s 1) (ν : Equiv.Perm (Fin s)) : Prop :=
  StrictMono fun k => (c.centre (ν k)).re

namespace IsRow

variable {c : DiscConfiguration s r} (h : c.IsRow)

include h

theorem scale_eq (i : Fin s) : c.scale i = ((c.scale i).re : ℂ) :=
  Complex.ext rfl (by simp [h.im_scale i])

theorem norm_scale (i : Fin s) : ‖c.scale i‖ = (c.scale i).re := by
  conv_lhs => rw [h.scale_eq i, Complex.norm_real, Real.norm_of_nonneg (h.re_scale_pos i).le]

theorem norm_centre (i : Fin s) : ‖c.centre i‖ = |(c.centre i).re| :=
  (Complex.abs_re_eq_norm.2 (h.im_centre i)).symm

theorem comp {d : DiscConfiguration q s} (hd : d.IsRow) : (c.comp d).IsRow where
  im_centre i := by simp [DiscConfiguration.comp, h.im_centre, h.im_scale, hd.im_centre]
  im_scale i := by simp [DiscConfiguration.comp, h.im_scale, hd.im_scale]
  re_scale_pos i := by
    simp [DiscConfiguration.comp, h.im_scale, hd.im_scale]
    exact mul_pos (h.re_scale_pos _) (hd.re_scale_pos i)

end IsRow

theorem isRow_pair (r : ℕ) : (pair r).IsRow where
  im_centre := Fin.cases (by simp [pair]) (Fin.cases (by simp [pair]) (by simp [pair]))
  im_scale := Fin.cases (by simp [pair]) (Fin.cases (by simp [pair]) (by simp [pair]))
  re_scale_pos := Fin.cases (by simp [pair]) (Fin.cases (by simp [pair]) (by simp [pair]))

theorem isRow_drop (r : ℕ) : (drop r).IsRow where
  im_centre := by simp [drop]
  im_scale := by simp [drop]
  re_scale_pos := by simp [drop]

theorem isRow_relabel (τ : Equiv.Perm (Fin r)) : (relabel τ).IsRow where
  im_centre := by simp [relabel]
  im_scale := by simp [relabel]
  re_scale_pos := by simp [relabel]

theorem IsSortedBy.relabel {c : DiscConfiguration s 1} {ν : Equiv.Perm (Fin s)}
    (h : c.IsSortedBy ν) (τ : Equiv.Perm (Fin s)) :
    (c.comp (DiscConfiguration.relabel τ)).IsSortedBy (τ⁻¹ * ν) := fun k l hkl => by
  simpa [IsSortedBy, DiscConfiguration.comp, DiscConfiguration.relabel] using h hkl

namespace IsRow

variable {c : DiscConfiguration s 1} (h : c.IsRow)

include h

/-- The discs of a row do not overlap. -/
theorem separated_re (i j : Fin s) (hij : i ≠ j) :
    (c.scale i).re + (c.scale j).re ≤ |(c.centre i).re - (c.centre j).re| := by
  have h₁ := c.separated i j hij (Subsingleton.elim _ _)
  rwa [h.norm_scale, h.norm_scale, ← Complex.abs_re_eq_norm.2 (by simp [h.im_centre]),
    Complex.sub_re] at h₁

/-- The centres of a row are distinct. -/
theorem re_centre_injective : Function.Injective fun i => (c.centre i).re := fun i j e => by
  by_contra hij
  have h₁ := h.separated_re i j hij
  rw [sub_eq_zero.2 e, abs_zero] at h₁
  linarith [h.re_scale_pos i, h.re_scale_pos j]

/-- The discs of a row stand in some order. -/
theorem exists_isSortedBy : ∃ ν, c.IsSortedBy ν :=
  ⟨Tuple.sort fun i => (c.centre i).re, (Tuple.monotone_sort _).strictMono_of_injective
    (h.re_centre_injective.comp (Equiv.injective _))⟩

end IsRow

/-- The number of discs left of a disc of a row is its place. -/
theorem IsSortedBy.symm_eq_card {c : DiscConfiguration s 1} {ν : Equiv.Perm (Fin s)}
    (h : c.IsSortedBy ν) (i : Fin s) :
    (ν.symm i : ℕ) = (Finset.univ.filter fun j => (c.centre j).re < (c.centre i).re).card := by
  obtain ⟨a, rfl⟩ := ν.surjective i
  rw [show (Finset.univ.filter fun j => (c.centre j).re < (c.centre (ν a)).re) =
    (Finset.Iio a).map ν.toEmbedding from Finset.ext fun j => by
      obtain ⟨b, rfl⟩ := ν.surjective j
      simpa using h.lt_iff_lt]
  simp

/-- The halves of the first disc of a row take its place and the next. -/
theorem IsSortedBy.symm_comp_pair {c : DiscConfiguration (q + 1) 1} {ν : Equiv.Perm (Fin (q + 1))}
    {ν' : Equiv.Perm (Fin (q + 2))} (hc : c.IsRow) (h : c.IsSortedBy ν)
    (h' : (c.comp (pair q)).IsSortedBy ν') :
    (ν'.symm 0 : ℕ) = ν.symm 0 ∧ (ν'.symm 1 : ℕ) = ν.symm 0 + 1 := by
  have h₀ := hc.re_scale_pos 0
  have e (x : Fin (q + 2)) (d : ℝ) (hd : |d| ≤ 1 / 2)
      (hx : ((c.comp (pair q)).centre x).re = (c.centre 0).re + (c.scale 0).re * d) (l : Fin q) :
      ((c.comp (pair q)).centre l.succ.succ).re < ((c.comp (pair q)).centre x).re ↔
        (c.centre l.succ).re < (c.centre 0).re := by
    have h₁ := hc.separated_re l.succ 0 (Fin.succ_ne_zero l)
    have := hc.re_scale_pos l.succ
    obtain ⟨d₀, d₁⟩ := abs_le.1 hd
    rw [hx, show ((c.comp (pair q)).centre l.succ.succ).re = (c.centre l.succ).re by
      simp [DiscConfiguration.comp, pair]]
    constructor <;> intro <;> rcases le_abs.1 h₁ with h₂ | h₂ <;> nlinarith
  have e₀ := e 0 (-(1 / 2)) (by norm_num) (by
    simp [DiscConfiguration.comp, pair, hc.im_scale]; ring)
  have e₁ := e 1 (1 / 2) (by norm_num) (by simp [DiscConfiguration.comp, pair, hc.im_scale])
  have h₂ : ((c.comp (pair q)).centre 0).re < ((c.comp (pair q)).centre 1).re := by
    simp [DiscConfiguration.comp, pair, hc.im_scale]
    linarith
  simp only [h'.symm_eq_card, h.symm_eq_card, Finset.card_filter, Fin.sum_univ_succ (n := q + 1),
    Fin.sum_univ_succ (n := q), Fin.succ_zero_eq_one, lt_irrefl, if_false, e₀, e₁, h₂,
    not_lt_of_gt h₂, if_true]
  omega

/-- A continuous family of rows keeps its order. -/
theorem IsSortedBy.of_continuous {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {c : Z → DiscConfiguration s 1} (hc : Continuous fun t => (c t).centre)
    (hrow : ∀ t, (c t).IsRow) {ν : Equiv.Perm (Fin s)} {t₀ : Z} (h : (c t₀).IsSortedBy ν) (t : Z) :
    (c t).IsSortedBy ν := fun a b hab => by
  by_contra hle
  have hcont : Continuous fun u => ((c u).centre (ν b)).re - ((c u).centre (ν a)).re := by fun_prop
  obtain ⟨u, hu⟩ := intermediate_value_univ t t₀ hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨sub_nonpos.2 (not_lt.1 hle), (sub_pos.2 (h hab)).le⟩)
  exact hab.ne' (ν.injective ((hrow u).re_centre_injective (sub_eq_zero.1 hu)))

/-- Equal discs in a row, in the order of a permutation. -/
def rowOf (ν : Equiv.Perm (Fin s)) : DiscConfiguration s 1 where
  target := 0
  centre i := (((2 * (ν.symm i : ℕ) + 1 : ℝ) / s - 1 : ℝ) : ℂ)
  scale _ := ((1 / s : ℝ) : ℂ)
  scale_ne_zero i := by
    simp only [ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero, Nat.cast_eq_zero]
    exact Nat.pos_iff_ne_zero.1 i.pos
  inside i := by
    have hs : (0 : ℝ) < s := Nat.cast_pos.2 i.pos
    have hk : ((ν.symm i : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast (ν.symm i).2
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.2 hs), ← le_sub_iff_add_le, abs_le]
    constructor <;> rw [← sub_nonneg]
    · field_simp
      linarith [(ν.symm i : ℕ).cast_nonneg (α := ℝ)]
    · field_simp
      linarith
  separated i j hij _ := by
    have hs : (0 : ℝ) < s := Nat.cast_pos.2 i.pos
    rw [Complex.norm_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hs),
      show (2 * ((ν.symm i : ℕ) : ℝ) + 1) / s - 1 - ((2 * ((ν.symm j : ℕ) : ℝ) + 1) / s - 1) =
        2 / s * (((ν.symm i : ℕ) : ℝ) - (ν.symm j : ℕ)) by ring,
      abs_mul, abs_of_pos (div_pos two_pos hs)]
    have h₁ : (1 : ℝ) ≤ |((ν.symm i : ℕ) : ℝ) - (ν.symm j : ℕ)| := by
      have hne : (ν.symm i : ℕ) ≠ ν.symm j := fun e => hij (ν.symm.injective (Fin.ext e))
      rcases lt_or_gt_of_ne hne with h | h
      · have : ((ν.symm i : ℕ) : ℝ) + 1 ≤ (ν.symm j : ℕ) := by exact_mod_cast h
        exact le_abs.2 (.inr (by linarith))
      · have : ((ν.symm j : ℕ) : ℝ) + 1 ≤ (ν.symm i : ℕ) := by exact_mod_cast h
        exact le_abs.2 (.inl (by linarith))
    calc (1 : ℝ) / s + 1 / s = 2 / s * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (div_pos two_pos hs).le

theorem isRow_rowOf (ν : Equiv.Perm (Fin s)) : (rowOf ν).IsRow where
  im_centre i := by simp [rowOf]
  im_scale i := by simp [rowOf]
  re_scale_pos i := by simpa [rowOf] using i.pos

theorem isSortedBy_rowOf (ν : Equiv.Perm (Fin s)) : (rowOf ν).IsSortedBy ν := fun k l hkl => by
  have hs : (0 : ℝ) < s := Nat.cast_pos.2 k.pos
  simp only [rowOf, Complex.ofReal_re, Equiv.symm_apply_apply, sub_lt_sub_iff_right]
  refine div_lt_div_of_pos_right ?_ hs
  have : ((k : ℕ) : ℝ) < (l : ℕ) := by exact_mod_cast hkl
  linarith

/-- Rows in which neighbours are the halves of the first disc, in every order. -/
theorem exists_row_comp_pair_isSortedBy {ν : Equiv.Perm (Fin (q + 2))} {m m' : Fin (q + 2)}
    (hm : (m' : ℕ) = m + 1) (h₀ : ν m = 0) (h₁ : ν m' = 1) :
    ∃ (c : DiscConfiguration (q + 1) 1) (μ : Equiv.Perm (Fin (q + 1))), c.IsRow ∧
      c.IsSortedBy μ ∧ (μ.symm 0 : ℕ) = m ∧ (c.comp (pair q)).IsSortedBy ν := by
  let k : Fin (q + 1) := ⟨m, by have := m'.2; omega⟩
  obtain ⟨μ₀, hμ₀⟩ :=
    ((isRow_rowOf (Equiv.swap 0 k)).comp (isRow_pair q)).exists_isSortedBy
  obtain ⟨e₀, e₁⟩ :=
    (isSortedBy_rowOf (Equiv.swap 0 k)).symm_comp_pair (isRow_rowOf _) hμ₀
  simp only [Equiv.symm_swap, Equiv.swap_apply_left, k] at e₀ e₁
  have f₀ : μ₀ m = 0 := (Equiv.eq_symm_apply μ₀).1 (Fin.ext e₀.symm)
  have f₁ : μ₀ m' = 1 := (Equiv.eq_symm_apply μ₀).1 (Fin.ext (hm.trans e₁.symm))
  have g₀ : (μ₀ * ν⁻¹) 0 = 0 := by
    rw [Equiv.Perm.mul_apply, show ν⁻¹ 0 = m from (Equiv.symm_apply_eq ν).2 h₀.symm, f₀]
  obtain ⟨π, hπ⟩ := exists_fixFirst_eq g₀
  obtain ⟨τ, rfl⟩ := exists_fixFirst_eq (π := π) (Fin.succ_injective _ <| by
    rw [← fixFirst_succ, hπ, Fin.succ_zero_eq_one, Equiv.Perm.mul_apply,
      show ν⁻¹ 1 = m' from (Equiv.symm_apply_eq ν).2 h₁.symm, f₁])
  refine ⟨(rowOf (Equiv.swap 0 k)).comp (relabel (fixFirst τ)), _,
    (isRow_rowOf _).comp (isRow_relabel _), (isSortedBy_rowOf _).relabel _, ?_, fun a b hab => ?_⟩
  · rw [← Equiv.Perm.inv_def, mul_inv_rev, inv_inv]
    simp [k]
  · have e (i : Fin (q + 2)) :
        (((rowOf (Equiv.swap 0 k)).comp (relabel (fixFirst τ))).comp (pair q)).centre i =
          ((rowOf (Equiv.swap 0 k)).comp (pair q)).centre (fixFirst (fixFirst τ) i) := by
      have f₂ : fixFirst (fixFirst τ) (1 : Fin (q + 2)) = 1 := by
        rw [show (1 : Fin (q + 2)) = Fin.succ 0 from rfl, fixFirst_succ, fixFirst_zero]
      refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i <;>
        simp [DiscConfiguration.comp, relabel, pair, f₂]
    simp only [e, hπ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact hμ₀ hab

end DiscConfiguration

namespace DiscMotion

open DiscConfiguration

variable {s : ℕ} {c c' : DiscConfiguration s 1} {ν : Equiv.Perm (Fin s)} (h : c.IsRow)
  (h' : c'.IsRow) (hν : c.IsSortedBy ν) (hν' : c'.IsSortedBy ν)

include h h' hν hν' in
theorem lineMap_separated (t : I) (i j : Fin s) (hij : i ≠ j) :
    ((1 - (t : ℝ)) * (c.scale i).re + t * (c'.scale i).re) +
      ((1 - (t : ℝ)) * (c.scale j).re + t * (c'.scale j).re) ≤
    |((1 - (t : ℝ)) * (c.centre i).re + t * (c'.centre i).re) -
      ((1 - (t : ℝ)) * (c.centre j).re + t * (c'.centre j).re)| := by
  obtain ⟨a, rfl⟩ := ν.surjective i
  obtain ⟨b, rfl⟩ := ν.surjective j
  have key {d : DiscConfiguration s 1} (hd : d.IsRow) (hs : d.IsSortedBy ν) {a b : Fin s}
      (hab : a < b) :
      (d.scale (ν a)).re + (d.scale (ν b)).re ≤ (d.centre (ν b)).re - (d.centre (ν a)).re := by
    have h₁ := d.separated (ν b) (ν a) (ν.injective.ne hab.ne') (Subsingleton.elim _ _)
    rw [hd.norm_scale, hd.norm_scale, ← Complex.abs_re_eq_norm.2 (by simp [hd.im_centre]),
      Complex.sub_re, abs_of_pos (sub_pos.2 (hs hab))] at h₁
    linarith
  obtain ⟨t₀, t₁⟩ := t.2
  rcases lt_or_gt_of_ne (ne_of_apply_ne ν hij) with hab | hab
  · refine le_trans ?_ (neg_le_abs _)
    nlinarith [key h hν hab, key h' hν' hab]
  · refine le_trans ?_ (le_abs_self _)
    nlinarith [key h hν hab, key h' hν' hab]

/-- The straight motion between two rows of one order. -/
def lineMap : DiscMotion s 1 where
  config t :=
    { target := 0
      centre i := (((1 - (t : ℝ)) * (c.centre i).re + t * (c'.centre i).re : ℝ) : ℂ)
      scale i := (((1 - (t : ℝ)) * (c.scale i).re + t * (c'.scale i).re : ℝ) : ℂ)
      scale_ne_zero i := by
        rw [ne_eq, Complex.ofReal_eq_zero]
        rcases t.2.1.eq_or_lt with e | e
        · rw [← e]
          linarith [h.re_scale_pos i]
        · nlinarith [h.re_scale_pos i, mul_pos e (h'.re_scale_pos i), t.2.2]
      inside i := by
        obtain ⟨t₀, t₁⟩ := t.2
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 t₁) (h.re_scale_pos i).le)
            (mul_nonneg t₀ (h'.re_scale_pos i).le))]
        have e₁ := c.inside i
        have e₂ := c'.inside i
        rw [h.norm_centre, h.norm_scale] at e₁
        rw [h'.norm_centre, h'.norm_scale] at e₂
        have := abs_add_le ((1 - (t : ℝ)) * (c.centre i).re) (t * (c'.centre i).re)
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 t₁), abs_of_nonneg t₀] at this
        nlinarith
      separated i j hij _ := by
        obtain ⟨t₀, t₁⟩ := t.2
        rw [← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 t₁) (h.re_scale_pos i).le)
            (mul_nonneg t₀ (h'.re_scale_pos i).le)),
          abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 t₁) (h.re_scale_pos j).le)
            (mul_nonneg t₀ (h'.re_scale_pos j).le))]
        exact lineMap_separated h h' hν hν' t i j hij }
  target := 0
  target_eq _ := rfl
  continuous_centre := by fun_prop
  continuous_scale := by fun_prop

theorem isRow_lineMap (t : I) : ((lineMap h h' hν hν').config t).IsRow where
  im_centre _ := Complex.ofReal_im _
  im_scale _ := Complex.ofReal_im _
  re_scale_pos i := by
    obtain ⟨t₀, t₁⟩ := t.2
    simp only [lineMap, Complex.ofReal_re]
    rcases t₀.eq_or_lt with e | e
    · rw [← e]
      linarith [h.re_scale_pos i]
    · nlinarith [h.re_scale_pos i, mul_pos e (h'.re_scale_pos i)]

theorem lineMap_zero {M : Type*} [TopologicalSpace M] {o : SurfaceOrientation M}
    (e : DiscEmbeddings o 1) : ((lineMap h h' hν hν').config 0).precomp e = c.precomp e :=
  DiscEmbeddings.ext fun i z => congrArg e.1 (Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by
    simp [DiscConfiguration.toFun, lineMap, Complex.ext_iff, h.im_centre, h.im_scale])))

theorem lineMap_one {M : Type*} [TopologicalSpace M] {o : SurfaceOrientation M}
    (e : DiscEmbeddings o 1) : ((lineMap h h' hν hν').config 1).precomp e = c'.precomp e :=
  DiscEmbeddings.ext fun i z => congrArg e.1 (Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by
    simp [DiscConfiguration.toFun, lineMap, Complex.ext_iff, h'.im_centre, h'.im_scale])))

end DiscMotion

namespace DiscMotion

theorem isRow_assoc (r : ℕ) (t : I) : ((assoc r).config t).IsRow where
  im_centre i := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => ?_)) i <;>
      simp only [assoc, Fin.cons_zero, Fin.cons_succ] <;> simp
  im_scale i := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => ?_)) i <;>
      simp only [assoc, Fin.cons_zero, Fin.cons_succ] <;> simp
  re_scale_pos i := by
    have := t.2.1
    have := t.2.2
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => ?_)) i <;>
      simp only [assoc, Fin.cons_zero, Fin.cons_succ] <;> simp <;> linarith

theorem isRow_grow (r : ℕ) {ε : ℂ} {hε : ‖ε‖ = 1} (him : ε.im = 0) (t : I) :
    ((grow r ε hε).config t).IsRow where
  im_centre i := by refine Fin.cases ?_ (fun j => ?_) i <;> simp [grow, him]
  im_scale i := by refine Fin.cases ?_ (fun j => ?_) i <;> simp [grow]
  re_scale_pos i := by
    have := t.2.1
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [grow] <;> linarith

end DiscMotion

end Canon

end
