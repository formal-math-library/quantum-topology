/-
Two trivial arcs of the bigon, one at each edge, and their values in the stated skein algebra.
-/
import Canon.Lemmas.Skein.BigonRibbons
import Canon.Lemmas.Skein.BigonCharts
import Canon.Skein.Bigon
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# Two trivial arcs of the bigon

The bigon is the strip `[0, 1] × ℝ`.  This file studies the stated tangle made of two caps, one
at each edge: the left cap leaves the left edge at `(0, -8)` at the height `1 / 2` and returns to
it at `(0, 8)` at the height `-1 / 2`; the right cap leaves the right edge at `(1, -8)` at the
height `-1 / 2` and returns to it at `(1, 8)` at the height `1 / 2`.  Each cap is the image of the
standard trivial arc `Skein.returnArc` under a chart of its edge (`Skein.Bigon.leftChart`,
`Skein.Bigon.rightChart`), with the heights lowered by `1 / 2`, so the trivial arc relations of
the stated skein algebra give the class of the two caps for every choice of states.

## Main definitions

* `Skein.Bigon.capX`, `Skein.Bigon.capY`, `Skein.Bigon.capH`: the coordinates and the heights of
  the two caps.
* `Skein.Bigon.capTangle σ`: the stated tangle of the two caps.
* `Skein.Bigon.rightCapTangle σ`: the stated tangle of the right cap alone.

## Main results

* `Skein.Bigon.isRibbonFamily_cap`: the two caps form a tangle.
* `Skein.Bigon.IsRibbonFamily.comp_injective`: a subfamily of a family of ribbons is a family of
  ribbons.
* `Skein.Bigon.isTrivialArcUnion_capTangle`: the two caps are the right cap together with a
  trivial arc at the left edge.
* `Skein.Bigon.isTrivialArcUnion_rightCapTangle`: the right cap is a trivial arc at the right
  edge.
* `Skein.Bigon.mk_capTangle_eq_zero_left`, `Skein.Bigon.mk_capTangle_eq_zero_right`,
  `Skein.Bigon.mk_capTangle_pos_neg`: the class of the two caps is `0` when the two ends of a cap
  have the same state, and `r⁻¹ • r⁻¹ • 1` when each cap has the state `+` on its higher and
  `-` on its lower end.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The first coordinates of the two caps: the left cap is the curve
`t ↦ (t (1 - t) / (1 + t (1 - t)), 16 t - 8)`, which leaves the left edge at `(0, -8)` and
returns to it at `(0, 8)`; the right cap is its mirror image `x ↦ 1 - x`. -/
def capX : Fin 2 → ℝ → ℝ :=
  ![fun t => t * (1 - t) / (1 + t * (1 - t)), fun t => 1 / (1 + t * (1 - t))]

/-- The second coordinates of the two caps. -/
def capY : Fin 2 → ℝ → ℝ := fun _ t => 16 * t - 8

/-- The heights of the two caps: the left cap descends from the height `1 / 2` at `(0, -8)` to
the height `-1 / 2` at `(0, 8)`, the right cap rises from `-1 / 2` at `(1, -8)` to `1 / 2` at
`(1, 8)`. -/
def capH : Fin 2 → ℝ → ℝ := ![fun t => 1 / 2 - t, fun t => t - 1 / 2]

/-- The first coordinate of the left cap. -/
theorem capX_zero (t : ℝ) : capX 0 t = t * (1 - t) / (1 + t * (1 - t)) :=
  rfl

/-- The first coordinate of the right cap. -/
theorem capX_one (t : ℝ) : capX 1 t = 1 / (1 + t * (1 - t)) :=
  rfl

/-- The second coordinate of a cap. -/
theorem capY_apply (j : Fin 2) (t : ℝ) : capY j t = 16 * t - 8 :=
  rfl

/-- The height of the left cap. -/
theorem capH_zero (t : ℝ) : capH 0 t = 1 / 2 - t :=
  rfl

/-- The height of the right cap. -/
theorem capH_one (t : ℝ) : capH 1 t = t - 1 / 2 :=
  rfl

/-- On `[0, 1]` the product `t (1 - t)` lies in `[0, 1 / 4]`. -/
theorem mul_one_sub_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t * (1 - t) ∈ Icc (0 : ℝ) (1 / 4) :=
  ⟨mul_nonneg ht.1 (by linarith [ht.2]), by nlinarith [sq_nonneg (t - 1 / 2)]⟩

/-- For `t` in `[0, 1]` the product `t (1 - t)` vanishes exactly at the two end points. -/
theorem mul_one_sub_eq_zero_iff {t : ℝ} : t * (1 - t) = 0 ↔ t = 0 ∨ t = 1 := by
  rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- The two caps form a tangle. -/
theorem isRibbonFamily_cap : IsRibbonFamily capX capY capH where
  contDiffOn_fst := by
    have hden : ∀ t ∈ Icc (0 : ℝ) 1, 1 + t * (1 - t) ≠ 0 := fun t ht => by
      have := (mul_one_sub_mem_Icc ht).1
      linarith
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact ContDiffOn.div (ContDiff.contDiffOn (by fun_prop))
        (ContDiff.contDiffOn (by fun_prop)) hden
    · exact ContDiffOn.div contDiffOn_const (ContDiff.contDiffOn (by fun_prop)) hden
  contDiffOn_snd := fun _ => ContDiff.contDiffOn (by unfold capY; fun_prop)
  contDiffOn_height := Fin.forall_fin_two.2
    ⟨ContDiff.contDiffOn (f := fun t : ℝ => 1 / 2 - t) (by fun_prop),
      ContDiff.contDiffOn (f := fun t : ℝ => t - 1 / 2) (by fun_prop)⟩
  mem_Icc := Fin.forall_fin_two.2
    ⟨fun _ ht => div_one_add_mem_Icc (mul_one_sub_mem_Icc ht).1,
      fun _ ht => one_div_one_add_mem_Icc (mul_one_sub_mem_Icc ht).1⟩
  boundary_iff := by
    refine Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hu := (mul_one_sub_mem_Icc ht).1
      have hpos : (0 : ℝ) < 1 + t * (1 - t) := by linarith
      rw [capX_zero, ← mul_one_sub_eq_zero_iff (t := t), div_eq_zero_iff,
        div_eq_one_iff_eq hpos.ne']
      constructor
      · rintro ((h | h) | h)
        · exact h
        · exact absurd h hpos.ne'
        · linarith
      · exact fun h => Or.inl (Or.inl h)
    · have hu := (mul_one_sub_mem_Icc ht).1
      have hpos : (0 : ℝ) < 1 + t * (1 - t) := by linarith
      rw [capX_one, ← mul_one_sub_eq_zero_iff (t := t), div_eq_zero_iff,
        div_eq_one_iff_eq hpos.ne']
      constructor
      · rintro ((h | h) | h)
        · exact absurd h one_ne_zero
        · exact absurd h hpos.ne'
        · linarith
      · exact fun h => Or.inr (by linarith)
  velocity := fun j t _ => Or.inr ⟨16, by norm_num, by
    have h : HasDerivAt (fun t : ℝ => 16 * t - 8) 16 t := by
      simpa using ((hasDerivAt_id t).const_mul (16 : ℝ)).sub_const 8
    exact h.hasDerivWithinAt⟩
  separated := by
    intro j j' t ht t' ht' e1 e2
    have htt' : t = t' := by
      rw [capY_apply, capY_apply] at e2
      linarith
    subst htt'
    have hu := mul_one_sub_mem_Icc ht
    have hpos : (0 : ℝ) < 1 + t * (1 - t) := by linarith [hu.1]
    have hne : capX 0 t ≠ capX 1 t := by
      rw [capX_zero, capX_one, Ne, div_left_inj' hpos.ne']
      linarith [hu.2]
    left
    refine ⟨?_, rfl⟩
    fin_cases j <;> fin_cases j'
    · rfl
    · exact absurd e1 hne
    · exact absurd e1.symm hne
    · rfl
  ends_separated := by
    have h00 : capX 0 0 = 0 := by norm_num [capX_zero]
    have h01 : capX 0 1 = 0 := by norm_num [capX_zero]
    have h10 : capX 1 0 = 1 := by norm_num [capX_one]
    have h11 : capX 1 1 = 1 := by norm_num [capX_one]
    intro j j' t ht t' ht' e
    fin_cases j <;> fin_cases j' <;> rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      first
      | exact Or.inl ⟨rfl, rfl⟩
      | (right
         simp only [Fin.zero_eta, Fin.mk_one, capH_zero, capH_one]
         norm_num
         done)
      | (exfalso
         simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11] at e
         norm_num at e)

/-- A subfamily of a family of ribbons is a family of ribbons. -/
theorem IsRibbonFamily.comp_injective {m m' : ℕ} {X Y H : Fin m → ℝ → ℝ}
    (h : IsRibbonFamily X Y H) {e : Fin m' → Fin m} (he : Function.Injective e) :
    IsRibbonFamily (fun j => X (e j)) (fun j => Y (e j)) (fun j => H (e j)) where
  contDiffOn_fst := fun j => h.contDiffOn_fst (e j)
  contDiffOn_snd := fun j => h.contDiffOn_snd (e j)
  contDiffOn_height := fun j => h.contDiffOn_height (e j)
  mem_Icc := fun j => h.mem_Icc (e j)
  boundary_iff := fun j => h.boundary_iff (e j)
  velocity := fun j => h.velocity (e j)
  separated := fun j j' t ht t' ht' e1 e2 =>
    (h.separated (e j) (e j') t ht t' ht' e1 e2).imp_left fun hh => ⟨he hh.1, hh.2⟩
  ends_separated := fun j j' t ht t' ht' e1 =>
    (h.ends_separated (e j) (e j') t ht t' ht' e1).imp_left fun hh => ⟨he hh.1, hh.2⟩

/-- The stated tangle of the two caps; `σ 0 false`, `σ 0 true` are the labels of the higher and of
the lower end of the left cap, `σ 1 false`, `σ 1 true` those of the lower and of the higher end
of the right cap. -/
def capTangle {L : Type*} (σ : Fin 2 → Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle capX capY capH isRibbonFamily_cap σ

/-- The stated tangle of the right cap alone; `σ false` and `σ true` are the labels of its lower
and of its higher end. -/
def rightCapTangle {L : Type*} (σ : Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle (fun _ : Fin 1 => capX 1) (fun _ => capY 1) (fun _ => capH 1)
    (isRibbonFamily_cap.comp_injective (e := fun _ : Fin 1 => (1 : Fin 2))
      (Function.injective_of_subsingleton _)) fun _ => σ

/-- The points of the two caps: those of the left cap and those of the right cap. -/
theorem mem_capTangle_bands {L : Type*} (σ : Fin 2 → Bool → L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (capTangle σ).1.1 ↔
      (∃ t ∈ Icc (0 : ℝ) 1, (q.1.1 : ℝ) = capX 0 t ∧ q.1.2 = capY 0 t ∧
        |q.2 - capH 0 t| ≤ 1 / 4) ∨
      ∃ t ∈ Icc (0 : ℝ) 1, (q.1.1 : ℝ) = capX 1 t ∧ q.1.2 = capY 1 t ∧
        |q.2 - capH 1 t| ≤ 1 / 4 := by
  rw [capTangle, mem_ribbonTangle_bands, Fin.exists_fin_two]

/-- The points of the right cap. -/
theorem mem_rightCapTangle_bands {L : Type*} (σ : Bool → L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (rightCapTangle σ).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, (q.1.1 : ℝ) = capX 1 t ∧ q.1.2 = capY 1 t ∧
        |q.2 - capH 1 t| ≤ 1 / 4 := by
  rw [rightCapTangle, mem_ribbonTangle_bands]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The points of the ends of the two caps with the label `l`. -/
theorem mem_capTangle_ends {L : Type*} (σ : Fin 2 → Bool → L) (l : L)
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (capTangle σ).1.2 l ↔
      ((σ 0 false = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = -8 ∧ |q.2 - 1 / 2| ≤ 1 / 4) ∨
        (σ 0 true = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 8 ∧ |q.2 + 1 / 2| ≤ 1 / 4)) ∨
      ((σ 1 false = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = -8 ∧ |q.2 + 1 / 2| ≤ 1 / 4) ∨
        (σ 1 true = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = 8 ∧ |q.2 - 1 / 2| ≤ 1 / 4)) := by
  rw [capTangle, mem_ribbonTangle_ends, Fin.exists_fin_two]
  norm_num [capX_zero, capX_one, capY_apply, capH_zero, capH_one]

/-- The points of the ends of the right cap with the label `l`. -/
theorem mem_rightCapTangle_ends {L : Type*} (σ : Bool → L) (l : L)
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (rightCapTangle σ).1.2 l ↔
      (σ false = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = -8 ∧ |q.2 + 1 / 2| ≤ 1 / 4) ∨
        (σ true = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = 8 ∧ |q.2 - 1 / 2| ≤ 1 / 4) := by
  rw [rightCapTangle, mem_ribbonTangle_ends]
  norm_num [capX_one, capY_apply, capH_one]

/-! ### The images of the standard pictures under the two charts -/

/-- The left cap is the image of the standard trivial arc under the chart
`(x₀, x₁) ↦ (x₀ / (1 + x₀), 8 x₁)` of the left edge, with the heights lowered by `1 / 2`. -/
theorem mem_image_leftChart_returnArc (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (leftChart 8 0) (fun h : ℝ => h - 1 / 2) '' returnArc ↔
      ∃ t ∈ Icc (0 : ℝ) 1, (q.1.1 : ℝ) = capX 0 t ∧ q.1.2 = capY 0 t ∧
        |q.2 - capH 0 t| ≤ 1 / 4 := by
  constructor
  · rintro ⟨⟨x, h⟩, ⟨hx, hh⟩, rfl⟩
    have h0 : 0 ≤ x.1 0 := x.2
    have h2 : |x.1 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith)
    rw [abs_le] at h2
    have e : (x.1 1 + 1) / 2 * (1 - (x.1 1 + 1) / 2) = x.1 0 := by
      have e' : (x.1 1 + 1) / 2 * (1 - (x.1 1 + 1) / 2) = (1 - x.1 1 ^ 2) / 4 := by ring
      rw [e', ← hx]
      ring
    refine ⟨(x.1 1 + 1) / 2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_, ?_, ?_⟩
    · show ((leftChart 8 0 x).1 : ℝ) = capX 0 ((x.1 1 + 1) / 2)
      rw [leftChart_fst_coe, capX_zero, e]
    · show 8 * x.1 1 + 0 = capY 0 ((x.1 1 + 1) / 2)
      rw [capY_apply]
      ring
    · show |h - 1 / 2 - capH 0 ((x.1 1 + 1) / 2)| ≤ 1 / 4
      have e' : h - 1 / 2 - capH 0 ((x.1 1 + 1) / 2) = h - (1 - x.1 1) / 2 := by
        rw [capH_zero]
        ring
      rw [e']
      exact hh
  · rintro ⟨t, ht, e1, e2, e3⟩
    have hu := (mul_one_sub_mem_Icc ht).1
    have hx0 : (arch (fun t => 2 * t - 1) t).1 0 = t * (1 - t) := by
      rw [arch_val_zero, max_eq_left hu]
    have hx1 : (arch (fun t => 2 * t - 1) t).1 1 = 2 * t - 1 := rfl
    refine ⟨(arch (fun t => 2 * t - 1) t, q.2 + 1 / 2), ⟨?_, ?_⟩, ?_⟩
    · show 4 * (arch (fun t => 2 * t - 1) t).1 0 = 1 - (arch (fun t => 2 * t - 1) t).1 1 ^ 2
      rw [hx0, hx1]
      ring
    · show |q.2 + 1 / 2 - (1 - (arch (fun t => 2 * t - 1) t).1 1) / 2| ≤ 1 / 4
      have e' : q.2 + 1 / 2 - (1 - (arch (fun t => 2 * t - 1) t).1 1) / 2 = q.2 - capH 0 t := by
        rw [hx1, capH_zero]
        ring
      rw [e']
      exact e3
    · refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
      · show ((leftChart 8 0 (arch (fun t => 2 * t - 1) t)).1 : ℝ) = q.1.1
        rw [leftChart_fst_coe, hx0, e1, capX_zero]
      · show 8 * (arch (fun t => 2 * t - 1) t).1 1 + 0 = q.1.2
        rw [hx1, e2, capY_apply]
        ring
      · show q.2 + 1 / 2 - 1 / 2 = q.2
        ring

/-- The right cap is the image of the standard trivial arc under the chart
`(x₀, x₁) ↦ (1 / (1 + x₀), -8 x₁)` of the right edge, with the heights lowered by `1 / 2`. -/
theorem mem_image_rightChart_returnArc (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (rightChart 8 0) (fun h : ℝ => h - 1 / 2) '' returnArc ↔
      ∃ t ∈ Icc (0 : ℝ) 1, (q.1.1 : ℝ) = capX 1 t ∧ q.1.2 = capY 1 t ∧
        |q.2 - capH 1 t| ≤ 1 / 4 := by
  constructor
  · rintro ⟨⟨x, h⟩, ⟨hx, hh⟩, rfl⟩
    have h0 : 0 ≤ x.1 0 := x.2
    have h2 : |x.1 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith)
    rw [abs_le] at h2
    have e : (1 - x.1 1) / 2 * (1 - (1 - x.1 1) / 2) = x.1 0 := by
      have e' : (1 - x.1 1) / 2 * (1 - (1 - x.1 1) / 2) = (1 - x.1 1 ^ 2) / 4 := by ring
      rw [e', ← hx]
      ring
    refine ⟨(1 - x.1 1) / 2, ⟨by linarith [h2.2], by linarith [h2.1]⟩, ?_, ?_, ?_⟩
    · show ((rightChart 8 0 x).1 : ℝ) = capX 1 ((1 - x.1 1) / 2)
      rw [rightChart_fst_coe, capX_one, e]
    · show 0 - 8 * x.1 1 = capY 1 ((1 - x.1 1) / 2)
      rw [capY_apply]
      ring
    · show |h - 1 / 2 - capH 1 ((1 - x.1 1) / 2)| ≤ 1 / 4
      have e' : h - 1 / 2 - capH 1 ((1 - x.1 1) / 2) = h - (1 - x.1 1) / 2 := by
        rw [capH_one]
        ring
      rw [e']
      exact hh
  · rintro ⟨t, ht, e1, e2, e3⟩
    have hu := (mul_one_sub_mem_Icc ht).1
    have hx0 : (arch (fun t => 1 - 2 * t) t).1 0 = t * (1 - t) := by
      rw [arch_val_zero, max_eq_left hu]
    have hx1 : (arch (fun t => 1 - 2 * t) t).1 1 = 1 - 2 * t := rfl
    refine ⟨(arch (fun t => 1 - 2 * t) t, q.2 + 1 / 2), ⟨?_, ?_⟩, ?_⟩
    · show 4 * (arch (fun t => 1 - 2 * t) t).1 0 = 1 - (arch (fun t => 1 - 2 * t) t).1 1 ^ 2
      rw [hx0, hx1]
      ring
    · show |q.2 + 1 / 2 - (1 - (arch (fun t => 1 - 2 * t) t).1 1) / 2| ≤ 1 / 4
      have e' : q.2 + 1 / 2 - (1 - (arch (fun t => 1 - 2 * t) t).1 1) / 2 = q.2 - capH 1 t := by
        rw [hx1, capH_one]
        ring
      rw [e']
      exact e3
    · refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
      · show ((rightChart 8 0 (arch (fun t => 1 - 2 * t) t)).1 : ℝ) = q.1.1
        rw [rightChart_fst_coe, hx0, e1, capX_one]
      · show 0 - 8 * (arch (fun t => 1 - 2 * t) t).1 1 = q.1.2
        rw [hx1, e2, capY_apply]
        ring
      · show q.2 + 1 / 2 - 1 / 2 = q.2
        ring

/-- The image of the upper end under the chart of the left edge, with the heights lowered by
`1 / 2`: the end of the left cap over `(0, -8)`. -/
theorem mem_image_leftChart_upperEnd (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (leftChart 8 0) (fun h : ℝ => h - 1 / 2) '' upperEnd ↔
      (q.1.1 : ℝ) = 0 ∧ q.1.2 = -8 ∧ |q.2 - 1 / 2| ≤ 1 / 4 := by
  constructor
  · rintro ⟨⟨x, h⟩, ⟨hx0, hx1, hh⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show ((leftChart 8 0 x).1 : ℝ) = 0
      rw [leftChart_fst_coe, hx0, zero_div]
    · show 8 * x.1 1 + 0 = -8
      rw [hx1]
      norm_num
    · show |h - 1 / 2 - 1 / 2| ≤ 1 / 4
      have e : h - 1 / 2 - 1 / 2 = h - 1 := by ring
      rw [e]
      exact hh
  · rintro ⟨e1, e2, e3⟩
    have hx0 : (arch (fun _ => (-1 : ℝ)) 0).1 0 = 0 := by
      rw [arch_val_zero]
      simp
    have hx1 : (arch (fun _ => (-1 : ℝ)) 0).1 1 = -1 := rfl
    refine ⟨(arch (fun _ => (-1 : ℝ)) 0, q.2 + 1 / 2), ⟨hx0, hx1, ?_⟩, ?_⟩
    · show |q.2 + 1 / 2 - 1| ≤ 1 / 4
      have e : q.2 + 1 / 2 - 1 = q.2 - 1 / 2 := by ring
      rw [e]
      exact e3
    · refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
      · show ((leftChart 8 0 (arch (fun _ => (-1 : ℝ)) 0)).1 : ℝ) = q.1.1
        rw [leftChart_fst_coe, hx0, e1, zero_div]
      · show 8 * (arch (fun _ => (-1 : ℝ)) 0).1 1 + 0 = q.1.2
        rw [hx1, e2]
        norm_num
      · show q.2 + 1 / 2 - 1 / 2 = q.2
        ring

/-- The image of the lower end under the chart of the left edge, with the heights lowered by
`1 / 2`: the end of the left cap over `(0, 8)`. -/
theorem mem_image_leftChart_lowerEnd (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (leftChart 8 0) (fun h : ℝ => h - 1 / 2) '' lowerEnd ↔
      (q.1.1 : ℝ) = 0 ∧ q.1.2 = 8 ∧ |q.2 + 1 / 2| ≤ 1 / 4 := by
  constructor
  · rintro ⟨⟨x, h⟩, ⟨hx0, hx1, hh⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show ((leftChart 8 0 x).1 : ℝ) = 0
      rw [leftChart_fst_coe, hx0, zero_div]
    · show 8 * x.1 1 + 0 = 8
      rw [hx1]
      norm_num
    · show |h - 1 / 2 + 1 / 2| ≤ 1 / 4
      have e : h - 1 / 2 + 1 / 2 = h := by ring
      rw [e]
      exact hh
  · rintro ⟨e1, e2, e3⟩
    have hx0 : (arch (fun _ => (1 : ℝ)) 0).1 0 = 0 := by
      rw [arch_val_zero]
      simp
    have hx1 : (arch (fun _ => (1 : ℝ)) 0).1 1 = 1 := rfl
    refine ⟨(arch (fun _ => (1 : ℝ)) 0, q.2 + 1 / 2), ⟨hx0, hx1, ?_⟩, ?_⟩
    · show |q.2 + 1 / 2| ≤ 1 / 4
      exact e3
    · refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
      · show ((leftChart 8 0 (arch (fun _ => (1 : ℝ)) 0)).1 : ℝ) = q.1.1
        rw [leftChart_fst_coe, hx0, e1, zero_div]
      · show 8 * (arch (fun _ => (1 : ℝ)) 0).1 1 + 0 = q.1.2
        rw [hx1, e2]
        norm_num
      · show q.2 + 1 / 2 - 1 / 2 = q.2
        ring

/-- The image of the upper end under the chart of the right edge, with the heights lowered by
`1 / 2`: the end of the right cap over `(1, 8)`. -/
theorem mem_image_rightChart_upperEnd (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (rightChart 8 0) (fun h : ℝ => h - 1 / 2) '' upperEnd ↔
      (q.1.1 : ℝ) = 1 ∧ q.1.2 = 8 ∧ |q.2 - 1 / 2| ≤ 1 / 4 := by
  constructor
  · rintro ⟨⟨x, h⟩, ⟨hx0, hx1, hh⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show ((rightChart 8 0 x).1 : ℝ) = 1
      rw [rightChart_fst_coe, hx0, add_zero, div_one]
    · show 0 - 8 * x.1 1 = 8
      rw [hx1]
      norm_num
    · show |h - 1 / 2 - 1 / 2| ≤ 1 / 4
      have e : h - 1 / 2 - 1 / 2 = h - 1 := by ring
      rw [e]
      exact hh
  · rintro ⟨e1, e2, e3⟩
    have hx0 : (arch (fun _ => (-1 : ℝ)) 0).1 0 = 0 := by
      rw [arch_val_zero]
      simp
    have hx1 : (arch (fun _ => (-1 : ℝ)) 0).1 1 = -1 := rfl
    refine ⟨(arch (fun _ => (-1 : ℝ)) 0, q.2 + 1 / 2), ⟨hx0, hx1, ?_⟩, ?_⟩
    · show |q.2 + 1 / 2 - 1| ≤ 1 / 4
      have e : q.2 + 1 / 2 - 1 = q.2 - 1 / 2 := by ring
      rw [e]
      exact e3
    · refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
      · show ((rightChart 8 0 (arch (fun _ => (-1 : ℝ)) 0)).1 : ℝ) = q.1.1
        rw [rightChart_fst_coe, hx0, e1, add_zero, div_one]
      · show 0 - 8 * (arch (fun _ => (-1 : ℝ)) 0).1 1 = q.1.2
        rw [hx1, e2]
        norm_num
      · show q.2 + 1 / 2 - 1 / 2 = q.2
        ring

/-- The image of the lower end under the chart of the right edge, with the heights lowered by
`1 / 2`: the end of the right cap over `(1, -8)`. -/
theorem mem_image_rightChart_lowerEnd (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (rightChart 8 0) (fun h : ℝ => h - 1 / 2) '' lowerEnd ↔
      (q.1.1 : ℝ) = 1 ∧ q.1.2 = -8 ∧ |q.2 + 1 / 2| ≤ 1 / 4 := by
  constructor
  · rintro ⟨⟨x, h⟩, ⟨hx0, hx1, hh⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show ((rightChart 8 0 x).1 : ℝ) = 1
      rw [rightChart_fst_coe, hx0, add_zero, div_one]
    · show 0 - 8 * x.1 1 = -8
      rw [hx1]
      norm_num
    · show |h - 1 / 2 + 1 / 2| ≤ 1 / 4
      have e : h - 1 / 2 + 1 / 2 = h := by ring
      rw [e]
      exact hh
  · rintro ⟨e1, e2, e3⟩
    have hx0 : (arch (fun _ => (1 : ℝ)) 0).1 0 = 0 := by
      rw [arch_val_zero]
      simp
    have hx1 : (arch (fun _ => (1 : ℝ)) 0).1 1 = 1 := rfl
    refine ⟨(arch (fun _ => (1 : ℝ)) 0, q.2 + 1 / 2), ⟨hx0, hx1, ?_⟩, ?_⟩
    · show |q.2 + 1 / 2| ≤ 1 / 4
      exact e3
    · refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
      · show ((rightChart 8 0 (arch (fun _ => (1 : ℝ)) 0)).1 : ℝ) = q.1.1
        rw [rightChart_fst_coe, hx0, e1, add_zero, div_one]
      · show 0 - 8 * (arch (fun _ => (1 : ℝ)) 0).1 1 = q.1.2
        rw [hx1, e2]
        norm_num
      · show q.2 + 1 / 2 - 1 / 2 = q.2
        ring

/-- The image of the standard half-ball under a chart of the left edge lies over the part
`x ≤ 3 / 4` of the strip. -/
theorem fst_le_of_mem_image_leftChart {a b : ℝ} {f : ℝ → ℝ} {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hq : q ∈ Prod.map (leftChart a b) f '' standardHalfBall) : (q.1.1 : ℝ) ≤ 3 / 4 := by
  obtain ⟨⟨x, h⟩, ⟨hx, -⟩, rfl⟩ := hq
  have h0 : 0 ≤ x.1 0 := x.2
  have h3 : x.1 0 ≤ 3 := (abs_le.1 (hx 0)).2
  show ((leftChart a b x).1 : ℝ) ≤ 3 / 4
  rw [leftChart_fst_coe, div_le_iff₀ (by linarith)]
  linarith

/-- The right cap lies over the part `x ≥ 4 / 5` of the strip. -/
theorem le_capX_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 4 / 5 ≤ capX 1 t := by
  have hu := mul_one_sub_mem_Icc ht
  rw [capX_one, le_div_iff₀ (by linarith [hu.1])]
  linarith [hu.2]

/-! ### The two caps as trivial arcs -/

/-- The two caps are the right cap together with a trivial arc at the left edge: the left cap,
whose higher end has the label `σ 0 false` and whose lower end has the label `σ 0 true`. -/
theorem isTrivialArcUnion_capTangle {L : Type*} (σ : Fin 2 → Bool → L) :
    StatedTangle.IsTrivialArcUnion orientation (σ 0 false) (σ 0 true) (rightCapTangle (σ 1))
      (capTangle σ) := by
  refine ⟨leftChart 8 0, fun h => h - 1 / 2, isOrientedHalfDisc_leftChart (by norm_num) 0,
    ⟨by fun_prop, fun h => by simp⟩, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro q hq hq'
    obtain ⟨t, ht, e1, -⟩ := (mem_rightCapTangle_bands _ q).1 hq'
    have h1 := fst_le_of_mem_image_leftChart hq
    have h2 := le_capX_one ht
    linarith
  · intro p hp hpb hcc
    exfalso
    obtain ⟨t, ht, e1, -⟩ := (mem_rightCapTangle_bands _ p).1 hp
    have h2 := le_capX_one ht
    have hp1 : (p.1.1 : ℝ) = 1 := by
      rcases (mem_boundary_strip_iff p.1).1 hpb with h | h
      · linarith
      · exact h
    have hz : (0 : EuclideanHalfSpace 2).1 0 = 0 := rfl
    have h0 : ((leftChart 8 0 0).1 : ℝ) = 0 := by
      rw [leftChart_fst_coe, hz, zero_div]
    exact connectedComponentIn_boundary_ne h0 hp1 hcc.symm
  · ext q
    rw [mem_capTangle_bands, mem_union, mem_rightCapTangle_bands, mem_image_leftChart_returnArc,
      or_comm]
  · funext l
    ext q
    rw [mem_capTangle_ends]
    simp only [addEnds, mem_union, mem_ofPred_eq, mem_rightCapTangle_ends,
      mem_image_leftChart_upperEnd, mem_image_leftChart_lowerEnd]
    tauto

/-- The right cap is the empty tangle together with a trivial arc at the right edge, whose
higher end has the label `σ true` and whose lower end has the label `σ false`. -/
theorem isTrivialArcUnion_rightCapTangle {L : Type*} (σ : Bool → L) :
    StatedTangle.IsTrivialArcUnion orientation (σ true) (σ false)
      (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
      (rightCapTangle σ) := by
  refine ⟨rightChart 8 0, fun h => h - 1 / 2, isOrientedHalfDisc_rightChart (by norm_num) 0,
    ⟨by fun_prop, fun h => by simp⟩, disjoint_empty _, fun p hp => absurd hp (notMem_empty p),
    ?_, ?_⟩
  · ext q
    rw [mem_rightCapTangle_bands, ← mem_image_rightChart_returnArc]
    exact (or_iff_right (notMem_empty q)).symm
  · funext l
    ext q
    rw [mem_rightCapTangle_ends]
    simp only [addEnds, StatedTangle.empty, mem_union, mem_ofPred_eq,
      mem_image_rightChart_upperEnd, mem_image_rightChart_lowerEnd, mem_empty_iff_false,
      false_or]
    tauto

variable (R : Type*) [CommRing R] (r : Rˣ) (σ : Fin 2 → Bool → ℤˣ)

/-- The two caps vanish when the two ends of the left cap have the same state. -/
theorem mk_capTangle_eq_zero_left (h : σ 0 false = σ 0 true) :
    StatedSkein.mk orientation R r (capTangle σ) = 0 := by
  have key := isTrivialArcUnion_capTangle σ
  rw [← h] at key
  rcases Int.units_eq_one_or (σ 0 false) with h1 | h1
  · rw [h1] at key
    exact StatedSkein.mk_trivialArc_eq_zero (Or.inl key)
  · rw [h1] at key
    exact StatedSkein.mk_trivialArc_eq_zero (Or.inr key)

/-- The two caps vanish when the left cap has the state `+` on its higher and `-` on its
lower end and the two ends of the right cap have the same state. -/
theorem mk_capTangle_eq_zero_right (h0 : σ 0 false = 1) (h1 : σ 0 true = -1)
    (h : σ 1 false = σ 1 true) :
    StatedSkein.mk orientation R r (capTangle σ) = 0 := by
  have key := isTrivialArcUnion_capTangle σ
  rw [h0, h1] at key
  have key' := isTrivialArcUnion_rightCapTangle (σ 1)
  rw [← h] at key'
  rw [StatedSkein.mk_trivialArc key]
  rcases Int.units_eq_one_or (σ 1 false) with h2 | h2
  · rw [h2] at key'
    rw [StatedSkein.mk_trivialArc_eq_zero (Or.inl key'), smul_zero]
  · rw [h2] at key'
    rw [StatedSkein.mk_trivialArc_eq_zero (Or.inr key'), smul_zero]

/-- The two caps with the state `+` on the higher and `-` on the lower end of each. -/
theorem mk_capTangle_pos_neg (h0 : σ 0 false = 1) (h1 : σ 0 true = -1) (h2 : σ 1 false = -1)
    (h3 : σ 1 true = 1) :
    StatedSkein.mk orientation R r (capTangle σ) =
      ((r⁻¹ : Rˣ) : R) • ((r⁻¹ : Rˣ) : R) • (1 : StatedSkein orientation R r) := by
  have key := isTrivialArcUnion_capTangle σ
  rw [h0, h1] at key
  have key' := isTrivialArcUnion_rightCapTangle (σ 1)
  rw [h2, h3] at key'
  rw [StatedSkein.mk_trivialArc key, StatedSkein.mk_trivialArc key', StatedSkein.one_def]

end Bigon

end Skein
