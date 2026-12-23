/-
The two caps of the bigon as a product, and the reflected trivial arc with the states `+`, `-`.
-/
import Canon.Lemmas.Skein.BigonReflectedCap
import Canon.Lemmas.Skein.BigonTriangleExchange
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# The two caps of the bigon as a product

The bigon is the strip `[0, 1] × ℝ`.  Its two caps `Skein.Bigon.capTangle σ`, a trivial arc at
the left edge and a trivial arc at the right edge, are the product, in the stated skein algebra
of the bigon, of the left cap alone and of the right cap alone.  The left cap alone is the image
of the standard trivial arc of the half-plane under a chart of the left edge, so its value for
the states `-` and `+` is known; this gives the class of the two caps when the left cap has the
state `-` on its higher and the state `+` on its lower end, a case which the trivial arc
relations do not cover.  With it the last value of the reflected trivial arc follows.

## Main definitions and statements

* `Skein.Bigon.isRibbonFamily_cap_add`, `Skein.Bigon.isotopic_capTangle_add`: the two caps may be
  raised and lowered independently.
* `Skein.Bigon.leftCapTangle`, `Skein.Bigon.lowCapTangle`: the left cap alone, between the
  heights `0` and `1`, and the right cap alone, between the heights `-1` and `0`.
* `Skein.Bigon.isotopic_stack_leftCapTangle`: the stack of the first above the second is
  isotopic to the two caps.
* `Skein.Bigon.mk_leftCapTangle_neg_pos`: the value `-r⁻⁵` of the left cap alone.
* `Skein.Bigon.mk_capTangle_neg_pos`: the two caps with the states `-` and `+` on the left cap.
* `Skein.Bigon.mk_reflectedCapTangle_neg_pos`: the value `r` of the reflected trivial arc with
  the state `-` on its higher and the state `+` on its lower end.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

variable {L : Type*}

/-! ### The two caps at independent heights -/

/-- The two caps of the bigon, the left one raised by `c 0` and the right one by `c 1`, are the
ribbons of a tangle: the caps do not meet in the strip, the two ends of each differ in height by
`1`, and the two caps end on different edges. -/
theorem isRibbonFamily_cap_add (c : Fin 2 → ℝ) :
    IsRibbonFamily capX capY (fun j t => capH j t + c j) where
  contDiffOn_fst := isRibbonFamily_cap.contDiffOn_fst
  contDiffOn_snd := isRibbonFamily_cap.contDiffOn_snd
  contDiffOn_height := fun j => (isRibbonFamily_cap.contDiffOn_height j).add contDiffOn_const
  mem_Icc := isRibbonFamily_cap.mem_Icc
  boundary_iff := isRibbonFamily_cap.boundary_iff
  velocity := isRibbonFamily_cap.velocity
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
         simp only [Fin.zero_eta, Fin.mk_one, capH_zero, capH_one, add_sub_add_right_eq_sub]
         norm_num
         done)
      | (exfalso
         simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11] at e
         norm_num at e)

/-- Raising the two caps of the bigon independently is an isotopy. -/
theorem isotopic_capTangle_add (c : Fin 2 → ℝ) (σ : Fin 2 → Bool → L) :
    (ribbonTangle capX capY (fun j t => capH j t + c j) (isRibbonFamily_cap_add c) σ).IsotopicB
      (capTangle σ) := by
  refine isotopic_ribbonTangle_of_eq (X := fun _ => capX) (Y := fun _ => capY)
    (H := fun u j t => capH j t + (1 - u) * c j)
    (fun j => (isRibbonFamily_cap.contDiffOn_fst j).comp contDiff_snd.contDiffOn fun p hp => hp.2)
    (fun j => (isRibbonFamily_cap.contDiffOn_snd j).comp contDiff_snd.contDiffOn fun p hp => hp.2)
    (fun j => ((isRibbonFamily_cap.contDiffOn_height j).comp contDiff_snd.contDiffOn
      fun p hp => hp.2).add ((contDiff_const.sub contDiff_fst).mul contDiff_const).contDiffOn)
    (fun u _ => isRibbonFamily_cap_add fun j => (1 - u) * c j) (isRibbonFamily_cap_add c)
    isRibbonFamily_cap rfl rfl ?_ rfl rfl ?_ σ
  · funext j t
    simp
  · funext j t
    simp

/-! ### The left cap alone and the right cap alone -/

/-- The left cap alone, raised by `1 / 2`: it leaves the left edge at the point `(0, -8)`, at the
height `1`, with the label `τ false`, and returns to it at the point `(0, 8)`, at the height `0`,
with the label `τ true`.  It is the image of the standard trivial arc of the half-plane under the
chart `(x₀, x₁) ↦ (x₀ / (1 + x₀), 8 x₁)` of the left edge, the heights being kept. -/
def leftCapTangle (τ : Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle (fun _ : Fin 1 => capX 0) (fun _ => capY 0) (fun _ t => capH 0 t + 1 / 2)
    ((isRibbonFamily_cap.comp_injective (e := fun _ : Fin 1 => (0 : Fin 2))
      (Function.injective_of_subsingleton _)).height_add_const (1 / 2)) fun _ => τ

/-- The right cap alone, lowered by `1 / 2`: it leaves the right edge at the point `(1, -8)`, at
the height `-1`, with the label `τ false`, and returns to it at the point `(1, 8)`, at the height
`0`, with the label `τ true`. -/
def lowCapTangle (τ : Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle (fun _ : Fin 1 => capX 1) (fun _ => capY 1) (fun _ t => capH 1 t + -(1 / 2))
    ((isRibbonFamily_cap.comp_injective (e := fun _ : Fin 1 => (1 : Fin 2))
      (Function.injective_of_subsingleton _)).height_add_const (-(1 / 2))) fun _ => τ

/-- The points of the left cap alone. -/
theorem mem_leftCapTangle_bands (τ : Bool → L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (leftCapTangle τ).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, (q.1.1 : ℝ) = capX 0 t ∧ q.1.2 = capY 0 t ∧
        |q.2 - (capH 0 t + 1 / 2)| ≤ 1 / 4 := by
  rw [leftCapTangle, mem_ribbonTangle_bands]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The points of the right cap alone, lowered by `1 / 2`. -/
theorem mem_lowCapTangle_bands (τ : Bool → L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (lowCapTangle τ).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, (q.1.1 : ℝ) = capX 1 t ∧ q.1.2 = capY 1 t ∧
        |q.2 - (capH 1 t + -(1 / 2))| ≤ 1 / 4 := by
  rw [lowCapTangle, mem_ribbonTangle_bands]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The points of the ends of the left cap alone with the label `l`. -/
theorem mem_leftCapTangle_ends (τ : Bool → L) (l : L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (leftCapTangle τ).1.2 l ↔
      (τ false = l ∧ (q.1.1 : ℝ) = capX 0 0 ∧ q.1.2 = capY 0 0 ∧
          |q.2 - (capH 0 0 + 1 / 2)| ≤ 1 / 4) ∨
        (τ true = l ∧ (q.1.1 : ℝ) = capX 0 1 ∧ q.1.2 = capY 0 1 ∧
          |q.2 - (capH 0 1 + 1 / 2)| ≤ 1 / 4) := by
  rw [leftCapTangle, mem_ribbonTangle_ends]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The points of the ends of the right cap alone, lowered by `1 / 2`, with the label `l`. -/
theorem mem_lowCapTangle_ends (τ : Bool → L) (l : L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (lowCapTangle τ).1.2 l ↔
      (τ false = l ∧ (q.1.1 : ℝ) = capX 1 0 ∧ q.1.2 = capY 1 0 ∧
          |q.2 - (capH 1 0 + -(1 / 2))| ≤ 1 / 4) ∨
        (τ true = l ∧ (q.1.1 : ℝ) = capX 1 1 ∧ q.1.2 = capY 1 1 ∧
          |q.2 - (capH 1 1 + -(1 / 2))| ≤ 1 / 4) := by
  rw [lowCapTangle, mem_ribbonTangle_ends]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The right cap alone, lowered by `1 / 2`, is isotopic to the right cap. -/
theorem isotopic_lowCapTangle (τ : Bool → L) : (rightCapTangle τ).IsotopicB (lowCapTangle τ) :=
  isotopic_ribbonTangle_height_add_const _ _ _

/-- A point lies in a set of the thickened strip raised by `1` when the point below it at
distance `1` lies in the set. -/
theorem mem_image_height_add_one {A : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (id : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (fun h : ℝ => h + 1) '' A ↔
      (q.1, q.2 - 1) ∈ A := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro h
    exact ⟨(q.1, q.2 - 1), h, by simp⟩

/-- **The stack of the left cap above the right cap.**  The stack of the left cap alone above
the lowered right cap is isotopic to the two caps, the left one raised by `3 / 2` and the right
one lowered by `1 / 2`; the ends keep their labels. -/
theorem isotopic_stack_leftCapTangle (σ : Fin 2 → Bool → L) :
    ((leftCapTangle (σ 0)).stack (lowCapTangle (σ 1))).IsotopicB
      (ribbonTangle capX capY (fun j t => capH j t + (![3 / 2, -(1 / 2)] : Fin 2 → ℝ) j)
        (isRibbonFamily_cap_add _) σ) := by
  refine StatedTangle.isotopic_stack_of_le (fun p hp => ?_) (fun q hq => ?_)
    (Prod.ext (Set.ext fun q => ?_) (funext fun l => Set.ext fun q => ?_))
  · obtain ⟨t, ht, -, -, h3⟩ := (mem_leftCapTangle_bands _ p).1 hp
    rw [capH_zero] at h3
    have h4 := (abs_le.1 h3).1
    linarith [ht.2]
  · obtain ⟨t, ht, -, -, h3⟩ := (mem_lowCapTangle_bands _ q).1 hq
    rw [capH_one] at h3
    have h4 := (abs_le.1 h3).2
    linarith [ht.2]
  · show q ∈ (ribbonTangle capX capY _ (isRibbonFamily_cap_add _) σ).1.1 ↔ _
    rw [mem_ribbonTangle_bands, Fin.exists_fin_two, mem_union, mem_image_height_add_one,
      Prod.map_id, image_id, mem_leftCapTangle_bands, mem_lowCapTangle_bands]
    refine or_congr (exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_) Iff.rfl
    have e : q.2 - (capH 0 t + (![3 / 2, -(1 / 2)] : Fin 2 → ℝ) 0) =
        q.2 - 1 - (capH 0 t + 1 / 2) := by
      show q.2 - (capH 0 t + 3 / 2) = _
      ring
    rw [e]
  · show q ∈ (ribbonTangle capX capY _ (isRibbonFamily_cap_add _) σ).1.2 l ↔ _
    rw [mem_ribbonTangle_ends, Fin.exists_fin_two, mem_union, mem_image_height_add_one,
      Prod.map_id, image_id, mem_leftCapTangle_ends, mem_lowCapTangle_ends]
    refine or_congr (or_congr (and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_) (and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_)) Iff.rfl
    · have e : q.2 - (capH 0 0 + (![3 / 2, -(1 / 2)] : Fin 2 → ℝ) 0) =
          q.2 - 1 - (capH 0 0 + 1 / 2) := by
        show q.2 - (capH 0 0 + 3 / 2) = _
        ring
      rw [e]
    · have e : q.2 - (capH 0 1 + (![3 / 2, -(1 / 2)] : Fin 2 → ℝ) 0) =
          q.2 - 1 - (capH 0 1 + 1 / 2) := by
        show q.2 - (capH 0 1 + 3 / 2) = _
        ring
      rw [e]

/-! ### The values -/

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The left cap alone with the states `-` and `+`.**  In the stated skein algebra of the
bigon the class of the left cap alone with the state `-` on its higher and the state `+` on its
lower end is `-r⁻⁵`, that is `-q^(-5/2)`. -/
theorem mk_leftCapTangle_neg_pos (τ : Bool → ℤˣ) (h0 : τ false = -1) (h1 : τ true = 1) :
    StatedSkein.mk orientation R r (leftCapTangle τ) =
      -((((r ^ 5)⁻¹ : Rˣ) : R) • (1 : StatedSkein orientation R r)) := by
  have hψ : IsOrientedHalfDisc orientation (leftChart 8 0) :=
    isOrientedHalfDisc_leftChart (by norm_num) 0
  rw [StatedSkein.one_def]
  refine StatedSkein.mk_image_returnArc_neg_pos R r hψ (injective_leftChart (by norm_num) 0)
    ?_ ?_
  · ext q
    rw [mem_leftCapTangle_bands, ← mem_image_prodMap_sub_iff _ (1 / 2),
      mem_image_leftChart_returnArc]
    refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    have e : q.2 - (capH 0 t + 1 / 2) = q.2 - 1 / 2 - capH 0 t := by ring
    rw [e]
  · funext l
    ext q
    rw [mem_leftCapTangle_ends]
    simp only [addEnds, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_or]
    rw [← mem_image_prodMap_sub_iff _ (1 / 2) upperEnd,
      ← mem_image_prodMap_sub_iff _ (1 / 2) lowerEnd, mem_image_leftChart_upperEnd,
      mem_image_leftChart_lowerEnd, h0, h1]
    have ea : q.2 - (capH 0 0 + 1 / 2) = q.2 - 1 / 2 - 1 / 2 := by
      rw [capH_zero]
      ring
    have eb : q.2 - (capH 0 1 + 1 / 2) = q.2 - 1 / 2 + 1 / 2 := by
      rw [capH_zero]
      ring
    have ex0 : capX 0 0 = 0 := by
      rw [capX_zero]
      norm_num
    have ex1 : capX 0 1 = 0 := by
      rw [capX_zero]
      norm_num
    have ey0 : capY 0 0 = -8 := by
      rw [capY_apply]
      norm_num
    have ey1 : capY 0 1 = 8 := by
      rw [capY_apply]
      norm_num
    rw [ea, eb, ex0, ex1, ey0, ey1]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.2, h.1⟩
    · rintro (h | h)
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.2, h.1⟩

/-- **The two caps with the states `-` and `+` on the left cap.**  When the higher end of the
left cap has the state `-` and its lower end the state `+`, the class of the two caps of the
bigon is `-r⁻⁵`, that is `-q^(-5/2)`, times the class of the right cap: the two caps are the
product of the left cap alone and the right cap alone. -/
theorem mk_capTangle_neg_pos (σ : Fin 2 → Bool → ℤˣ) (h0 : σ 0 false = -1) (h1 : σ 0 true = 1) :
    StatedSkein.mk orientation R r (capTangle σ) =
      -((((r ^ 5)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r (rightCapTangle (σ 1))) := by
  have key := congrArg (fun x => x * StatedSkein.mk orientation R r (lowCapTangle (σ 1)))
    (mk_leftCapTangle_neg_pos R r (σ 0) h0 h1)
  simp only [neg_mul, smul_mul_assoc, one_mul] at key
  rw [StatedSkein.mk_mul_mk, StatedSkein.mk_eq_of_isotopic (isotopic_stack_leftCapTangle σ),
    StatedSkein.mk_eq_of_isotopic (isotopic_capTangle_add _ σ),
    ← StatedSkein.mk_eq_of_isotopic (isotopic_lowCapTangle (σ 1))] at key
  exact key

/-- **The reflected trivial arc with the states `-` and `+`.**  In the stated skein algebra of
the bigon the class of the reflected trivial arc at the left edge, whose ends are in negative
order, with the state `-` on its higher end, over `(0, 1)`, and the state `+` on its lower end,
over `(0, 0)`, is `r`, that is `q^(1/2)`: it is `-q³` times the value `-q^(-5/2)` of the trivial
arc with the same states on its higher and on its lower end. -/
theorem mk_reflectedCapTangle_neg_pos (τ : Bool → ℤˣ) (h0 : τ false = 1) (h1 : τ true = -1) :
    StatedSkein.mk orientation R r (reflectedCapTangle τ) =
      (r : R) • (1 : StatedSkein orientation R r) := by
  have hτ : τ = fun b => bif b then (-1 : ℤˣ) else 1 := by
    funext b
    cases b
    · exact h0
    · exact h1
  have hY₂ : StatedSkein.mk orientation R r
      (rightCapTangle (zeroLabels (endLabels ![(1 : ℤˣ), -1] ![-1, 1]) 1)) =
      ((r⁻¹ : Rˣ) : R) • (1 : StatedSkein orientation R r) := by
    have key : StatedTangle.IsTrivialArcUnion orientation (1 : ℤˣ) (-1)
        (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ)
        (rightCapTangle (zeroLabels (endLabels ![(1 : ℤˣ), -1] ![-1, 1]) 1)) :=
      isTrivialArcUnion_rightCapTangle _
    rw [StatedSkein.mk_trivialArc key, StatedSkein.one_def]
  rw [hτ, mk_reflectedCapTangle R r 1 (-1), mk_capTangle_neg_pos R r _ rfl rfl,
    mk_capTangle_neg_pos R r _ rfl rfl, mk_rightCapTangle_neg_pos R r _ rfl rfl, hY₂,
    mk_returnCapTangle_neg_pos R r _ rfl rfl]
  have e2 : (((r ^ 2)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have e5 : (((r ^ 5)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 5 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [e2, e5, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  simp only [smul_smul, ← neg_smul, ← sub_smul, ← add_smul]
  congr 1
  linear_combination (((r⁻¹ : Rˣ) : R) ^ 7 * (((r : R) * ((r⁻¹ : Rˣ) : R)) ^ 2 +
    (r : R) * ((r⁻¹ : Rˣ) : R) + 1) + (r : R) * (((r : R) * ((r⁻¹ : Rˣ) : R)) ^ 5 +
    ((r : R) * ((r⁻¹ : Rˣ) : R)) ^ 4 + ((r : R) * ((r⁻¹ : Rˣ) : R)) ^ 3 +
    ((r : R) * ((r⁻¹ : Rˣ) : R)) ^ 2 + (r : R) * ((r⁻¹ : Rˣ) : R) + 1)) * Units.mul_inv r

end Bigon

end Skein
