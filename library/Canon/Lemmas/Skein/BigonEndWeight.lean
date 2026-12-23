/-
End weights on the stated skein module of the strip, and what they tell apart in its tensor
square.
-/
import Canon.Lemmas.Skein.BigonArcs
import Canon.Lemmas.Skein.GaugedEndWeight
import Canon.Lemmas.Skein.PuncturedEndWeight
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# End weights of the strip and the order of the two halves

The strip `[0, 1] × ℝ` has two boundary edges.  Over a ring with `3 = 0` and for a unit `r` with
`r² = -1` the gauged end weights are linear forms on the stated skein module of the strip; two of
them, for equal and for opposite signs of the two edges, take the values `r⁻¹ (s - t)` and
`s + t` on a single arc across the strip with the states `s` on the left and `t` on the right.
They are enough to tell tensors of single arcs apart, with no knowledge of the structure of the
skein module.  This is used to show what a decomposition along the two halves of the strip
cannot be: it cannot send a single arc to itself in the first factor, the two halves cannot be
taken in the other order, and the sum over the states on the cut cannot be left out.

## Main statements

* `Skein.Bigon.endWeightForm`, `Skein.Bigon.endWeightForm_one_one_mk`,
  `Skein.Bigon.endWeightForm_one_neg_one_mk`: the two linear forms and their values on single
  arcs.
* `Skein.Bigon.triangularDecomposition_mk_levelTangle_swap`: a decomposition along the halves
  taken in the other order sends parallel arcs to the sum of the tensors of the right and of the
  left pieces, in this order.
* `Skein.Bigon.tprod_mk_one_ne`: the tensor `α₊₋ ⊗ 1` is not `α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`.
* `Skein.Bigon.stateSum_swap_apply_mk_ne`, `Skein.Bigon.stateSum_swap_apply_mk_flat_ne`: a
  decomposition along the halves taken in the other order does not send `α₊₋` to
  `α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`.
* `Skein.Bigon.exists_lift_apply_mk_flat_ne`: nor does a homomorphism that sends every
  transverse tangle to the tensor of the two pieces of one of its lifts, with no sum over the
  states on the cut.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set

noncomputable section

namespace Skein

namespace Bigon

open PuncturedHalfPlane (signRoot signRoot_sq_mul signRoot_one signRoot_neg_one)

/-- A gauge of the ends of the strip `[0, 1] × ℝ`: the gauged height of a point at the height `t`
is `arctan t` over the left edge and `4 + arctan t` over the right edge, so all the ends over
the left edge are below all the ends over the right edge; the signs of the left and of the right
edge are `sL` and `sR`. -/
def endGauge (sL sR : ℤˣ) :
    EndGauge (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) where
  height p := 4 * (p.1.1 : ℝ) + Real.arctan p.2
  sign z := if (z.1 : ℝ) = 1 then sR else sL
  continuousOn_height :=
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).add
      (Real.continuous_arctan.comp continuous_snd)).continuousOn
  height_lt_iff := by
    intro x hx y hy hcc t u
    have hy' : y ∈ connectedComponentIn
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x := by
      rw [hcc]
      exact mem_connectedComponentIn hy
    rw [connectedComponentIn_boundary_strip hx] at hy'
    have hxy : (y.1 : ℝ) = (x.1 : ℝ) := hy'
    change 4 * (x.1 : ℝ) + Real.arctan t < 4 * (y.1 : ℝ) + Real.arctan u ↔ t < u
    rw [hxy, add_lt_add_iff_left, Real.arctan_lt_arctan_iff]
  height_ne := by
    intro x hx y hy hcc t u
    change 4 * (x.1 : ℝ) + Real.arctan t ≠ 4 * (y.1 : ℝ) + Real.arctan u
    have b1 := Real.neg_pi_div_two_lt_arctan t
    have b2 := Real.arctan_lt_pi_div_two t
    have b3 := Real.neg_pi_div_two_lt_arctan u
    have b4 := Real.arctan_lt_pi_div_two u
    have b5 := Real.pi_le_four
    intro e
    apply hcc
    rw [connectedComponentIn_boundary_strip hx, connectedComponentIn_boundary_strip hy]
    rcases (mem_boundary_strip_iff x).1 hx with hx0 | hx1 <;>
      rcases (mem_boundary_strip_iff y).1 hy with hy0 | hy1
    · rw [hx0, hy0]
    · exfalso
      rw [hx0, hy1] at e
      linarith
    · exfalso
      rw [hx1, hy0] at e
      linarith
    · rw [hx1, hy1]
  sign_eq := by
    intro x hx y hy hcc
    have hy' : y ∈ connectedComponentIn
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x := by
      rw [hcc]
      exact mem_connectedComponentIn hy
    rw [connectedComponentIn_boundary_strip hx] at hy'
    have hxy : (y.1 : ℝ) = (x.1 : ℝ) := hy'
    show (if (x.1 : ℝ) = 1 then sR else sL) = if (y.1 : ℝ) = 1 then sR else sL
    rw [hxy]

variable {R : Type*} [CommRing R]

/-- The sign of the left edge. -/
theorem endGauge_sign_of_left (sL sR : ℤˣ) {z : Icc (0 : ℝ) 1 × ℝ} (hz : (z.1 : ℝ) = 0) :
    (endGauge sL sR).sign z = sL := by
  show (if (z.1 : ℝ) = 1 then sR else sL) = sL
  rw [if_neg (by rw [hz]; norm_num)]

/-- The sign of the right edge. -/
theorem endGauge_sign_of_right (sL sR : ℤˣ) {z : Icc (0 : ℝ) 1 × ℝ} (hz : (z.1 : ℝ) = 1) :
    (endGauge sL sR).sign z = sR :=
  if_pos hz

/-- **The gauged end weight of a single arc across the strip.**  The left end is the lower one
for the gauge, so the weight is the constant times the difference of the gauged labels of the
left and of the right end, times the factors of the two edges. -/
theorem gaugedEndWeight_levelTangle_one (sL sR : ℤˣ) (ρ : ℤˣ → R) (c₀ : R) {y hl hr : Fin 1 → ℝ}
    (hy : Function.Injective y) (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|) (σ : Fin 1 → Bool → ℤˣ) :
    (levelTangle y hl hr hy hL hR σ).gaugedEndWeight (endGauge sL sR) ρ c₀ =
      ρ sL * ρ sR *
        (c₀ * ((((sL * σ 0 false : ℤˣ) : ℤ) : R) - (((sR * σ 0 true : ℤˣ) : ℤ) : R))) := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [StatedTangle.gaugedEndWeight_eq (endGauge sL sR) ρ c₀ _
    (isTangleParam_levelBand hy hL hR _) rfl rfl]
  have x0 : (((path (y 0) 0).1 : Icc (0 : ℝ) 1) : ℝ) = 0 := path_fst_coe _ hI0
  have x1 : (((path (y 0) 1).1 : Icc (0 : ℝ) 1) : ℝ) = 1 := path_fst_coe _ hI1
  have sg0 : (endGauge sL sR).sign (path (y 0) 0) = sL := endGauge_sign_of_left sL sR x0
  have sg1 : (endGauge sL sR).sign (path (y 0) 1) = sR := endGauge_sign_of_right sL sR x1
  have h0 : ∀ t : ℝ, (endGauge sL sR).height (path (y 0) 0, t) = Real.arctan t := fun t => by
    show 4 * (((path (y 0) 0).1 : Icc (0 : ℝ) 1) : ℝ) + Real.arctan t = Real.arctan t
    rw [x0]
    ring
  have h1 : ∀ t : ℝ, (endGauge sL sR).height (path (y 0) 1, t) = 4 + Real.arctan t := fun t => by
    show 4 * (((path (y 0) 1).1 : Icc (0 : ℝ) 1) : ℝ) + Real.arctan t = 4 + Real.arctan t
    rw [x1]
    ring
  rw [EndGauge.paramWeight, EndGauge.endFactor, Fintype.prod_prod_type, Fin.prod_univ_one,
    Fintype.prod_bool, EndWeight.weight_succ _ _ _ (fun e => e.1.elim0), EndWeight.weight_zero]
  simp only [EndGauge.endHeight, EndGauge.endLabel, levelBand, verticalBand, endParam,
    cond_true, cond_false, mul_zero, add_zero, mul_one, sg0, sg1, h0, h1]
  have b1 := Real.arctan_lt_pi_div_two (hl 0)
  have b2 := Real.neg_pi_div_two_lt_arctan (hl 0 + (hr 0 - hl 0))
  have b3 := Real.pi_le_four
  have e1 : SignType.sign (4 + Real.arctan (hl 0 + (hr 0 - hl 0)) - Real.arctan (hl 0)) = 1 :=
    sign_pos (by linarith)
  rw [e1]
  simp only [SignType.coe_one, Int.cast_one, mul_one]
  ring

/-! ### The linear forms on the stated skein module -/

variable {r : Rˣ} (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))

/-- **The end weights of the strip as linear forms on its stated skein module**, over a ring with
`3 = 0` and for a unit `r` with `r² = -1`: the gauged end weight for the gauge
`Skein.Bigon.endGauge sL sR`. -/
def endWeightForm (sL sR : ℤˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    StatedSkein o R r →ₗ[R] R :=
  StatedSkein.gaugedEndWeightFunctional o (endGauge sL sR) (signRoot r) (signRoot_sq_mul hr) r
    h3 hr

/-- The end weights of the unit, the class of the empty tangle, are `1`. -/
theorem endWeightForm_one (sL sR : ℤˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    endWeightForm o sL sR h3 hr 1 = 1 := by
  rw [StatedSkein.one_def, endWeightForm, StatedSkein.gaugedEndWeightFunctional_mk]
  exact StatedTangle.gaugedEndWeight_eq_one _ _ _ _ fun _ => rfl

/-- The end weights of a single arc across the strip with the states `σ 0 false` on the left and
`σ 0 true` on the right. -/
theorem endWeightForm_mk_levelTangle_one (sL sR : ℤˣ) (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) {y hl hr' : Fin 1 → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr' i - hr' j|)
    (σ : Fin 1 → Bool → ℤˣ) :
    endWeightForm o sL sR h3 hr (StatedSkein.mk o R r (levelTangle y hl hr' hy hL hR σ)) =
      signRoot r sL * signRoot r sR * (((r⁻¹ : Rˣ) : R) *
        ((((sL * σ 0 false : ℤˣ) : ℤ) : R) - (((sR * σ 0 true : ℤˣ) : ℤ) : R))) := by
  rw [endWeightForm, StatedSkein.gaugedEndWeightFunctional_mk, gaugedEndWeight_levelTangle_one]

/-! ### Two linear forms on a tensor square -/

omit o in
/-- Two linear forms on a module give a linear form on its tensor square indexed by `Fin 2`: the
product of the first form of the first factor and of the second form of the second factor. -/
theorem exists_linearMap_tprod_pair_mul {A : Type*} [AddCommGroup A] [Module R A]
    (w₁ w₂ : A →ₗ[R] R) :
    ∃ Λ : (⨂[R] _ : Fin 2, A) →ₗ[R] R,
      ∀ x y, Λ (PiTensorProduct.tprod R ![x, y]) = w₁ x * w₂ y := by
  let m : MultilinearMap R (fun _ : Fin 2 => A) R :=
    { toFun := fun f => w₁ (f 0) * w₂ (f 1)
      map_update_add' := fun f i x y => by
        revert i
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · simp [add_mul]
        · simp [mul_add]
      map_update_smul' := fun f i c x => by
        revert i
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · simp [mul_assoc]
        · simp [mul_left_comm] }
  refine ⟨PiTensorProduct.lift m, fun x y => ?_⟩
  rw [PiTensorProduct.lift.tprod]
  rfl

/-! ### The decomposition with the two halves exchanged -/

variable {n : ℕ} {χ : Fin 2 → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}

omit o in
/-- Lifts along the two halves taken in the other order are the lifts along the two halves, with
the two pieces exchanged. -/
theorem isFaceLift_swap_iff {L : Type*}
    (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
    (T₀ : Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) :
    StatedTangle.IsFaceLift (fun i => χ (1 - i)) T T₀ ↔
      StatedTangle.IsFaceLift χ T fun i => T₀ (1 - i) := by
  have hinv : ∀ i : Fin 2, 1 - (1 - i) = i := by decide
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun f => ?_, fun f l p hp => ?_, fun f g l p q hpq hh => ?_⟩
    · have := h1 (1 - f)
      simp only [hinv] at this
      exact this
    · have := h2 (1 - f) l p
      simp only [hinv] at this
      exact this hp
    · have := h3 (1 - f) (1 - g) l p q
      simp only [hinv] at this
      exact this hpq hh
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun f => ?_, fun f l p hp => ?_, fun f g l p q hpq hh => ?_⟩
    · have := h1 (1 - f)
      simp only [hinv] at this
      exact this
    · have := h2 (1 - f) l p hp
      simp only [hinv] at this
      exact this
    · have := h3 (1 - f) (1 - g) l p q hpq hh
      simp only [hinv] at this
      exact this

/-- **The decomposition of parallel arcs with the two halves exchanged.**  A decomposition of
the stated skein algebra of the strip along its two halves taken in the other order, the right
half first, sends the class of parallel arcs to the sum, over the labels on the middle line, of
the tensor products of the classes of the right and of the left halves, in this order. -/
theorem triangularDecomposition_mk_levelTangle_swap
    (R : Type*) [CommRing R] (r : Rˣ)
    (Δ : StatedSkein o R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein o R r)
    (hΔ : IsTriangularDecomposition.StateSum (fun i => χ (1 - i)) Δ)
    (hχ : ∀ i p, (((χ i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2) ∧ (χ i p).2 = p.2)
    {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|)
    (η μ : Fin n → ℤˣ) :
    Δ (StatedSkein.mk o R r (levelTangle y hl hr hy hL hR (endLabels η μ))) =
      ∑ ν : Fin n → ℤˣ, PiTensorProduct.tprod R
        ![StatedSkein.mk o R r (levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)),
          StatedSkein.mk o R r (levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν))] := by
  classical
  rw [hΔ.2 _ ((isVerticallyTransverse_midLine_levelTangle hy hL hR hM
      _).isJointlyVerticallyTransverse
      fun e => image_connectedComponentIn_eq_midLine hχ (f := 1 - e.1.1) e.2.1 e.2.2)]
  set G : (Fin n → ℤˣ) → Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ :=
    fun ν => ![levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ),
      levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν)] with hG
  have hGinj : Function.Injective G := by
    intro ν ν' h
    exact levelTangle_right_injective hy hL hM η (congrFun h 1)
  have hset : IsTriangularDecomposition.lifts (fun i => χ (1 - i))
      (levelTangle y hl hr hy hL hR (endLabels η μ)) = range G := by
    ext T₀
    rw [IsTriangularDecomposition.lifts, mem_ofPred_eq, isFaceLift_swap_iff,
      isFaceLift_levelTangle_iff hχ hy hL hR hM, mem_range]
    constructor
    · rintro ⟨ν, h⟩
      refine ⟨ν, funext fun i => ?_⟩
      revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · exact (congrFun h 1).symm
      · exact (congrFun h 0).symm
    · rintro ⟨ν, rfl⟩
      refine ⟨ν, funext fun i => ?_⟩
      revert i
      exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [hset, finsum_mem_range hGinj, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  funext f
  revert f
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-! ### Single arcs: what the end weights tell apart -/

section Single

variable {y hl hr : Fin 1 → ℝ} (hy : Function.Injective y)
  (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
  (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|)

/-- The end weight for equal signs of the two edges, on a single arc with the states `s`, `t`:
`r⁻¹ (s - t)`. -/
theorem endWeightForm_one_one_mk (h3 : (3 : R) = 0) (hr' : (r : R) ^ 2 = -1) (s t : ℤˣ) :
    endWeightForm o 1 1 h3 hr'
        (StatedSkein.mk o R r (levelTangle y hl hr hy hL hR (endLabels ![s] ![t]))) =
      ((r⁻¹ : Rˣ) : R) * ((((s : ℤˣ) : ℤ) : R) - (((t : ℤˣ) : ℤ) : R)) := by
  rw [endWeightForm_mk_levelTangle_one, signRoot_one]
  simp [endLabels]

/-- The end weight for opposite signs of the two edges, on a single arc with the states `s`,
`t`: `s + t`. -/
theorem endWeightForm_one_neg_one_mk (h3 : (3 : R) = 0) (hr' : (r : R) ^ 2 = -1) (s t : ℤˣ) :
    endWeightForm o 1 (-1) h3 hr'
        (StatedSkein.mk o R r (levelTangle y hl hr hy hL hR (endLabels ![s] ![t]))) =
      (((s : ℤˣ) : ℤ) : R) + (((t : ℤˣ) : ℤ) : R) := by
  rw [endWeightForm_mk_levelTangle_one, signRoot_one, signRoot_neg_one]
  simp [endLabels]

omit hM in
/-- **A single arc is not a scalar in the first factor.**  Over a non-trivial ring with `3 = 0`
and for a unit `r` with `r² = -1`, the tensor `α₊₋ ⊗ 1` is not the sum
`α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋` of the tensors of single arcs with these states, whatever the levels and
the heights of the arcs: the end weight for equal signs of the two edges, applied to both
factors, tells them apart. -/
theorem tprod_mk_one_ne [Nontrivial R] (h3 : (3 : R) = 0) (hr' : (r : R) ^ 2 = -1)
    {y₁ l₁ r₁ y₂ l₂ r₂ : Fin 1 → ℝ} (hy₁ : Function.Injective y₁)
    (hL₁ : ∀ i j, i ≠ j → 1 ≤ |l₁ i - l₁ j|) (hR₁ : ∀ i j, i ≠ j → 1 ≤ |r₁ i - r₁ j|)
    (hy₂ : Function.Injective y₂)
    (hL₂ : ∀ i j, i ≠ j → 1 ≤ |l₂ i - l₂ j|) (hR₂ : ∀ i j, i ≠ j → 1 ≤ |r₂ i - r₂ j|) :
    PiTensorProduct.tprod R
        ![StatedSkein.mk o R r (levelTangle y hl hr hy hL hR (endLabels ![1] ![-1])), 1] ≠
      PiTensorProduct.tprod R
          ![StatedSkein.mk o R r (levelTangle y₁ l₁ r₁ hy₁ hL₁ hR₁ (endLabels ![1] ![1])),
            StatedSkein.mk o R r (levelTangle y₂ l₂ r₂ hy₂ hL₂ hR₂ (endLabels ![1] ![-1]))] +
        PiTensorProduct.tprod R
          ![StatedSkein.mk o R r (levelTangle y₁ l₁ r₁ hy₁ hL₁ hR₁ (endLabels ![1] ![-1])),
            StatedSkein.mk o R r
              (levelTangle y₂ l₂ r₂ hy₂ hL₂ hR₂ (endLabels ![-1] ![-1]))] := by
  intro h
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_tprod_pair_mul (endWeightForm (r := r) o 1 1 h3 hr')
    (endWeightForm (r := r) o 1 1 h3 hr')
  have h1 := congrArg Λ h
  rw [map_add, hΛ, hΛ, hΛ, endWeightForm_one] at h1
  simp only [endWeightForm_one_one_mk, Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg, sub_self, mul_zero, zero_mul, add_zero, mul_one] at h1
  have h2 : ((r⁻¹ : Rˣ) : R) = 0 := by linear_combination ((r⁻¹ : Rˣ) : R) * h3 - h1
  exact (r⁻¹).isUnit.ne_zero h2

/-- **The two halves cannot be exchanged.**  Over a non-trivial ring with `3 = 0` and for a unit
`r` with `r² = -1`, a decomposition of the stated skein algebra of the strip along its two
halves taken in the other order, the right half first, does not send the single arc `α₊₋` to
`α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`, the left halves first: it sends it to `α₊₋ ⊗ α₊₊ + α₋₋ ⊗ α₊₋`, and the
end weights for equal and for opposite signs of the two edges, applied to the first and to the
second factor, tell the two sums apart. -/
theorem stateSum_swap_apply_mk_ne [Nontrivial R] (h3 : (3 : R) = 0) (hr' : (r : R) ^ 2 = -1)
    (Δ : StatedSkein o R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein o R r)
    (hΔ : IsTriangularDecomposition.StateSum (fun i => χ (1 - i)) Δ)
    (hχ : ∀ i p, (((χ i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2) ∧ (χ i p).2 = p.2) :
    Δ (StatedSkein.mk o R r (levelTangle y hl hr hy hL hR (endLabels ![1] ![-1]))) ≠
      PiTensorProduct.tprod R
          ![StatedSkein.mk o R r
              (levelTangle y hl (midHeights hl hr) hy hL hM (endLabels ![1] ![1])),
            StatedSkein.mk o R r
              (levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ![1] ![-1]))] +
        PiTensorProduct.tprod R
          ![StatedSkein.mk o R r
              (levelTangle y hl (midHeights hl hr) hy hL hM (endLabels ![1] ![-1])),
            StatedSkein.mk o R r
              (levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ![-1] ![-1]))] := by
  intro h
  have hc : ∀ u : ℤˣ, (uniqueElim u : Fin 1 → ℤˣ) = ![u] := fun u => funext fun j => by
    simp [Matrix.cons_val_fin_one, uniqueElim_const]
  rw [triangularDecomposition_mk_levelTangle_swap o R r Δ hΔ hχ hy hL hR hM,
    ← (Equiv.funUnique (Fin 1) ℤˣ).symm.sum_comp, UnitsInt.univ,
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simp only [Equiv.funUnique_symm_apply, hc] at h
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_tprod_pair_mul (endWeightForm (r := r) o 1 1 h3 hr')
    (endWeightForm (r := r) o 1 (-1) h3 hr')
  have h1 := congrArg Λ h
  rw [map_add, map_add, hΛ, hΛ, hΛ, hΛ] at h1
  simp only [endWeightForm_one_one_mk, endWeightForm_one_neg_one_mk, Units.val_one,
    Units.val_neg, Int.cast_one, Int.cast_neg, sub_self, mul_zero, add_zero, zero_add,
    add_neg_cancel] at h1
  have h2 : ((r⁻¹ : Rˣ) : R) = 0 := by
    linear_combination (3 * ((r⁻¹ : Rˣ) : R)) * h3 - h1
  exact (r⁻¹).isUnit.ne_zero h2

end Single

/-! ### The single flat arc -/

section Flat

variable (hy : Function.Injective (flat 1)) (hS : ∀ i j, i ≠ j → 1 ≤ |flat 1 i - flat 1 j|)

/-- **The two halves cannot be exchanged: the single flat arc.**  For the single arc at the
level and at the height `0`, whose two halves are this arc again: over a non-trivial ring with
`3 = 0` and for a unit `r` with `r² = -1`, a decomposition of the stated skein algebra of the
strip along its two halves taken in the other order does not send `α₊₋` to
`α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`. -/
theorem stateSum_swap_apply_mk_flat_ne [Nontrivial R] (h3 : (3 : R) = 0)
    (hr' : (r : R) ^ 2 = -1)
    (Δ : StatedSkein o R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein o R r)
    (hΔ : IsTriangularDecomposition.StateSum (fun i => χ (1 - i)) Δ)
    (hχ : ∀ i p, (((χ i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2) ∧ (χ i p).2 = p.2) :
    Δ (StatedSkein.mk o R r
        (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS (endLabels ![1] ![-1]))) ≠
      PiTensorProduct.tprod R
          ![StatedSkein.mk o R r
              (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS (endLabels ![1] ![1])),
            StatedSkein.mk o R r
              (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS (endLabels ![1] ![-1]))] +
        PiTensorProduct.tprod R
          ![StatedSkein.mk o R r
              (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS (endLabels ![1] ![-1])),
            StatedSkein.mk o R r
              (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS (endLabels ![-1] ![-1]))] := by
  have hmid : midHeights (flat 1) (flat 1) = flat 1 := funext fun j => by simp [midHeights]
  have hM : ∀ i j : Fin 1, i ≠ j →
      1 ≤ |midHeights (flat 1) (flat 1) i - midHeights (flat 1) (flat 1) j| := by
    rw [hmid]
    exact hS
  have key := stateSum_swap_apply_mk_ne o hy hS hS hM h3 hr' Δ hΔ hχ
  simp only [levelTangle_congr hy hS hM hS hS rfl hmid,
    levelTangle_congr hy hM hS hS hS hmid rfl] at key
  exact key

/-- **One lift is not the state sum.**  Over a non-trivial ring with `3 = 0` and for a unit `r`
with `r² = -1`, let an algebra homomorphism from the stated skein algebra of the strip to its
tensor square send the class of every stated tangle that is vertically transverse to the cut to
the tensor product of the classes of the two pieces of one of its lifts to the two halves.  Then
it does not send the single flat arc `α₊₋` to `α₊₊ ⊗ α₊₋ + α₊₋ ⊗ α₋₋`: the lifts of the arc are
the two pairs `α₊₊`, `α₊₋` and `α₊₋`, `α₋₋`, and the end weights for equal and for opposite signs
of the two edges, applied to the two factors in one order or in the other, tell each of the two
terms from their sum. -/
theorem exists_lift_apply_mk_flat_ne [Nontrivial R] (h3 : (3 : R) = 0)
    (hr' : (r : R) ^ 2 = -1)
    (Δ : StatedSkein o R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein o R r)
    (hχ : ∀ i p, (((χ i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2) ∧ (χ i p).2 = p.2)
    (hΔ : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      T.IsJointlyVerticallyTransverse
          (fun e : {e : Fin 2 × (Icc (0 : ℝ) 1 × ℝ) //
              e.2 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
                χ e.1 e.2 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)} =>
            χ e.1.1 ''
              connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) e.1.2) →
        ∃ T₀ ∈ IsTriangularDecomposition.lifts χ T,
          Δ (StatedSkein.mk o R r T) =
            PiTensorProduct.tprod R fun f => StatedSkein.mk o R r (T₀ f)) :
    Δ (StatedSkein.mk o R r
        (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS (endLabels ![1] ![-1]))) ≠
      PiTensorProduct.tprod R
          ![StatedSkein.mk o R r
              (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS (endLabels ![1] ![1])),
            StatedSkein.mk o R r
              (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS (endLabels ![1] ![-1]))] +
        PiTensorProduct.tprod R
          ![StatedSkein.mk o R r
              (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS (endLabels ![1] ![-1])),
            StatedSkein.mk o R r
              (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS (endLabels ![-1] ![-1]))] := by
  intro h
  have hmid : midHeights (flat 1) (flat 1) = flat 1 := funext fun j => by simp [midHeights]
  have hM : ∀ i j : Fin 1, i ≠ j →
      1 ≤ |midHeights (flat 1) (flat 1) i - midHeights (flat 1) (flat 1) j| := by
    rw [hmid]
    exact hS
  obtain ⟨T₀, hT₀, hval⟩ := hΔ _
    ((isVerticallyTransverse_midLine_levelTangle hy hS hS hM
      (endLabels ![1] ![-1])).isJointlyVerticallyTransverse
      fun e => image_connectedComponentIn_eq_midLine hχ e.2.1 e.2.2)
  rw [IsTriangularDecomposition.lifts, mem_ofPred_eq,
    isFaceLift_levelTangle_iff hχ hy hS hS hM] at hT₀
  obtain ⟨ν, rfl⟩ := hT₀
  have hfun : (fun f : Fin 2 => StatedSkein.mk o R r
      ((![levelTangle (flat 1) (flat 1) (midHeights (flat 1) (flat 1)) hy hS hM
          (endLabels ![1] ν),
        levelTangle (flat 1) (midHeights (flat 1) (flat 1)) (flat 1) hy hM hS
          (endLabels ν ![-1])] : Fin 2 → _) f)) =
      ![StatedSkein.mk o R r (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS
          (endLabels ![1] ν)),
        StatedSkein.mk o R r (levelTangle (flat 1) (flat 1) (flat 1) hy hS hS
          (endLabels ν ![-1]))] := by
    funext f
    revert f
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact congrArg _ (levelTangle_congr hy hS hM hS hS rfl hmid _)
    · exact congrArg _ (levelTangle_congr hy hM hS hS hS hmid rfl _)
  rw [hval, hfun] at h
  have hν : ν = ![ν 0] := funext fun j => by
    rw [Subsingleton.elim j 0]
    rfl
  rcases Int.units_eq_one_or (ν 0) with h1 | h1
  · rw [hν, h1] at h
    obtain ⟨Λ, hΛ⟩ := exists_linearMap_tprod_pair_mul (endWeightForm (r := r) o 1 1 h3 hr')
      (endWeightForm (r := r) o 1 (-1) h3 hr')
    have h2 := congrArg Λ h
    simp only [map_add, hΛ] at h2
    simp only [endWeightForm_one_one_mk, endWeightForm_one_neg_one_mk, Units.val_one,
      Units.val_neg, Int.cast_one, Int.cast_neg] at h2
    have h4 : ((r⁻¹ : Rˣ) : R) = 0 := by linear_combination h2 - ((r⁻¹ : Rˣ) : R) * h3
    exact (r⁻¹).isUnit.ne_zero h4
  · rw [hν, h1] at h
    obtain ⟨Λ, hΛ⟩ := exists_linearMap_tprod_pair_mul (endWeightForm (r := r) o 1 (-1) h3 hr')
      (endWeightForm (r := r) o 1 1 h3 hr')
    have h2 := congrArg Λ h
    simp only [map_add, hΛ] at h2
    simp only [endWeightForm_one_one_mk, endWeightForm_one_neg_one_mk, Units.val_one,
      Units.val_neg, Int.cast_one, Int.cast_neg] at h2
    have h4 : ((r⁻¹ : Rˣ) : R) = 0 := by linear_combination -h2 - ((r⁻¹ : Rˣ) : R) * h3
    exact (r⁻¹).isUnit.ne_zero h4

end Flat

end Bigon

end Skein
