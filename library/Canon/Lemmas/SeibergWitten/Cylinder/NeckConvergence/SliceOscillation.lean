/-
The oscillation of `|α|²` on the slices of a flat neck.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.GradientBounds

/-!
# Slices of a neck with dense periods

Where the periods along the slices have dense second coordinates and a bounded fundamental domain,
every point of a slice is a translate of one with bounded first and small second coordinate.  We
ask this uniformly of a family of sets of periods, and then a periodic function is nearly constant
on the slice once its derivative along the first axis is small, with the same constants for the
whole family.  By the Dirac equation
this is so for `|α|²` where `β` is small.  As the energy of the neck is bounded, every long
interval then holds a slice on which `|α|²` is close to `4 r`.

## Main definitions and results

* `SeibergWitten.Cylinder.HasSliceNets`: periods with uniform nets on the slices.
* `SeibergWitten.Cylinder.exists_abs_sub_slice_le`: periodic functions on slices.
* `SeibergWitten.Cylinder.IsNeckMonopole.abs_axisDeriv_alphaSq_le`: the derivatives of `|α|²`.
* `SeibergWitten.Cylinder.IsNeckMonopole.exists_slice_near`: good slices.
-/

open scoped Topology ContDiff ComplexConjugate Quaternion
open Set Filter Complex MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

variable {r ℓ M R : ℝ} {Lat : Set (Fin 3 → ℝ)} {ψ : (Fin 3 → ℝ) → ℍ[ℝ]}
  {a : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- A family of sets of periods has **slice nets** if its periods along the slices have
fundamental domains in one box and, for every `ρ > 0`, move the second coordinates of the box to
within `ρ` of zero with first coordinates bounded in terms of `ρ` alone, by the same bound for the
whole family. -/
def HasSliceNets (𝓛 : Set (Set (Fin 3 → ℝ))) : Prop :=
  ∃ R : ℝ, (∀ Lat ∈ 𝓛, ∀ x : Fin 3 → ℝ,
      ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0) ∧
    ∀ ρ > 0, ∃ L : ℝ, ∀ Lat ∈ 𝓛, ∀ t : ℝ, |t| ≤ R →
      ∃ l ∈ Lat, |l 0| ≤ L ∧ |t + l 1| ≤ ρ ∧ l 2 = 0

/-- The periods of a family with slice nets have fundamental domains in one box. -/
theorem HasSliceNets.exists_box {𝓛 : Set (Set (Fin 3 → ℝ))} (h : HasSliceNets 𝓛) :
    ∃ R : ℝ, ∀ Lat ∈ 𝓛, ∀ x : Fin 3 → ℝ,
      ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0 :=
  let ⟨R, hR, _⟩ := h
  ⟨R, hR⟩

/-- Periods along the slices with dense second coordinates move the points of an interval to
within `ρ` of zero by bounded first coordinates. -/
theorem exists_slice_net (hL : ∀ l ∈ Lat, l 2 = 0)
    (hdense : Dense ((fun l : Fin 3 → ℝ => l 1) '' Lat)) (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ L : ℝ, ∀ t : ℝ, |t| ≤ R → ∃ l ∈ Lat, |l 0| ≤ L ∧ |t + l 1| ≤ ρ ∧ l 2 = 0 := by
  obtain ⟨F, hF, hfin, hcov⟩ := (isCompact_Icc (a := -R) (b := R)).elim_finite_subcover_image
    (b := Lat) (c := fun l : Fin 3 → ℝ => {t : ℝ | |t + l 1| < ρ})
    (fun l _ => isOpen_lt ((continuous_id.add continuous_const).abs) continuous_const)
    (fun t _ => by
      obtain ⟨-, ⟨l, hl, rfl⟩, hs⟩ := hdense.exists_mem_open isOpen_Ioo
        (nonempty_Ioo.2 (show -t - ρ < -t + ρ by linarith))
      replace hs : -t - ρ < l 1 ∧ l 1 < -t + ρ := hs
      have hlt : |t + l 1| < ρ := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact mem_iUnion₂.2 ⟨l, hl, hlt⟩)
  refine ⟨∑ l ∈ hfin.toFinset, |l 0|, fun t ht => ?_⟩
  obtain ⟨m, hmF, hm⟩ := mem_iUnion₂.1 (hcov (abs_le.1 ht))
  exact ⟨m, hF hmF, Finset.single_le_sum (f := fun l : Fin 3 → ℝ => |l 0|)
    (fun i _ => abs_nonneg _) (hfin.mem_toFinset.2 hmF), le_of_lt hm, hL m (hF hmF)⟩

/-- Periods along the slices with a bounded fundamental domain and dense second coordinates have
slice nets. -/
theorem HasSliceNets.singleton (hL : ∀ l ∈ Lat, l 2 = 0)
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ Lat, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R)
    (hdense : Dense ((fun l : Fin 3 → ℝ => l 1) '' Lat)) : HasSliceNets {Lat} := by
  refine ⟨R, fun Lat' hLat' x => ?_, fun ρ hρ => ?_⟩
  · obtain rfl : Lat' = Lat := hLat'
    obtain ⟨l, hl, h0, h1⟩ := hbox x
    exact ⟨l, hl, h0, h1, hL l hl⟩
  · obtain ⟨L, hnet⟩ := exists_slice_net hL hdense R hρ
    exact ⟨L, fun Lat' (hLat' : Lat' = Lat) => hLat' ▸ hnet⟩

/-- **Periodic functions are nearly constant on a slice** when their derivative along the first
axis is small, uniformly over a family of periods with slice nets. -/
theorem exists_abs_sub_slice_le {𝓛 : Set (Set (Fin 3 → ℝ))} (hnets : HasSliceNets 𝓛) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Lat ∈ 𝓛, ∀ (f : (Fin 3 → ℝ) → ℝ) (z D₀ D₁ : ℝ), Differentiable ℝ f →
      (∀ l ∈ Lat, l 2 = 0 → ∀ y : Fin 3 → ℝ, y 2 = z → f (y + l) = f y) →
      (∀ y : Fin 3 → ℝ, y 2 = z → |axisDeriv 0 f y| ≤ D₀ ∧ |axisDeriv 1 f y| ≤ D₁) →
      ∀ x x' : Fin 3 → ℝ, x 2 = z → x' 2 = z → |f x - f x'| ≤ 2 * (D₀ * L + D₁ * ρ) := by
  obtain ⟨R, hR, hnet⟩ := hnets
  obtain ⟨L, hL⟩ := hnet ρ hρ
  refine ⟨|R| + |L|, by positivity, fun Lat hLat f z D₀ D₁ hf hper hD => ?_⟩
  suffices key : ∀ x : Fin 3 → ℝ, x 2 = z → |f x - f ![0, 0, z]| ≤ D₀ * (|R| + |L|) + D₁ * ρ by
    intro x x' hx hx'
    have h1 := abs_le.1 (key x hx)
    have h2 := abs_le.1 (key x' hx')
    rw [abs_le]
    constructor <;> linarith
  intro x hx
  obtain ⟨l, hl, h0, h1, hl2⟩ := hR Lat hLat x
  obtain ⟨m, hm, hm0, hp1, hm2⟩ := hL Lat hLat _ h1
  set p := x + l + m
  have hp2 : p 2 = z := by simp [p, hx, hl2, hm2]
  have hfp : f p = f x := by
    rw [hper m hm hm2 (x + l) (by simp [hx, hl2]), hper l hl hl2 x hx]
  have hp0 : |p 0| ≤ |R| + |L| := (abs_add_le _ _).trans
    (add_le_add (h0.trans (le_abs_self R)) (hm0.trans (le_abs_self L)))
  set q := p + (-p 1) • coordVec 1
  have hq2 : q 2 = z := by simp [q, hp2, coordVec]
  have hend : q + (-q 0) • coordVec 0 = ![0, 0, z] := by
    funext k
    fin_cases k <;> simp [q, coordVec, hp2]
  have hq0 : q 0 = p 0 := by simp [q, coordVec]
  obtain ⟨hD0, hD1⟩ := hD p hp2
  have e1 := norm_sub_le_axis hf (y := p) (k := 1) (D := D₁)
    (fun t => (hD _ (by simp [coordVec, hp2])).2) (-p 1)
  have e0 := norm_sub_le_axis hf (y := q) (k := 0) (D := D₀)
    (fun t => (hD _ (by simp [coordVec, hq2])).1) (-q 0)
  rw [hend, Real.norm_eq_abs, abs_neg, hq0] at e0
  rw [Real.norm_eq_abs, abs_neg] at e1
  have hb1 : D₁ * |p 1| ≤ D₁ * ρ :=
    mul_le_mul_of_nonneg_left hp1 ((abs_nonneg _).trans hD1)
  have hb0 : D₀ * |p 0| ≤ D₀ * (|R| + |L|) :=
    mul_le_mul_of_nonneg_left hp0 ((abs_nonneg _).trans hD0)
  rw [← hfp]
  have e1' := abs_le.1 e1
  have e0' := abs_le.1 e0
  rw [abs_le]
  constructor <;> linarith

namespace IsNeckMonopole

variable (h : IsNeckMonopole r ℓ Lat ψ a)
include h

/-- **The derivatives of `|α|²` along the slice.**  That along the first axis is governed by the
derivative of `β`. -/
theorem abs_axisDeriv_alphaSq_le {y : Fin 3 → ℝ} (hy : |y 2| < ℓ) {C g : ℝ}
    (hM : alphaSq (ψ y) ≤ M)
    (hC : covSq (halfForm a) (fun z => spinorAlpha (ψ z)) y ≤ C)
    (hg : covSq (halfForm a) (fun z => spinorBeta (ψ z)) y ≤ g) :
    |axisDeriv 0 (fun z => alphaSq (ψ z)) y| ≤ 4 * Real.sqrt M * Real.sqrt g ∧
      |axisDeriv 1 (fun z => alphaSq (ψ z)) y| ≤ 2 * Real.sqrt M * Real.sqrt C := by
  set A := halfForm a
  set u : (Fin 3 → ℝ) → ℂ := fun z => spinorAlpha (ψ z)
  have hu : Differentiable ℝ u := h.smooth_alpha.differentiable (by simp)
  have hun : ‖u y‖ ≤ Real.sqrt M := (norm_parts_le (ψ := ψ) (y := y) hM le_rfl).1
  have hd : ∀ k {B : ℝ}, ‖covAxis A k u y‖ ≤ B →
      |axisDeriv k (fun z => alphaSq (ψ z)) y| ≤ 2 * (Real.sqrt M * B) := by
    intro k B hB
    rw [show (fun z => alphaSq (ψ z)) = fun z => normSq (u z) from
      funext fun z => (normSq_spinorAlpha _).symm, congrFun (axisDeriv_normSq (A := A) hu k) y,
      abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) two_pos.le
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hun hB (norm_nonneg _) (Real.sqrt_nonneg _)
  have h0 : ‖covAxis A 0 u y‖ ≤ 2 * Real.sqrt g := by
    rw [(h.dirac_parts hy).1, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      simpa using (norm_covAxis_le _ y).trans (Real.sqrt_le_sqrt hg)
  have a0 := hd 0 h0
  have a1 := hd 1 ((norm_covAxis_le 1 y).trans (Real.sqrt_le_sqrt hC))
  constructor <;> linarith

/-- **Good slices.**  Where `β` and the oscillation are small every long interval holds a slice
with `|α|²` close to `4 r`, as the energy is bounded. -/
theorem exists_slice_near {e E₀ z : ℝ} (he : 0 < e) (hz : |z| ≤ ℓ)
    (hz' : |z + (|E₀| + 1) * (16 / e) ^ 2| ≤ ℓ)
    (hE : ∀ z z' : ℝ, -ℓ ≤ z → z ≤ z' → z' ≤ ℓ →
      ∫ y in Icc ![0, 0, z] ![1, 1, z'], ((alphaSq (ψ y) - betaSq (ψ y)) / 4 - r) ^ 2 ≤ E₀)
    (hb : ∀ y : Fin 3 → ℝ, y 2 ∈ Icc z (z + (|E₀| + 1) * (16 / e) ^ 2) →
      betaSq (ψ y) ≤ e / 8)
    (hosc : ∀ x x' : Fin 3 → ℝ, x 2 ∈ Icc z (z + (|E₀| + 1) * (16 / e) ^ 2) → x' 2 = x 2 →
      |alphaSq (ψ x) - alphaSq (ψ x')| ≤ e / 8) :
    ∃ z' ∈ Icc z (z + (|E₀| + 1) * (16 / e) ^ 2), ∀ x : Fin 3 → ℝ, x 2 = z' →
      |alphaSq (ψ x) - 4 * r| ≤ e / 2 := by
  set n := (|E₀| + 1) * (16 / e) ^ 2
  have hn : 0 ≤ n := by positivity
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_le] at hcon
  have hlow : ∀ y : Fin 3 → ℝ, y ∈ Icc ![0, 0, z] ![1, 1, z + n] →
      (e / 16) ^ 2 ≤ ((alphaSq (ψ y) - betaSq (ψ y)) / 4 - r) ^ 2 := by
    intro y hy
    have hy2 : y 2 ∈ Icc z (z + n) := ⟨by simpa using hy.1 2, by simpa using hy.2 2⟩
    obtain ⟨x, hx, hfar⟩ := hcon (y 2) hy2
    have ho := abs_le.1 (hosc y x hy2 hx)
    have hb' := hb y hy2
    have hb0 : 0 ≤ betaSq (ψ y) := by unfold betaSq; positivity
    rw [← sq_abs ((alphaSq (ψ y) - betaSq (ψ y)) / 4 - r)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rcases lt_abs.1 hfar with h' | h'
    · exact le_abs.2 (.inl (by linarith))
    · exact le_abs.2 (.inr (by linarith))
  obtain ⟨hw, hb2⟩ := h.smooth_squares
  have hint : IntegrableOn (fun y => ((alphaSq (ψ y) - betaSq (ψ y)) / 4 - r) ^ 2)
      (Icc ![0, 0, z] ![1, 1, z + n]) :=
    ((((hw.continuous.sub hb2.continuous).div_const 4).sub continuous_const).pow 2
      ).continuousOn.integrableOn_compact isCompact_Icc
  have hle : (![0, 0, z] : Fin 3 → ℝ) ≤ ![1, 1, z + n] := by
    intro k
    fin_cases k <;> simp [hn]
  have hvol : (volume (Icc (![0, 0, z] : Fin 3 → ℝ) ![1, 1, z + n])).toReal = n := by
    rw [Real.volume_Icc_pi_toReal hle, Fin.prod_univ_three]
    simp
  have key := setIntegral_ge_of_const_le_real measurableSet_Icc
    (isCompact_Icc.measure_lt_top.ne) hlow hint
  rw [measureReal_def, hvol] at key
  have hEz := hE z (z + n) (abs_le.1 hz).1 (by linarith) (abs_le.1 hz').2
  have hval : (e / 16) ^ 2 * n = |E₀| + 1 := by
    simp only [n]
    field_simp
  linarith [le_abs_self E₀]

end IsNeckMonopole

end SeibergWitten.Cylinder
