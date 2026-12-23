/-
The stack of the strip swap is standard at the crossing of its two connectors.
-/
import Canon.Lemmas.Skein.Fibred.StandardChart
import Canon.Lemmas.Skein.Fibred.StandardCores
import Canon.Lemmas.Skein.FiniteGeneration.SwapRegular

/-!
# The crossing of the two connectors of the strip swap

The two closed curves of the strip swap (`Skein.StripSwap.stack`) are closed by two connectors
which cross each other once, on the middle line of the strip.  Near this crossing both
connectors are straight and run at the heights `1` and `-1`.  This file shows that, in the chart
`Skein.StripSwap.crossChart` of the thickened surface at the crossing, the stack is the standard
crossing of the skein relation (`Skein.Fibred.IsStandardCores`): the first connector is the upper
strand, the second connector the lower strand, and nothing else of the stack lies over the
square of the chart.

## Main results

* `Skein.StripSwap.Setup.exists_isFibreChart_crossChart`: for one of the two signs the chart at
  the crossing is a fibre chart.
* `Skein.StripSwap.Setup.exists_isStandardCores`: the stack is standard at the crossing of the
  connectors.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.StripSwap

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

section Chart

variable (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (P : Profile)

/-- The first connector in the chart at the crossing: its point at the level `-(c x)` is the
point of the upper strand of the standard crossing over `x`. -/
theorem conn_zero_eq_crossChart (τ : ℝ) {x : ℝ} (hx : |x| ≤ 4) :
    thick e !₂[P.κ (-(P.c * x)), -(P.c * x), 2 - P.χ (-(P.c * x))] =
      crossChart e P τ !₂[x, 0, hill x] := by
  have hc := P.c_pos
  have hcx : |-(P.c * x)| ≤ 4 * P.c := by
    rw [abs_neg, abs_mul, abs_of_pos hc]
    nlinarith
  rw [P.κ_of_abs_le (by linarith), P.χ_of_abs_le (by linarith [P.c_le]), crossChart]
  congr 1
  ext i
  fin_cases i
  · simp
    ring
  · simp
  · simp [hill_zero]
    norm_num

/-- The second connector in the chart at the crossing: its point at the level `c τ y` is the
point of the lower strand of the standard crossing over `y`. -/
theorem conn_one_eq_crossChart {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {y : ℝ} (hy : |y| ≤ 4) :
    thick e !₂[P.κ (-(P.c * (τ * y))), P.c * (τ * y), -(2 - P.χ (P.c * (τ * y)))] =
      crossChart e P τ !₂[0, y, -hill y] := by
  have hc := P.c_pos
  have hτy : |τ * y| ≤ 4 := by
    rcases hτ with rfl | rfl
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  have hhill : hill (τ * y) = hill y := by
    rcases hτ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, hill_neg]
  have hcy : |P.c * (τ * y)| ≤ 4 * P.c := by
    rw [abs_mul, abs_of_pos hc]
    nlinarith
  rw [P.κ_of_abs_le (by rw [abs_neg]; linarith), P.χ_of_abs_le (by linarith [P.c_le]),
    crossChart]
  congr 1
  ext i
  fin_cases i
  · simp
    ring
  · simp
  · simp [hill_zero, hhill]
    ring

end Chart

variable [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

namespace Setup

variable (hS : Setup o K e P h sa sb)

include hS

/-- **The chart at the crossing of the connectors.**  For one of the two signs `τ` the chart
`crossChart e P τ` of the thickened surface is a fibre chart: it is the chart over `e` composed
with a map of `ℝ³` over an affine isomorphism of the plane. -/
theorem exists_isFibreChart_crossChart :
    ∃ (τ : ℝ) (e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))), (τ = 1 ∨ τ = -1) ∧
      IsFibreChart o Prod.fst e' (crossChart e P τ) := by
  have hc := P.c_pos
  have hΛ := P.Λ_pos
  have hcΛ : P.c * P.Λ ≠ 0 := (mul_pos hc hΛ).ne'
  have h0 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z 1 :=
    contDiff_euclidean.1 contDiff_id 1
  -- the affine isomorphism of the plane and its inverse
  set k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    !₂[P.x₀ + P.c * P.Λ * (z 0 + z 1), P.c * (z 1 - z 0)] with hk
  set k' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w =>
    !₂[((w 0 - P.x₀) / (P.c * P.Λ) - w 1 / P.c) / 2,
      ((w 0 - P.x₀) / (P.c * P.Λ) + w 1 / P.c) / 2] with hk'
  have hkc : ContDiff ℝ ∞ k := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa [hk] using contDiff_const.add (contDiff_const.mul (h0.add h1))
    · simpa [hk] using contDiff_const.mul (h1.sub h0)
  have hk'c : ContDiff ℝ ∞ k' := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa [hk'] using ((((h0.sub contDiff_const).div_const (P.c * P.Λ)).sub
        (h1.div_const P.c)).div_const 2)
    · simpa [hk'] using ((((h0.sub contDiff_const).div_const (P.c * P.Λ)).add
        (h1.div_const P.c)).div_const 2)
  have hkk' : ∀ z, k' (k z) = z := by
    intro z
    ext i
    fin_cases i
    · simp [hk, hk']
      field_simp
      ring
    · simp [hk, hk']
      field_simp
      ring
  have hk'k : ∀ w, k (k' w) = w := by
    intro w
    ext i
    fin_cases i
    · simp [hk, hk']
      field_simp
      ring
    · simp [hk, hk']
      field_simp
      ring
  have hα : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => hill (z 1) - hill (z 0) :=
    (contDiff_hill.comp h1).sub (contDiff_hill.comp h0)
  obtain ⟨τ, e', hτ, hchart⟩ :=
    hS.chart.exists_comp_fibreShift hkc hk'c hkk' hk'k hα one_ne_zero
  refine ⟨τ, e', ?_, ?_⟩
  · rcases (abs_eq (zero_le_one' ℝ)).1 hτ with hτ | hτ
    · exact Or.inl hτ
    · exact Or.inr hτ
  · have heq : crossChart e P τ = fun q : EuclideanSpace ℝ (Fin 3) =>
        thick e (fibreShift k (fun z => hill (z 1) - hill (z 0)) 1 !₂[q 0, τ * q 1, q 2]) := by
      funext q
      simp [crossChart, fibreShift, hk]
    rw [heq]
    exact hchart

/-- **The stack is standard at the crossing of the connectors.**  In the chart at the crossing,
for one of the two signs, the upper curve of the stack is the upper strand of the standard
crossing and the lower curve its lower strand, both run through at constant speed, and no other
point of the stack lies over the square of the chart. -/
theorem exists_isStandardCores :
    ∃ (τ : ℝ) (e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (t₁ c₁ t₂ c₂ : ℝ),
      (τ = 1 ∨ τ = -1) ∧
        IsStandardCores o Prod.fst (stack K e P sa sb) e' (crossChart e P τ) 0 1 t₁ c₁ t₂ c₂ := by
  have hc := P.c_pos
  have hd := P.d_pos
  have hΛ := P.Λ_pos
  have hcd := P.c_le
  obtain ⟨τ, e', hτ, hchart⟩ := hS.exists_isFibreChart_crossChart
  have hτ0 : τ ≠ 0 := by
    rcases hτ with rfl | rfl <;> norm_num
  have hτabs : |τ| = 1 := by
    rcases hτ with rfl | rfl <;> simp
  -- the two connectors as arcs of the two curves of the stack
  obtain ⟨a, w, hw, hup⟩ := exists_pieceCurve_eq (upperPiece K e P sa) (Equiv.swap 0 1) 0
    (ρ := P.d / 4) (by positivity) hS.upperLength_pos hS.upper_join (p := 1)
    (exists_iterate_swap 1)
  obtain ⟨a', w', hw', hlow⟩ := exists_pieceCurve_eq (lowerPiece K e P sb) (Equiv.swap 0 1) 0
    (ρ := P.d / 4) (by positivity) hS.lowerLength_pos hS.lower_join (p := 1)
    (exists_iterate_swap 1)
  refine ⟨τ, e', a + w * P.d, -(w * P.c), a' + w' * P.d, w' * P.c * τ, hτ,
    ⟨hchart, neg_ne_zero.2 (mul_pos hw hc).ne', mul_ne_zero (mul_pos hw' hc).ne' hτ0,
      fun x hx => ?_, fun y hy => ?_, fun i s q hq0 hq1 hsh => ?_⟩⟩
  · -- the upper strand
    have hx' : |x| ≤ 4 := abs_le.2 ⟨hx.1, hx.2⟩
    have hcx : |P.c * x| ≤ 4 * P.c := by
      rw [abs_mul, abs_of_pos hc]
      nlinarith
    obtain ⟨hcx1, hcx2⟩ := abs_le.1 hcx
    have hmem : P.d - P.c * x ∈ Icc 0 (upperLength P sa sb 1) := by
      show P.d - P.c * x ∈ Icc 0 (2 * P.d)
      exact ⟨by linarith, by linarith⟩
    have e1 : a + w * P.d + -(w * P.c) * x = a + w * (P.d - P.c * x) := by ring
    show upper K e P sa sb (a + w * P.d + -(w * P.c) * x) = _
    rw [e1, upper, hup _ hmem]
    show chartArc e P.d P.κ (fun t => 2 - P.χ t) (P.d - P.c * x) = _
    rw [chartArc, show P.d - P.c * x - P.d = -(P.c * x) by ring]
    exact conn_zero_eq_crossChart e P τ hx'
  · -- the lower strand
    have hy' : |y| ≤ 4 := abs_le.2 ⟨hy.1, hy.2⟩
    have hcy : |P.c * (τ * y)| ≤ 4 * P.c := by
      rw [abs_mul, abs_mul, hτabs, one_mul, abs_of_pos hc]
      nlinarith
    obtain ⟨hcy1, hcy2⟩ := abs_le.1 hcy
    have hmem : P.d + P.c * (τ * y) ∈ Icc 0 (lowerLength P sa sb 1) := by
      show P.d + P.c * (τ * y) ∈ Icc 0 (2 * P.d)
      exact ⟨by linarith, by linarith⟩
    have e1 : a' + w' * P.d + w' * P.c * τ * y = a' + w' * (P.d + P.c * (τ * y)) := by ring
    show lower K e P sa sb (a' + w' * P.d + w' * P.c * τ * y) = _
    rw [e1, lower, hlow _ hmem]
    show chartArc e P.d (fun t => P.κ (-t)) (fun t => -(2 - P.χ t)) (P.d + P.c * (τ * y)) = _
    rw [chartArc, show P.d + P.c * (τ * y) - P.d = P.c * (τ * y) by ring]
    exact conn_one_eq_crossChart e P hτ hy'
  · -- the points of the stack over the square of the chart
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = P.x₀ + P.c * P.Λ * (q 0 + τ * q 1) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = P.c * (τ * q 1 - q 0) := ⟨_, rfl⟩
    have hshq : (crossChart e P τ q).1 = e.symm !₂[ξ, t] := by
      rw [hξ, ht, crossChart, thick_fst]
    have hτq : |τ * q 1| ≤ 4 := by
      rwa [abs_mul, hτabs, one_mul]
    have htabs : |t| ≤ 8 * P.c := by
      rw [ht, abs_mul, abs_of_pos hc]
      have h8 : |τ * q 1 - q 0| ≤ 8 := (abs_sub _ _).trans (by linarith)
      nlinarith
    have hξabs : |ξ - P.x₀| ≤ 8 * P.c * P.Λ := by
      have e1 : ξ - P.x₀ = P.c * P.Λ * (q 0 + τ * q 1) := by rw [hξ]; ring
      rw [e1, abs_mul, abs_of_pos (mul_pos hc hΛ)]
      have h8 : |q 0 + τ * q 1| ≤ 8 := (abs_add_le _ _).trans (by linarith)
      nlinarith [mul_pos hc hΛ]
    obtain ⟨hξ1, hξ2⟩ := abs_le.1 hξabs
    rcases (hS.mem_range_stack_iff i _).1 ⟨s, rfl⟩ with ⟨σ, hσ, hx⟩ | ⟨t', ht', hx⟩
    · -- a point of an arc of `K`: it would lie on a graph too close to the crossing
      exfalso
      have hK : (K σ).1 = e.symm !₂[ξ, t] := by
        rw [← hshq, ← hsh, hx]
      have htd : |t| < P.d := lt_of_le_of_lt htabs (by linarith)
      obtain ⟨-, -, r, hr⟩ := hS.arc_cases i hσ htd (by linarith [P.c_lt_left, P.η_pos])
        (by linarith [P.c_lt_right, P.η_pos]) hK
      have hgap := hS.gap r t htabs
      rw [← hr] at hgap
      linarith
    · -- a point of a connector
      have hfst : e.symm !₂[connG P i t', t'] = e.symm !₂[ξ, t] := by
        rw [← hshq, ← hsh, hx, thick_fst]
      obtain ⟨hg, rfl⟩ := eq_of_symm_eq hS.chart.target_eq hfst
      rw [hx]
      fin_cases i
      · have hκ : P.κ t' = ξ := hg
        rw [P.κ_of_abs_le htabs] at hκ
        have hq1z : τ * q 1 = 0 := by
          have e1 : 2 * (P.c * P.Λ) * (τ * q 1) = 0 := by
            rw [hξ, ht] at hκ
            linear_combination -hκ
          exact (mul_eq_zero.1 e1).resolve_left (mul_pos two_pos (mul_pos hc hΛ)).ne'
        have hq1' : q 1 = 0 := (mul_eq_zero.1 hq1z).resolve_left hτ0
        refine Or.inl ⟨hq1', ?_⟩
        have ht0 : t' = -(P.c * q 0) := by rw [ht, hq1z]; ring
        show thick e !₂[P.κ t', t', 2 - P.χ t'] = _
        rw [ht0]
        exact conn_zero_eq_crossChart e P τ hq0
      · have hκ : P.κ (-t') = ξ := hg
        rw [P.κ_of_abs_le (by rwa [abs_neg])] at hκ
        have hq0z : q 0 = 0 := by
          have e1 : 2 * (P.c * P.Λ) * q 0 = 0 := by
            rw [hξ, ht] at hκ
            linear_combination -hκ
          exact (mul_eq_zero.1 e1).resolve_left (mul_pos two_pos (mul_pos hc hΛ)).ne'
        refine Or.inr ⟨hq0z, ?_⟩
        have ht0 : t' = P.c * (τ * q 1) := by rw [ht, hq0z]; ring
        show thick e !₂[P.κ (-t'), t', -(2 - P.χ t')] = _
        rw [ht0]
        exact conn_one_eq_crossChart e P hτ hq1

end Setup

end Skein.StripSwap
