import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex
import Mathlib.Topology.Order.ProjIcc

/-!
# The triangular prism with four squares on its triangle

The triangular prism `s₀, s₁ ≥ 0, s₀ + s₁ ≤ 1, 0 ≤ s₂ ≤ 1`, its facets, and four charts by cubes:
the maps that read two times and a height as a point of the prism, one for each of the four chains
of length two below a vertex of weight two.
-/

noncomputable section

namespace Canon.LinkHomology.TriangularPrism

open Set
open scoped unitInterval

/-- The triangular prism. -/
def points : Set (Fin 3 → ℝ) :=
  {w | 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 + w 1 ≤ 1 ∧ w 2 ∈ Icc (0 : ℝ) 1}

/-- The triangular prism is convex. -/
theorem convex_points : Convex ℝ points := by
  rintro v ⟨h0, h1, h2, h3⟩ w ⟨k0, k1, k2, k3⟩ a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha h0) (mul_nonneg hb k0),
    add_nonneg (mul_nonneg ha h1) (mul_nonneg hb k1), ?_, convex_Icc 0 1 h3 k3 ha hb hab⟩
  show a * v 0 + b * w 0 + (a * v 1 + b * w 1) ≤ 1
  nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left k2 hb]

/-- The five facets of the prism. -/
def facets : Set (Set points) :=
  {{w | w.1 0 = 0}, {w | w.1 1 = 0}, {w | w.1 0 + w.1 1 = 1}, {w | w.1 2 = 0}, {w | w.1 2 = 1}}

/-- The unit interval, clamped. -/
def clamp (y : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one y

/-- A clamped number lies in the unit interval. -/
theorem clamp_mem (y : ℝ) : clamp y ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one y).2

/-- Clamping is continuous. -/
theorem continuous_clamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc

/-- The denominator of a chart whose chain ends at the added object, or at the least vertex. -/
def chartDen (star : Bool) (t₀ t₁ : ℝ) : ℝ :=
  if star then 2 / (2 - t₁) + t₀ else 2 + t₀ * t₁

/-- The denominator of a chart is at least one. -/
theorem one_le_chartDen (star : Bool) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (h₁ : t₁ ∈ Icc (0 : ℝ) 1) : 1 + t₀ * t₁ ≤ chartDen star t₀ t₁ := by
  rcases star with - | -
  · show _ ≤ 2 + t₀ * t₁
    linarith
  · show _ ≤ 2 / (2 - t₁) + t₀
    have h : (1 : ℝ) ≤ 2 / (2 - t₁) := by
      rw [le_div_iff₀ (by linarith [h₁.2])]
      linarith [h₁.1]
    nlinarith [h₀.1, h₁.2]

/-- The coordinates of a chart: `first` is the coordinate of the first object of the chain. -/
def chartCoord (first : Bool) (star : Bool) (t₀ t₁ : ℝ) (second : Bool) : ℝ :=
  (if star then (if second = first then 1 else t₀) else if second = first then t₁ else t₀ * t₁) /
    chartDen star t₀ t₁

/-- A chart lands in the triangle. -/
theorem chartCoord_sum_le (first star : Bool) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (h₁ : t₁ ∈ Icc (0 : ℝ) 1) :
    (∀ b, 0 ≤ chartCoord first star t₀ t₁ b) ∧
      chartCoord first star t₀ t₁ false + chartCoord first star t₀ t₁ true ≤ 1 := by
  have hD := one_le_chartDen star h₀ h₁
  have h0 : 0 ≤ t₀ * t₁ := mul_nonneg h₀.1 h₁.1
  refine ⟨fun b => div_nonneg ?_ (by linarith), ?_⟩
  · split_ifs <;> linarith [h₀.1, h₁.1]
  rw [chartCoord, chartCoord, ← add_div, div_le_one (by linarith)]
  cases first <;> cases star <;> simp only [chartDen, Bool.false_eq_true, Bool.true_eq_false,
    if_true, if_false] <;>
    first
    | linarith [h₁.2]
    | (have h : (1 : ℝ) ≤ 2 / (2 - t₁) := by
        rw [le_div_iff₀ (by linarith [h₁.2])]
        linarith [h₁.1]
       linarith)

/-- The chart of a chain: its first object is the unit point of the coordinate `first`, and it
ends at the added object if `star`, at the least vertex otherwise. -/
def chart (first star : Bool) : C(Fin 3 → ℝ, points) :=
  ⟨fun y => ⟨![chartCoord first star (clamp (y 0)) (clamp (y 1)) false,
      chartCoord first star (clamp (y 0)) (clamp (y 1)) true, clamp (y 2)], by
      obtain ⟨h, h'⟩ := chartCoord_sum_le first star (clamp_mem (y 0)) (clamp_mem (y 1))
      exact ⟨h false, h true, h', clamp_mem _⟩⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hc : ∀ i, Continuous fun y : Fin 3 → ℝ => clamp (y i) := fun i =>
      continuous_clamp.comp (continuous_apply i)
    have hcoord : ∀ b, Continuous fun y : Fin 3 → ℝ =>
        chartCoord first star (clamp (y 0)) (clamp (y 1)) b := fun b => by
      refine Continuous.div ?_ ?_ fun y => ne_of_gt (lt_of_lt_of_le (by
        nlinarith [(clamp_mem (y 0)).1, (clamp_mem (y 1)).1])
        (one_le_chartDen star (clamp_mem (y 0)) (clamp_mem (y 1))))
      · split_ifs <;> first | exact continuous_const | exact hc _ | exact (hc 0).mul (hc 1)
      · rcases star with - | -
        · exact continuous_const.add ((hc 0).mul (hc 1))
        · exact (continuous_const.div (continuous_const.sub (hc 1)) fun y => by
            simp only [Pi.sub_apply]
            linarith [(clamp_mem (y 1)).2]).add (hc 0)
    fin_cases i
    · exact hcoord false
    · exact hcoord true
    · exact hc 2⟩

/-- The three straight simplices of the staircase triangulation. -/
def staircase : Fin 3 → Fin 4 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 1]],
    ![![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![0, 1, 1]],
    ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 1]]]

/-- The staircase lies in the prism. -/
theorem staircase_mem (j : Fin 3) (i : Fin 4) : staircase j i ∈ points := by
  fin_cases j <;> fin_cases i <;> simp [staircase, points]

/-- A straight simplex of the staircase triangulation. -/
def staircaseSimplex (j : Fin 3) : SingularSimplex points 3 :=
  straightSimplexIn convex_points (staircase j) (staircase_mem j)

end Canon.LinkHomology.TriangularPrism

end
