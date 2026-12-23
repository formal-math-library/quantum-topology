/-
The total linking integral of a link which is a strip system outside a cube and the standard
crossing or a standard smoothing inside.
-/
import Canon.Lemmas.Skein.StripLinkingSplit
import Canon.Lemmas.Skein.CrossingModel
import Canon.Lemmas.Skein.SmoothingPieces

/-!
# Crossing and smoothings on a strip system

A strip system (`Skein.IsStripSystem`) is the part of a framed link outside a coordinate cube.
Here the picture inside the cube is the standard crossing or one of the bands of the standard
smoothings, and the total linking integral of the resulting link is computed up to multiples of
`16π`: it is the outside term of the strip system, plus `4π` times the sign of the chart for the
crossing, plus nothing for a smoothing.

## Main results

* `Skein.IsStripSystem.exists_int_totalLinkingIntegral_crossing_split`, `…_crossing_join`: the
  link with the standard crossing inside the cube.
* `Skein.IsStripSystem.exists_int_totalLinkingIntegral_smoothing_split`, `…_smoothing_join`: the
  link with two bands of a smoothing inside the cube.
* `Skein.IsStripSystem.exists_int_totalLinkingIntegral_zeroSmoothing_of_split`,
  `…_zeroSmoothing_of_join`: the `0`-smoothing of a crossing has total linking integral smaller
  by `4π` times the sign of the chart, when the bands through the crossing are directed so that
  the `0`-smoothing respects the directions.
* `Skein.IsStripSystem.exists_int_totalLinkingIntegral_inftySmoothing`: for a crossing of a band
  with itself, the two smoothings have the same total linking integral.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-! ### The rectangles of the crossing and of the smoothings -/

/-- The part of the upper band of the standard crossing in the standard ball, as a rectangle run
through from west to east: `(u, t) ↦ overStrip (-3 + 6 u, t)`. -/
def overPiece (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  overStrip (-3 + 6 * p.1, p.2)

/-- The part of the lower band of the standard crossing in the standard ball, as a rectangle run
through from south to north with the opposite transverse coordinate:
`(u, t) ↦ underStrip (-3 + 6 u, -t)`. -/
def underPiece (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  underStrip (-3 + 6 * p.1, -p.2)

/-- A band of a standard smoothing as a rectangle, run through forwards (`a = 0`) or backwards
(`a = 1`), with its transverse coordinate multiplied by the sign `τ`. -/
def ballPiece (α β a τ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  arcPiece α β (a + (1 - 2 * a) * p.1, τ * p.2)

/-- The parameters of the rectangle of the upper band lie in the rectangle `[-3, 3] × [-1, 1]`. -/
theorem overPiece_param_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ((-3 + 6 * p.1, p.2) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩

/-- The parameters of the rectangle of the lower band lie in the rectangle `[-3, 3] × [-1, 1]`. -/
theorem underPiece_param_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ((-3 + 6 * p.1, -p.2) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩

/-- The rectangle of the upper band is the part of the upper band in the standard ball. -/
theorem image_overPiece :
    overPiece '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      overStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, overPiece_param_mem hp, rfl⟩
  · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    refine ⟨((y + 3) / 6, s), ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hs⟩, ?_⟩
    show overStrip (-3 + 6 * ((y + 3) / 6), s) = overStrip (y, s)
    congr 2
    ring

/-- The rectangle of the lower band is the part of the lower band in the standard ball. -/
theorem image_underPiece :
    underPiece '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      underStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, underPiece_param_mem hp, rfl⟩
  · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    refine ⟨((y + 3) / 6, -s), ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
      ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩, ?_⟩
    show underStrip (-3 + 6 * ((y + 3) / 6), - -s) = underStrip (y, s)
    rw [neg_neg]
    congr 2
    ring

/-- The parameters of a rectangle of a smoothing lie in the rectangle `[0, 1] × [-1, 1]`. -/
theorem ballPiece_param_mem {a τ : ℝ} (ha : a = 0 ∨ a = 1) (hτ : |τ| = 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ((a + (1 - 2 * a) * p.1, τ * p.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  refine ⟨smoothingEdge_param_mem_Icc ha hp.1, abs_le.1 ?_⟩
  rw [abs_mul, hτ, one_mul]
  exact abs_le.2 hp.2

/-- A rectangle of a smoothing is mapped onto the band of the smoothing. -/
theorem image_ballPiece {α β a τ : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (ha : a = 0 ∨ a = 1)
    (hτ : |τ| = 1) :
    ballPiece α β a τ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = smoothingArc α β := by
  have hττ : τ * τ = 1 := mul_self_eq_one_of_abs_eq_one hτ
  rw [← image_arcPiece hα hβ]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ballPiece_param_mem ha hτ hp, rfl⟩
  · rintro ⟨⟨u, t⟩, hp, rfl⟩
    have hq := ballPiece_param_mem ha hτ hp
    refine ⟨_, hq, ?_⟩
    show arcPiece α β (a + (1 - 2 * a) * (a + (1 - 2 * a) * u), τ * (τ * t)) = arcPiece α β (u, t)
    have e1 : a + (1 - 2 * a) * (a + (1 - 2 * a) * u) = u := by
      rcases ha with rfl | rfl <;> ring
    rw [e1, ← mul_assoc, hττ, one_mul]

/-- A rectangle of a smoothing is mapped injectively. -/
theorem injOn_ballPiece {α β a τ : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (ha : a = 0 ∨ a = 1)
    (hτ : |τ| = 1) : InjOn (ballPiece α β a τ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  intro p hp q hq hpq
  have h1 := injOn_arcPiece hα hβ (ballPiece_param_mem ha hτ hp) (ballPiece_param_mem ha hτ hq)
    hpq
  rw [Prod.mk.injEq] at h1
  refine Prod.ext ?_ (mul_left_cancel₀ hτ0 h1.2)
  rcases ha with rfl | rfl <;> linarith [h1.1]

/-- The rectangles of the smoothings are continuous. -/
theorem continuous_ballPiece (α β a τ : ℝ) : Continuous (ballPiece α β a τ) :=
  (continuous_arcPiece α β).comp (by fun_prop)

/-- The long edge `t = 1` of a rectangle of a smoothing, in coordinates. -/
theorem coords3_ballPiece_one (α β a τ v : ℝ) :
    coords3 (ballPiece α β a τ (v, 1)) = smoothingEdge α β a τ v := by
  simp [ballPiece, smoothingEdge]

/-- The long edge `t = -1` of a rectangle of a smoothing, in coordinates. -/
theorem coords3_ballPiece_neg_one (α β a τ v : ℝ) :
    coords3 (ballPiece α β a τ (v, -1)) = smoothingEdge α β a (-τ) v := by
  simp [ballPiece, smoothingEdge]

/-- The short side `u = 0` of a rectangle of a smoothing run through forwards lies on the upper
band of the crossing. -/
theorem ballPiece_zero_zero {α β τ t : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (hτ : |τ| = 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : ballPiece α β 0 τ (0, t) = overStrip (3 * α, β * (τ * t)) := by
  have h := (ballPiece_param_mem (a := 0) (Or.inl rfl) hτ (p := (0, t))
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩).2
  rw [← arcPiece_zero hα hβ h]
  simp [ballPiece]

/-- The short side `u = 1` of a rectangle of a smoothing run through forwards lies on the lower
band of the crossing. -/
theorem ballPiece_zero_one {α β τ t : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (hτ : |τ| = 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : ballPiece α β 0 τ (1, t) = underStrip (3 * β, α * (τ * t)) := by
  have h := (ballPiece_param_mem (a := 0) (Or.inl rfl) hτ (p := (0, t))
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩).2
  rw [← arcPiece_one hα hβ h]
  simp [ballPiece]

/-- The short side `u = 0` of a rectangle of a smoothing run through backwards lies on the lower
band of the crossing. -/
theorem ballPiece_one_zero {α β τ t : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (hτ : |τ| = 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : ballPiece α β 1 τ (0, t) = underStrip (3 * β, α * (τ * t)) := by
  have h := (ballPiece_param_mem (a := 0) (Or.inl rfl) hτ (p := (0, t))
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩).2
  rw [← arcPiece_one hα hβ h]
  simp [ballPiece]

/-- The short side `u = 1` of a rectangle of a smoothing run through backwards lies on the upper
band of the crossing. -/
theorem ballPiece_one_one {α β τ t : ℝ} (hα : |α| = 1) (hβ : |β| = 1) (hτ : |τ| = 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : ballPiece α β 1 τ (1, t) = overStrip (3 * α, β * (τ * t)) := by
  have h := (ballPiece_param_mem (a := 0) (Or.inl rfl) hτ (p := (0, t))
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩).2
  rw [← arcPiece_zero hα hβ h]
  norm_num [ballPiece]

variable {m : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {bZ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {S : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### The smoothings -/

/-- The hypotheses of the local formula for two rectangles of a smoothing. -/
theorem ballPiece_pair {α β a₀ a₁ τ₀ τ₁ : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (ha₀ : a₀ = 0 ∨ a₀ = 1) (ha₁ : a₁ = 0 ∨ a₁ = 1) (hτ₀ : |τ₀| = 1) (hτ₁ : |τ₁| = 1) :
    (∀ r, ContinuousOn ((![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
        Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ r, InjOn ((![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
        Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ r, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        (![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r p ∈ standardBall) ∧
      Disjoint (ballPiece α β a₀ τ₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
        (ballPiece (-α) (-β) a₁ τ₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      IsInsidePair
        (fun r v => coords3 ((![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, 1)))
        (fun r v => coords3 ((![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, -1))) ∧
      (∀ r, ∀ v ∈ Icc (0 : ℝ) 1,
        (coords3 ((![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, 1))).2.2 = 0) ∧
      ∀ r, ∀ v ∈ Icc (0 : ℝ) 1,
        (coords3 ((![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, -1))).2.2 = 0 := by
  have hα' : |-α| = 1 := by rwa [abs_neg]
  have hβ' : |-β| = 1 := by rwa [abs_neg]
  have eP : (fun r v => coords3 ((![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
      Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, 1))) =
      ![smoothingEdge α β a₀ τ₀, smoothingEdge (-α) (-β) a₁ τ₁] := by
    funext r v
    fin_cases r
    · exact coords3_ballPiece_one α β a₀ τ₀ v
    · exact coords3_ballPiece_one (-α) (-β) a₁ τ₁ v
  have eN : (fun r v => coords3 ((![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
      Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, -1))) =
      ![smoothingEdge α β a₀ (-τ₀), smoothingEdge (-α) (-β) a₁ (-τ₁)] := by
    funext r v
    fin_cases r
    · exact coords3_ballPiece_neg_one α β a₀ τ₀ v
    · exact coords3_ballPiece_neg_one (-α) (-β) a₁ τ₁ v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    fin_cases r
    · exact (continuous_ballPiece α β a₀ τ₀).continuousOn
    · exact (continuous_ballPiece (-α) (-β) a₁ τ₁).continuousOn
  · intro r
    fin_cases r
    · exact injOn_ballPiece hα hβ ha₀ hτ₀
    · exact injOn_ballPiece hα' hβ' ha₁ hτ₁
  · intro r p hp
    fin_cases r
    · exact smoothingArc_subset_standardBall α β
        (image_ballPiece hα hβ ha₀ hτ₀ ▸ mem_image_of_mem _ hp)
    · exact smoothingArc_subset_standardBall (-α) (-β)
        (image_ballPiece hα' hβ' ha₁ hτ₁ ▸ mem_image_of_mem _ hp)
  · rw [image_ballPiece hα hβ ha₀ hτ₀, image_ballPiece hα' hβ' ha₁ hτ₁]
    exact disjoint_smoothingArc α β
  · rw [eP, eN]
    exact isInsidePair_smoothingEdge hα hβ ha₀ ha₁ hτ₀ hτ₁
  · intro r v _
    rw [congrFun (congrFun eP r) v]
    fin_cases r
    · exact smoothingEdge_apply_thd _ _ _ _ _
    · exact smoothingEdge_apply_thd _ _ _ _ _
  · intro r v _
    rw [congrFun (congrFun eN r) v]
    fin_cases r
    · exact smoothingEdge_apply_thd _ _ _ _ _
    · exact smoothingEdge_apply_thd _ _ _ _ _

/-- **A smoothing closing up each strip on itself.**  Let the two bands of a standard smoothing,
as rectangles `ballPiece α β a₀ τ₀` and `ballPiece (-α) (-β) a₁ τ₁`, run from the end of the
first, respectively second, strip of a strip system to the start of the same strip.  A band
family sweeping out the union of the strip system and the image of the two bands has two bands
more than the system, and its total linking integral is the outside term of the strip system up
to an integer multiple of `16π`. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_smoothing_split
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c)
    {α β a₀ a₁ τ₀ τ₁ : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (ha₀ : a₀ = 0 ∨ a₀ = 1) (ha₁ : a₁ = 0 ∨ a₁ = 1) (hτ₀ : |τ₀| = 1) (hτ₁ : |τ₁| = 1)
    (h00 : ∀ t ∈ Icc (-1 : ℝ) 1, ballPiece α β a₀ τ₀ (0, t) = c 0 t)
    (h10 : ∀ t ∈ Icc (-1 : ℝ) 1, ballPiece (-α) (-β) a₁ τ₁ (0, t) = c 1 t)
    (h01 : ∀ t ∈ Icc (-1 : ℝ) 1, ballPiece α β a₀ τ₀ (1, t) = a 0 t)
    (h11 : ∀ t ∈ Icc (-1 : ℝ) 1, ballPiece (-α) (-β) a₁ τ₁ (1, t) = a 1 t)
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
      φ '' (smoothingArc α β ∪ smoothingArc (-α) (-β))) :
    n' = m + 2 ∧ ∃ z : ℤ, totalLinkingIntegral b' = stripTerm φ bZ S a c + 16 * Real.pi * z := by
  have hα' : |-α| = 1 := by rwa [abs_neg]
  have hβ' : |-β| = 1 := by rwa [abs_neg]
  obtain ⟨hJc, hJi, hJm, hJd, hJ, hP, hN⟩ := ballPiece_pair hα hβ ha₀ ha₁ hτ₀ hτ₁
  have hJ0 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, (![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
      Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (0, t) = c r t := by
    intro r
    fin_cases r
    · exact h00
    · exact h10
  have hJ1 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, (![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
      Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (1, t) = a r t := by
    intro r
    fin_cases r
    · exact h01
    · exact h11
  obtain ⟨hn, z, hz⟩ := h.exists_int_totalLinkingIntegral_of_split
    ![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] hJc hJi hJm hJd hJ hJ0 hJ1 hb'
    (by
      rw [hU]
      congr 2
      exact congrArg₂ _ (image_ballPiece hα hβ ha₀ hτ₀).symm
        (image_ballPiece hα' hβ' ha₁ hτ₁).symm)
  refine ⟨hn, z, ?_⟩
  rw [hz, gaussLinking_closure_eq_zero_of_planar
    (contDiff_cubeMap (h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)))
    (injOn_cubeMap h.injOn) hJ hP hN, zero_add]

/-- **A smoothing joining the two strips to each other.**  Let the two bands of a standard
smoothing, as rectangles `ballPiece α β a₀ τ₀` and `ballPiece (-α) (-β) a₁ τ₁`, run from the end
of the first, respectively second, strip of a strip system to the start of the other strip.  A
band family sweeping out the union of the strip system and the image of the two bands has one
band more than the system, and its total linking integral is the outside term of the strip
system up to an integer multiple of `16π`. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_smoothing_join
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c)
    {α β a₀ a₁ τ₀ τ₁ : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (ha₀ : a₀ = 0 ∨ a₀ = 1) (ha₁ : a₁ = 0 ∨ a₁ = 1) (hτ₀ : |τ₀| = 1) (hτ₁ : |τ₁| = 1)
    (h00 : ∀ t ∈ Icc (-1 : ℝ) 1, ballPiece α β a₀ τ₀ (0, t) = c 0 t)
    (h10 : ∀ t ∈ Icc (-1 : ℝ) 1, ballPiece (-α) (-β) a₁ τ₁ (0, t) = c 1 t)
    (h01 : ∀ t ∈ Icc (-1 : ℝ) 1, ballPiece α β a₀ τ₀ (1, t) = a 1 t)
    (h11 : ∀ t ∈ Icc (-1 : ℝ) 1, ballPiece (-α) (-β) a₁ τ₁ (1, t) = a 0 t)
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
      φ '' (smoothingArc α β ∪ smoothingArc (-α) (-β))) :
    n' = m + 1 ∧ ∃ z : ℤ, totalLinkingIntegral b' = stripTerm φ bZ S a c + 16 * Real.pi * z := by
  have hα' : |-α| = 1 := by rwa [abs_neg]
  have hβ' : |-β| = 1 := by rwa [abs_neg]
  obtain ⟨hJc, hJi, hJm, hJd, hJ, hP, hN⟩ := ballPiece_pair hα hβ ha₀ ha₁ hτ₀ hτ₁
  have hJ0 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, (![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] :
      Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (0, t) = c r t := by
    intro r
    fin_cases r
    · exact h00
    · exact h10
  obtain ⟨hn, z, hz⟩ := h.exists_int_totalLinkingIntegral_of_join
    ![ballPiece α β a₀ τ₀, ballPiece (-α) (-β) a₁ τ₁] hJc hJi hJm hJd hJ hJ0 h01 h11 hb'
    (by
      rw [hU]
      congr 2
      exact congrArg₂ _ (image_ballPiece hα hβ ha₀ hτ₀).symm
        (image_ballPiece hα' hβ' ha₁ hτ₁).symm)
  refine ⟨hn, z, ?_⟩
  rw [hz, gaussLinking_closure_eq_zero_of_planar
    (contDiff_cubeMap (h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)))
    (injOn_cubeMap h.injOn) hJ hP hN, zero_add]

/-! ### The crossing -/

/-- The hypotheses of the local formula for the two rectangles of the standard crossing. -/
theorem crossingPiece_pair :
    (∀ r, ContinuousOn ((![overPiece, underPiece] :
        Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ r, InjOn ((![overPiece, underPiece] :
        Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ r, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        (![overPiece, underPiece] : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r p ∈
          standardBall) ∧
      Disjoint (overPiece '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
        (underPiece '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (fun r v => coords3 ((![overPiece, underPiece] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, 1))) = crossingEdgePos ∧
      (fun r v => coords3 ((![overPiece, underPiece] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, -1))) = crossingEdgeNeg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    fin_cases r
    · exact (continuous_overStrip.comp (by fun_prop)).continuousOn
    · exact (continuous_underStrip.comp (by fun_prop)).continuousOn
  · intro r
    fin_cases r
    · intro p _ q _ hpq
      have h1 := overStrip_injective hpq
      rw [Prod.mk.injEq] at h1
      exact Prod.ext (by linarith [h1.1]) h1.2
    · intro p _ q _ hpq
      have h1 := underStrip_injective hpq
      rw [Prod.mk.injEq] at h1
      exact Prod.ext (by linarith [h1.1]) (by linarith [h1.2])
  · intro r p hp
    fin_cases r
    · exact overStrip_mem_standardBall (overPiece_param_mem hp)
    · exact underStrip_mem_standardBall (underPiece_param_mem hp)
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, _, hq⟩
    exact overStrip_ne_underStrip (p := (-3 + 6 * p.1, p.2)) hp.2 hq.symm
  · funext r v
    fin_cases r
    · rfl
    · rfl
  · funext r v
    fin_cases r
    · rfl
    · show coords3 (underStrip (-3 + 6 * v, - -1)) = coords3 (underStrip (-3 + 6 * v, 1))
      rw [neg_neg]

/-- The image of the standard crossing in the cube is the image of the two rectangles. -/
theorem image_crossingTangle_eq (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    φ '' (crossingTangle ∩ standardBall) =
      φ '' (overPiece '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        underPiece '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  rw [crossingTangle_inter_standardBall, image_overPiece, image_underPiece]

/-- **The crossing closing up each strip on itself.**  Let the upper band of the standard
crossing run from the end of the first strip of a strip system to its start, and the lower band
from the end of the second strip to its start, the transverse coordinate of the second strip
being opposite to the one of the lower band.  A band family sweeping out the union of the strip
system and the image of the crossing has two bands more than the system, and its total linking
integral is, up to an integer multiple of `16π`, the outside term of the strip system plus `4π`
times the sign of the Jacobian determinant of the chart. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_crossing_split
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t = overStrip (-3, t))
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, c 1 t = underStrip (-3, -t))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t = overStrip (3, t))
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, a 1 t = underStrip (3, -t))
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' (crossingTangle ∩ standardBall)) :
    n' = m + 2 ∧ ∃ z : ℤ, totalLinkingIntegral b' =
      4 * Real.pi * Real.sign ε + stripTerm φ bZ S a c + 16 * Real.pi * z := by
  obtain ⟨hJc, hJi, hJm, hJd, eP, eN⟩ := crossingPiece_pair
  have hJ0 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, (![overPiece, underPiece] :
      Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (0, t) = c r t := by
    intro r
    fin_cases r
    · intro t ht
      show overStrip (-3 + 6 * 0, t) = c 0 t
      rw [hc0 t ht, mul_zero, add_zero]
    · intro t ht
      show underStrip (-3 + 6 * 0, -t) = c 1 t
      rw [hc1 t ht, mul_zero, add_zero]
  have hJ1 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, (![overPiece, underPiece] :
      Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (1, t) = a r t := by
    intro r
    fin_cases r
    · intro t ht
      show overStrip (-3 + 6 * 1, t) = a 0 t
      rw [ha0 t ht]
      norm_num
    · intro t ht
      show underStrip (-3 + 6 * 1, -t) = a 1 t
      rw [ha1 t ht]
      norm_num
  obtain ⟨hn, z, hz⟩ := h.exists_int_totalLinkingIntegral_of_split ![overPiece, underPiece]
    hJc hJi hJm hJd (by rw [eP, eN]; exact isInsidePair_crossingEdge) hJ0 hJ1 hb'
    (by rw [hU, image_crossingTangle_eq]; rfl)
  refine ⟨hn, z, ?_⟩
  rw [hz, eP, eN, gaussLinking_closure_crossingEdge
    (contDiff_cubeMap (h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)))
    (injOn_cubeMap h.injOn) hε]

/-- **The crossing joining the two strips to each other.**  Let the upper band of the standard
crossing run from the end of the first strip of a strip system to the start of the second, and
the lower band from the end of the second strip to the start of the first, the transverse
coordinate of the strips at the lower band being opposite to the one of the lower band.  A band
family sweeping out the union of the strip system and the image of the crossing has one band
more than the system, and its total linking integral is, up to an integer multiple of `16π`, the
outside term of the strip system plus `4π` times the sign of the Jacobian determinant of the
chart. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_crossing_join
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t = overStrip (-3, t))
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, c 1 t = underStrip (-3, -t))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t = underStrip (3, -t))
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, a 1 t = overStrip (3, t))
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' (crossingTangle ∩ standardBall)) :
    n' = m + 1 ∧ ∃ z : ℤ, totalLinkingIntegral b' =
      4 * Real.pi * Real.sign ε + stripTerm φ bZ S a c + 16 * Real.pi * z := by
  obtain ⟨hJc, hJi, hJm, hJd, eP, eN⟩ := crossingPiece_pair
  have hJ0 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, (![overPiece, underPiece] :
      Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (0, t) = c r t := by
    intro r
    fin_cases r
    · intro t ht
      show overStrip (-3 + 6 * 0, t) = c 0 t
      rw [hc0 t ht, mul_zero, add_zero]
    · intro t ht
      show underStrip (-3 + 6 * 0, -t) = c 1 t
      rw [hc1 t ht, mul_zero, add_zero]
  have hJ1 : ∀ t ∈ Icc (-1 : ℝ) 1, overPiece (1, t) = a 1 t := by
    intro t ht
    show overStrip (-3 + 6 * 1, t) = a 1 t
    rw [ha1 t ht]
    norm_num
  have hJ1' : ∀ t ∈ Icc (-1 : ℝ) 1, underPiece (1, t) = a 0 t := by
    intro t ht
    show underStrip (-3 + 6 * 1, -t) = a 0 t
    rw [ha0 t ht]
    norm_num
  obtain ⟨hn, z, hz⟩ := h.exists_int_totalLinkingIntegral_of_join ![overPiece, underPiece]
    hJc hJi hJm hJd (by rw [eP, eN]; exact isInsidePair_crossingEdge) hJ0 hJ1 hJ1' hb'
    (by rw [hU, image_crossingTangle_eq]; rfl)
  refine ⟨hn, z, ?_⟩
  rw [hz, eP, eN, gaussLinking_closure_crossingEdge
    (contDiff_cubeMap (h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)))
    (injOn_cubeMap h.injOn) hε]

/-! ### Comparing the crossing with its smoothings -/

/-- **The `0`-smoothing of a crossing of two strips, each closed up by the crossing.**  Consider
a strip system whose first strip runs from the east side of the cube to its west side and whose
second strip runs from the north side to the south side, the sides being parametrised by
`t ↦ overStrip (±3, t)` and `t ↦ underStrip (±3, -t)`.  If `b` sweeps out the strip system with
the standard crossing in the cube and `b₀` the strip system with the standard `0`-smoothing,
then `b` has two bands more than the system, `b₀` has one band more, and the total linking
integral of `b₀` is the one of `b` minus `4π` times the sign of the Jacobian determinant of the
chart, up to an integer multiple of `16π`. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_zeroSmoothing_of_split
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t = overStrip (-3, t))
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, c 1 t = underStrip (-3, -t))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t = overStrip (3, t))
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, a 1 t = underStrip (3, -t))
    {n n₀ : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (hU : bandSet b = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' (crossingTangle ∩ standardBall))
    (hU₀ : bandSet b₀ = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' (zeroSmoothing ∩ standardBall)) :
    n = m + 2 ∧ n₀ = m + 1 ∧ ∃ z : ℤ, totalLinkingIntegral b₀ =
      totalLinkingIntegral b - 4 * Real.pi * Real.sign ε + 16 * Real.pi * z := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h1'' : |(- -1 : ℝ)| = 1 := by rw [neg_neg, abs_one]
  obtain ⟨hn, z, hz⟩ := h.exists_int_totalLinkingIntegral_crossing_split hε hc0 hc1 ha0 ha1 hb hU
  obtain ⟨hn₀, z₀, hz₀⟩ := h.exists_int_totalLinkingIntegral_smoothing_join (α := -1) (β := 1)
    (a₀ := 0) (a₁ := 1) (τ₀ := 1) (τ₁ := -1) h1' h1 (Or.inl rfl) (Or.inr rfl) h1 h1'
    (fun t ht => by rw [ballPiece_zero_zero h1' h1 h1 ht, hc0 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_one_zero h1'' h1' h1' ht, hc1 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_zero_one h1' h1 h1 ht, ha1 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_one_one h1'' h1' h1' ht, ha0 t ht]; norm_num)
    hb₀ (by rw [hU₀, zeroSmoothing_inter_standardBall, neg_neg])
  refine ⟨hn, hn₀, z₀ - z, ?_⟩
  rw [hz₀, hz]
  push_cast
  ring

/-- **The `0`-smoothing of a crossing of two strips joined by the crossing.**  Consider a strip
system whose first strip runs from the north side of the cube to its west side and whose second
strip runs from the east side to the south side, the sides being parametrised by
`t ↦ overStrip (±3, t)` and `t ↦ underStrip (±3, -t)`.  If `b` sweeps out the strip system with
the standard crossing in the cube and `b₀` the strip system with the standard `0`-smoothing,
then `b` has one band more than the system, `b₀` has two bands more, and the total linking
integral of `b₀` is the one of `b` minus `4π` times the sign of the Jacobian determinant of the
chart, up to an integer multiple of `16π`. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_zeroSmoothing_of_join
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t = overStrip (-3, t))
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, c 1 t = underStrip (-3, -t))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t = underStrip (3, -t))
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, a 1 t = overStrip (3, t))
    {n n₀ : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (hU : bandSet b = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' (crossingTangle ∩ standardBall))
    (hU₀ : bandSet b₀ = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' (zeroSmoothing ∩ standardBall)) :
    n = m + 1 ∧ n₀ = m + 2 ∧ ∃ z : ℤ, totalLinkingIntegral b₀ =
      totalLinkingIntegral b - 4 * Real.pi * Real.sign ε + 16 * Real.pi * z := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h1'' : |(- -1 : ℝ)| = 1 := by rw [neg_neg, abs_one]
  obtain ⟨hn, z, hz⟩ := h.exists_int_totalLinkingIntegral_crossing_join hε hc0 hc1 ha0 ha1 hb hU
  obtain ⟨hn₀, z₀, hz₀⟩ := h.exists_int_totalLinkingIntegral_smoothing_split (α := -1) (β := 1)
    (a₀ := 0) (a₁ := 1) (τ₀ := 1) (τ₁ := -1) h1' h1 (Or.inl rfl) (Or.inr rfl) h1 h1'
    (fun t ht => by rw [ballPiece_zero_zero h1' h1 h1 ht, hc0 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_one_zero h1'' h1' h1' ht, hc1 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_zero_one h1' h1 h1 ht, ha0 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_one_one h1'' h1' h1' ht, ha1 t ht]; norm_num)
    hb₀ (by rw [hU₀, zeroSmoothing_inter_standardBall, neg_neg])
  refine ⟨hn, hn₀, z₀ - z, ?_⟩
  rw [hz₀, hz]
  push_cast
  ring

/-- **The two smoothings of a crossing of a band with itself.**  Consider a strip system whose
first strip runs from the north side of the cube (`t ↦ underStrip (3, -t)`) to its west side
(`t ↦ overStrip (-3, t)`) and whose second strip runs from the south side
(`t ↦ underStrip (-3, t)`) to the east side (`t ↦ overStrip (3, -t)`).  If `b₀` sweeps out the
strip system with the standard `0`-smoothing in the cube and `b∞` the strip system with the
standard `∞`-smoothing, then `b₀` has two bands more than the system, `b∞` has one band more, and
the two total linking integrals agree up to an integer multiple of `16π`. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_inftySmoothing
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c)
    (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t = overStrip (-3, t))
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, c 1 t = overStrip (3, -t))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t = underStrip (3, -t))
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, a 1 t = underStrip (-3, t))
    {n₀ n₁ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b₁ : Fin n₁ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (hb₁ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₁)
    (hU₀ : bandSet b₀ = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' (zeroSmoothing ∩ standardBall))
    (hU₁ : bandSet b₁ = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' (inftySmoothing ∩ standardBall)) :
    n₀ = m + 2 ∧ n₁ = m + 1 ∧ ∃ z : ℤ, totalLinkingIntegral b₁ =
      totalLinkingIntegral b₀ + 16 * Real.pi * z := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h1'' : |(- -1 : ℝ)| = 1 := by rw [neg_neg, abs_one]
  obtain ⟨hn₀, z₀, hz₀⟩ := h.exists_int_totalLinkingIntegral_smoothing_split (α := -1) (β := 1)
    (a₀ := 0) (a₁ := 0) (τ₀ := 1) (τ₁ := 1) h1' h1 (Or.inl rfl) (Or.inl rfl) h1 h1
    (fun t ht => by rw [ballPiece_zero_zero h1' h1 h1 ht, hc0 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_zero_zero h1'' h1' h1 ht, hc1 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_zero_one h1' h1 h1 ht, ha0 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_zero_one h1'' h1' h1 ht, ha1 t ht]; norm_num)
    hb₀ (by rw [hU₀, zeroSmoothing_inter_standardBall, neg_neg])
  obtain ⟨hn₁, z₁, hz₁⟩ := h.exists_int_totalLinkingIntegral_smoothing_join (α := -1) (β := -1)
    (a₀ := 0) (a₁ := 0) (τ₀ := -1) (τ₁ := -1) h1' h1' (Or.inl rfl) (Or.inl rfl) h1' h1'
    (fun t ht => by rw [ballPiece_zero_zero h1' h1' h1' ht, hc0 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_zero_zero h1'' h1'' h1' ht, hc1 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_zero_one h1' h1' h1' ht, ha1 t ht]; norm_num)
    (fun t ht => by rw [ballPiece_zero_one h1'' h1'' h1' ht, ha0 t ht]; norm_num)
    hb₁ (by rw [hU₁, inftySmoothing_inter_standardBall, neg_neg, union_comm (smoothingArc 1 1)])
  refine ⟨hn₀, hn₁, z₁ - z₀, ?_⟩
  rw [hz₁, hz₀]
  push_cast
  ring

end Skein
