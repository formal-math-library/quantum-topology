/-
The total linking integral of a link which is a strip system outside a cube and the flattened
standard crossing of two ribbons or one of its flattened smoothings inside.
-/
import Canon.Lemmas.Skein.RibbonCrossingModel
import Canon.Lemmas.Skein.StripLinkingSplit

/-!
# The crossing of two ribbons and its smoothings on a strip system

A strip system (`Skein.IsStripSystem`) is the part of a framed link outside a coordinate cube.
Here the picture inside the cube is the standard crossing of two vertical ribbons or one of its
two smoothings, laid flat at their ends by the flattening diffeomorphism, and the total linking
integral of the resulting link is computed up to multiples of `16π`: it is the outside term of
the strip system, plus `4π` times the sign of the chart for the crossing, plus nothing for a
smoothing.

## Main definitions and results

* `Skein.flatCrossing`, `Skein.flatZeroSmoothing`, `Skein.flatInftySmoothing`: the three
  flattened pictures inside the standard ball.
* `Skein.flatBallPiece`: a flattened ribbon of a smoothing as a rectangle, run through forwards
  or backwards.
* `Skein.IsStripSystem.exists_int_totalLinkingIntegral_flatZero_of_split`,
  `Skein.IsStripSystem.exists_int_totalLinkingIntegral_flatZero_of_join`: the `0`-smoothing of
  a crossing of ribbons has total linking integral smaller by `4π` times the sign of the chart.
* `Skein.IsStripSystem.exists_int_totalLinkingIntegral_flatInfty`: for a crossing of a ribbon
  with itself, the two smoothings have the same total linking integral.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-! ### The flattened pictures -/

/-- The flattened standard crossing of two ribbons inside the standard ball: the two flattened
ribbons over the coordinate axes. -/
def flatCrossing : Set (EuclideanSpace ℝ (Fin 3)) :=
  flatOver '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪ flatUnder '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)

/-- The flattened `0`-smoothing of the standard crossing of two ribbons inside the standard
ball: the flattened ribbons over the arc from the negative first axis to the positive second
axis and over the arc from the positive first axis to the negative second axis. -/
def flatZeroSmoothing : Set (EuclideanSpace ℝ (Fin 3)) :=
  flatArc (-1) 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
    flatArc 1 (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)

/-- The flattened `∞`-smoothing of the standard crossing of two ribbons inside the standard
ball: the flattened ribbons over the arc from the negative first axis to the negative second
axis and over the arc from the positive first axis to the positive second axis. -/
def flatInftySmoothing : Set (EuclideanSpace ℝ (Fin 3)) :=
  flatArc (-1) (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
    flatArc 1 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)

/-- The two ends of the flattened upper ribbon lie on the flattened crossing and on both of its
flattened smoothings. -/
theorem flatOver_end_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) {x : ℝ} (hx : x = 3 ∨ x = -3) :
    flatOver (x, s) ∈ flatCrossing ∧ flatOver (x, s) ∈ flatZeroSmoothing ∧
      flatOver (x, s) ∈ flatInftySmoothing := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hm : ((-3 : ℝ), s) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨le_rfl, by norm_num⟩, hs⟩
  have hxm : (x, s) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := by
    rcases hx with rfl | rfl
    · exact ⟨⟨by norm_num, le_rfl⟩, hs⟩
    · exact hm
  refine ⟨Or.inl ⟨_, hxm, rfl⟩, ?_⟩
  rw [flatOver_end hx (abs_le.2 hs)]
  rcases hx with rfl | rfl
  · have e : ∀ β : ℝ, overStrip (3, s) = flatArc 1 β (-3, s) := fun β => by
      rw [flatArc_neg_three h1 (abs_le.2 hs), mul_one]
    exact ⟨Or.inr ⟨_, hm, (e (-1)).symm⟩, Or.inr ⟨_, hm, (e 1).symm⟩⟩
  · have e : ∀ β : ℝ, overStrip (-3, s) = flatArc (-1) β (-3, s) := fun β => by
      rw [flatArc_neg_three h1' (abs_le.2 hs)]
      norm_num
    exact ⟨Or.inl ⟨_, hm, (e 1).symm⟩, Or.inl ⟨_, hm, (e (-1)).symm⟩⟩

/-- The two ends of the flattened lower ribbon lie on the flattened crossing and on both of its
flattened smoothings. -/
theorem flatUnder_end_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) {x : ℝ} (hx : x = 3 ∨ x = -3) :
    flatUnder (x, s) ∈ flatCrossing ∧ flatUnder (x, s) ∈ flatZeroSmoothing ∧
      flatUnder (x, s) ∈ flatInftySmoothing := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hm : ((3 : ℝ), s) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨by norm_num, le_rfl⟩, hs⟩
  have hxm : (x, s) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := by
    rcases hx with rfl | rfl
    · exact hm
    · exact ⟨⟨le_rfl, by norm_num⟩, hs⟩
  refine ⟨Or.inr ⟨_, hxm, rfl⟩, ?_⟩
  rw [flatUnder_end hx (abs_le.2 hs)]
  rcases hx with rfl | rfl
  · have e : ∀ α : ℝ, underStrip (3, s) = flatArc α 1 (3, s) := fun α => by
      rw [flatArc_three h1 (abs_le.2 hs), mul_one]
    exact ⟨Or.inl ⟨_, hm, (e (-1)).symm⟩, Or.inr ⟨_, hm, (e 1).symm⟩⟩
  · have e : ∀ α : ℝ, underStrip (-3, s) = flatArc α (-1) (3, s) := fun α => by
      rw [flatArc_three h1' (abs_le.2 hs)]
      norm_num
    exact ⟨Or.inr ⟨_, hm, (e 1).symm⟩, Or.inl ⟨_, hm, (e (-1)).symm⟩⟩

/-! ### The rectangles of the smoothings -/

/-- A flattened ribbon of a smoothing as a rectangle `[0, 1] × [-1, 1]`, run through forwards
(`d = 1`) or backwards (`d = -1`). -/
def flatBallPiece (α β d : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  flatArc α β (d * (-3 + 6 * p.1), p.2)

/-- The parameters of a rectangle of a flattened smoothing lie in the rectangle
`[-3, 3] × [-1, 1]`. -/
theorem flatBallPiece_param_mem {d : ℝ} (hd : d = 1 ∨ d = -1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ((d * (-3 + 6 * p.1), p.2) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := by
  rcases hd with rfl | rfl
  · exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  · exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

/-- A rectangle of a flattened smoothing is mapped onto the flattened ribbon inside the standard
ball. -/
theorem image_flatBallPiece (α β : ℝ) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    flatBallPiece α β d '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      flatArc α β '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, flatBallPiece_param_mem hd hp, rfl⟩
  · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    have hdu : -3 ≤ d * u ∧ d * u ≤ 3 := by
      rcases hd with rfl | rfl
      · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨((d * u + 3) / 6, s), ⟨⟨by linarith [hdu.1], by linarith [hdu.2]⟩, hs⟩, ?_⟩
    show flatArc α β (d * (-3 + 6 * ((d * u + 3) / 6)), s) = flatArc α β (u, s)
    congr 2
    linear_combination u * hdd

/-- The start of a rectangle of a flattened smoothing run through forwards. -/
theorem flatBallPiece_one_zero {α : ℝ} (β : ℝ) (hα : |α| = 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : flatBallPiece α β 1 (0, t) = overStrip (3 * α, t) := by
  rw [← flatArc_neg_three (β := β) hα (abs_le.2 ht)]
  show flatArc α β (1 * (-3 + 6 * 0), t) = _
  norm_num

/-- The end of a rectangle of a flattened smoothing run through forwards. -/
theorem flatBallPiece_one_one (α : ℝ) {β : ℝ} (hβ : |β| = 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : flatBallPiece α β 1 (1, t) = underStrip (3 * β, t) := by
  rw [← flatArc_three (α := α) hβ (abs_le.2 ht)]
  show flatArc α β (1 * (-3 + 6 * 1), t) = _
  norm_num

/-- The start of a rectangle of a flattened smoothing run through backwards. -/
theorem flatBallPiece_neg_one_zero (α : ℝ) {β : ℝ} (hβ : |β| = 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : flatBallPiece α β (-1) (0, t) = underStrip (3 * β, t) := by
  rw [← flatArc_three (α := α) hβ (abs_le.2 ht)]
  show flatArc α β (-1 * (-3 + 6 * 0), t) = _
  norm_num

/-- The end of a rectangle of a flattened smoothing run through backwards. -/
theorem flatBallPiece_neg_one_one {α : ℝ} (β : ℝ) (hα : |α| = 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : flatBallPiece α β (-1) (1, t) = overStrip (3 * α, t) := by
  rw [← flatArc_neg_three (β := β) hα (abs_le.2 ht)]
  show flatArc α β (-1 * (-3 + 6 * 1), t) = _
  norm_num

/-- At its two ends the flattened ribbon over an arc lies in the plane `z = 0`, on a vertical
face of the standard ball. -/
theorem flatArc_end {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1) {u s : ℝ} (hu : u = 3 ∨ u = -3)
    (hs : |s| ≤ 1) :
    flatArc α β (u, s) 2 = 0 ∧ max |flatArc α β (u, s) 0| |flatArc α β (u, s) 1| = 3 := by
  have hs' := abs_le.1 hs
  have hq : |s / 4| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : ∀ γ : ℝ, |γ| = 1 → |3 * γ| = 3 := fun γ hγ => by
    rw [abs_mul, hγ, mul_one]
    norm_num
  have hh : ∀ γ : ℝ, |γ| = 1 → hill (3 * γ) = 0 := fun γ hγ => by
    have hγ2 : γ * γ = 1 := by rw [← abs_mul_abs_self, hγ, mul_one]
    exact hill_eq_zero (by nlinarith)
  rcases hu with rfl | rfl
  · rw [flatArc_three hβ hs, underStrip_apply_zero, underStrip_apply_one, underStrip_apply_two,
      h3 β hβ, hh β hβ, neg_zero]
    exact ⟨rfl, max_eq_right hq⟩
  · rw [flatArc_neg_three hα hs, overStrip_apply_zero, overStrip_apply_one, overStrip_apply_two,
      h3 α hα, hh α hα]
    exact ⟨rfl, max_eq_left hq⟩

variable {m : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {bZ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {S : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {a c : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **The hypotheses of the local formula for two rectangles of a flattened smoothing.**  The
two rectangles are disjoint embedded rectangles of the standard ball whose edges form an inside
pair; their upper edges lie in the half-space `z ≥ 0` and their lower edges in the half-space
`z ≤ 0`. -/
theorem flatBallPiece_pair {α β d₀ d₁ : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (hd₀ : d₀ = 1 ∨ d₀ = -1) (hd₁ : d₁ = 1 ∨ d₁ = -1) :
    (∀ r, ContinuousOn ((![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
        Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ r, InjOn ((![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
        Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ r, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        (![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r p ∈ standardBall) ∧
      Disjoint (flatBallPiece α β d₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
        (flatBallPiece (-α) (-β) d₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      IsInsidePair
        (fun r v => coords3 ((![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, 1)))
        (fun r v => coords3 ((![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, -1))) ∧
      (∀ r, ∀ v ∈ Icc (0 : ℝ) 1,
        0 ≤ (coords3 ((![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, 1))).2.2) ∧
      ∀ r, ∀ v ∈ Icc (0 : ℝ) 1,
        (coords3 ((![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
          Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (v, -1))).2.2 ≤ 0 := by
  have hα' : |-α| = 1 := by rwa [abs_neg]
  have hβ' : |-β| = 1 := by rwa [abs_neg]
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ :=
    (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  -- the properties of one rectangle
  have hcont : ∀ α β d : ℝ, Continuous (flatBallPiece α β d) := fun α β d =>
    (contDiff_flatArc α β).continuous.comp (by fun_prop)
  have hinj : ∀ α β d : ℝ, |α| = 1 → |β| = 1 → d = 1 ∨ d = -1 →
      InjOn (flatBallPiece α β d) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro α β d hα hβ hd p _ q _ hpq
    have h1 := flatArc_injective hα hβ hpq
    rw [Prod.mk.injEq] at h1
    refine Prod.ext ?_ h1.2
    rcases hd with rfl | rfl <;> linarith [h1.1]
  have hmem : ∀ α β d : ℝ, |α| = 1 → |β| = 1 → d = 1 ∨ d = -1 →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, flatBallPiece α β d p ∈ standardBall :=
    fun α β d hα hβ hd p hp => flatArc_mem_standardBall hα hβ (flatBallPiece_param_mem hd hp)
  have hedge : ∀ α β d τ : ℝ,
      ContDiff ℝ 2 (fun v : ℝ => coords3 (flatBallPiece α β d (v, τ))) := fun α β d τ =>
    coords3.contDiff.comp (((contDiff_flatArc α β).of_le h2).comp (by fun_prop))
  have htwo : ∀ α β d : ℝ, |α| = 1 → |β| = 1 →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |flatBallPiece α β d p 2| ≤ 1 :=
    fun α β d hα hβ p hp => abs_flatArc_two_le hα hβ (p := (d * (-3 + 6 * p.1), p.2))
      (abs_le.2 hp.2)
  have hlt : ∀ α β d : ℝ, |α| = 1 → |β| = 1 → d = 1 ∨ d = -1 →
      ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        max |flatBallPiece α β d p 0| |flatBallPiece α β d p 1| < 3 := by
    intro α β d hα hβ hd p hp
    refine flatArc_lt hα hβ (p := (d * (-3 + 6 * p.1), p.2)) ?_
    rcases hd with rfl | rfl
    · exact abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    · exact abs_lt.2 ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
  have hend : ∀ α β d : ℝ, |α| = 1 → |β| = 1 → d = 1 ∨ d = -1 →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 →
        flatBallPiece α β d p 2 = 0 ∧
          max |flatBallPiece α β d p 0| |flatBallPiece α β d p 1| = 3 := by
    intro α β d hα hβ hd p hp hp0
    refine flatArc_end hα hβ ?_ (abs_le.2 hp.2)
    rcases hd with rfl | rfl <;> rcases hp0 with h | h <;> rw [h] <;> norm_num
  have hpos : ∀ α β d : ℝ, |α| = 1 → |β| = 1 → ∀ v : ℝ,
      0 ≤ (coords3 (flatBallPiece α β d (v, 1))).2.2 := by
    intro α β d hα hβ v
    obtain ⟨k, hk, e⟩ := exists_flatArc_apply_two hα hβ (p := (d * (-3 + 6 * v), 1))
      (by norm_num)
    rw [coords3_apply]
    show 0 ≤ flatArc α β (d * (-3 + 6 * v), 1) 2
    rw [e]
    exact heightSquash_nonneg (by nlinarith [hk.1])
  have hneg : ∀ α β d : ℝ, |α| = 1 → |β| = 1 → ∀ v : ℝ,
      (coords3 (flatBallPiece α β d (v, -1))).2.2 ≤ 0 := by
    intro α β d hα hβ v
    obtain ⟨k, hk, e⟩ := exists_flatArc_apply_two hα hβ (p := (d * (-3 + 6 * v), -1))
      (by norm_num)
    rw [coords3_apply]
    show flatArc α β (d * (-3 + 6 * v), -1) 2 ≤ 0
    rw [e]
    exact heightSquash_nonpos (by nlinarith [hk.1])
  have hJi : ∀ r, InjOn ((![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
      Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro r
    fin_cases r
    · exact hinj α β d₀ hα hβ hd₀
    · exact hinj (-α) (-β) d₁ hα' hβ' hd₁
  have hJm : ∀ r, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
        Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r p ∈ standardBall := by
    intro r p hp
    fin_cases r
    · exact hmem α β d₀ hα hβ hd₀ p hp
    · exact hmem (-α) (-β) d₁ hα' hβ' hd₁ p hp
  have hJd : Disjoint (flatBallPiece α β d₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (flatBallPiece (-α) (-β) d₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
    exact flatArc_ne_neg hα hβ _ _ h.symm
  refine ⟨?_, hJi, hJm, hJd, ?_, ?_, ?_⟩
  · intro r
    fin_cases r
    · exact (hcont α β d₀).continuousOn
    · exact (hcont (-α) (-β) d₁).continuousOn
  · refine isInsidePair_of_rectangles
      (J := ![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁]) (fun r => ?_) hJi hJd
      (fun r p hp => ⟨hJm r p hp, ?_⟩) (fun r p hp => ?_) (fun r p hp hp0 => ?_)
    · fin_cases r
      · exact ⟨hedge α β d₀ 1, hedge α β d₀ (-1)⟩
      · exact ⟨hedge (-α) (-β) d₁ 1, hedge (-α) (-β) d₁ (-1)⟩
    · fin_cases r
      · exact htwo α β d₀ hα hβ p hp
      · exact htwo (-α) (-β) d₁ hα' hβ' p hp
    · fin_cases r
      · exact hlt α β d₀ hα hβ hd₀ p hp
      · exact hlt (-α) (-β) d₁ hα' hβ' hd₁ p hp
    · fin_cases r
      · exact hend α β d₀ hα hβ hd₀ p hp hp0
      · exact hend (-α) (-β) d₁ hα' hβ' hd₁ p hp hp0
  · intro r v _
    fin_cases r
    · exact hpos α β d₀ hα hβ v
    · exact hpos (-α) (-β) d₁ hα' hβ' v
  · intro r v _
    fin_cases r
    · exact hneg α β d₀ hα hβ v
    · exact hneg (-α) (-β) d₁ hα' hβ' v

/-! ### The smoothings -/

/-- **A flattened smoothing closing up each strip on itself.**  Let the two ribbons of a
flattened smoothing, as rectangles `flatBallPiece α β d₀` and `flatBallPiece (-α) (-β) d₁`, run
from the end of the first, respectively second, strip of a strip system to the start of the same
strip.  A band family sweeping out the union of the strip system and the image of the two ribbons
has two bands more than the system, and its total linking integral is the outside term of the
strip system up to an integer multiple of `16π`. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_flatSmoothing_split
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c)
    {α β d₀ d₁ : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (hd₀ : d₀ = 1 ∨ d₀ = -1) (hd₁ : d₁ = 1 ∨ d₁ = -1)
    (h00 : ∀ t ∈ Icc (-1 : ℝ) 1, flatBallPiece α β d₀ (0, t) = c 0 t)
    (h10 : ∀ t ∈ Icc (-1 : ℝ) 1, flatBallPiece (-α) (-β) d₁ (0, t) = c 1 t)
    (h01 : ∀ t ∈ Icc (-1 : ℝ) 1, flatBallPiece α β d₀ (1, t) = a 0 t)
    (h11 : ∀ t ∈ Icc (-1 : ℝ) 1, flatBallPiece (-α) (-β) d₁ (1, t) = a 1 t)
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
      φ '' (flatArc α β '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        flatArc (-α) (-β) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) :
    n' = m + 2 ∧ ∃ z : ℤ, totalLinkingIntegral b' = stripTerm φ bZ S a c + 16 * Real.pi * z := by
  obtain ⟨hJc, hJi, hJm, hJd, hJ, hP, hN⟩ := flatBallPiece_pair hα hβ hd₀ hd₁
  have hJ0 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
        Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (0, t) = c r t := by
    intro r
    fin_cases r
    · exact h00
    · exact h10
  have hJ1 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
        Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (1, t) = a r t := by
    intro r
    fin_cases r
    · exact h01
    · exact h11
  obtain ⟨hn, z, hz⟩ := h.exists_int_totalLinkingIntegral_of_split
    ![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] hJc hJi hJm hJd hJ hJ0 hJ1 hb'
    (by
      rw [hU]
      congr 2
      exact congrArg₂ _ (image_flatBallPiece α β hd₀).symm
        (image_flatBallPiece (-α) (-β) hd₁).symm)
  refine ⟨hn, z, ?_⟩
  rw [hz, gaussLinking_closure_eq_zero_of_nonneg
    (contDiff_cubeMap (h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)))
    (injOn_cubeMap h.injOn) hJ hP hN, zero_add]

/-- **A flattened smoothing joining the two strips to each other.**  Let the two ribbons of a
flattened smoothing, as rectangles `flatBallPiece α β d₀` and `flatBallPiece (-α) (-β) d₁`, run
from the end of the first, respectively second, strip of a strip system to the start of the
other strip.  A band family sweeping out the union of the strip system and the image of the two
ribbons has one band more than the system, and its total linking integral is the outside term of
the strip system up to an integer multiple of `16π`. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_flatSmoothing_join
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c)
    {α β d₀ d₁ : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (hd₀ : d₀ = 1 ∨ d₀ = -1) (hd₁ : d₁ = 1 ∨ d₁ = -1)
    (h00 : ∀ t ∈ Icc (-1 : ℝ) 1, flatBallPiece α β d₀ (0, t) = c 0 t)
    (h10 : ∀ t ∈ Icc (-1 : ℝ) 1, flatBallPiece (-α) (-β) d₁ (0, t) = c 1 t)
    (h01 : ∀ t ∈ Icc (-1 : ℝ) 1, flatBallPiece α β d₀ (1, t) = a 1 t)
    (h11 : ∀ t ∈ Icc (-1 : ℝ) 1, flatBallPiece (-α) (-β) d₁ (1, t) = a 0 t)
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
      φ '' (flatArc α β '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        flatArc (-α) (-β) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) :
    n' = m + 1 ∧ ∃ z : ℤ, totalLinkingIntegral b' = stripTerm φ bZ S a c + 16 * Real.pi * z := by
  obtain ⟨hJc, hJi, hJm, hJd, hJ, hP, hN⟩ := flatBallPiece_pair hα hβ hd₀ hd₁
  have hJ0 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] :
        Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) r (0, t) = c r t := by
    intro r
    fin_cases r
    · exact h00
    · exact h10
  obtain ⟨hn, z, hz⟩ := h.exists_int_totalLinkingIntegral_of_join
    ![flatBallPiece α β d₀, flatBallPiece (-α) (-β) d₁] hJc hJi hJm hJd hJ hJ0 h01 h11 hb'
    (by
      rw [hU]
      congr 2
      exact congrArg₂ _ (image_flatBallPiece α β hd₀).symm
        (image_flatBallPiece (-α) (-β) hd₁).symm)
  refine ⟨hn, z, ?_⟩
  rw [hz, gaussLinking_closure_eq_zero_of_nonneg
    (contDiff_cubeMap (h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)))
    (injOn_cubeMap h.injOn) hJ hP hN, zero_add]

/-! ### The crossing -/

/-- A rectangle `[-3, 3] × [-1, 1]` run through by the parameter `u ↦ -3 + 6 u`. -/
theorem image_affine_rectangle {X : Type*} (f : ℝ × ℝ → X) :
    (fun p : ℝ × ℝ => f (-3 + 6 * p.1, p.2)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      f '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, flatCrossing_param_mem hp, rfl⟩
  · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    refine ⟨((y + 3) / 6, s), ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hs⟩, ?_⟩
    show f (-3 + 6 * ((y + 3) / 6), s) = f (y, s)
    congr 2
    ring

/-- The two rectangles of the flattened crossing sweep out the flattened crossing. -/
theorem image_flatCrossingPiece :
    flatCrossingPiece 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      flatCrossingPiece 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = flatCrossing :=
  congrArg₂ _ (image_affine_rectangle flatOver) (image_affine_rectangle flatUnder)

/-- **The flattened crossing closing up each strip on itself.**  Let the flattened upper ribbon
of the standard crossing of ribbons run from the end of the first strip of a strip system to its
start, and the flattened lower ribbon from the end of the second strip to its start.  A band
family sweeping out the union of the strip system and the image of the crossing has two bands
more than the system, and its total linking integral is, up to an integer multiple of `16π`, the
outside term of the strip system plus `4π` times the sign of the Jacobian determinant of the
chart. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_flatCrossing_split
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t = flatOver (-3, t))
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, c 1 t = flatUnder (-3, t))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t = flatOver (3, t))
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, a 1 t = flatUnder (3, t))
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' flatCrossing) :
    n' = m + 2 ∧ ∃ z : ℤ, totalLinkingIntegral b' =
      4 * Real.pi * Real.sign ε + stripTerm φ bZ S a c + 16 * Real.pi * z := by
  obtain ⟨hJc, hJi, hJm, hJd, hJ⟩ := flatCrossingPiece_pair
  have hJ0 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, flatCrossingPiece r (0, t) = c r t := by
    intro r
    fin_cases r
    · intro t ht
      show flatOver (-3 + 6 * 0, t) = c 0 t
      rw [hc0 t ht, mul_zero, add_zero]
    · intro t ht
      show flatUnder (-3 + 6 * 0, t) = c 1 t
      rw [hc1 t ht, mul_zero, add_zero]
  have hJ1 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, flatCrossingPiece r (1, t) = a r t := by
    intro r
    fin_cases r
    · intro t ht
      show flatOver (-3 + 6 * 1, t) = a 0 t
      rw [ha0 t ht]
      norm_num
    · intro t ht
      show flatUnder (-3 + 6 * 1, t) = a 1 t
      rw [ha1 t ht]
      norm_num
  obtain ⟨hn, z, hz⟩ := h.exists_int_totalLinkingIntegral_of_split flatCrossingPiece
    hJc hJi hJm hJd hJ hJ0 hJ1 hb' (by rw [hU, image_flatCrossingPiece])
  refine ⟨hn, z, ?_⟩
  rw [hz]
  congr 2
  exact gaussLinking_closure_flatCrossing
    (contDiff_cubeMap (h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)))
    (injOn_cubeMap h.injOn) hε

/-- **The flattened crossing joining the two strips to each other.**  Let the flattened upper
ribbon of the standard crossing of ribbons run from the end of the first strip of a strip system
to the start of the second, and the flattened lower ribbon from the end of the second strip to
the start of the first.  A band family sweeping out the union of the strip system and the image
of the crossing has one band more than the system, and its total linking integral is, up to an
integer multiple of `16π`, the outside term of the strip system plus `4π` times the sign of the
Jacobian determinant of the chart. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_flatCrossing_join
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t = flatOver (-3, t))
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, c 1 t = flatUnder (-3, t))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t = flatUnder (3, t))
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, a 1 t = flatOver (3, t))
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hU : bandSet b' = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' flatCrossing) :
    n' = m + 1 ∧ ∃ z : ℤ, totalLinkingIntegral b' =
      4 * Real.pi * Real.sign ε + stripTerm φ bZ S a c + 16 * Real.pi * z := by
  obtain ⟨hJc, hJi, hJm, hJd, hJ⟩ := flatCrossingPiece_pair
  have hJ0 : ∀ r, ∀ t ∈ Icc (-1 : ℝ) 1, flatCrossingPiece r (0, t) = c r t := by
    intro r
    fin_cases r
    · intro t ht
      show flatOver (-3 + 6 * 0, t) = c 0 t
      rw [hc0 t ht, mul_zero, add_zero]
    · intro t ht
      show flatUnder (-3 + 6 * 0, t) = c 1 t
      rw [hc1 t ht, mul_zero, add_zero]
  have hJ1 : ∀ t ∈ Icc (-1 : ℝ) 1, flatCrossingPiece 0 (1, t) = a 1 t := by
    intro t ht
    show flatOver (-3 + 6 * 1, t) = a 1 t
    rw [ha1 t ht]
    norm_num
  have hJ1' : ∀ t ∈ Icc (-1 : ℝ) 1, flatCrossingPiece 1 (1, t) = a 0 t := by
    intro t ht
    show flatUnder (-3 + 6 * 1, t) = a 0 t
    rw [ha0 t ht]
    norm_num
  obtain ⟨hn, z, hz⟩ := h.exists_int_totalLinkingIntegral_of_join flatCrossingPiece
    hJc hJi hJm hJd hJ hJ0 hJ1 hJ1' hb' (by rw [hU, image_flatCrossingPiece])
  refine ⟨hn, z, ?_⟩
  rw [hz]
  congr 2
  exact gaussLinking_closure_flatCrossing
    (contDiff_cubeMap (h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)))
    (injOn_cubeMap h.injOn) hε

/-! ### Comparing the crossing with its smoothings -/

/-- **The `0`-smoothing of a crossing of two ribbons, each strip closed up by the crossing.**
Consider a strip system whose first strip runs from the east side of the cube to its west side
and whose second strip runs from the north side to the south side, the sides being the ends of
the flattened ribbons of the crossing.  If `b` sweeps out the strip system with the flattened
crossing in the cube and `b₀` the strip system with the flattened `0`-smoothing, then `b` has
two bands more than the system, `b₀` has one band more, and the total linking integral of `b₀`
is the one of `b` minus `4π` times the sign of the Jacobian determinant of the chart, up to an
integer multiple of `16π`. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_flatZero_of_split
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t = flatOver (-3, t))
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, c 1 t = flatUnder (-3, t))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t = flatOver (3, t))
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, a 1 t = flatUnder (3, t))
    {n n₀ : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (hU : bandSet b = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' flatCrossing)
    (hU₀ : bandSet b₀ = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' flatZeroSmoothing) :
    n = m + 2 ∧ n₀ = m + 1 ∧ ∃ z : ℤ, totalLinkingIntegral b₀ =
      totalLinkingIntegral b - 4 * Real.pi * Real.sign ε + 16 * Real.pi * z := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h1'' : |(- -1 : ℝ)| = 1 := by rw [neg_neg, abs_one]
  have h3 : (3 : ℝ) = 3 ∨ (3 : ℝ) = -3 := Or.inl rfl
  have hm3 : (-3 : ℝ) = 3 ∨ (-3 : ℝ) = -3 := Or.inr rfl
  obtain ⟨hn, z, hz⟩ :=
    h.exists_int_totalLinkingIntegral_flatCrossing_split hε hc0 hc1 ha0 ha1 hb hU
  obtain ⟨hn₀, z₀, hz₀⟩ := h.exists_int_totalLinkingIntegral_flatSmoothing_join (α := -1)
    (β := 1) (d₀ := 1) (d₁ := -1) h1' h1 (Or.inl rfl) (Or.inr rfl)
    (fun t ht => by
      rw [flatBallPiece_one_zero 1 h1' ht, hc0 t ht, flatOver_end hm3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_neg_one_zero (- -1) h1' ht, hc1 t ht, flatUnder_end hm3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_one_one (-1) h1 ht, ha1 t ht, flatUnder_end h3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_neg_one_one (-1) h1'' ht, ha0 t ht, flatOver_end h3 (abs_le.2 ht)]
      norm_num)
    hb₀ (by rw [hU₀, flatZeroSmoothing, neg_neg])
  refine ⟨hn, hn₀, z₀ - z, ?_⟩
  rw [hz₀, hz]
  push_cast
  ring

/-- **The `0`-smoothing of a crossing of two ribbons, the strips joined by the crossing.**
Consider a strip system whose first strip runs from the north side of the cube to its west side
and whose second strip runs from the east side to the south side, the sides being the ends of
the flattened ribbons of the crossing.  If `b` sweeps out the strip system with the flattened
crossing in the cube and `b₀` the strip system with the flattened `0`-smoothing, then `b` has
one band more than the system, `b₀` has two bands more, and the total linking integral of `b₀`
is the one of `b` minus `4π` times the sign of the Jacobian determinant of the chart, up to an
integer multiple of `16π`. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_flatZero_of_join
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t = flatOver (-3, t))
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, c 1 t = flatUnder (-3, t))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t = flatUnder (3, t))
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, a 1 t = flatOver (3, t))
    {n n₀ : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (hU : bandSet b = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' flatCrossing)
    (hU₀ : bandSet b₀ = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' flatZeroSmoothing) :
    n = m + 1 ∧ n₀ = m + 2 ∧ ∃ z : ℤ, totalLinkingIntegral b₀ =
      totalLinkingIntegral b - 4 * Real.pi * Real.sign ε + 16 * Real.pi * z := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h1'' : |(- -1 : ℝ)| = 1 := by rw [neg_neg, abs_one]
  have h3 : (3 : ℝ) = 3 ∨ (3 : ℝ) = -3 := Or.inl rfl
  have hm3 : (-3 : ℝ) = 3 ∨ (-3 : ℝ) = -3 := Or.inr rfl
  obtain ⟨hn, z, hz⟩ :=
    h.exists_int_totalLinkingIntegral_flatCrossing_join hε hc0 hc1 ha0 ha1 hb hU
  obtain ⟨hn₀, z₀, hz₀⟩ := h.exists_int_totalLinkingIntegral_flatSmoothing_split (α := -1)
    (β := 1) (d₀ := 1) (d₁ := -1) h1' h1 (Or.inl rfl) (Or.inr rfl)
    (fun t ht => by
      rw [flatBallPiece_one_zero 1 h1' ht, hc0 t ht, flatOver_end hm3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_neg_one_zero (- -1) h1' ht, hc1 t ht, flatUnder_end hm3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_one_one (-1) h1 ht, ha0 t ht, flatUnder_end h3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_neg_one_one (-1) h1'' ht, ha1 t ht, flatOver_end h3 (abs_le.2 ht)]
      norm_num)
    hb₀ (by rw [hU₀, flatZeroSmoothing, neg_neg])
  refine ⟨hn, hn₀, z₀ - z, ?_⟩
  rw [hz₀, hz]
  push_cast
  ring

/-- **The two smoothings of a crossing of a ribbon with itself.**  Consider a strip system whose
first strip runs from the north side of the cube to its west side and whose second strip runs
from the south side to the east side, the sides being the ends of the flattened ribbons of the
crossing.  If `b₀` sweeps out the strip system with the flattened `0`-smoothing in the cube and
`b∞` the strip system with the flattened `∞`-smoothing, then `b₀` has two bands more than the
system, `b∞` has one band more, and the two total linking integrals agree up to an integer
multiple of `16π`. -/
theorem IsStripSystem.exists_int_totalLinkingIntegral_flatInfty
    (h : IsStripSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ bZ S a c)
    (hc0 : ∀ t ∈ Icc (-1 : ℝ) 1, c 0 t = flatOver (-3, t))
    (hc1 : ∀ t ∈ Icc (-1 : ℝ) 1, c 1 t = flatOver (3, t))
    (ha0 : ∀ t ∈ Icc (-1 : ℝ) 1, a 0 t = flatUnder (3, t))
    (ha1 : ∀ t ∈ Icc (-1 : ℝ) 1, a 1 t = flatUnder (-3, t))
    {n₀ n₁ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b₁ : Fin n₁ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (hb₁ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₁)
    (hU₀ : bandSet b₀ = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' flatZeroSmoothing)
    (hU₁ : bandSet b₁ = bandSet bZ ∪ (S 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
        S 1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪ φ '' flatInftySmoothing) :
    n₀ = m + 2 ∧ n₁ = m + 1 ∧ ∃ z : ℤ, totalLinkingIntegral b₁ =
      totalLinkingIntegral b₀ + 16 * Real.pi * z := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have h1'' : |(- -1 : ℝ)| = 1 := by rw [neg_neg, abs_one]
  have h3 : (3 : ℝ) = 3 ∨ (3 : ℝ) = -3 := Or.inl rfl
  have hm3 : (-3 : ℝ) = 3 ∨ (-3 : ℝ) = -3 := Or.inr rfl
  obtain ⟨hn₀, z₀, hz₀⟩ := h.exists_int_totalLinkingIntegral_flatSmoothing_split (α := -1)
    (β := 1) (d₀ := 1) (d₁ := 1) h1' h1 (Or.inl rfl) (Or.inl rfl)
    (fun t ht => by
      rw [flatBallPiece_one_zero 1 h1' ht, hc0 t ht, flatOver_end hm3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_one_zero (-1) h1'' ht, hc1 t ht, flatOver_end h3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_one_one (-1) h1 ht, ha0 t ht, flatUnder_end h3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_one_one (- -1) h1' ht, ha1 t ht, flatUnder_end hm3 (abs_le.2 ht)]
      norm_num)
    hb₀ (by rw [hU₀, flatZeroSmoothing, neg_neg])
  obtain ⟨hn₁, z₁, hz₁⟩ := h.exists_int_totalLinkingIntegral_flatSmoothing_join (α := -1)
    (β := -1) (d₀ := 1) (d₁ := 1) h1' h1' (Or.inl rfl) (Or.inl rfl)
    (fun t ht => by
      rw [flatBallPiece_one_zero (-1) h1' ht, hc0 t ht, flatOver_end hm3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_one_zero (- -1) h1'' ht, hc1 t ht, flatOver_end h3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_one_one (-1) h1' ht, ha1 t ht, flatUnder_end hm3 (abs_le.2 ht)]
      norm_num)
    (fun t ht => by
      rw [flatBallPiece_one_one (- -1) h1'' ht, ha0 t ht, flatUnder_end h3 (abs_le.2 ht)]
      norm_num)
    hb₁ (by rw [hU₁, flatInftySmoothing, neg_neg])
  refine ⟨hn₀, hn₁, z₁ - z₀, ?_⟩
  rw [hz₁, hz₀]
  push_cast
  ring

end Skein
