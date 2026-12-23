/-
An arc of the equator pushed over a quarter of the 3-sphere.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Suspension
import Canon.Lemmas.SpineCalculus.AlexanderTrick
import Canon.Lemmas.Topology.SpaceShear

/-!
# From the equator to the outer meridian across a quarter sphere

The quarter `x₀, x₃ ≥ 0` of `S³` is, after scaling to `|x₀| + |x₁| + |x₂| + |x₃| = 1`, an
octahedron in the coordinates `x₁`, `x₂`, `x₃ - x₀`.  There the equator and the path through the
two poles are sections of one linear function, and a shear carries one to the other.

## Main results

* `QuantumHyperbolic.BraidComplex.exists_shear_image`: shears carry graphs to graphs.
* `QuantumHyperbolic.BraidComplex.exists_equator_to_poles`: the homeomorphism.
-/

noncomputable section

open Metric Set Function
open scoped Topology

namespace QuantumHyperbolic.BraidComplex

/-- The points of `S³` with given vanishing set of `f` over the graph of `w` in the chart `φ`. -/
def levelGraph (φ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → Fin 3 → ℝ)
    (f : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ) (w : ℝ → ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | f p = 0 ∧ ∃ s, |s| ≤ 1 ∧ φ p = ![s, w s, 0]}

/-- An injective continuous map of an open set of `S³` off a point to space is open. -/
theorem isOpen_image_of_injOn_sphere {φ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → Fin 3 → ℝ}
    (hφ : Continuous φ) {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hU : IsOpen U) (hinj : InjOn φ U) (h3 : ∀ p ∈ U, p.1 3 ≠ -1) : IsOpen (φ '' U) := by
  have hinj' : InjOn (φ ∘ SpineCalculus.capInv) (SpineCalculus.capInv ⁻¹' U) :=
      fun y hy z hz h => by
    rw [← SpineCalculus.capProj_capInv y, ← SpineCalculus.capProj_capInv z, hinj hy hz h]
  have h := Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp)
    (hU.preimage SpineCalculus.continuous_capInv)
    (hφ.comp SpineCalculus.continuous_capInv).continuousOn hinj'
  have hrange : U ⊆ range SpineCalculus.capInv := fun p hp =>
    ⟨SpineCalculus.capProj p, SpineCalculus.capInv_capProj (h3 p hp)⟩
  rwa [image_comp, image_preimage_eq_of_subset hrange] at h

/-- **Shears carry graphs to graphs.** -/
theorem exists_shear_image {φ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → Fin 3 → ℝ}
    (hφ : Continuous φ) {O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hinj : InjOn φ O) (h3 : ∀ p ∈ O, p.1 3 ≠ -1)
    {f : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ} (hf : Continuous f)
    (hf0 : ∀ p, 0 ≤ f p) (hinj0 : InjOn φ (f ⁻¹' {0})) {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (huv : ∀ s, |s| ≤ 1 → 0 ≤ u s ∧ u s ≤ v s ∧ v s ≤ 1 - |s|)
    (hseg : ∀ s, |s| ≤ 1 → ∀ t ∈ Icc (u s) (v s),
      ∃ q, f q = 0 ∧ φ q = ![s, t, 0] ∧ (|s| < 1 → q ∈ O) ∧ (|s| = 1 → q ∉ O)) :
    ∃ Φ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ p ∉ O, Φ p = p) ∧ Φ '' levelGraph φ f u = levelGraph φ f v := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := Manifold3.exists_shear hφ hO hinj
    (fun U hUO hU => isOpen_image_of_injOn_sphere hφ hU (hinj.mono hUO) fun p hp => h3 p (hUO hp))
    hf hf0 hu hv (fun s hs => huv s hs.le)
    (fun s hs t ht => by
      obtain ⟨q, h1, h2, h4, -⟩ := hseg s hs.le t ht
      exact ⟨q, h4 hs, h1, h2⟩)
    (fun p p' hp hp' _ _ _ h => hinj0 hp' hp h)
  have key : ∀ p ∈ levelGraph φ f u, ∀ s, |s| ≤ 1 → φ p = ![s, u s, 0] →
      f (Φ p) = 0 ∧ φ (Φ p) = ![s, v s, 0] := by
    rintro p ⟨hp, -⟩ s hs hps
    obtain ⟨q, hq, hqs, hqO, hqO'⟩ := hseg s hs (u s) ⟨le_rfl, (huv s hs).2.1⟩
    obtain rfl : q = p := hinj0 hq hp (hqs.trans hps.symm)
    rcases hs.lt_or_eq with h | h
    · exact (hΦ' q (hqO h) hq s h hps).2
    · rw [hΦ q (hqO' h)]
      obtain ⟨a, b, c⟩ := huv s hs
      have : v s = u s := by linarith
      exact ⟨hq, by rw [hps, this]⟩
  refine ⟨Φ, hΦ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs, hps⟩ := hp.2
    obtain ⟨h1, h2⟩ := key p hp s hs hps
    exact ⟨h1, s, hs, h2⟩
  · rintro y ⟨hy, s, hs, hys⟩
    obtain ⟨q, hq, hqs, -, -⟩ := hseg s hs (u s) ⟨le_rfl, (huv s hs).2.1⟩
    have hqg : q ∈ levelGraph φ f u := ⟨hq, s, hs, hqs⟩
    obtain ⟨h1, h2⟩ := key q hqg s hs hqs
    exact ⟨q, hqg, hinj0 h1 hy (h2.trans hys.symm)⟩

/-- The quarter `x₀, x₃ ≥ 0`. -/
def quarterSphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {p | 0 ≤ p.1 0 ∧ 0 ≤ p.1 3}

/-- The two ends `± e₁` of the arcs. -/
def arcEnds : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | p.1 0 = 0 ∧ p.1 2 = 0 ∧ p.1 3 = 0}

/-- The half of the equator in the quarter. -/
def equatorArc : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | 0 ≤ p.1 0 ∧ p.1 2 = 0 ∧ p.1 3 = 0}

/-- The arc from `-e₁` to the upper pole on the rim. -/
def upperArc : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | p.1 0 = 0 ∧ p.1 3 = 0 ∧ p.1 1 ≤ 0 ∧ 0 ≤ p.1 2}

/-- The arc from the lower pole to `e₁` on the rim. -/
def lowerArc : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | p.1 0 = 0 ∧ p.1 3 = 0 ∧ 0 ≤ p.1 1 ∧ p.1 2 ≤ 0}

theorem isClosed_arcEnds : IsClosed arcEnds :=
  (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const))

theorem continuous_coord (i : Fin 4) :
    Continuous fun p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => p.1 i := by fun_prop

/-- The sum of the absolute values of the coordinates. -/
def absSum (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ℝ :=
  |p.1 0| + |p.1 1| + |p.1 2| + |p.1 3|

theorem sum_sq_coord (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := by
  have h : ‖p.1‖ = 1 := by simp
  rw [← Knot.norm_sq_eq_sum_four, h, one_pow]

theorem absSum_pos (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : 0 < absSum p := by
  have := sum_sq_coord p
  unfold absSum
  nlinarith [abs_nonneg (p.1 0), abs_nonneg (p.1 1), abs_nonneg (p.1 2), abs_nonneg (p.1 3),
    sq_abs (p.1 0), sq_abs (p.1 1), sq_abs (p.1 2), sq_abs (p.1 3)]

/-- The negative parts of `a` and `b`. -/
def negSum (a b : ℝ) : ℝ := max (-a) 0 + max (-b) 0

/-- The octahedral coordinates, scaled out where `x₀` or `x₃` is negative. -/
def octCoord (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ℝ × ℝ × ℝ :=
  let σ := 1 + 4 * negSum (p.1 0 / absSum p) (p.1 3 / absSum p)
  (σ * (p.1 1 / absSum p), σ * (p.1 2 / absSum p), σ * ((p.1 3 - p.1 0) / absSum p))

theorem continuous_octCoord : Continuous octCoord := by
  have hL : Continuous absSum := by unfold absSum; fun_prop
  have h : ∀ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ,
      Continuous g → Continuous fun p => g p / absSum p :=
    fun g hg => hg.div hL fun p => (absSum_pos p).ne'
  have h0 := h _ (continuous_coord 0)
  have h1 := h _ (continuous_coord 1)
  have h2 := h _ (continuous_coord 2)
  have h3 := h _ (continuous_coord 3)
  have h30 := h _ ((continuous_coord 3).sub (continuous_coord 0))
  simp only [Pi.sub_apply] at h30
  have hσ : Continuous fun p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      1 + 4 * negSum (p.1 0 / absSum p) (p.1 3 / absSum p) := by
    unfold negSum
    exact continuous_const.add (continuous_const.mul
      ((h0.neg.max continuous_const).add (h3.neg.max continuous_const)))
  exact (hσ.mul h1).prodMk ((hσ.mul h2).prodMk (hσ.mul h30))

theorem negSum_facts (a b : ℝ) :
    0 ≤ negSum a b ∧ negSum a b ≤ |a| + |b| ∧ a + b + 2 * negSum a b = |a| + |b| ∧
      |b - a| ≤ |a| + |b| ∧
      (negSum a b = 0 ∨ |b - a| = |a| + |b| ∨ negSum a b = -(a + b) ∧ negSum a b = |a| + |b|) := by
  have h : |b - a| ≤ |a| + |b| := by
    rw [add_comm |a|]
    exact abs_sub _ _
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · have e : negSum a b = 0 := by simp [negSum, ha, hb]
    rw [abs_of_nonneg ha, abs_of_nonneg hb] at h ⊢
    exact ⟨e.ge, by linarith, by linarith, h, Or.inl e⟩
  · have e : negSum a b = -b := by simp [negSum, ha, hb]
    rw [abs_of_nonneg ha, abs_of_nonpos hb] at h ⊢
    exact ⟨by linarith, by linarith, by linarith, h,
      Or.inr (Or.inl (by rw [abs_of_nonpos (by linarith)]; ring))⟩
  · have e : negSum a b = -a := by simp [negSum, ha, hb]
    rw [abs_of_nonpos ha, abs_of_nonneg hb] at h ⊢
    exact ⟨by linarith, by linarith, by linarith, h,
      Or.inr (Or.inl (by rw [abs_of_nonneg (by linarith)]; ring))⟩
  · have e : negSum a b = -a + -b := by simp [negSum, ha, hb]
    rw [abs_of_nonpos ha, abs_of_nonpos hb] at h ⊢
    exact ⟨by linarith, e.le, by linarith, h, Or.inr (Or.inr ⟨by linarith, e⟩)⟩

/-- The scaling tells points apart near the quarter, in one direction. -/
theorem negSum_le_of_scaled_eq {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (ha : |a₀| + |a₁| + |a₂| + |a₃| = 1) (hb : |b₀| + |b₁| + |b₂| + |b₃| = 1)
    (hWb : -(1 / 4) < b₀ + b₃)
    (h1 : (1 + 4 * negSum a₀ a₃) * a₁ = (1 + 4 * negSum b₀ b₃) * b₁)
    (h2 : (1 + 4 * negSum a₀ a₃) * a₂ = (1 + 4 * negSum b₀ b₃) * b₂)
    (h3 : (1 + 4 * negSum a₀ a₃) * (a₃ - a₀) = (1 + 4 * negSum b₀ b₃) * (b₃ - b₀)) :
    negSum b₀ b₃ ≤ negSum a₀ a₃ := by
  obtain ⟨hNa, hNar, -, hda, -⟩ := negSum_facts a₀ a₃
  obtain ⟨hNb, hNbr, -, -, hbcase⟩ := negSum_facts b₀ b₃
  set Na := negSum a₀ a₃
  set Nb := negSum b₀ b₃
  by_contra hlt
  rw [not_le] at hlt
  have hsa : 0 < 1 + 4 * Na := by linarith
  have hsb : 0 < 1 + 4 * Nb := by linarith
  have e : (1 + 4 * Na) * (1 - (|a₀| + |a₃|)) = (1 + 4 * Nb) * (1 - (|b₀| + |b₃|)) := by
    have e1 := congrArg abs h1
    have e2 := congrArg abs h2
    rw [abs_mul, abs_mul, abs_of_pos hsa, abs_of_pos hsb] at e1 e2
    rw [show 1 - (|a₀| + |a₃|) = |a₁| + |a₂| by linarith,
      show 1 - (|b₀| + |b₃|) = |b₁| + |b₂| by linarith]
    linarith
  have hrb : |b₀| + |b₃| ≤ 1 := by linarith [abs_nonneg b₁, abs_nonneg b₂]
  have hle : |a₀| + |a₃| ≤ |b₀| + |b₃| := by nlinarith
  have hd := congrArg abs h3
  rw [abs_mul, abs_mul, abs_of_pos hsa, abs_of_pos hsb] at hd
  rcases hbcase with h | h | ⟨h, h'⟩
  · linarith
  · rw [h] at hd
    have : 0 < |b₀| + |b₃| := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (hda.trans hle) hsa.le]
  · rcases hle.lt_or_eq with hl | hl
    · have : (1 + 4 * Na) * (1 - (|a₀| + |a₃|)) ≤
          (1 + 4 * (|a₀| + |a₃|)) * (1 - (|a₀| + |a₃|)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    · rw [hl] at e
      nlinarith

/-- **The octahedral coordinates are injective near the quarter.** -/
theorem injOn_octCoord : InjOn octCoord {p | -(absSum p / 4) < p.1 0 + p.1 3} := by
  intro p hp q hq h
  have hL := absSum_pos p
  have hM := absSum_pos q
  set a : Fin 4 → ℝ := fun i => p.1 i / absSum p with ha
  set b : Fin 4 → ℝ := fun i => q.1 i / absSum q with hb
  have hunit : ∀ r : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      |r.1 0 / absSum r| + |r.1 1 / absSum r| + |r.1 2 / absSum r| +
      |r.1 3 / absSum r| = 1 := fun r => by
    simp only [abs_div, abs_of_pos (absSum_pos r), ← add_div]
    exact div_self (absSum_pos r).ne'
  have hW : ∀ r : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), -(absSum r / 4) < r.1 0 + r.1 3 →
      -(1 / 4) < r.1 0 / absSum r + r.1 3 / absSum r := fun r hr => by
    rw [← add_div, lt_div_iff₀ (absSum_pos r)]
    linarith
  simp only [octCoord, Prod.ext_iff, sub_div] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hN : negSum (a 0) (a 3) = negSum (b 0) (b 3) := le_antisymm
    (negSum_le_of_scaled_eq (hunit q) (hunit p) (hW p hp) h1.symm h2.symm h3.symm)
    (negSum_le_of_scaled_eq (hunit p) (hunit q) (hW q hq) h1 h2 h3)
  obtain ⟨hn0, -, hna, -, -⟩ := negSum_facts (a 0) (a 3)
  obtain ⟨-, -, hnb, -, -⟩ := negSum_facts (b 0) (b 3)
  simp only [ha, hb] at hN hn0 hna hnb
  rw [← hN] at h1 h2 h3 hnb
  set N := negSum (p.1 0 / absSum p) (p.1 3 / absSum p)
  have hσ : 1 + 4 * N ≠ 0 := by linarith
  have e1 := mul_left_cancel₀ hσ h1
  have e2 := mul_left_cancel₀ hσ h2
  have e30 := mul_left_cancel₀ hσ h3
  have u1 := hunit p
  have u2 := hunit q
  rw [e1, e2] at u1
  have e0 : p.1 0 / absSum p = q.1 0 / absSum q := by linarith
  have e3 : p.1 3 / absSum p = q.1 3 / absSum q := by linarith
  set t := absSum p / absSum q with htdef
  have hi : ∀ i, p.1 i = t * q.1 i := by
    intro i
    have : p.1 i / absSum p = q.1 i / absSum q := by fin_cases i <;> assumption
    rw [div_eq_div_iff hL.ne' hM.ne'] at this
    rw [htdef, div_mul_eq_mul_div, eq_div_iff hM.ne', this]
    ring
  have hp2 := sum_sq_coord p
  rw [hi 0, hi 1, hi 2, hi 3] at hp2
  have ht : t ^ 2 = 1 := by linear_combination hp2 - t ^ 2 * sum_sq_coord q
  have : t = 1 := by
    rcases sq_eq_one_iff.1 ht with h | h
    · exact h
    · have : 0 < t := div_pos hL hM
      linarith
  apply Subtype.ext
  ext i
  rw [hi i, this, one_mul]

/-- The ratio of the third coordinate of the path through the poles to `1 - |s|`. -/
def riseRatio (s : ℝ) : ℝ := max 0 (1 - 2 * |s|) / max (1 / 2) (1 - |s|)

/-- The ratio of the second coordinate of the path through the poles to `1 - |s|`. -/
def turnRatio (s : ℝ) : ℝ := -2 * s / max (1 - |s|) |s|

theorem riseRatio_nonneg (s : ℝ) : 0 ≤ riseRatio s :=
  div_nonneg (le_max_left _ _) (le_trans (by norm_num) (le_max_left _ _))

theorem continuous_riseRatio : Continuous riseRatio :=
  Continuous.div (by fun_prop) (by fun_prop) fun s =>
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)).ne'

theorem continuous_turnRatio : Continuous turnRatio :=
  Continuous.div (by fun_prop) (by fun_prop) fun s => by
    have h1 := le_max_left (1 - |s|) |s|
    have h2 := le_max_right (1 - |s|) |s|
    linarith

theorem ratio_middle {s : ℝ} (hs : |s| ≤ 1 / 2) :
    (1 - |s|) * riseRatio s = 1 - 2 * |s| ∧ (1 - |s|) * turnRatio s = -2 * s := by
  rw [riseRatio, turnRatio, max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_left (by linarith)]
  constructor <;> exact mul_div_cancel₀ _ (by linarith)

theorem ratio_west {s : ℝ} (hs : s ≤ -(1 / 2)) : riseRatio s = 0 ∧ turnRatio s = 2 := by
  rw [riseRatio, turnRatio, abs_of_nonpos (by linarith : s ≤ 0), max_eq_left (a := (0 : ℝ))
    (by linarith), max_eq_right (a := 1 - -s) (by linarith)]
  refine ⟨zero_div _, ?_⟩
  rw [div_eq_iff (by linarith : -s ≠ 0)]
  ring

theorem ratio_east {s : ℝ} (hs : 1 / 2 ≤ s) : riseRatio s = 0 ∧ turnRatio s = -2 := by
  rw [riseRatio, turnRatio, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s), max_eq_left (a := (0 : ℝ))
    (by linarith), max_eq_right (a := 1 - s) (by linarith)]
  refine ⟨zero_div _, ?_⟩
  rw [div_eq_iff (by linarith : s ≠ 0)]

/-- The linear change of the octahedral coordinates that straightens both arcs. -/
def sectionMap (y : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  let s := y.1 - y.2.1 / 2
  let t := (y.2.2 + (1 - |s|)) / (1 + riseRatio s)
  ![s, t, y.2.1 - t * turnRatio s]

theorem continuous_sectionMap : Continuous sectionMap := by
  have hs : Continuous fun y : ℝ × ℝ × ℝ => y.1 - y.2.1 / 2 := by fun_prop
  have ht : Continuous fun y : ℝ × ℝ × ℝ =>
      (y.2.2 + (1 - |y.1 - y.2.1 / 2|)) / (1 + riseRatio (y.1 - y.2.1 / 2)) :=
    Continuous.div (by fun_prop) (continuous_const.add (continuous_riseRatio.comp hs)) fun y => by
      linarith [riseRatio_nonneg (y.1 - y.2.1 / 2)]
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa [sectionMap] using hs
  · simpa [sectionMap] using ht
  · have := ((continuous_fst.comp continuous_snd : Continuous fun y : ℝ × ℝ × ℝ => y.2.1).sub
      (ht.mul (continuous_turnRatio.comp hs)))
    exact this

theorem sectionMap_injective : Injective sectionMap := by
  intro y z h
  have h0 : y.1 - y.2.1 / 2 = z.1 - z.2.1 / 2 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [sectionMap, h0] at h1 h2
  rw [div_eq_div_iff (by linarith [riseRatio_nonneg (z.1 - z.2.1 / 2)])
    (by linarith [riseRatio_nonneg (z.1 - z.2.1 / 2)])] at h1
  have e3 : y.2.2 = z.2.2 := by
    have := mul_right_cancel₀ (by linarith [riseRatio_nonneg (z.1 - z.2.1 / 2)]) h1
    linarith
  rw [e3] at h2
  have e2 : y.2.1 = z.2.1 := by linarith
  exact Prod.ext (by linarith) (Prod.ext e2 e3)

/-- The segment between the arcs over `s`, with parameter `t`. -/
def segmentPoint (s t : ℝ) : ℝ × ℝ × ℝ :=
  (s + t * turnRatio s / 2, t * turnRatio s, t * (1 + riseRatio s) - (1 - |s|))

theorem sectionMap_segmentPoint (s t : ℝ) : sectionMap (segmentPoint s t) = ![s, t, 0] := by
  have : 1 + riseRatio s ≠ 0 := by linarith [riseRatio_nonneg s]
  funext i
  fin_cases i <;> simp [sectionMap, segmentPoint, this]

/-- The path through the poles stays on the boundary of the octahedron. -/
theorem pathPoint_gauge {s : ℝ} (hs : |s| ≤ 1) :
    |s + (1 - |s|) * turnRatio s / 2| + |(1 - |s|) * turnRatio s| +
      |(1 - |s|) * riseRatio s| = 1 := by
  rcases le_total |s| (1 / 2) with h | h
  · obtain ⟨e1, e2⟩ := ratio_middle h
    rw [e1, e2, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * |s|), abs_mul,
      show s + -2 * s / 2 = 0 by ring]
    norm_num
  obtain ⟨a, b⟩ := abs_le.1 hs
  rcases le_abs.1 h with h' | h'
  · obtain ⟨e1, e2⟩ := ratio_east h'
    rw [e1, e2, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s), mul_zero, abs_zero, add_zero,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ s + (1 - s) * -2 / 2),
      abs_of_nonpos (by linarith : (1 - s) * -2 ≤ 0)]
    ring
  · obtain ⟨e1, e2⟩ := ratio_west (by linarith : s ≤ -(1 / 2))
    rw [e1, e2, abs_of_nonpos (by linarith : s ≤ 0), mul_zero, abs_zero, add_zero,
      abs_of_nonpos (by linarith : s + (1 - -s) * 2 / 2 ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ (1 - -s) * 2)]
    ring

theorem segmentPoint_mem {s t : ℝ} (hs : |s| ≤ 1) (h0 : 0 ≤ t) (h1 : t ≤ 1 - |s|) :
    |(segmentPoint s t).1| + |(segmentPoint s t).2.1| + |(segmentPoint s t).2.2| ≤ 1 := by
  obtain ⟨w, hw0, hw1, rfl⟩ : ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ w * (1 - |s|) = t := by
    rcases hs.lt_or_eq with h | h
    · exact ⟨t / (1 - |s|), div_nonneg h0 (by linarith), (div_le_one (by linarith)).2 h1,
        div_mul_cancel₀ _ (by linarith)⟩
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  have hP := pathPoint_gauge hs
  set D := (1 - |s|) * turnRatio s
  set R := (1 - |s|) * riseRatio s
  have e1 : (segmentPoint s (w * (1 - |s|))).1 = (1 - w) * s + w * (s + D / 2) := by
    simp only [segmentPoint, D]; ring
  have e2 : (segmentPoint s (w * (1 - |s|))).2.1 = w * D := by simp only [segmentPoint, D]; ring
  have e3 : (segmentPoint s (w * (1 - |s|))).2.2 = (1 - w) * -(1 - |s|) + w * R := by
    simp only [segmentPoint, R]; ring
  rw [e1, e2, e3, abs_mul w D, abs_of_nonneg hw0]
  have t1 : |(1 - w) * s + w * (s + D / 2)| ≤ (1 - w) * |s| + w * |s + D / 2| :=
    (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (sub_nonneg.2 hw1)])
  have t3 : |(1 - w) * -(1 - |s|) + w * R| ≤ (1 - w) * (1 - |s|) + w * |R| :=
    (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (sub_nonneg.2 hw1), abs_neg,
        abs_of_nonneg (sub_nonneg.2 hs)])
  have t4 : w * |s + D / 2| + w * |D| + w * |R| = w := by rw [← mul_add, ← mul_add, hP, mul_one]
  nlinarith

/-- The point of the quarter with given octahedral coordinates. -/
theorem exists_octCoord_eq {y : ℝ × ℝ × ℝ} (hy : |y.1| + |y.2.1| + |y.2.2| ≤ 1) :
    ∃ p ∈ quarterSphere, ∃ L, 0 < L ∧ octCoord p = y ∧ p.1 1 = L * y.1 ∧ p.1 2 = L * y.2.1 ∧
      p.1 0 = L * ((1 - |y.1| - |y.2.1| - y.2.2) / 2) ∧
      p.1 3 = L * ((1 - |y.1| - |y.2.1| + y.2.2) / 2) := by
  obtain ⟨a, b⟩ := abs_le.1 (le_refl |y.2.2|)
  set X : EuclideanSpace ℝ (Fin 4) := !₂[(1 - |y.1| - |y.2.1| - y.2.2) / 2, y.1, y.2.1,
    (1 - |y.1| - |y.2.1| + y.2.2) / 2] with hX
  have hX0 : 0 ≤ X 0 := by simp [hX]; linarith
  have hX3 : 0 ≤ X 3 := by simp [hX]; linarith
  have hsum : |X 0| + |X 1| + |X 2| + |X 3| = 1 := by
    rw [abs_of_nonneg hX0, abs_of_nonneg hX3]
    simp [hX]
    ring
  have hne : X ≠ 0 := fun h => by simp [h] at hsum
  have hn : 0 < ‖X‖ := norm_pos_iff.2 hne
  let p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨‖X‖⁻¹ • X, by simp [norm_smul, hn.ne']⟩
  have hp : ∀ i, p.1 i = ‖X‖⁻¹ * X i := fun i => by simp [p]
  have hL : absSum p = ‖X‖⁻¹ := by
    simp only [absSum, hp, abs_mul, abs_of_pos (inv_pos.2 hn)]
    rw [← mul_add, ← mul_add, ← mul_add, hsum, mul_one]
  have hdiv : ∀ i, p.1 i / absSum p = X i := fun i => by
    rw [hL, hp, mul_div_cancel_left₀ _ (inv_pos.2 hn).ne']
  refine ⟨p, ⟨by rw [hp]; positivity, by rw [hp]; positivity⟩, ‖X‖⁻¹, inv_pos.2 hn, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp only [octCoord, sub_div, hdiv]
    have hN : negSum (X 0) (X 3) = 0 := by simp [negSum, hX0, hX3]
    rw [hN]
    simp [hX]
    ring_nf
  all_goals rw [hp]; simp [hX]

theorem negSum_of_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : negSum a b = 0 := by
  simp [negSum, ha, hb]

/-- **Across the quarter sphere.** -/
theorem exists_equator_to_poles {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsClosed C) (hCq : C ∩ quarterSphere ⊆ arcEnds) :
    ∃ Φ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ p ∈ C, Φ p = p) ∧
      (∀ p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), p.1 3 < -(1 / 2) → Φ p = p) ∧
      Φ '' equatorArc = upperArc ∪ outerMeridian ∪ lowerArc := by
  set W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {p | -(absSum p / 4) < p.1 0 + p.1 3}
  set O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Cᶜ ∩ arcEndsᶜ ∩ W ∩ {p | -(1 / 2) < p.1 3}
  have hO : IsOpen O := by
    refine ((hC.isOpen_compl.inter isClosed_arcEnds.isOpen_compl).inter ?_).inter
      (isOpen_lt continuous_const (continuous_coord 3))
    exact isOpen_lt (by unfold absSum; fun_prop) (by fun_prop)
  set φ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → Fin 3 → ℝ := sectionMap ∘ octCoord
  set f : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ := fun p => max 0 (-(p.1 0 + p.1 3))
  have hinjW : InjOn φ W := sectionMap_injective.injOn.comp injOn_octCoord (mapsTo_univ _ _)
  have hf0W : f ⁻¹' {0} ⊆ W := fun p hp => by
    have hp' : max 0 (-(p.1 0 + p.1 3)) = 0 := hp
    have := le_max_right 0 (-(p.1 0 + p.1 3))
    show -(absSum p / 4) < _
    linarith [absSum_pos p]
  have hseg : ∀ s, |s| ≤ 1 → ∀ t ∈ Icc (0 : ℝ) (1 - |s|), ∃ q, f q = 0 ∧ φ q = ![s, t, 0] ∧
      (|s| < 1 → q ∈ O) ∧ (|s| = 1 → q ∉ O) := by
    intro s hs t ht
    obtain ⟨q, hq, L, hL, hqy, q1, q2, q0, q3⟩ := exists_octCoord_eq (segmentPoint_mem hs ht.1 ht.2)
    have hf : f q = 0 := max_eq_left (by linarith [hq.1, hq.2])
    refine ⟨q, hf, by simp [φ, hqy, sectionMap_segmentPoint], fun h => ?_, fun h hqO => ?_⟩
    · have hends : q ∉ arcEnds := by
        rintro ⟨e0, e2, e3⟩
        rw [q2, mul_eq_zero, or_iff_right hL.ne'] at e2
        rw [q0, mul_eq_zero, or_iff_right hL.ne'] at e0
        rw [q3, mul_eq_zero, or_iff_right hL.ne'] at e3
        have e1 : (segmentPoint s t).1 = s + (segmentPoint s t).2.1 / 2 := by
          simp [segmentPoint]
        rw [e2] at e1 e0
        rw [e1] at e0
        simp at e0
        simp [e2, e1] at e3
        linarith [abs_nonneg s]
      exact ⟨⟨⟨fun hqC => hends (hCq ⟨hqC, hq⟩), hends⟩, hf0W hf⟩,
        lt_of_lt_of_le (by norm_num) hq.2⟩
    · have ht0 : t = 0 := le_antisymm (by linarith [ht.2]) ht.1
      simp [segmentPoint, ht0, h] at q0 q2 q3
      exact hqO.1.1.2 ⟨q0, q2, q3⟩
  obtain ⟨Φ, hΦ, hΦi⟩ := exists_shear_image (φ := φ) (u := fun _ => 0) (v := fun s => 1 - |s|)
    (continuous_sectionMap.comp continuous_octCoord) hO
    (hinjW.mono fun p hp => hp.1.2)
    (fun p hp h => by have h' := hp.2; simp only [mem_ofPred_eq, h] at h'; norm_num at h')
    (f := f) (by fun_prop) (fun p => le_max_left _ _) (hinjW.mono hf0W) continuous_const
    (by fun_prop) (fun s hs => ⟨le_rfl, by linarith, le_rfl⟩) hseg
  refine ⟨Φ, fun p hp => hΦ p fun h => h.1.1.1 hp,
    fun p hp => hΦ p fun h => by have h' : -(1 / 2) < p.1 3 := h.2; linarith, ?_⟩
  have hoct : ∀ p ∈ quarterSphere, octCoord p =
      (p.1 1 / absSum p, p.1 2 / absSum p, (p.1 3 - p.1 0) / absSum p) := fun p hp => by
    simp [octCoord, negSum_of_quarter (div_nonneg hp.1 (absSum_pos p).le)
      (div_nonneg hp.2 (absSum_pos p).le)]
  have hf_quarter : ∀ p ∈ quarterSphere, f p = 0 := fun p hp =>
    max_eq_left (by linarith [hp.1, hp.2])
  have hu : equatorArc = levelGraph φ f fun _ => 0 := by
    ext p
    constructor
    · rintro ⟨h0, h2, h3⟩
      have hq : p ∈ quarterSphere := ⟨h0, h3.ge⟩
      have hL := absSum_pos p
      have hLe : absSum p = p.1 0 + |p.1 1| := by simp [absSum, h2, h3, abs_of_nonneg h0]
      refine ⟨hf_quarter p hq, p.1 1 / absSum p, ?_, ?_⟩
      · rw [abs_div, abs_of_pos hL, div_le_one hL]
        linarith
      · rw [← sectionMap_segmentPoint]
        show sectionMap (octCoord p) = _
        congr 1
        rw [hoct p hq]
        simp [segmentPoint, h2, h3, abs_div, abs_of_pos hL]
        field_simp
        linarith
    · rintro ⟨hp, s, hs, hps⟩
      obtain ⟨q, hq, L, hL, hqy, -, q2, q0, q3⟩ :=
        exists_octCoord_eq (segmentPoint_mem hs le_rfl (sub_nonneg.2 hs))
      obtain rfl : q = p := hinjW.mono hf0W (hf_quarter q hq) hp
        (by simp [φ, hqy, sectionMap_segmentPoint] at hps ⊢; rw [hps])
      simp [segmentPoint] at q2 q3
      exact ⟨hq.1, q2, q3⟩
  have hv : upperArc ∪ outerMeridian ∪ lowerArc = levelGraph φ f fun s => 1 - |s| := by
    ext p
    constructor
    · intro hp
      have hq : p ∈ quarterSphere := by
        rcases hp with (⟨h0, h3, -, -⟩ | ⟨h0, -, h3⟩) | ⟨h0, h3, -, -⟩
        · exact ⟨h0.ge, h3.ge⟩
        · exact ⟨h0.ge, h3⟩
        · exact ⟨h0.ge, h3.ge⟩
      have hL := absSum_pos p
      refine ⟨hf_quarter p hq, p.1 1 / absSum p - p.1 2 / absSum p / 2, ?_⟩
      set s := p.1 1 / absSum p - p.1 2 / absSum p / 2 with hs
      rcases hp with (⟨h0, h3, h1, h2⟩ | ⟨h0, h1, h3⟩) | ⟨h0, h3, h1, h2⟩
      · have hLe : absSum p = -p.1 1 + p.1 2 := by
          simp [absSum, h0, h3, abs_of_nonpos h1, abs_of_nonneg h2]
        have hy : p.1 2 / absSum p - p.1 1 / absSum p = 1 := by
          rw [← sub_div, div_eq_one_iff_eq hL.ne']; linarith
        have hy1 : p.1 1 / absSum p ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hL.le
        have hy2 : 0 ≤ p.1 2 / absSum p := div_nonneg h2 hL.le
        have hs' : s ≤ -(1 / 2) := by rw [hs]; linarith
        obtain ⟨e1, e2⟩ := ratio_west hs'
        have hsa : |s| = -s := abs_of_nonpos (by linarith)
        refine ⟨by rw [hsa, hs]; linarith, ?_⟩
        rw [← sectionMap_segmentPoint]
        show sectionMap (octCoord p) = _
        congr 1
        rw [hoct p hq]
        simp only [segmentPoint, e1, e2, hsa, h0, h3, sub_self, zero_div]
        ext <;> simp only [] <;> linarith
      · have hLe : absSum p = |p.1 2| + p.1 3 := by simp [absSum, h0, h1, abs_of_nonneg h3]
        have hy : |p.1 2 / absSum p| + p.1 3 / absSum p = 1 := by
          rw [abs_div, abs_of_pos hL, ← add_div, div_eq_one_iff_eq hL.ne']; linarith
        have hsy : s = -(p.1 2 / absSum p / 2) := by rw [hs, h1]; simp
        have hsa : |s| = |p.1 2 / absSum p| / 2 := by
          rw [hsy, abs_neg, abs_div]; norm_num
        have hy3 : 0 ≤ p.1 3 / absSum p := div_nonneg h3 hL.le
        have hs' : |s| ≤ 1 / 2 := by linarith
        obtain ⟨e1, e2⟩ := ratio_middle hs'
        refine ⟨by linarith, ?_⟩
        rw [← sectionMap_segmentPoint]
        show sectionMap (octCoord p) = _
        congr 1
        rw [hoct p hq]
        simp only [segmentPoint, h0, h1, sub_zero, zero_div, mul_add, mul_one, e1, e2]
        ext <;> simp only [] <;> linarith
      · have hLe : absSum p = p.1 1 + -p.1 2 := by
          simp [absSum, h0, h3, abs_of_nonneg h1, abs_of_nonpos h2]
        have hy : p.1 1 / absSum p - p.1 2 / absSum p = 1 := by
          rw [← sub_div, div_eq_one_iff_eq hL.ne']; linarith
        have hy1 : 0 ≤ p.1 1 / absSum p := div_nonneg h1 hL.le
        have hy2 : p.1 2 / absSum p ≤ 0 := div_nonpos_of_nonpos_of_nonneg h2 hL.le
        have hs' : 1 / 2 ≤ s := by rw [hs]; linarith
        obtain ⟨e1, e2⟩ := ratio_east hs'
        have hsa : |s| = s := abs_of_nonneg (by linarith)
        refine ⟨by rw [hsa, hs]; linarith, ?_⟩
        rw [← sectionMap_segmentPoint]
        show sectionMap (octCoord p) = _
        congr 1
        rw [hoct p hq]
        simp only [segmentPoint, e1, e2, hsa, h0, h3, sub_self, zero_div]
        ext <;> simp only [] <;> linarith
    · rintro ⟨hp, s, hs, hps⟩
      obtain ⟨q, hq, L, hL, hqy, q1, q2, q0, q3⟩ :=
        exists_octCoord_eq (segmentPoint_mem hs (sub_nonneg.2 hs) le_rfl)
      obtain rfl : q = p := hinjW.mono hf0W (hf_quarter q hq) hp
        (by simp [φ, hqy, sectionMap_segmentPoint] at hps ⊢; rw [hps])
      have hg := pathPoint_gauge hs
      simp only [segmentPoint] at q0 q1 q2 q3
      obtain ⟨a, b⟩ := abs_le.1 hs
      rcases le_total |s| (1 / 2) with h | h
      · obtain ⟨e1, e2⟩ := ratio_middle h
        simp only [mul_add, mul_one, e1, e2] at q0 q1 q2 q3 hg
        refine Or.inl (Or.inr ⟨?_, ?_, hq.2⟩)
        · rw [q0, show s + -2 * s / 2 = 0 by ring, abs_mul]
          norm_num
        · rw [q1]; ring
      rcases le_abs.1 h with h' | h'
      · obtain ⟨e1, e2⟩ := ratio_east h'
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s)] at q0 q1 q2 q3
        simp only [e1, e2] at q0 q1 q2 q3
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s + (1 - s) * -2 / 2),
          abs_of_nonpos (by linarith : (1 - s) * -2 ≤ 0)] at q0 q3
        refine Or.inr ⟨?_, ?_, ?_, ?_⟩
        · rw [q0]; ring
        · rw [q3]; ring
        · rw [q1]; exact mul_nonneg hL.le (by linarith)
        · rw [q2]; exact mul_nonpos_of_nonneg_of_nonpos hL.le (by linarith)
      · obtain ⟨e1, e2⟩ := ratio_west (by linarith : s ≤ -(1 / 2))
        rw [abs_of_nonpos (by linarith : s ≤ 0)] at q0 q1 q2 q3
        simp only [e1, e2] at q0 q1 q2 q3
        rw [abs_of_nonpos (by linarith : s + (1 - -s) * 2 / 2 ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ (1 - -s) * 2)] at q0 q3
        refine Or.inl (Or.inl ⟨?_, ?_, ?_, ?_⟩)
        · rw [q0]; ring
        · rw [q3]; ring
        · rw [q1]; exact mul_nonpos_of_nonneg_of_nonpos hL.le (by linarith)
        · rw [q2]; exact mul_nonneg hL.le (by linarith)
  rw [hu, hv, hΦi]

end QuantumHyperbolic.BraidComplex

end
