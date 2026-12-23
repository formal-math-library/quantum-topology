import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PictureSum
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatLink
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatTwistWord
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pictures of bands of half twists

Two points opposite on the circle of a half twist, turned about its centre while the height rises,
draw two strands. Seen from the side they cross once in each half turn, the strand that is nearer
to the left of the centre above, and so a band of `m` half turns is a picture of the integer tangle.

## Main results

* `Canon.PlatModel.exists_bandPicture`
-/

noncomputable section

open scoped ContDiff
open Real Set

namespace Canon.PlatModel

open UnorientedVirtualTangleDiagram

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point at an angle on the circle of the half twists of a band, the angle zero at its first
end. -/
def turnPoint (h : Bool) (θ : ℝ) : ℝ × ℝ :=
  if h then (-cos θ, -1 - sin θ) else (1 + sin θ, -cos θ)

lemma turnPoint_add_two_pi (h : Bool) (θ : ℝ) : turnPoint h (θ + 2 * π) = turnPoint h θ := by
  cases h <;> simp [turnPoint, cos_add, sin_add]

lemma contDiff_turnPoint (h : Bool) : ContDiff ℝ ∞ (turnPoint h) := by
  cases h
  · show ContDiff ℝ ∞ fun θ => (1 + sin θ, -cos θ)
    fun_prop
  · show ContDiff ℝ ∞ fun θ => (-cos θ, -1 - sin θ)
    fun_prop

lemma twistTurn_turnPoint (h : Bool) (θ φ : ℝ) :
    twistTurn (bandCentre h) θ (turnPoint h φ) = turnPoint h (θ + φ) := by
  have e : twistCutoff 1 = 1 :=
    smoothTransition.one_of_one_le (by norm_num)
  have hr : ((turnPoint h φ).1 - (bandCentre h).1) ^ 2 +
      ((turnPoint h φ).2 - (bandCentre h).2) ^ 2 = 1 := by
    cases h <;> simp [turnPoint, bandCentre]
    all_goals
      linear_combination Real.sin_sq_add_cos_sq φ
  simp only [twistTurn, hr, e, mul_one]
  cases h <;> simp [turnPoint, bandCentre, cos_add, sin_add] <;> constructor <;> ring

/-- The horizontal place of a point of the plane seen from the side. -/
def viewX (p : ℝ × ℝ) : ℝ := -p.2 * exp (-p.1 / 4)

@[simp] lemma sideView_apply_zero (p : ℝ × ℝ) (z : ℝ) : sideView p z 0 = viewX p := rfl

@[simp] lemma sideView_apply_two (p : ℝ × ℝ) (z : ℝ) : sideView p z 2 = -p.1 := rfl

/-- How far the strand opposite the angle is seen to the right of the one at the angle. -/
def sideGap (h : Bool) (θ : ℝ) : ℝ := viewX (turnPoint h (θ + π)) - viewX (turnPoint h θ)

lemma sideGap_add_int_mul_pi (h : Bool) (θ : ℝ) (k : ℤ) :
    sideGap h (θ + k * π) = 0 ↔ sideGap h θ = 0 := by
  have h1 : ∀ θ, sideGap h (θ + π) = -sideGap h θ := fun θ => by
    rw [sideGap, sideGap, show θ + π + π = θ + 2 * π by ring, turnPoint_add_two_pi]
    ring
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show θ + ((k + 1 : ℤ) : ℝ) * π = θ + ((k : ℤ) : ℝ) * π + π by push_cast; ring, h1,
      neg_eq_zero]
    exact ih
  | pred k ih =>
    refine Iff.trans ?_ ih
    rw [show θ + ((-(k : ℤ) : ℤ) : ℝ) * π = θ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * π + π by
      push_cast; ring, h1, neg_eq_zero]

lemma exists_turnPoint_add_int_mul_pi (h : Bool) (θ η : ℝ) (hη : η = 0 ∨ η = π) (k : ℤ) :
    ∃ η' : ℝ, (η' = 0 ∨ η' = π) ∧ turnPoint h (θ + k * π + η) = turnPoint h (θ + η') := by
  have hp : ∀ (n : ℤ) (x : ℝ), turnPoint h (x + n * (2 * π)) = turnPoint h x := fun n x => by
    simp [turnPoint]
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · exact ⟨η, hη, by rw [← hp j (θ + η)]; push_cast; ring_nf⟩
  · rcases hη with rfl | rfl
    · exact ⟨π, .inr rfl, by rw [← hp j (θ + π)]; push_cast; ring_nf⟩
    · exact ⟨0, .inl rfl, by rw [← hp (j + 1) (θ + 0)]; push_cast; ring_nf⟩

/-- In each half turn from the first end the strands are seen to cross once, transversally, the
one at the angle above. -/
theorem exists_crossingAngle (h : Bool) :
    ∃ θ₀ ∈ Ioo (-π) 0, sideGap h θ₀ = 0 ∧ deriv (sideGap h) θ₀ < 0 ∧
      (turnPoint h θ₀).1 < (turnPoint h (θ₀ + π)).1 ∧
      ∀ θ ∈ Icc (-π) 0, sideGap h θ = 0 → θ = θ₀ := by
  cases h with
  | false =>
    set K : ℝ → ℝ := fun θ => exp (-(1 - sin θ) / 4) + exp (-(1 + sin θ) / 4)
    have hK : ∀ θ, 0 < K θ := fun θ => by positivity
    have e : sideGap false = fun θ => -cos θ * K θ := by
      ext θ
      simp [sideGap, viewX, turnPoint, K, sin_add, cos_add]
      ring_nf
    have hd : HasDerivAt (fun θ => -cos θ * K θ) (sin (-(π / 2)) * K (-(π / 2))) (-(π / 2)) := by
      have hK' : DifferentiableAt ℝ K (-(π / 2)) := by fun_prop
      refine ((hasDerivAt_cos (-(π / 2))).neg.mul hK'.hasDerivAt).congr_deriv ?_
      simp
    refine ⟨-(π / 2), ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, by simp [e], ?_, ?_, ?_⟩
    · rw [e, hd.deriv]
      simpa using hK (-(π / 2))
    · simp [turnPoint, sin_add]
    · intro θ hθ h0
      rw [e] at h0
      have hc : cos θ = 0 := by simpa [(hK θ).ne'] using h0
      have := Real.injOn_cos (x₁ := -θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
        (x₂ := π / 2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by simp [hc])
      linarith
  | true =>
    set H : ℝ → ℝ := fun θ => (1 + sin θ) * exp (cos θ / 2) - (1 - sin θ) with hH
    set H' : ℝ → ℝ := fun θ => cos θ * exp (cos θ / 2) +
      (1 + sin θ) * (exp (cos θ / 2) * (-sin θ / 2)) + cos θ with hH'
    have e : sideGap true = fun θ => -exp (-cos θ / 4) * H θ := by
      ext θ
      have : exp (cos θ / 4) = exp (-cos θ / 4) * exp (cos θ / 2) := by
        rw [← exp_add]
        ring_nf
      simp [sideGap, viewX, turnPoint, H, sin_add, cos_add, this]
      ring_nf
    have hd : ∀ θ, HasDerivAt H (H' θ) θ := fun θ => by
      refine ((((hasDerivAt_sin θ).const_add 1).mul ((hasDerivAt_cos θ).div_const 2).exp).sub
        ((hasDerivAt_sin θ).const_sub 1)).congr_deriv ?_
      simp only [hH']
      ring
    have hneg : ∀ θ ∈ Icc (-π) (-(π / 2)), H θ < 0 := fun θ hθ => by
      have hs : sin θ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2, pi_pos]) hθ.1
      have hc : cos θ ≤ 0 := by
        rw [← cos_neg]
        exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.2])
          (by linarith [hθ.1, pi_pos])
      have h1 : exp (cos θ / 2) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have h2 : 0 ≤ 1 + sin θ := by linarith [neg_one_le_sin θ]
      rcases hc.eq_or_lt with hc | hc
      · have hs' : sin θ = -1 := by
          rcases sq_eq_one_iff.1 (show sin θ ^ 2 = 1 by nlinarith [sin_sq_add_cos_sq θ]) with h | h
          · linarith
          · exact h
        simp only [hH, hs']
        norm_num
      · have h3 : exp (cos θ / 2) < 1 := exp_lt_one_iff.2 (by linarith)
        simp only [hH]
        rcases h2.eq_or_lt with h4 | h4
        · rw [← h4, zero_mul]
          linarith
        · nlinarith [mul_lt_mul_of_pos_left h3 h4]
    have hpos : ∀ θ ∈ Ioo (-(π / 2)) 0, 0 < H' θ := fun θ hθ => by
      have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
      have hs : sin θ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hθ.2.le (by linarith [hθ.1, pi_pos])
      have h2 : 0 ≤ 1 + sin θ := by linarith [neg_one_le_sin θ]
      have h3 : 0 ≤ (1 + sin θ) * (exp (cos θ / 2) * (-sin θ / 2)) :=
        mul_nonneg h2 (mul_nonneg (exp_pos _).le (by linarith))
      have h4 := mul_pos hc (exp_pos (cos θ / 2))
      simp only [hH']
      linarith
    have hmono : StrictMonoOn H (Icc (-(π / 2)) 0) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun θ hθ => by
        rw [interior_Icc] at hθ
        rw [(hd θ).deriv]
        exact hpos θ hθ
    obtain ⟨θ₀, hθ₀, hz⟩ : ∃ θ₀ ∈ Ioo (-(π / 2)) 0, H θ₀ = 0 := by
      refine intermediate_value_Ioo (by linarith [pi_pos]) (by fun_prop) ⟨hneg _ ⟨by
        linarith [pi_pos], le_rfl⟩, ?_⟩
      simp [hH, one_lt_exp_iff]
    have hc₀ : 0 < cos θ₀ := cos_pos_of_mem_Ioo ⟨hθ₀.1, by linarith [hθ₀.2, pi_pos]⟩
    refine ⟨θ₀, ⟨by linarith [hθ₀.1, pi_pos], hθ₀.2⟩, by simp [e, hz], ?_, ?_, fun θ hθ h0 => ?_⟩
    · have hg : HasDerivAt (fun θ => -exp (-cos θ / 4) * H θ) _ θ₀ :=
        ((hasDerivAt_cos θ₀).neg.div_const 4).exp.neg.mul (hd θ₀)
      rw [e, HasDerivAt.deriv hg, hz, mul_zero, zero_add]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos _)) (hpos θ₀ hθ₀)
    · simp [turnPoint]
      linarith
    · replace h0 : H θ = 0 := by simpa [e, (exp_pos _).ne'] using h0
      rcases le_or_gt θ (-(π / 2)) with h1 | h1
      · exact absurd h0 (hneg θ ⟨hθ.1, h1⟩).ne
      · exact hmono.injOn ⟨h1.le, hθ.2⟩ ⟨hθ₀.1.le, hθ₀.2.le⟩ (h0.trans hz.symm)

lemma sideGap_int_mul_pi_ne_zero (h : Bool) (k : ℤ) : sideGap h (k * π) ≠ 0 := fun e => by
  have e0 : sideGap h 0 = 0 := (sideGap_add_int_mul_pi h 0 k).1 (by rwa [zero_add])
  obtain ⟨θ₀, hθ₀, -, -, -, huniq⟩ := exists_crossingAngle h
  exact hθ₀.2.ne (huniq 0 ⟨by linarith [pi_pos], le_rfl⟩ e0).symm

/-- The strand at an angle that depends on the height. -/
def strand (h : Bool) (φ : ℝ → ℝ) (η z : ℝ) : E := sideView (turnPoint h (φ z + η)) z

/-- The two opposite strands between two heights. -/
def bandSet (h : Bool) (φ : ℝ → ℝ) (z₀ z₁ : ℝ) : Set E :=
  {q | ∃ z ∈ Icc z₀ z₁, ∃ η : ℝ, (η = 0 ∨ η = π) ∧ strand h φ η z = q}

lemma strand_add_int_mul_pi (h : Bool) (φ : ℝ → ℝ) (k : ℤ) {η : ℝ} (hη : η = 0 ∨ η = π) (z : ℝ) :
    ∃ η' : ℝ, (η' = 0 ∨ η' = π) ∧ strand h (fun z => φ z + k * π) η z = strand h φ η' z := by
  obtain ⟨η', hη', e⟩ := exists_turnPoint_add_int_mul_pi h (φ z) η hη k
  exact ⟨η', hη', congrArg (sideView · z) e⟩

lemma bandSet_add_int_mul_pi (h : Bool) (φ : ℝ → ℝ) (k : ℤ) (z₀ z₁ : ℝ) :
    bandSet h (fun z => φ z + k * π) z₀ z₁ = bandSet h φ z₀ z₁ := by
  refine Subset.antisymm ?_ ?_ <;> rintro q ⟨z, hz, η, hη, rfl⟩
  · obtain ⟨η', hη', e⟩ := strand_add_int_mul_pi h φ k hη z
    exact ⟨z, hz, η', hη', e.symm⟩
  · obtain ⟨η', hη', e⟩ := strand_add_int_mul_pi h (fun z => φ z + k * π) (-k) hη z
    exact ⟨z, hz, η', hη', by rw [← e]; simp [strand]⟩

lemma bandSet_union (h : Bool) (φ : ℝ → ℝ) {z₀ z₁ z₂ : ℝ} (h₁ : z₀ ≤ z₁) (h₂ : z₁ ≤ z₂) :
    bandSet h φ z₀ z₁ ∪ bandSet h φ z₁ z₂ = bandSet h φ z₀ z₂ := by
  ext q
  constructor
  · rintro (⟨z, hz, hq⟩ | ⟨z, hz, hq⟩)
    exacts [⟨z, ⟨hz.1, hz.2.trans h₂⟩, hq⟩, ⟨z, ⟨h₁.trans hz.1, hz.2⟩, hq⟩]
  · rintro ⟨z, hz, hq⟩
    rcases le_total z z₁ with hle | hle
    exacts [.inl ⟨z, ⟨hz.1, hle⟩, hq⟩, .inr ⟨z, ⟨hle, hz.2⟩, hq⟩]

/-- The four ends of a band between two heights. -/
def bandEnds (h : Bool) (z₀ z₁ : ℝ) : Fin 4 → E :=
  ![sideView (turnPoint h 0) z₀, sideView (turnPoint h 0) z₁, sideView (turnPoint h π) z₁,
    sideView (turnPoint h π) z₀]

/-- A half turn of two strands is a picture of one crossing. -/
theorem exists_crossingPicture (h positive : Bool) {dbl : Set E} {z₀ z₁ : ℝ} {φ : ℝ → ℝ}
    (hz : z₀ < z₁) (hφ : Differentiable ℝ φ) (h₀ : φ z₀ = if positive then 0 else -π)
    (h₁ : φ z₁ = if positive then -π else 0)
    (hd : ∀ z ∈ Ioo z₀ z₁, 0 < (if positive then -1 else 1) * deriv φ z)
    (hdbl : ∀ z ∈ Icc z₀ z₁, ∀ η : ℝ, (η = 0 ∨ η = π) →
      (strand h φ η z ∈ dbl ↔ sideGap h (φ z) = 0)) :
    ∃ P : (singleCrossing positive).Picture (bandSet h φ z₀ z₁) dbl,
      (fun i => P.pos (.inr i)) = bandEnds h z₀ z₁ := by
  obtain ⟨θ₀, hθ₀, hgap, hgap', hover, huniq⟩ := exists_crossingAngle h
  have hcont := hφ.continuous.continuousOn (s := Icc z₀ z₁)
  obtain ⟨zc, hzc, hφc⟩ : ∃ zc ∈ Ioo z₀ z₁, φ zc = θ₀ := by
    cases positive
    · exact intermediate_value_Ioo hz.le hcont (by simpa [h₀, h₁] using hθ₀)
    · exact intermediate_value_Ioo' hz.le hcont (by simpa [h₀, h₁] using hθ₀)
  have hrange : ∀ z ∈ Icc z₀ z₁, φ z ∈ Icc (-π) 0 ∧ (φ z = θ₀ → z = zc) := by
    intro z hz'
    have l : z₀ ∈ Icc z₀ z₁ := left_mem_Icc.2 hz.le
    have r : z₁ ∈ Icc z₀ z₁ := right_mem_Icc.2 hz.le
    cases positive
    · have m : StrictMonoOn φ (Icc z₀ z₁) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
        fun x hx => by simpa using hd x (by simpa using hx)
      simp only [Bool.false_eq_true, if_false] at h₀ h₁
      exact ⟨⟨h₀ ▸ m.monotoneOn l hz' hz'.1, h₁ ▸ m.monotoneOn hz' r hz'.2⟩,
        fun e => m.injOn hz' (Ioo_subset_Icc_self hzc) (e.trans hφc.symm)⟩
    · have m : StrictAntiOn φ (Icc z₀ z₁) := strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
        fun x hx => by simpa using hd x (by simpa using hx)
      simp only [if_true] at h₀ h₁
      exact ⟨⟨h₁ ▸ m.antitoneOn hz' r hz'.2, h₀ ▸ m.antitoneOn l hz' hz'.1⟩,
        fun e => m.injOn hz' (Ioo_subset_Icc_self hzc) (e.trans hφc.symm)⟩
  set w : Fin 4 → ℝ := if positive then ![z₁, z₁, z₀, z₀] else ![z₀, z₁, z₁, z₀] with hw
  set η : Fin 4 → ℝ := ![π, 0, π, 0] with hη'
  have hη : ∀ s, η s = 0 ∨ η s = π := fun s => by fin_cases s <;> simp [hη']
  have hw_mem : ∀ s, w s = z₀ ∨ w s = z₁ := fun s => by
    cases positive <;> fin_cases s <;> simp [hw]
  set γ : Fin 4 → ℝ → E := fun s t => strand h φ (η s) (zc + (w s - zc) * t) with hγ
  have hmemz : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, zc + (w s - zc) * t ∈ Icc z₀ z₁ := by
    intro s t ht
    rcases hw_mem s with e | e <;> rw [e] <;> constructor <;>
      nlinarith [hzc.1, hzc.2, ht.1, ht.2,
        mul_nonneg (sub_nonneg.2 hzc.1.le) (sub_nonneg.2 ht.2),
        mul_nonneg (sub_nonneg.2 hzc.2.le) ht.1]
  have hstrand : ∀ e, Differentiable ℝ (strand h φ e) := fun e =>
    (contDiff_sideView.differentiable (by simp)).comp (f := fun z => (turnPoint h (φ z + e), z))
      ((((contDiff_turnPoint h).differentiable (by simp)).comp (hφ.add_const e)).prodMk
        differentiable_id)
  set a : ℝ → ℝ := fun e => deriv (fun θ => viewX (turnPoint h (θ + e))) θ₀ * deriv φ zc with ha
  have hvx : ∀ e, Differentiable ℝ fun θ => viewX (turnPoint h (θ + e)) := fun e => by
    have hu : ContDiff ℝ ∞ viewX := by unfold viewX; fun_prop
    exact ((hu.comp (contDiff_turnPoint h)).differentiable (by simp)).comp
      (differentiable_id.add_const e)
  have hD : ∀ e, deriv (strand h φ e) zc 0 = a e ∧ deriv (strand h φ e) zc 1 = 1 := by
    intro e
    have hh := hasDerivAt_coords.1 ((hstrand e) zc).hasDerivAt
    refine ⟨(hh 0).unique ?_, (hh 1).unique (hasDerivAt_id zc)⟩
    exact ((hvx e) θ₀).hasDerivAt.comp_of_eq zc (hφ zc).hasDerivAt hφc.symm
  have hsgn : 0 < (if positive then 1 else -1) * (a π - a 0) := by
    have hg : HasDerivAt (sideGap h) (deriv (fun θ => viewX (turnPoint h (θ + π))) θ₀ -
        deriv (fun θ => viewX (turnPoint h (θ + 0))) θ₀) θ₀ := by
      have := ((hvx π) θ₀).hasDerivAt.sub ((hvx 0) θ₀).hasDerivAt
      simp only [add_zero] at this ⊢
      exact this
    rw [hg.deriv] at hgap'
    have hd' := hd zc hzc
    simp only [ha, ← sub_mul]
    simp only [add_zero] at hgap'
    cases positive <;> simp at hd' ⊢ <;> nlinarith
  set v : Fin 4 → E := fun s => (w s - zc) • deriv (strand h φ (η s)) zc with hv
  refine ⟨(Picture.ofCrossing positive γ v (fun s => ?_) ?_ ?_ (fun s => ?_) (fun s => ?_)
    (fun s t ht => ?_) (fun s => ?_) (fun s => ?_)).congrSet ?_, funext fun i => ?_⟩
  · simp only [hγ, mul_zero, add_zero]
    fin_cases s <;> rfl
  · simp only [hγ, hη', mul_zero, add_zero, strand, sideView_apply_zero, sideView_apply_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, hφc, Prod.mk.injEq, and_true]
    rw [sideGap, sub_eq_zero] at hgap
    simpa using hgap.symm
  · simp [hγ, hη', strand, hφc, hover]
  · have hs : ∀ k k' e e', Link.planeCross
        ((k • deriv (strand h φ e) zc) 0, (k • deriv (strand h φ e) zc) 1)
        ((k' • deriv (strand h φ e') zc) 0, (k' • deriv (strand h φ e') zc) 1) =
        k * k' * (a e - a e') := fun k k' e e' => by
      simp [Link.planeCross, (hD e).1, (hD e).2, (hD e').1, (hD e').2]
      ring
    rw [hv, hs]
    have h0 := sub_pos.2 hzc.1
    have h1 := sub_pos.2 hzc.2
    cases positive <;> fin_cases s <;> simp [hw, hη'] at hsgn ⊢ <;>
      nlinarith [mul_pos h0 h1, mul_pos h0 h0, mul_pos h1 h1, hsgn]
  · simpa [hγ, hφc] using (hdbl zc (Ioo_subset_Icc_self hzc) _ (hη s)).2 (by rw [hφc]; exact hgap)
  · intro hm
    have hz' := hmemz s t (Ioc_subset_Icc_self ht)
    have := (hrange _ hz').2 (huniq _ (hrange _ hz').1 ((hdbl _ hz' _ (hη s)).1 hm))
    rcases hw_mem s with e | e <;> rw [e] at this <;> nlinarith [hzc.1, hzc.2, ht.1]
  · exact ((hstrand _).continuous.comp (by fun_prop)).continuousOn
  · have : HasDerivAt (fun t : ℝ => zc + (w s - zc) * t) (w s - zc) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (w s - zc)).const_add zc
    exact (((hstrand (η s)) zc).hasDerivAt.scomp_of_eq 0 this (by simp)).hasDerivWithinAt
  · ext q
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨s, t, ht, rfl⟩
      exact ⟨_, hmemz s t ht, _, hη s, rfl⟩
    · rintro ⟨z, hz', e, he, rfl⟩
      obtain ⟨s, hs, hs'⟩ : ∃ s, η s = e ∧ w s = if z ≤ zc then z₀ else z₁ := by
        by_cases hle : z ≤ zc <;> rcases he with rfl | rfl <;> cases positive <;>
          simp [hw, hη', hle, Fin.exists_fin_succ]
      have hne : w s - zc ≠ 0 := by
        rw [hs']
        split_ifs <;> [exact sub_ne_zero.2 hzc.1.ne; exact sub_ne_zero.2 hzc.2.ne']
      refine ⟨s, (z - zc) / (w s - zc), ?_, by
        simp only [hγ]; rw [mul_div_cancel₀ _ hne, add_sub_cancel, hs]⟩
      rw [hs']
      split_ifs with hle
      · exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith [hzc.1]),
          (div_le_one_of_neg (by linarith [hzc.1])).2 (by linarith [hz'.1])⟩
      · exact ⟨div_nonneg (by linarith) (by linarith [hzc.2]),
          (div_le_one (by linarith [hzc.2])).2 (by linarith [hz'.2])⟩
  · show γ (i - if positive then 1 else 0) 1 = _
    have hπ : turnPoint h (-π) = turnPoint h π := by
      rw [← turnPoint_add_two_pi h (-π)]
      congr 1
      ring
    cases positive <;> fin_cases i <;>
      simp [hγ, hw, hη', bandEnds, strand, h₀, h₁, hπ]

/-- A band of half turns is a picture of the integer tangle. -/
theorem exists_bandPicture (h : Bool) (m : ℤ) (n : ℕ) {dbl : Set E} {φ : ℝ → ℝ}
    (hφ : ∀ z, φ z = -(m : ℝ) * π * bandPhase n z)
    (hdbl : ∀ z ∈ Icc (bandBottom n) (bandBottom (n + 1)), ∀ η : ℝ, (η = 0 ∨ η = π) →
      (strand h φ η z ∈ dbl ↔ sideGap h (φ z) = 0))
    (hfree : (integerTangle m).numFreeCircles = 0) :
    ∃ P : (integerTangle m).Picture (bandSet h φ (bandBottom n) (bandBottom (n + 1))) dbl,
      (fun i => P.pos (.inr i)) = bandEnds h (bandBottom n) (bandBottom (n + 1)) := by
  set z₀ := bandBottom n with hz₀
  set z₁ := bandBottom (n + 1) with hz₁
  have hz : z₀ < z₁ := bandBottom_lt_succ n
  have hstart : φ z₀ = 0 := by rw [hφ, bandPhase_of_le le_rfl, mul_zero]
  have hpt : ∀ z, φ z = 0 → ∀ η, strand h φ η z = sideView (turnPoint h η) z := fun z e η => by
    rw [strand, e, zero_add]
  have hnot : ∀ z ∈ Icc z₀ z₁, ∀ k : ℤ, φ z = k * π → ∀ η : ℝ, (η = 0 ∨ η = π) →
      strand h φ η z ∉ dbl := fun z hz' k e η hη hm =>
    sideGap_int_mul_pi_ne_zero h k (e ▸ (hdbl z hz' η hη).1 hm)
  have hl : z₀ ∈ Icc z₀ z₁ := left_mem_Icc.2 hz.le
  rcases eq_or_ne m 0 with rfl | hm
  · have hzero : ∀ z, φ z = 0 := fun z => by simp [hφ]
    have hnot' : ∀ z ∈ Icc z₀ z₁, ∀ η : ℝ, (η = 0 ∨ η = π) →
        sideView (turnPoint h η) z ∉ dbl := fun z hz' η hη =>
      hpt z (hzero z) η ▸ hnot z hz' 0 (by simp [hzero]) η hη
    set P₀ := Picture.ofPoints _ _ (hnot' z₀ hl 0 (.inl rfl)) (hnot' z₀ hl π (.inr rfl))
    set γ : ℝ → ℝ → E := fun η t => sideView (turnPoint h η) (z₀ + (z₁ - z₀) * t) with hγ
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + (z₁ - z₀) * t ∈ Icc z₀ z₁ := fun t ht =>
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hc : ∀ η, ContinuousOn (γ η) (Icc 0 1) := fun η =>
      (contDiff_sideView.continuous.comp (f := fun t => (turnPoint h η, z₀ + (z₁ - z₀) * t))
        (by fun_prop)).continuousOn
    have hd : ∀ η : ℝ, (η = 0 ∨ η = π) → ∀ t ∈ Ioc (0 : ℝ) 1, γ η t ∉ dbl := fun η hη t ht =>
      hnot' _ (hseg t (Ioc_subset_Icc_self ht)) η hη
    set P₁ := P₀.extend 1 (γ 0) (by simp [P₀, Picture.ofPoints, hγ]) (hc 0) (hd 0 (.inl rfl))
    set P₂ := P₁.extend 2 (γ π) (by simp [P₁, P₀, Picture.extend, Picture.ofPoints, hγ]) (hc π)
      (hd π (.inr rfl))
    refine ⟨P₂.congrSet ?_, funext fun i => ?_⟩
    · ext q
      constructor
      · rintro (((rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
        exacts [⟨z₀, hl, 0, .inl rfl, hpt _ (hzero _) _⟩, ⟨z₀, hl, π, .inr rfl, hpt _ (hzero _) _⟩,
          ⟨_, hseg t ht, 0, .inl rfl, hpt _ (hzero _) _⟩, ⟨_, hseg t ht, π, .inr rfl, hpt _ (hzero _) _⟩]
      · rintro ⟨z, hz', η, hη, rfl⟩
        have ht : (z - z₀) / (z₁ - z₀) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hz'.1]) (by linarith),
            (div_le_one (by linarith)).2 (by linarith [hz'.2])⟩
        have e : strand h φ η z = γ η ((z - z₀) / (z₁ - z₀)) := by
          rw [hpt z (hzero z), hγ]
          simp only
          rw [mul_div_cancel₀ _ (sub_ne_zero.2 hz.ne'), add_sub_cancel]
        rcases hη with rfl | rfl
        exacts [.inl (.inr ⟨_, ht, e.symm⟩), .inr ⟨_, ht, e.symm⟩]
    · show P₂.pos (.inr i) = _
      fin_cases i <;> simp [P₂, P₁, P₀, Picture.extend, Picture.ofPoints, bandEnds, hγ]
  · set N := m.natAbs with hN
    have hN0 : 0 < N := Int.natAbs_pos.2 hm
    set positive : Bool := decide (0 < m) with hpos
    set σ : ℝ := if positive then -1 else 1 with hσ
    have hmσ : -(m : ℝ) = σ * N := by
      have : (N : ℤ) = |m| := Int.natCast_natAbs m
      rw [← Int.cast_natCast N, this]
      rcases lt_or_gt_of_ne hm with h' | h'
      · rw [abs_of_neg h']; simp [hσ, hpos, h'.not_gt]
      · rw [abs_of_pos h']; simp [hσ, hpos, h']
    have hcd : ContDiff ℝ ∞ φ := by
      rw [funext hφ]
      exact contDiff_const.mul (contDiff_bandPhase n)
    have hd : ∀ z ∈ Ioo z₀ z₁, 0 < σ * deriv φ z := by
      intro z hz'
      have hw : 0 < z₁ - z₀ := sub_pos.2 hz
      have hlin : HasDerivAt (fun z => (z - z₀) / (z₁ - z₀)) (1 / (z₁ - z₀)) z := by
        simpa using ((hasDerivAt_id z).sub_const z₀).div_const (z₁ - z₀)
      have hx : (z - z₀) / (z₁ - z₀) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith [hz'.1]) hw, (div_lt_one hw).2 (by linarith [hz'.2])⟩
      have hs := deriv_smoothTransition_pos hx.1 hx.2
      have hder : HasDerivAt φ (σ * N * π *
          (deriv smoothTransition ((z - z₀) / (z₁ - z₀)) * (1 / (z₁ - z₀)))) z := by
        rw [funext hφ, hmσ]
        exact (((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp z
          hlin).const_mul _
      rw [hder.deriv]
      have hsσ : σ * σ = 1 := by simp only [hσ]; split_ifs <;> norm_num
      calc (0 : ℝ) < σ * σ * (N * π *
            (deriv smoothTransition ((z - z₀) / (z₁ - z₀)) * (1 / (z₁ - z₀)))) := by
            rw [hsσ, one_mul]; positivity
        _ = _ := by ring
    have hcut : ∀ k : ℕ, ∃ w, k ≤ N → w ∈ Icc z₀ z₁ ∧ bandPhase n w = (k : ℝ) / N := by
      intro k
      by_cases hk : k ≤ N
      · obtain ⟨w, hw, e⟩ := intermediate_value_Icc hz.le
          (contDiff_bandPhase n).continuous.continuousOn (show (k : ℝ) / N ∈ _ from by
            rw [bandPhase_of_le le_rfl, bandPhase_of_ge le_rfl]
            exact ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hk)⟩)
        exact ⟨w, fun _ => ⟨hw, e⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose w hw using hcut
    have hmono : StrictMonoOn (bandPhase n) (Icc z₀ z₁) := fun x hx y hy hxy =>
      smoothTransition_strictMonoOn
        ⟨div_nonneg (by linarith [hx.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [hx.2])⟩
        ⟨div_nonneg (by linarith [hy.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [hy.2])⟩
        (div_lt_div_of_pos_right (by linarith) (by linarith))
    have hw0 : w 0 = z₀ := hmono.injOn (hw 0 N.zero_le).1 hl
      (by rw [(hw 0 N.zero_le).2, bandPhase_of_le le_rfl]; simp)
    have hwN : w N = z₁ := hmono.injOn (hw N le_rfl).1 (right_mem_Icc.2 hz.le)
      (by rw [(hw N le_rfl).2, bandPhase_of_ge le_rfl, div_self (by positivity)])
    have hwlt : ∀ {k}, k + 1 ≤ N → w k < w (k + 1) := fun {k} hk => by
      refine (hmono.lt_iff_lt (hw k (by omega)).1 (hw (k + 1) hk).1).1 ?_
      rw [(hw k (by omega)).2, (hw (k + 1) hk).2]
      push_cast
      gcongr
      linarith
    have hwφ : ∀ {k}, k ≤ N → φ (w k) = σ * k * π := fun {k} hk => by
      rw [hφ, hmσ, (hw k hk).2]
      field_simp
    set T : ℕ → UnorientedVirtualTangleDiagram 4 := fun k =>
      (fun T => T.sum (singleCrossing positive))^[k] zeroTangle with hT
    have hsucc : ∀ k, T (k + 1) = (T k).sum (singleCrossing positive) := fun k => by
      simp only [hT, Function.iterate_succ_apply']
    have hTfree : ∀ k ≤ N, (T k).numFreeCircles = 0 := fun k hk => by
      induction hk using Nat.decreasingInduction with
      | self => exact hfree
      | of_succ k _ ih =>
        rw [hsucc] at ih
        have := numFreeCircles_add_le_sum (T k) (singleCrossing positive)
        omega
    have main : ∀ k ≤ N, ∃ P : (T k).Picture (bandSet h φ z₀ (w k)) dbl,
        (fun i => P.pos (.inr i)) = bandEnds h z₀ (w k) := by
      intro k hk
      induction k with
      | zero =>
        have h0 : ∀ η : ℝ, (η = 0 ∨ η = π) → sideView (turnPoint h η) z₀ ∉ dbl := fun η hη =>
          hpt z₀ hstart η ▸ hnot z₀ hl 0 (by simp [hstart]) η hη
        refine ⟨(Picture.ofPoints _ _ (h0 0 (.inl rfl)) (h0 π (.inr rfl))).congrSet ?_,
          funext fun i => ?_⟩
        · rw [hw0]
          ext q
          constructor
          · rintro (rfl | rfl)
            exacts [⟨z₀, ⟨le_rfl, le_rfl⟩, 0, .inl rfl, hpt _ hstart _⟩,
              ⟨z₀, ⟨le_rfl, le_rfl⟩, π, .inr rfl, hpt _ hstart _⟩]
          · rintro ⟨z, ⟨hza, hzb⟩, η, hη, rfl⟩
            obtain rfl : z = z₀ := le_antisymm hzb hza
            rcases hη with rfl | rfl
            exacts [.inl (hpt _ hstart _), .inr (hpt _ hstart _)]
        · show (Picture.ofPoints _ _ (h0 0 (.inl rfl)) (h0 π (.inr rfl))).pos (.inr i) = _
          rw [hw0]
          fin_cases i <;> rfl
      | succ k ih =>
        obtain ⟨P, hP⟩ := ih (by omega)
        have hka : w k ∈ Icc z₀ z₁ := (hw k (by omega)).1
        have hkb : w (k + 1) ∈ Icc z₀ z₁ := (hw (k + 1) hk).1
        set j : ℤ := if positive then (k : ℤ) else -((k : ℤ) + 1) with hj
        set ψ : ℝ → ℝ := fun z => φ z + j * π with hψ
        have hψd : deriv ψ = deriv φ := funext fun z => by simp [hψ]
        obtain ⟨Q, hQ⟩ := exists_crossingPicture h positive (dbl := dbl) (φ := ψ) (hwlt hk)
          ((hcd.differentiable (by simp)).add_const _)
          (by simp only [hψ, hwφ (show k ≤ N by omega), hσ, hj]; cases positive <;> simp; ring)
          (by simp only [hψ, hwφ hk, hσ, hj]; cases positive <;> simp; all_goals ring)
          (fun z hz' => by
            rw [hψd]
            exact hd z ⟨hka.1.trans_lt hz'.1, hz'.2.trans_le hkb.2⟩)
          (fun z hz' η hη => by
            obtain ⟨η', hη', e⟩ := strand_add_int_mul_pi h φ j hη z
            rw [e, hdbl z ⟨hka.1.trans hz'.1, hz'.2.trans hkb.2⟩ η' hη', hψ,
              sideGap_add_int_mul_pi])
        have hne : ∀ x y, P.pos (.inl x) ≠ Q.pos (.inl y) := by
          intro x y e
          obtain ⟨z, hzP, η, hη, hq⟩ := P.pos_mem_carrier (.inl x)
          obtain ⟨z', hzQ, η', hη', hq'⟩ :=
            (bandSet_add_int_mul_pi h φ j _ _).subset (Q.pos_mem_carrier (.inl y))
          have hzz : z = z' := congrArg (fun q : E => q 1) (hq.trans (e.trans hq'.symm))
          obtain rfl : z = w k := le_antisymm hzP.2 (hzz ▸ hzQ.1)
          refine hnot _ hka (if positive then -(k : ℤ) else k) ?_ η hη (hq ▸ P.pos_mem x)
          rw [hwφ (by omega), hσ]
          cases positive <;> simp
        have hfr : ((T k).sum (singleCrossing positive)).numFreeCircles = 0 :=
          hsucc k ▸ hTfree (k + 1) hk
        obtain ⟨R, hR⟩ := P.exists_sum Q hne ((congrFun hP 2).trans (congrFun hQ 3).symm)
          ((congrFun hP 1).trans (congrFun hQ 0).symm) hfr
        rw [hsucc]
        refine ⟨R.congrSet ?_, ?_⟩
        · rw [bandSet_add_int_mul_pi, bandSet_union h φ hka.1 (hwlt hk).le]
        · show (fun i => R.pos (.inr i)) = _
          rw [hR, congrFun hP 0, congrFun hP 3, congrFun hQ 1, congrFun hQ 2]
          funext i
          fin_cases i <;> rfl
    have := main N le_rfl
    rw [hwN] at this
    exact this

end Canon.PlatModel

end
