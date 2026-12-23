import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.CycleAnnulus.Radius
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SheetEuler

/-!
# The blend of a sheet about the filled sutures

A sheet with a centred angle about the filled sutures is blended to minus one at them: outside
radius four it is kept, inside radius two it is a graph of the radius over the arcs of the filled
sutures on which the angle is at least one half, times a half circle.

## Main definitions

* `Canon.Sutured.blendAngle`
* `Canon.Sutured.Piece.IsCycleBlend`

## Main results

* `Canon.Sutured.Piece.exists_cycleBlend`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- Zero up to radius one, the second value times a step up to radius three, the third from radius
four on. -/
def blendAngle (r q l : ℝ) : ℝ :=
  Real.smoothTransition (r - 1) *
    (Real.smoothTransition (4 - r) * q + (1 - Real.smoothTransition (4 - r)) * l)

theorem contDiff_blendAngle :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => blendAngle z.1 z.2.1 z.2.2 :=
  (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).mul
    (((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
      contDiff_snd.fst).add ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub contDiff_fst))).mul contDiff_snd.snd))

theorem blendAngle_of_le_one {r : ℝ} (hr : r ≤ 1) (q l : ℝ) : blendAngle r q l = 0 := by
  simp [blendAngle, Real.smoothTransition.zero_of_nonpos (show r - 1 ≤ 0 by linarith)]

theorem blendAngle_of_le_three {r : ℝ} (hr : r ≤ 3) (q l : ℝ) :
    blendAngle r q l = Real.smoothTransition (r - 1) * q := by
  simp [blendAngle, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 - r by linarith)]

theorem blendAngle_of_four_le {r : ℝ} (hr : 4 ≤ r) (q l : ℝ) : blendAngle r q l = l := by
  simp [blendAngle, Real.smoothTransition.one_of_one_le (show 1 ≤ r - 1 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 4 - r ≤ 0 by linarith)]

theorem blendAngle_mem {r q l : ℝ} (hq : q ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (hl : l ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) : blendAngle r q l ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := by
  have h1 := Real.smoothTransition.nonneg (r - 1)
  have h2 := Real.smoothTransition.le_one (r - 1)
  have h3 := Real.smoothTransition.nonneg (4 - r)
  have h4 := Real.smoothTransition.le_one (4 - r)
  have hb : Real.smoothTransition (4 - r) * q + (1 - Real.smoothTransition (4 - r)) * l ∈
      Ioo (-(1 / 2) : ℝ) (3 / 2) :=
    convex_Ioo _ _ hq hl h3 (by linarith) (by ring)
  have h0 := convex_Ioo (-(1 / 2) : ℝ) (3 / 2) (x := 0) (by norm_num) hb
    (sub_nonneg.2 h2) h1 (by ring)
  simpa [blendAngle] using h0

/-- The circle reached from minus one by `u` turns. -/
def turnedNegOne (u : ℝ) : ℂ := -(Circle.exp (2 * Real.pi * u) : ℂ)

theorem contDiff_turnedNegOne : ContDiff ℝ ∞ turnedNegOne := by
  unfold turnedNegOne
  simp only [Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    contDiff_const).cexp.neg

theorem im_turnedNegOne (u : ℝ) : (turnedNegOne u).im = -Real.sin (2 * Real.pi * u) := by
  rw [turnedNegOne, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem turnedNegOne_zero : turnedNegOne 0 = -1 := by simp [turnedNegOne]

theorem turnedNegOne_eq_one_iff {u : ℝ} (hu : u ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) :
    turnedNegOne u = 1 ↔ u = 1 / 2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [turnedNegOne, neg_eq_iff_eq_neg, ← Complex.exp_pi_mul_I, ← Circle.coe_exp,
      ← Circle.ext_iff, Circle.exp_eq_exp] at h
    obtain ⟨j, hj⟩ := h
    have huj : u = j + 1 / 2 := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    rw [huj] at hu
    have h1 : -1 < j := by exact_mod_cast (show (-1 : ℝ) < j by linarith [hu.1])
    have h2 : j < 1 := by exact_mod_cast (show (j : ℝ) < 1 by linarith [hu.2])
    obtain rfl : j = 0 := by omega
    simpa using huj
  · rw [h, turnedNegOne, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Circle.coe_exp,
      Complex.exp_pi_mul_I, neg_neg]

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The sheet `φ` comes from the sheet of `φ₁` by a blend about the filled sutures: it is that
sheet outside radius four and, inside radius two, lies over the part of them where `L` is at least
one half, as a band of half circles; between the radii both are near the crossings `X`. -/
structure IsCycleBlend (P : Piece N) (φ₁ φ : N → ℂ) (π : N → N) (L ρ : N → ℝ) (X : Set N)
    (O : N → Set N) : Prop where
  isSheet : P.IsSheet φ
  eventually_neg_one : ∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, φ y = -1
  disjoint : Disjoint (P.rim φ) P.sutures
  lift : HasLiftOn (fun x => sheetClass φ x * (sheetClass φ₁ x)⁻¹) P.side
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ
  continuous : Continuous π
  pos : ∀ x ∈ P.side, x ∉ P.filled → 0 < ρ x
  outer : ∀ x ∈ P.side, 4 ≤ ρ x → (φ x = 1 ↔ φ₁ x = 1)
  inner : ∀ x ∈ P.sheet φ, ρ x ≤ 2 →
    π x ∈ P.filled ∧ 1 / 2 ≤ L (π x) ∧ (ρ x = 2 ↔ L (π x) = 1 / 2)
  near : ∀ x, (x ∈ P.sheet φ ∧ ρ x ∈ Icc 2 4) ∨ (x ∈ P.sheet φ₁ ∧ ρ x ≤ 4) →
    ∃ p ∈ X, x ∈ O p ∧ π x ∈ O p
  transverse : ∀ x ∈ P.sheet φ, ρ x ∈ Icc 2 4 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (ρ y, (φ y).im)) x) ∧
      (P.height x = 0 → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((ρ y, (φ y).im), P.height y)) x))
  transverse_start : ∀ x ∈ P.sheet φ₁, ρ x ∈ Ioc 0 4 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (ρ y, (φ₁ y).im)) x) ∧
      (P.height x = 0 → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((ρ y, (φ₁ y).im), P.height y)) x))
  slice : ∀ A ⊆ {p ∈ P.filled | 1 / 2 ≤ L p}, IsClosed A →
    Nonempty (↥{x ∈ P.sheet φ | ρ x ≤ 2 ∧ π x ∈ A} ≃ₜ ↥A × ↥(Icc (-1 : ℝ) 1))
  ends : ∀ p ∈ P.filled, 1 / 2 ≤ L p → ∀ s : ℝ, |s| = 1 →
    ∃ x ∈ P.rim φ, π x = p ∧ 0 < s * P.sign x

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] {P Q : Piece N}
  {π : N → N} {e : N → ℝ × ℝ → N} {ε w : ℝ} {V W : Set N} {L ρ μ : N → ℝ} {X : Set N}
  {O : N → Set N} {A : Set N} {φ₁ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Height and a pair are jointly regular when a vector moves the first of the pair keeping the
height, one moves the second keeping both, and the height is regular. -/
private theorem surjective_triple {f g h : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x) {u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3)}
    (h11 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x u₁ ≠ (0 : ℝ)) (h13 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x u₁ = (0 : ℝ))
    (h21 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x u₂ = (0 : ℝ)) (h22 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x u₂ ≠ (0 : ℝ))
    (h23 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x u₂ = (0 : ℝ)) (h33 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x u₃ ≠ (0 : ℝ)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((f y, g y), h y)) x) := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x
  let C : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x
  intro z
  obtain ⟨⟨a, b⟩, c⟩ := (z : (ℝ × ℝ) × ℝ)
  set t := c / C u₃
  set s := (a - t * A u₃) / A u₁
  refine ⟨t • u₃ + s • u₁ + ((b - t * B u₃ - s * B u₁) / B u₂) • u₂,
    ((mfderiv_pair_apply (hf.prodMk_space hg) hh _).trans
      (congrArg (fun p => (p, _)) (mfderiv_pair_apply hf hg _))).trans ?_⟩
  show ((A _, B _), C _) = ((a, b), c)
  simp only [map_add, map_smul, smul_eq_mul, show A u₂ = 0 from h21, show C u₁ = 0 from h13,
    show C u₂ = 0 from h23, t, s]
  rw [div_mul_cancel₀ _ (show C u₃ ≠ 0 from h33), div_mul_cancel₀ _ (show A u₁ ≠ 0 from h11),
    div_mul_cancel₀ _ (show B u₂ ≠ 0 from h22)]
  simp

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The differential at a vector, from the derivative along its curve. -/
private theorem mfderiv_eq_of_curve {f : N → ℝ} {x : N} {v : TangentSpace (𝓡 3) x}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) {c : ℝ → N}
    (hc : ∀ g : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x →
      HasDerivAt (g ∘ c) (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v) 0) {d : ℝ}
    (h : HasDerivAt (f ∘ c) d 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v = d :=
  (hc f hf).unique h

omit [T2Space N] in
/-- At a point of the domain at height and suture function `a` and `b`, the radius moves along a
vector with speeds `c` of these by `2 (a c.1 + b c.2) / w²`. -/
private theorem IsAngleRadius.mfderiv_radius (hR : P.IsAngleRadius π e ε V W L X O w ρ μ A) {x : N}
    (hx : x ∈ A) {v : TangentSpace (𝓡 3) x} :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x v =
      (2 * P.height x * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v) +
        2 * P.sign x * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x v)) / w ^ 2 := by
  obtain ⟨c, hc0, hcc, hc⟩ := exists_curve_hasDerivAt x v
  refine mfderiv_eq_of_curve (hR.contMDiff.mdifferentiableAt (by simp)) hc ?_
  have h := (((hc _ (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))).fun_pow 2).fun_add
    ((hc _ (P.contMDiff_sign.mdifferentiableAt (by simp))).fun_pow 2)).div_const (w ^ 2)
  have hev : ρ ∘ c =ᶠ[𝓝 0] fun t => (P.height (c t) ^ 2 + P.sign (c t) ^ 2) / w ^ 2 :=
    (hcc.eventually (hc0.symm ▸ hR.isOpen.mem_nhds hx : A ∈ 𝓝 (c 0))).mono fun t ht => hR.eqOn ht
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  simp [hc0]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- From radius two on the angle of the blend is one half only near the crossings. -/
private theorem IsAngleRadius.exists_crossing (hR : P.IsAngleRadius π e ε V W L X O w ρ μ A) {x : N}
    (hx : x ∈ A) (h2 : 2 ≤ ρ x) (hF : blendAngle (ρ x) (L (π x)) (L x) = 1 / 2) :
    ∃ p ∈ X, x ∈ O p ∧ π x ∈ O p ∧
      ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x v = (0 : ℝ) ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L x v ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) x v := by
  refine (hR.good x hx).resolve_left fun hg => ?_
  have h1 := Real.smoothTransition.one_of_one_le (show 1 ≤ ρ x - 1 by linarith)
  have h3 := Real.smoothTransition.nonneg (4 - ρ x)
  have h4 := Real.smoothTransition.le_one (4 - ρ x)
  rw [blendAngle, h1, one_mul] at hF
  rcases h3.eq_or_lt with h | h
  · rw [← h] at hF
    rw [show L x - 1 / 2 = 0 by linarith, mul_zero] at hg
    exact lt_irrefl _ hg
  · rcases mul_pos_iff.1 hg with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · nlinarith [mul_pos h ha, mul_nonneg (sub_nonneg.2 h4) hb.le]
    · nlinarith [mul_neg_of_pos_of_neg h ha,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h4) hb.le]

omit [T2Space N] in
/-- Where the angle of the blend is one half it moves along a vector that keeps the height, and
from radius two on along one that keeps also the radius. -/
private theorem IsAngleRadius.exists_rising (hR : P.IsAngleRadius π e ε V W L X O w ρ μ A)
    (hT : P.IsFilledTube π e ε V) (hL : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L) {x : N} (hx : x ∈ A)
    (hF : blendAngle (ρ x) (L (π x)) (L x) = 1 / 2) :
    (∃ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => blendAngle (ρ y) (L (π y)) (L y)) x v ≠ (0 : ℝ) ∧
        (P.height x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ))) ∧
    (2 ≤ ρ x → ∃ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => blendAngle (ρ y) (L (π y)) (L y)) x v ≠ (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x v = (0 : ℝ)) := by
  have hxV := (hR.subset hx).1
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => L (π z) := hL.comp hT.contMDiff
  have hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => blendAngle (ρ y) (L (π y)) (L y) :=
    contDiff_blendAngle.contMDiff.comp (hR.contMDiff.prodMk_space (hq.prodMk_space hL))
  have htwo : 2 ≤ ρ x → ∃ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => blendAngle (ρ y) (L (π y)) (L y)) x v ≠ (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x v = (0 : ℝ) := by
    intro h2
    have h1 := Real.smoothTransition.one_of_one_le (show 1 ≤ ρ x - 1 by linarith)
    have h3 := Real.smoothTransition.nonneg (4 - ρ x)
    have h4 := Real.smoothTransition.le_one (4 - ρ x)
    obtain ⟨p, -, -, -, v, hvh, hvs, hvL, hvq⟩ := hR.exists_crossing hx h2 hF
    obtain ⟨c, hc0, hcc, hc⟩ := exists_curve_hasDerivAt x v
    have hρv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x v = (0 : ℝ) := by
      rw [hR.mfderiv_radius hx, hvh, hvs]
      show ((2 * P.height x * 0 + 2 * P.sign x * 0) / w ^ 2 : ℝ) = 0
      simp
    have hTd : ∀ (g : ℝ → ℝ), DifferentiableAt ℝ g (ρ x) → HasDerivAt (fun t => g (ρ (c t))) 0 0 :=
      fun g hg => by
      have h := hc ρ (hR.contMDiff.mdifferentiableAt (by simp))
      rw [hρv] at h
      have h' : HasDerivAt g (deriv g (ρ x)) ((ρ ∘ c) 0) := by
        rw [comp_apply, hc0]; exact hg.hasDerivAt
      exact (h'.comp (0 : ℝ) h).congr_deriv (mul_zero _)
    have hdiff : ∀ u v : ℝ → ℝ, Differentiable ℝ u → v = Real.smoothTransition ∘ u →
        DifferentiableAt ℝ v (ρ x) := fun u v hu hv =>
      hv ▸ ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp _ (hu _)
    have hd := (hTd (fun r => Real.smoothTransition (r - 1))
      (hdiff (fun r => r - 1) _ (differentiable_id.sub_const 1) rfl)).fun_mul
      (((hTd (fun r => Real.smoothTransition (4 - r))
        (hdiff (fun r => 4 - r) _ (differentiable_id.const_sub 4) rfl)).fun_mul
        (hc _ (hq.mdifferentiableAt (by simp)))).fun_add
      (((hTd (fun r => Real.smoothTransition (4 - r))
        (hdiff (fun r => 4 - r) _ (differentiable_id.const_sub 4) rfl)).const_sub 1).fun_mul
        (hc L (hL.mdifferentiableAt (by simp)))))
    refine ⟨v, ?_, hvh, hρv⟩
    rw [mfderiv_eq_of_curve (hFs.mdifferentiableAt (by simp)) hc hd]
    simp only [comp_apply, hc0, h1, zero_mul, neg_zero, zero_add, one_mul]
    have key : ∀ a b : ℝ, 0 < a → 0 < b →
        0 < Real.smoothTransition (4 - ρ x) * a + (1 - Real.smoothTransition (4 - ρ x)) * b :=
      fun a b ha hb => by
      rcases h3.eq_or_lt with h | h
      · rw [← h, sub_zero, one_mul, zero_mul, zero_add]
        exact hb
      · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.2 h4) hb.le)
    exact ne_of_gt (α := ℝ) (key _ _ hvq hvL)
  refine ⟨?_, htwo⟩
  rcases le_or_gt 2 (ρ x) with h2 | h2
  · obtain ⟨v, h1, h3, -⟩ := htwo h2
    exact ⟨v, h1, fun _ => h3⟩
  have hF' := hF
  rw [blendAngle_of_le_three (by linarith)] at hF'
  have hT1 : 0 < ρ x - 1 := by
    by_contra! h
    rw [Real.smoothTransition.zero_of_nonpos h, zero_mul] at hF'
    norm_num at hF'
  have hev : (fun y => blendAngle (ρ y) (L (π y)) (L y)) =ᶠ[𝓝 x]
      fun y => Real.smoothTransition (ρ y - 1) * L (π y) :=
    ((hR.contMDiff.continuous.tendsto x).eventually_lt_const (show ρ x < 3 by linarith)).mono
      fun y hy => blendAngle_of_le_three hy.le _ _
  rw [hev.mfderiv_eq]
  have hprod : ∀ (v : TangentSpace (𝓡 3) x),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Real.smoothTransition (ρ y - 1) * L (π y)) x v =
        deriv Real.smoothTransition (ρ x - 1) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x v) *
          L (π x) + Real.smoothTransition (ρ x - 1) *
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) x v) := fun v => by
    obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x v
    have h' : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (ρ x - 1))
        ((fun t => ρ (c t) - 1) 0) := by
      simp only [hc0]
      exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have h := (h'.comp (0 : ℝ) ((hc ρ (hR.contMDiff.mdifferentiableAt (by simp))).sub_const 1)
      ).fun_mul (hc _ (hq.mdifferentiableAt (by simp)))
    refine (mfderiv_eq_of_curve (f := fun y => Real.smoothTransition (ρ y - 1) * L (π y))
      (((Real.smoothTransition.contDiff.contMDiff.comp
        (hR.contMDiff.sub contMDiff_const)).mul hq).mdifferentiableAt (by simp)) hc h).trans ?_
    simp only [comp_apply, hc0]
    rfl
  by_cases hker : ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ) ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x v = (0 : ℝ) ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) x v ≠ (0 : ℝ)
  · obtain ⟨v, hvh, hvs, hvq⟩ := hker
    refine ⟨v, fun h0 => ?_, fun _ => hvh⟩
    have h0' : deriv Real.smoothTransition (ρ x - 1) *
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x v) * L (π x) + Real.smoothTransition (ρ x - 1) *
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) x v) = 0 := (hprod v).symm.trans h0
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x v) = 0 by
      refine (hR.mfderiv_radius hx).trans ?_
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v) = 0 from hvh,
        show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x v) = 0 from hvs]
      simp
      rfl] at h0'
    simp only [mul_zero, zero_mul, zero_add] at h0'
    exact mul_ne_zero (Real.smoothTransition.pos_of_pos hT1).ne'
      (show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) x v) ≠ 0 from hvq) h0' 
  -- then the angle below is stationary
  push Not at hker
  have hzero : ∀ v : EuclideanSpace ℝ (Fin 3),
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) x v) = 0 := fun v => by
    obtain ⟨u, huh, hus, huπ⟩ := hT.exists_vector x hxV
      ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x v)
    let u' : EuclideanSpace ℝ (Fin 3) := u
    let Hh : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x
    let Hs : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x
    let Hq : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) x
    have hqu : Hq u' = 0 := by
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (L ∘ π) x u = (0 : ℝ)
      rw [mfderiv_comp_apply x (hL.mdifferentiableAt (by simp))
        (hT.contMDiff.mdifferentiableAt (by simp)), huπ, map_zero]
      rfl
    have h : Hq (v - u') = 0 := hker (v - u')
      (show Hh (v - u') = 0 by rw [map_sub, show Hh u' = Hh v from huh, sub_self])
      (show Hs (v - u') = 0 by rw [map_sub, show Hs u' = Hs v from hus, sub_self])
    rw [map_sub, hqu, sub_zero] at h
    exact h
  have hslope : deriv Real.smoothTransition (ρ x - 1) ≠ 0 :=
    (deriv_smoothTransition_pos hT1 (by linarith)).ne'
  have hq0 : L (π x) ≠ 0 := fun h => by rw [h, mul_zero] at hF'; norm_num at hF'
  have hρ0 : 0 < P.height x ^ 2 + P.sign x ^ 2 := by
    have h := hR.eqOn hx
    rw [squareRadius] at h
    by_contra! hle
    rw [le_antisymm hle (by positivity), zero_div] at h
    linarith
  have hw := hR.pos
  -- a vector with the speeds of height and suture function along the radius
  obtain ⟨c, hc⟩ : ∃ c : ℝ × ℝ, P.height x * c.1 + P.sign x * c.2 ≠ 0 ∧
      (P.height x = 0 → c.1 = 0) :=
    ⟨(P.height x, P.sign x), by
      show P.height x * P.height x + P.sign x * P.sign x ≠ 0
      nlinarith, id⟩
  obtain ⟨u, huh, hus, -⟩ := hT.exists_vector x hxV c
  refine ⟨u, ?_, fun h => by rw [huh, hc.2 h]⟩
  intro h0
  have h0' : deriv Real.smoothTransition (ρ x - 1) *
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x u) * L (π x) + Real.smoothTransition (ρ x - 1) *
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) x u) = 0 := (hprod u).symm.trans h0
  rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x u) = _ from hR.mfderiv_radius hx, hzero u,
    show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x u) = c.1 from huh,
    show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x u) = c.2 from hus, mul_zero, add_zero] at h0'
  refine mul_ne_zero (mul_ne_zero hslope (div_ne_zero ?_ (by positivity))) hq0 h0' 
  intro h
  exact hc.1 (by linarith)

/-- A sheet of the piece without filled sutures, with a centred angle about these, has a blend. -/
theorem exists_cycleBlend (hh : Q.height = P.height) (hφ₁ : Q.IsSheet φ₁) {U : Set N}
    (hsU : P.side ⊆ U) (hn : ∀ x ∈ U, ‖φ₁ x‖ = 1)
    (hsut : P.sutures ∩ P.sheet φ₁ ⊆ P.filled)
    (hT : P.IsFilledTube π e ε V) (hL : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L)
    (hLe : ∀ y ∈ W, (Circle.exp (2 * Real.pi * L y) : ℂ) = -φ₁ y)
    (hR : P.IsAngleRadius π e ε V W L X O w ρ μ A) :
    ∃ φ, P.IsCycleBlend φ₁ φ π L ρ X O := by
  classical
  set F : N → ℝ := fun y => blendAngle (ρ y) (L (π y)) (L y) with hFdef
  have hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := contDiff_blendAngle.contMDiff.comp
    (hR.contMDiff.prodMk_space ((hL.comp hT.contMDiff).prodMk_space hL))
  let φ : N → ℂ := fun y => μ y • turnedNegOne (F y) + (1 - μ y) • φ₁ y
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ :=
    (hR.contMDiff_cutoff.smul (contDiff_turnedNegOne.contMDiff.comp hFs)).add
      ((contMDiff_const.sub hR.contMDiff_cutoff).smul hφ₁.contMDiff)
  have hW : ∀ y ∈ W, turnedNegOne (L y) = φ₁ y := fun y hy => by
    rw [turnedNegOne, hLe y hy, neg_neg]
  have hin : ∀ y ∈ A, φ y = turnedNegOne (F y) := fun y hy => by
    simp [φ, hR.cutoff_eq_one y hy]
  have hout : ∀ y, 4 < ρ y → φ y = φ₁ y := fun y hy => by
    by_cases hμ : μ y = 0
    · simp [φ, hμ]
    obtain ⟨hyW, h4⟩ := hR.cutoff y hμ
    have hr := h4 hy
    have hF : F y = L y := blendAngle_of_four_le hy.le _ _
    show μ y • turnedNegOne (F y) + (1 - μ y) • φ₁ y = φ₁ y
    rw [hF, hW y hyW.2, ← add_smul, add_sub_cancel, one_smul]
  have hAat : ∀ y ∈ A, φ =ᶠ[𝓝 y] fun z => turnedNegOne (F z) := fun y hy =>
    eventually_of_mem (hR.isOpen.mem_nhds hy) hin
  have hBat : ∀ y, 4 < ρ y → φ =ᶠ[𝓝 y] φ₁ := fun y hy =>
    ((hR.contMDiff.continuous.tendsto y).eventually_const_lt hy).mono hout
  have hcases : ∀ y, y ∈ A ∨ 4 < ρ y := fun y =>
    (le_or_gt (ρ y) 5).imp (hR.mem_of_le y) fun h => by linarith
  have hFI : ∀ y ∈ A, F y ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := fun y hy =>
    blendAngle_mem (hR.mem_Ioo y hy).2 (hR.mem_Ioo y hy).1
  have hone : ∀ y ∈ A, φ y = 1 ↔ F y = 1 / 2 := fun y hy => by
    rw [hin y hy, turnedNegOne_eq_one_iff (hFI y hy)]
  -- on the domain the imaginary part is regular where the angle is
  have him : ∀ y ∈ A, F y = 1 / 2 → ∀ v : TangentSpace (𝓡 3) y,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F y v ≠ (0 : ℝ) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y v ≠ (0 : ℝ) := by
    intro y hy hF v hv h0
    have hg : HasDerivAt (fun t => (turnedNegOne t).im) (2 * Real.pi) (F y) := by
      simp only [im_turnedNegOne, hF]
      have h := (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul (2 * Real.pi)).sin).fun_neg
      refine h.congr_deriv ?_
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      ring
    have h := (hg.hasFDerivAt.hasMFDerivAt.comp y (hFs.mdifferentiableAt (by simp)).hasMFDerivAt
      ).congr_of_eventuallyEq ((hAat y hy).mono fun z hz => congrArg Complex.im hz)
    rw [h.mfderiv] at h0
    have h1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F y v) * (2 * Real.pi) = 0 := h0
    exact hv ((mul_eq_zero.1 h1).resolve_right Real.two_pi_pos.ne')
  have hh0 : ∀ y, P.height y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y ≠ 0 :=
    P.isCompactSide.regular
  have hρ0 : ∀ y, ρ y ≤ 5 → y ∈ P.sutures → ρ y = 0 := fun y hy hys => by
    rw [hR.eqOn (hR.mem_of_le y hy), squareRadius, hys.1, hys.2]
    simp
  have hnosut : ∀ y ∈ P.sutures, φ y ≠ 1 := fun y hys h1 => by
    rcases le_or_gt (ρ y) 4 with h | h
    · have hF := (hone y (hR.mem_of_le y (by linarith))).1 h1
      simp only [F, hρ0 y (by linarith) hys, blendAngle_of_le_one zero_le_one] at hF
      norm_num at hF
    · have hyf := hsut ⟨hys, hys.1.ge, (hout y h).symm.trans h1⟩
      have hy : P.squareRadius w y = 0 := by simp [squareRadius, hys.1, hys.2]
      have hyA : y ∈ A := by
        obtain ⟨-, hA⟩ := hR.square y hyf (0, 0)
          (show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 5 * w ^ 2 by nlinarith [sq_nonneg w])
        have h := hT.inv_apply y (hT.filled_subset hyf)
        rw [hT.apply_filled y hyf, hys.1, hys.2] at h
        rwa [h] at hA
      linarith [hR.eqOn hyA]
  have hneg : ∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, φ y = -1 := fun x hx => by
    have hxA : x ∈ A := by
      obtain ⟨-, hA⟩ := hR.square x hx (0, 0)
        (show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 5 * w ^ 2 by nlinarith [sq_nonneg w])
      have h := hT.inv_apply x (hT.filled_subset hx)
      rw [hT.apply_filled x hx, (P.filled_subset hx).1, (P.filled_subset hx).2] at h
      rwa [h] at hA
    have hρx : ρ x = 0 := by
      rw [hR.eqOn hxA, squareRadius, (P.filled_subset hx).1, (P.filled_subset hx).2]
      simp
    filter_upwards [hR.isOpen.mem_nhds hxA,
      (hR.contMDiff.continuous.tendsto x).eventually_lt_const (show ρ x < 1 by linarith)]
      with y hy hy1
    rw [hin y hy, show F y = 0 from blendAngle_of_le_one hy1.le _ _, turnedNegOne_zero]
  have hsheet : P.IsSheet φ := by
    refine ⟨hφ, fun y hy => ?_, fun y hy h1 h0 => ?_, fun y hy h1 => ?_,
      fun y hy hy' h1 => absurd h1 (hnosut y ⟨hy, hy'⟩), fun y hy h1 => ?_⟩
    · rcases hcases y with hA | h4
      · rw [hin y hA, turnedNegOne, norm_neg, Circle.norm_coe]
      · rw [hout y h4, hn y (hsU hy)]
    · rcases hcases y with hA | h4
      · obtain ⟨v, hv, -⟩ := (hR.exists_rising hT hL hA ((hone y hA).1 h1)).1
        exact him y hA ((hone y hA).1 h1) v hv (by rw [h0]; rfl)
      · exact hφ₁.regular y (by rw [hh]; exact hy) ((hout y h4).symm.trans h1)
          ((Filter.EventuallyEq.mfderiv_eq
            ((hBat y h4).mono fun z hz => (congrArg Complex.im hz).symm)).trans h0)
    · rcases hcases y with hA | h4
      · obtain ⟨v, hv, hvh⟩ := (hR.exists_rising hT hL hA ((hone y hA).1 h1)).1
        exact surjective_mfderiv_pair (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))
          ((Complex.imCLM.contDiff.contMDiff.comp hφ).mdifferentiableAt (by simp)) (hh0 y hy)
          (hvh hy) (him y hA ((hone y hA).1 h1) v hv)
      · have h := hφ₁.transverse y (by rw [hh]; exact hy) ((hout y h4).symm.trans h1)
        rw [hh] at h
        have he : (fun z => (P.height z, (φ z).im)) =ᶠ[𝓝 y] fun z => (P.height z, (φ₁ z).im) :=
          (hBat y h4).mono fun z hz => Prod.ext rfl (congrArg Complex.im hz)
        rwa [he.mfderiv_eq]
    · rw [(hneg y hy).self_of_nhds] at h1
      norm_num at h1
  -- the radius and the angle along the two sheets
  have hradius : ∀ y ∈ A, 0 < ρ y → ∃ u : TangentSpace (𝓡 3) y,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ y u ≠ (0 : ℝ) ∧
        (P.height y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y u = (0 : ℝ)) := by
    intro y hy hpos
    obtain ⟨u, huh, hus, -⟩ := hT.exists_vector y (hR.subset hy).1 (P.height y, P.sign y)
    refine ⟨u, ?_, fun h => by rw [huh]; exact h⟩
    rw [hR.mfderiv_radius hy, huh, hus]
    refine div_ne_zero ?_ (pow_ne_zero _ hR.pos.ne')
    rw [hR.eqOn hy, squareRadius, div_pos_iff_of_pos_right (by have := hR.pos; positivity)] at hpos
    intro h
    nlinarith
  have htrans : ∀ (ψ : N → ℂ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ → ∀ y ∈ A, 0 < ρ y →
      (∃ v : TangentSpace (𝓡 3) y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (ψ z).im) y v ≠ (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y v = (0 : ℝ) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ y v = (0 : ℝ)) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (ρ z, (ψ z).im)) y) ∧
        (P.height y = 0 → Surjective
          (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun z => ((ρ z, (ψ z).im), P.height z)) y)) := by
    rintro ψ hψ y hy hpos ⟨v, hv, hvh, hvρ⟩
    obtain ⟨u, huρ, huh⟩ := hradius y hy hpos
    have hρd := hR.contMDiff.mdifferentiableAt (x := y) (by simp)
    have hid := (Complex.imCLM.contDiff.contMDiff.comp hψ).mdifferentiableAt (x := y) (by simp)
    refine ⟨surjective_mfderiv_pair hρd hid (fun h => huρ (by rw [h]; rfl)) hvρ hv, fun h0 => ?_⟩
    obtain ⟨u₃, hu₃⟩ : ∃ u₃ : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y u₃ ≠ (0 : ℝ) := by
      by_contra! h
      exact hh0 y h0 (ContinuousLinearMap.ext h)
    exact surjective_triple hρd hid (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))
      huρ (huh h0) hvρ hv hvh hu₃
  have hlow : ∀ y ∈ P.sheet φ₁, ρ y ≤ 4 →
      y ∈ A ∧ L y = 1 / 2 ∧ ∃ p ∈ X, y ∈ O p ∧ π y ∈ O p ∧
        ∃ v : TangentSpace (𝓡 3) y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y v = (0 : ℝ) ∧
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y v = (0 : ℝ) ∧
          (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L y v := by
    intro y hy h4
    have hA := hR.mem_of_le y (by linarith)
    have hL2 : L y = 1 / 2 := (turnedNegOne_eq_one_iff (hR.mem_Ioo y hA).1).1
      ((hW y (hR.subset hA).2).trans hy.2)
    rcases hR.good y hA with hg | ⟨p, hp, h1, h2, v, hvh, hvs, hvL, -⟩
    · rw [hL2, sub_self, mul_zero] at hg
      exact absurd hg (lt_irrefl _)
    · exact ⟨hA, hL2, p, hp, h1, h2, v, hvh, hvs, hvL⟩
  have hgraph : ∀ y ∈ A, φ y = 1 → ρ y ≤ 2 →
      1 < ρ y ∧ Real.smoothTransition (ρ y - 1) * L (π y) = 1 / 2 := by
    intro y hA h1 h2
    have hF := (hone y hA).1 h1
    rw [show F y = _ from blendAngle_of_le_three (by linarith) _ _] at hF
    refine ⟨lt_of_not_ge fun h => ?_, hF⟩
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul] at hF
    norm_num at hF
  refine ⟨φ, hsheet, hneg, disjoint_left.2 fun y hy hys => hnosut y hys hy.2, ?_, hR.contMDiff,
    hT.contMDiff.continuous, fun y hy hyf => ?_, fun y hy h4 => ?_, fun y hy h2 => ?_,
    fun y hy => ?_, fun y hy h => ?_, fun y hy h => ?_, fun B hB hBc => ?_,
    fun p hp hLp s hs => ?_⟩
  · refine ⟨fun y => if ρ y ≤ 4 then 2 * Real.pi * (F y - L y) else 0, ?_, fun y hy => ?_⟩
    · refine Continuous.continuousOn (continuous_if_le hR.contMDiff.continuous continuous_const
        (continuous_const.mul (hFs.continuous.sub hL.continuous)).continuousOn continuousOn_const
        fun y hy => ?_)
      simp [F, blendAngle_of_four_le hy.ge]
    · have hn1 : ‖φ y‖ = 1 := hsheet.norm_eq_one y hy
      rw [eq_mul_inv_iff_mul_eq, Circle.ext_iff, Circle.coe_mul,
        coe_sheetClass (hn y (hsU hy)), coe_sheetClass hn1]
      dsimp only
      by_cases h4 : ρ y ≤ 4
      · have hA := hR.mem_of_le y (by linarith)
        rw [if_pos h4, hin y hA, ← hW y (hR.subset hA).2, turnedNegOne, turnedNegOne, mul_neg,
          ← Circle.coe_mul, ← Circle.exp_add,
          show 2 * Real.pi * (F y - L y) + 2 * Real.pi * L y = 2 * Real.pi * F y by ring]
      · rw [if_neg h4, Circle.exp_zero, Circle.coe_one, one_mul, hout y (not_le.1 h4)]
  · by_contra! hle
    have hA := hR.mem_of_le y (by linarith)
    have h := hR.eqOn hA
    have h0 : P.height y ^ 2 + P.sign y ^ 2 = 0 := by
      have h1 : P.squareRadius w y ≤ 0 := h ▸ hle
      rw [squareRadius, div_le_iff₀ (by have := hR.pos; positivity), zero_mul] at h1
      exact le_antisymm h1 (by positivity)
    have hh' : P.height y = 0 := by nlinarith [sq_nonneg (P.sign y)]
    have hs' : P.sign y = 0 := by nlinarith [sq_nonneg (P.height y)]
    refine hyf ?_
    have he := hT.inv_apply y (hR.subset hA).1
    have he' := hT.inv_apply (π y) (hT.filled_subset (hT.mapsTo (hR.subset hA).1))
    rw [hT.apply_filled _ (hT.mapsTo (hR.subset hA).1),
      (P.filled_subset (hT.mapsTo (hR.subset hA).1)).1,
      (P.filled_subset (hT.mapsTo (hR.subset hA).1)).2] at he'
    rw [hh', hs'] at he
    rw [← he, he']
    exact hT.mapsTo (hR.subset hA).1
  · rcases hcases y with hA | h
    · rw [hin y hA, show F y = L y from blendAngle_of_four_le h4 _ _, hW y (hR.subset hA).2]
    · rw [hout y h]
  · have hA := hR.mem_of_le y (by linarith)
    obtain ⟨h1, hF⟩ := hgraph y hA hy.2 h2
    have hpos := Real.smoothTransition.pos_of_pos (show 0 < ρ y - 1 by linarith)
    have hle := Real.smoothTransition.le_one (ρ y - 1)
    refine ⟨hT.mapsTo (hR.subset hA).1, by nlinarith, fun h => ?_, fun h => ?_⟩
    · rw [h] at hF
      norm_num at hF
      linarith
    · by_contra hne
      have hlt := Real.smoothTransition.lt_one_of_lt_one
        (show ρ y - 1 < 1 by linarith [lt_of_le_of_ne h2 hne])
      rw [h] at hF
      linarith
  · rcases hy with ⟨hy, h⟩ | ⟨hy, h⟩
    · have hA := hR.mem_of_le y (by linarith [h.2])
      obtain ⟨p, hp, h1, h2, -⟩ := hR.exists_crossing hA h.1 ((hone y hA).1 hy.2)
      exact ⟨p, hp, h1, h2⟩
    · obtain ⟨-, -, p, hp, h1, h2, -⟩ := hlow y hy h
      exact ⟨p, hp, h1, h2⟩
  · have hA := hR.mem_of_le y (by linarith [h.2])
    obtain ⟨v, hv, hvh, hvρ⟩ := (hR.exists_rising hT hL hA ((hone y hA).1 hy.2)).2 h.1
    exact htrans φ hφ y hA (by linarith [h.1]) ⟨v, him y hA ((hone y hA).1 hy.2) v hv, hvh, hvρ⟩
  · obtain ⟨hA, hL2, p, -, -, -, v, hvh, hvs, hvL⟩ := hlow y hy h.2
    refine htrans φ₁ hφ₁.contMDiff y hA h.1 ⟨v, ?_, hvh, ?_⟩
    · have hg : HasDerivAt (fun t => (turnedNegOne t).im) (2 * Real.pi) (L y) := by
        simp only [im_turnedNegOne, hL2]
        refine ((((hasDerivAt_id' (1 / 2 : ℝ)).const_mul (2 * Real.pi)).sin).fun_neg).congr_deriv ?_
        rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
        ring
      have he : ∀ᶠ z in 𝓝 y, (φ₁ z).im = (turnedNegOne (L z)).im :=
        eventually_of_mem (hR.isOpen.mem_nhds hA) fun z hz => by
          rw [hW z (hR.subset hz).2]
      rw [((hg.hasFDerivAt.hasMFDerivAt.comp y (hL.mdifferentiableAt (by simp)).hasMFDerivAt
        ).congr_of_eventuallyEq he).mfderiv]
      show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L y v) * (2 * Real.pi) ≠ 0
      exact mul_ne_zero hvL.ne' Real.two_pi_pos.ne'
    · rw [hR.mfderiv_radius hA, hvh, hvs]
      show ((2 * P.height y * 0 + 2 * P.sign y * 0) / w ^ 2 : ℝ) = 0
      simp
  · -- the band over a set of points where the angle is at least one half
    set S : Set N := {x ∈ P.sheet φ | ρ x ≤ 2 ∧ π x ∈ B}
    have hSc : IsCompact S := hsheet.isCompact_sheet.inter_right
      ((isClosed_le hR.contMDiff.continuous continuous_const).inter
        (hBc.preimage hT.contMDiff.continuous))
    have hdata : ∀ x ∈ S, x ∈ A ∧ 1 < ρ x ∧ Real.smoothTransition (ρ x - 1) * L (π x) = 1 / 2 ∧
        P.height x ^ 2 + P.sign x ^ 2 = w ^ 2 * ρ x ∧ 0 ≤ P.height x := fun x hx => by
      have hA := hR.mem_of_le x (by linarith [hx.2.1])
      obtain ⟨h1, h2⟩ := hgraph x hA hx.1.2 hx.2.1
      refine ⟨hA, h1, h2, ?_, hx.1.1⟩
      rw [hR.eqOn hA, squareRadius, mul_div_cancel₀ _ (pow_ne_zero _ hR.pos.ne')]
    let f : N → ℝ := fun x => P.sign x / (w * Real.sqrt (ρ x))
    have hden : ∀ x ∈ S, 0 < w * Real.sqrt (ρ x) := fun x hx =>
      mul_pos hR.pos (Real.sqrt_pos.2 (by linarith [(hdata x hx).2.1]))
    have hsq : ∀ x ∈ S, (w * Real.sqrt (ρ x)) ^ 2 = P.height x ^ 2 + P.sign x ^ 2 := fun x hx => by
      rw [mul_pow, Real.sq_sqrt (by linarith [(hdata x hx).2.1]), (hdata x hx).2.2.2.1]
    have hfI : ∀ x ∈ S, f x ∈ Icc (-1 : ℝ) 1 := fun x hx => by
      have hd := hden x hx
      have h := hsq x hx
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hd, div_le_one hd]
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (P.height x)]) hd.le
    let g : S → B × ↥(Icc (-1 : ℝ) 1) := fun x => (⟨π x, x.2.2.2⟩, ⟨f x, hfI x x.2⟩)
    have hgc : Continuous g := by
      have hfc : Continuous fun x : S => f x :=
        Continuous.div (P.continuous_sign.comp continuous_subtype_val) (continuous_const.mul
          (Real.continuous_sqrt.comp (hR.contMDiff.continuous.comp continuous_subtype_val)))
          fun x => (hden x x.2).ne'
      exact ((hT.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
        (hfc.subtype_mk _)
    have hTinj : ∀ a ∈ Ioc (1 : ℝ) 2, ∀ b ∈ Ioc (1 : ℝ) 2,
        Real.smoothTransition (a - 1) = Real.smoothTransition (b - 1) → a = b := fun a ha b hb h =>
      sub_left_inj.1 (smoothTransition_strictMonoOn.injOn
        ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ h)
    have hinj : Injective g := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hπ : π x = π y := congrArg (fun p => (p.1 : N)) hxy
      have hf : f x = f y := congrArg (fun p => (p.2 : ℝ)) hxy
      obtain ⟨hxA, hx1, hxT, hxr, hx0⟩ := hdata x hx
      obtain ⟨hyA, hy1, hyT, hyr, hy0⟩ := hdata y hy
      have hr : ρ x = ρ y := hTinj _ ⟨hx1, hx.2.1⟩ _ ⟨hy1, hy.2.1⟩
        (mul_right_cancel₀ (b := L (π y))
          (fun h => by rw [h, mul_zero] at hyT; norm_num at hyT)
          (by rw [hπ] at hxT; exact hxT.trans hyT.symm))
      have hs : P.sign x = P.sign y := by
        have := hden y hy
        simp only [f, hr] at hf
        exact (div_left_inj' this.ne').1 hf
      have hhh : P.height x = P.height y := by
        rw [hr, ← hyr, hs] at hxr
        exact (sq_eq_sq₀ hx0 hy0).1 (by linarith)
      refine Subtype.ext ?_
      show x = y
      rw [← hT.inv_apply x (hR.subset hxA).1, ← hT.inv_apply y (hR.subset hyA).1, hπ, hs, hhh]
    have hsurj : Surjective g := by
      rintro ⟨⟨p, hp⟩, ⟨s, hs⟩⟩
      obtain ⟨hpf, hLp⟩ := hB hp
      obtain ⟨u, hu, hTu⟩ : ∃ u ∈ Icc (0 : ℝ) 1, Real.smoothTransition u = 1 / (2 * L p) := by
        have h := intermediate_value_Icc (zero_le_one' ℝ)
          Real.smoothTransition.continuous.continuousOn
        rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h
        exact h ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
      set d := w * Real.sqrt (u + 1)
      have hd : 0 < d := mul_pos hR.pos (Real.sqrt_pos.2 (by linarith [hu.1]))
      have hd2 : d ^ 2 = w ^ 2 * (u + 1) := by
        rw [mul_pow, Real.sq_sqrt (by linarith [hu.1])]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      set c : ℝ × ℝ := (d * Real.sqrt (1 - s ^ 2), d * s)
      have hc : c.1 ^ 2 + c.2 ^ 2 = w ^ 2 * (u + 1) := by
        simp only [c, mul_pow, Real.sq_sqrt (sub_nonneg.2 hs2), hd2]
        ring
      obtain ⟨hce, hcA⟩ := hR.square p hpf c (by
        rw [hc]; nlinarith [hu.2, mul_pos hR.pos hR.pos])
      obtain ⟨-, hx1, hx2, hxπ⟩ := hT.apply_inv p hpf c hce
      have hρx : ρ (e p c) = u + 1 := by
        rw [hR.eqOn hcA, squareRadius, hx1, hx2, hc,
          mul_div_cancel_left₀ _ (pow_ne_zero _ hR.pos.ne')]
      have hmem : e p c ∈ S := by
        refine ⟨⟨by rw [hx1]; exact mul_nonneg hd.le (Real.sqrt_nonneg _), (hone _ hcA).2 ?_⟩,
          by rw [hρx]; linarith [hu.2], by rw [hxπ]; exact hp⟩
        show blendAngle _ _ _ = _
        rw [hρx, hxπ, blendAngle_of_le_three (by linarith [hu.2]), add_sub_cancel_right, hTu]
        field_simp
      refine ⟨⟨_, hmem⟩, Prod.ext (Subtype.ext hxπ) (Subtype.ext ?_)⟩
      show P.sign (e p c) / (w * Real.sqrt (ρ (e p c))) = s
      rw [hx2, hρx]
      exact mul_div_cancel_left₀ _ hd.ne'
    have := isCompact_iff_compactSpace.1 hSc
    exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hgc)⟩
  · obtain ⟨u, hu, hTu⟩ : ∃ u ∈ Icc (0 : ℝ) 1, Real.smoothTransition u = 1 / (2 * L p) := by
      have h := intermediate_value_Icc (zero_le_one' ℝ)
        Real.smoothTransition.continuous.continuousOn
      rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h
      exact h ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
    have hd : 0 < w * Real.sqrt (u + 1) := mul_pos hR.pos (Real.sqrt_pos.2 (by linarith [hu.1]))
    set c : ℝ × ℝ := (0, w * Real.sqrt (u + 1) * s)
    have hc : c.1 ^ 2 + c.2 ^ 2 = w ^ 2 * (u + 1) := by
      rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;>
        simp [c, mul_pow, Real.sq_sqrt (show 0 ≤ u + 1 by linarith [hu.1])]
    obtain ⟨hce, hcA⟩ := hR.square p hp c (by
      rw [hc]; nlinarith [hu.2, mul_pos hR.pos hR.pos])
    obtain ⟨-, hx1, hx2, hxπ⟩ := hT.apply_inv p hp c hce
    refine ⟨e p c, ⟨hx1, (hone _ hcA).2 ?_⟩, hxπ, ?_⟩
    · have hρx : ρ (e p c) = u + 1 := by
        rw [hR.eqOn hcA, squareRadius, hx1, hx2, hc,
          mul_div_cancel_left₀ _ (pow_ne_zero _ hR.pos.ne')]
      show blendAngle _ _ _ = _
      rw [hρx, hxπ, blendAngle_of_le_three (by linarith [hu.2]), add_sub_cancel_right, hTu]
      field_simp
    · rw [hx2]
      have h1 : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
      calc (0 : ℝ) < w * Real.sqrt (u + 1) := hd
        _ = s * (w * Real.sqrt (u + 1) * s) := by rw [mul_left_comm, h1, mul_one]

end Piece

end Canon.Sutured

end
