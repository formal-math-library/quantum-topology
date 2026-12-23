import Canon.Other.Proofs.Lemmas.Analysis.Turn
import Canon.Other.Proofs.Lemmas.Manifold.LevelCurves
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.ProductBox
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# The crossing of two sheets

Two sheets that cross transversally, also on the edge, meet in finitely many circles and arcs, and
over a small square of the two turns the piece is the product of that curve and the square; there
the two turns are independent, on the edge together with the height.

## Main definitions

* `Canon.Sutured.Piece.IsTransversePair`
* `Canon.Sutured.Piece.crossBox`

## Main results

* `Canon.Sutured.Piece.IsTransversePair.exists_hasEulerChar`
* `Canon.Sutured.Piece.IsTransversePair.exists_crossBox`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace Piece

/-- Two sheets that cross transversally, also on the edge. -/
structure IsTransversePair (P : Piece N) (φ ψ : N → ℂ) : Prop where
  isSheet_left : P.IsSheet φ
  isSheet_right : P.IsSheet ψ
  regular : ∀ x ∈ P.sheet φ ∩ P.sheet ψ,
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, (ψ y).im)) x)
  transverse : ∀ x ∈ P.rim φ ∩ P.rim ψ, Surjective
    (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (((φ y).im, (ψ y).im), P.height y)) x)

/-- The part of the piece where both turns are smaller than `r`. -/
def crossBox (P : Piece N) (φ ψ : N → ℂ) (r : ℝ) : Set N :=
  {x | 0 ≤ P.height x ∧ |turn (φ x)| < r ∧ |turn (ψ x)| < r}

variable {P : Piece N} {φ ψ : N → ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem eq_one_of_turn_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (h : turn z = 0) : z = 1 := by
  simpa [h] using (exp_turn hz).symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem norm_sub_one_le_turn {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ≤ 2 * π * |turn z| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * turn z)
  rw [mul_comm Complex.I, ← Circle.coe_exp, exp_turn hz, Real.norm_eq_abs, abs_mul,
    abs_of_pos Real.two_pi_pos] at h
  exact h

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem abs_turn_le_iff {z : ℂ} (hz : ‖z‖ = 1) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    |turn z| ≤ s ↔ Real.cos (2 * π * s) ≤ z.re := by
  obtain ⟨h1, h2⟩ := turn_mem_Ioc z
  have hre : z.re = Real.cos (2 * π * |turn z|) := by
    conv_lhs => rw [← exp_turn hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [← Real.cos_abs (2 * π * turn z), abs_mul, abs_of_pos Real.two_pi_pos]
  have ht : |turn z| ≤ 1 / 2 := abs_le.2 ⟨by linarith, h2⟩
  rw [hre, Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    ⟨by positivity, by nlinarith [Real.pi_pos, abs_nonneg (turn z)]⟩]
  exact ⟨fun h => mul_le_mul_of_nonneg_left h Real.two_pi_pos.le,
    fun h => le_of_mul_le_mul_left h Real.two_pi_pos⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem abs_turn_lt_iff {z : ℂ} (hz : ‖z‖ = 1) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    |turn z| < s ↔ Real.cos (2 * π * s) < z.re := by
  obtain ⟨h1, h2⟩ := turn_mem_Ioc z
  have hre : z.re = Real.cos (2 * π * |turn z|) := by
    conv_lhs => rw [← exp_turn hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [← Real.cos_abs (2 * π * turn z), abs_mul, abs_of_pos Real.two_pi_pos]
  have ht : |turn z| ≤ 1 / 2 := abs_le.2 ⟨by linarith, h2⟩
  rw [hre, Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    ⟨by positivity, by nlinarith [Real.pi_pos, abs_nonneg (turn z)]⟩]
  exact ⟨fun h => mul_lt_mul_of_pos_left h Real.two_pi_pos,
    fun h => lt_of_mul_lt_mul_left h Real.two_pi_pos.le⟩

/-- Open sets that cut from the piece an open square of the two turns and the outside of a closed
one. -/
theorem exists_isOpen_turns (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ) {w r : ℝ} (hw : 0 ≤ w)
    (hwr : w < r) (hr : r ≤ 1 / 2) :
    ∃ U₁ U₂ : Set N, IsOpen U₁ ∧ IsOpen U₂ ∧ ∀ x, 0 ≤ P.height x →
      (x ∈ U₁ ↔ |turn (φ x)| < r ∧ |turn (ψ x)| < r) ∧
      (x ∈ U₂ ↔ ¬(|turn (φ x)| ≤ w ∧ |turn (ψ x)| ≤ w)) := by
  have hc : ∀ {χ : N → ℂ}, P.IsSheet χ → Continuous fun x => (χ x).re := fun hχ =>
    Complex.continuous_re.comp hχ.contMDiff.continuous
  refine ⟨{x | Real.cos (2 * π * r) < (φ x).re} ∩ {x | Real.cos (2 * π * r) < (ψ x).re},
    ({x | Real.cos (2 * π * w) ≤ (φ x).re} ∩ {x | Real.cos (2 * π * w) ≤ (ψ x).re})ᶜ,
    (isOpen_lt continuous_const (hc hφ)).inter (isOpen_lt continuous_const (hc hψ)),
    ((isClosed_le continuous_const (hc hφ)).inter
      (isClosed_le continuous_const (hc hψ))).isOpen_compl, fun x hx => ⟨?_, ?_⟩⟩
  · rw [abs_turn_lt_iff (hφ.norm_eq_one x hx) (hw.trans hwr.le) hr,
      abs_turn_lt_iff (hψ.norm_eq_one x hx) (hw.trans hwr.le) hr]
    rfl
  · rw [abs_turn_le_iff (hφ.norm_eq_one x hx) hw (hwr.le.trans hr),
      abs_turn_le_iff (hψ.norm_eq_one x hx) hw (hwr.le.trans hr)]
    rfl

namespace IsTransversePair

variable (hp : P.IsTransversePair φ ψ)
include hp

theorem contMDiff_im_pair :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => ((φ y).im, (ψ y).im) :=
  (Complex.imCLM.contDiff.contMDiff.comp hp.isSheet_left.contMDiff).prodMk_space
    (Complex.imCLM.contDiff.contMDiff.comp hp.isSheet_right.contMDiff)

theorem symm : P.IsTransversePair ψ φ := by
  refine ⟨hp.isSheet_right, hp.isSheet_left, fun x hx => ?_, fun x hx => ?_⟩
  · exact surjective_mfderiv_swap_pair
      ((Complex.imCLM.contDiff.contMDiff.comp hp.isSheet_right.contMDiff x).mdifferentiableAt
        (by simp))
      ((Complex.imCLM.contDiff.contMDiff.comp hp.isSheet_left.contMDiff x).mdifferentiableAt
        (by simp))
      (hp.regular x ⟨hx.2, hx.1⟩)
  · let σ : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    have hd := σ.hasFDerivAt.hasMFDerivAt.comp x
      ((hp.contMDiff_im_pair.prodMk_space P.isCompactSide.contMDiff) x |>.mdifferentiableAt
        (by simp)).hasMFDerivAt
    rw [show (fun y => (((ψ y).im, (φ y).im), P.height y)) =
      σ ∘ fun y => (((φ y).im, (ψ y).im), P.height y) from rfl, hd.mfderiv]
    exact σ.surjective.comp (hp.transverse x ⟨hx.2, hx.1⟩)

theorem isCompact_inter : IsCompact (P.sheet φ ∩ P.sheet ψ) :=
  P.isCompact_side.of_isClosed_subset
    (((isClosed_le continuous_const P.continuous_height).inter
      (isClosed_eq hp.isSheet_left.contMDiff.continuous continuous_const)).inter
      ((isClosed_le continuous_const P.continuous_height).inter
        (isClosed_eq hp.isSheet_right.contMDiff.continuous continuous_const)))
    fun _ hx => hx.1.1

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] in
/-- The curve in which the sheets meet is a one-manifold with its ends on the edge. -/
theorem oneManifoldBoundary :
    OneManifoldBoundary fun x : ↥(P.sheet φ ∩ P.sheet ψ) => P.height x := by
  have hΓ : P.sheet φ ∩ P.sheet ψ = {x | x ∈ {y | 0 < (φ y).re ∧ 0 < (ψ y).re} ∧
      (φ x).im = 0 ∧ (ψ x).im = 0 ∧ 0 ≤ P.height x} := by
    ext x
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨by simp [h1.2], by simp [h2.2]⟩, by simp [h1.2], by simp [h2.2],
        h1.1⟩,
      fun ⟨⟨r1, r2⟩, i1, i2, h⟩ => ⟨⟨h, ?_⟩, h, ?_⟩⟩
    · have hn := hp.isSheet_left.norm_eq_one x h
      rw [← Complex.re_add_im (φ x), i1] at hn ⊢
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos r1] at hn ⊢
      exact_mod_cast hn
    · have hn := hp.isSheet_right.norm_eq_one x h
      rw [← Complex.re_add_im (ψ x), i2] at hn ⊢
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos r2] at hn ⊢
      exact_mod_cast hn
  exact oneManifoldBoundary_pairLevel
    (Complex.imCLM.contDiff.contMDiff.comp hp.isSheet_left.contMDiff)
    (Complex.imCLM.contDiff.contMDiff.comp hp.isSheet_right.contMDiff)
    P.isCompactSide.contMDiff
    ((isOpen_lt continuous_const
        (Complex.continuous_re.comp hp.isSheet_left.contMDiff.continuous)).inter
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp hp.isSheet_right.contMDiff.continuous)))
    hΓ hp.regular fun x hx h0 => hp.transverse x ⟨⟨h0, hx.1.2⟩, h0, hx.2.2⟩

/-- The curve in which the sheets meet has an Euler characteristic. -/
theorem exists_hasEulerChar :
    ∃ c, HasEulerChar ↥(P.sheet φ ∩ P.sheet ψ) c := by
  have : CompactSpace ↥(P.sheet φ ∩ P.sheet ψ) := isCompact_iff_compactSpace.1 hp.isCompact_inter
  obtain ⟨χ, hχ, -⟩ := hp.oneManifoldBoundary.exists_hasEulerChar
  exact ⟨χ, hχ⟩

/-- Over a small square of the turns the piece is the product of the crossing curve and the
square, and the turns are independent there, on the edge together with the height. -/
theorem exists_crossBox :
    ∃ r₀ > (0 : ℝ), r₀ ≤ 1 / 4 ∧ ∀ r ∈ Ioc 0 r₀,
      (∀ x ∈ P.crossBox φ ψ r,
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (turn (φ y), turn (ψ y))) x) ∧
        (P.height x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
          (fun y => ((turn (φ y), turn (ψ y)), P.height y)) x))) ∧
      ∃ e : P.crossBox φ ψ r ≃ₜ ↥(P.sheet φ ∩ P.sheet ψ) × ball (0 : ℝ × ℝ) r,
        ∀ x, ((e x).2 : ℝ × ℝ) = (turn (φ x.1), turn (ψ x.1)) ∧
          (P.height x.1 = 0 ↔ P.height (e x).1.1 = 0) := by
  set G : N → ℝ × ℝ := fun y => (turn (φ y), turn (ψ y))
  set W : Set N := {y | 0 < (φ y).re} ∩ {y | 0 < (ψ y).re}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp hp.isSheet_left.contMDiff.continuous)).inter
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp hp.isSheet_right.contMDiff.continuous))
  have hslit : ∀ {z : ℂ}, 0 < z.re → z ∈ Complex.slitPlane := fun h =>
    Complex.mem_slitPlane_iff.2 (Or.inl h)
  have hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ G W := fun y hy =>
    ((((contDiffAt_turn (hslit hy.1)).contMDiffAt.comp y
      (hp.isSheet_left.contMDiff y))).prodMk_space
      ((contDiffAt_turn (hslit hy.2)).contMDiffAt.comp y
        (hp.isSheet_right.contMDiff y))).contMDiffWithinAt
  have hΓW : P.sheet φ ∩ P.sheet ψ ⊆ W := fun x hx => ⟨by simp [hx.1.2], by simp [hx.2.2]⟩
  have hΓ : P.sheet φ ∩ P.sheet ψ = {x | x ∈ W ∧ 0 ≤ P.height x ∧ G x = 0} := by
    ext x
    refine ⟨fun hx => ⟨hΓW hx, hx.1.1, by simp [G, hx.1.2, hx.2.2, turn]⟩,
      fun ⟨_, h, hG0⟩ => ⟨⟨h, ?_⟩, h, ?_⟩⟩
    · exact eq_one_of_turn_eq_zero (hp.isSheet_left.norm_eq_one x h) (congrArg Prod.fst hG0)
    · exact eq_one_of_turn_eq_zero (hp.isSheet_right.norm_eq_one x h) (congrArg Prod.snd hG0)
  -- at a crossing the turns move as the imaginary parts
  have hdG : ∀ x ∈ P.sheet φ ∩ P.sheet ψ,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G x = (2 * π)⁻¹ • mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((φ y).im, (ψ y).im)) x := fun x hx => by
    have hone : ∀ {χ : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ → χ x = 1 →
        HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (χ y)) x
          ((2 * π)⁻¹ • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (χ y).im) x) := fun {χ} hχ h1 => by
      have hi := (Complex.imCLM.hasFDerivAt (x := χ x)).hasMFDerivAt.comp x
        ((hχ x).mdifferentiableAt (by simp)).hasMFDerivAt
      refine ((h1 ▸ hasFDerivAt_turn_one).hasMFDerivAt.comp x
        ((hχ x).mdifferentiableAt (by simp)).hasMFDerivAt).congr_mfderiv ?_
      rw [show (fun y => (χ y).im) = Complex.imCLM ∘ χ from rfl, hi.mfderiv]
      rfl
    have hl := hone hp.isSheet_left.contMDiff hx.1.2
    have hr := hone hp.isSheet_right.contMDiff hx.2.2
    refine ContinuousLinearMap.ext fun u => ?_
    have h1 := mfderiv_prod_self_apply hl.mdifferentiableAt hr.mdifferentiableAt u
    have h2 := mfderiv_prod_self_apply
      ((Complex.imCLM.contDiff.contMDiff.comp hp.isSheet_left.contMDiff x).mdifferentiableAt
        (by simp))
      ((Complex.imCLM.contDiff.contMDiff.comp hp.isSheet_right.contMDiff x).mdifferentiableAt
        (by simp))
      u
    refine h1.trans ?_
    rw [hl.mfderiv, hr.mfderiv]
    exact (congrArg (fun p : ℝ × ℝ => (2 * π)⁻¹ • p) h2).symm
  have hreg : ∀ x ∈ P.sheet φ ∩ P.sheet ψ,
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G x) := fun x hx p => by
    set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G x
    set B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, (ψ y).im)) x
    have hAB : A = (2 * π)⁻¹ • B := hdG x hx
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), B u = (2 * π : ℝ) • (show ℝ × ℝ from p) :=
      hp.regular x hx _
    refine ⟨u, ?_⟩
    show A u = (show ℝ × ℝ from p)
    rw [hAB, _root_.smul_apply, hu, inv_smul_smul₀ Real.two_pi_pos.ne']
  have hregf : ∀ x ∈ P.sheet φ ∩ P.sheet ψ, P.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (G y, P.height y)) x) := by
    rintro x hx h0 ⟨p, t⟩
    set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G x
    set B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, (ψ y).im)) x
    set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x
    have hAB : A = (2 * π)⁻¹ • B := hdG x hx
    have hm := (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
        (fun y => (((φ y).im, (ψ y).im), P.height y)) x u =
        (((2 * π : ℝ) • (show ℝ × ℝ from p), t) : (ℝ × ℝ) × ℝ) :=
      hp.transverse x ⟨⟨h0, hx.1.2⟩, h0, hx.2.2⟩ _
    have h2 : ((B u, D u) : (ℝ × ℝ) × ℝ) = ((2 * π : ℝ) • (show ℝ × ℝ from p), t) :=
      (mfderiv_prod_self_apply ((hp.contMDiff_im_pair x).mdifferentiableAt
        (by simp)) hm u).symm.trans hu
    refine ⟨u, (mfderiv_prod_self_apply ((hG.contMDiffAt (hW.mem_nhds (hΓW hx))).mdifferentiableAt
      (by simp)) hm u).trans ?_⟩
    show ((A u, D u) : (ℝ × ℝ) × ℝ) = (p, t)
    obtain ⟨h21, h22⟩ := Prod.ext_iff.1 h2
    rw [hAB, _root_.smul_apply, show B u = _ from h21, show D u = t from h22,
      inv_smul_smul₀ Real.two_pi_pos.ne']
  obtain ⟨O₁, hO₁, hΓO₁, -, r₁, hr₁, hbox⟩ := exists_productBox hW hG
    P.isCompactSide.contMDiff.contMDiffOn hΓ hp.isCompact_inter hreg hregf
  obtain ⟨O₂, hO₂, hΓO₂, -, hsurj⟩ := exists_open_forall_surjective hW hG
    P.isCompactSide.contMDiff.contMDiffOn hp.isCompact_inter hΓW hreg hregf fun x _ h0 =>
      surjective_mfderiv_of_ne_zero (P.isCompactSide.regular x h0)
  obtain ⟨μ, hμ, hμO⟩ : ∃ μ > (0 : ℝ), ∀ x ∈ P.side, ‖φ x - 1‖ < μ → ‖ψ x - 1‖ < μ →
      x ∈ O₁ ∩ O₂ := by
    set m : N → ℝ := fun x => max ‖φ x - 1‖ ‖ψ x - 1‖
    have hm : Continuous m := (hp.isSheet_left.contMDiff.continuous.sub continuous_const).norm.max
      (hp.isSheet_right.contMDiff.continuous.sub continuous_const).norm
    rcases (P.side \ (O₁ ∩ O₂)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ _ => by_contra fun h => (he.le ⟨hx, h⟩ :)⟩
    · obtain ⟨z, hz, hmin⟩ := (P.isCompact_side.diff (hO₁.inter hO₂)).exists_isMinOn hne
        hm.continuousOn
      refine ⟨m z, lt_of_le_of_ne (le_max_of_le_left (norm_nonneg _)) fun h => hz.2 ?_,
        fun x hx h1 h2 => by_contra fun h => (hmin ⟨hx, h⟩ : m z ≤ m x).not_gt (max_lt h1 h2)⟩
      have h1 := (le_max_left _ _).trans_eq h.symm
      have h2 := (le_max_right _ _).trans_eq h.symm
      rw [norm_le_zero_iff, sub_eq_zero] at h1 h2
      exact ⟨hΓO₁ ⟨⟨hz.1, h1⟩, hz.1, h2⟩, hΓO₂ ⟨⟨hz.1, h1⟩, hz.1, h2⟩⟩
  refine ⟨min (min r₁ (1 / 4)) (μ / (2 * π)), lt_min (lt_min hr₁ (by norm_num))
    (div_pos hμ Real.two_pi_pos), (min_le_left _ _).trans (min_le_right _ _), fun r hr => ?_⟩
  have hrμ : r * (2 * π) ≤ μ := (le_div_iff₀ Real.two_pi_pos).1 (hr.2.trans (min_le_right _ _))
  have hin : ∀ x ∈ P.crossBox φ ψ r, x ∈ O₁ ∩ O₂ := fun x ⟨hx, h1, h2⟩ => by
    refine hμO x hx ?_ ?_
    · exact (norm_sub_one_le_turn (hp.isSheet_left.norm_eq_one x hx)).trans_lt
        (lt_of_lt_of_le (by nlinarith [Real.two_pi_pos]) hrμ)
    · exact (norm_sub_one_le_turn (hp.isSheet_right.norm_eq_one x hx)).trans_lt
        (lt_of_lt_of_le (by nlinarith [Real.two_pi_pos]) hrμ)
  have hset : P.crossBox φ ψ r =
      {x | x ∈ O₁ ∧ 0 ≤ P.height x ∧ G x ∈ ball (0 : ℝ × ℝ) r} := by
    ext x
    simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, G]
    exact ⟨fun hx => ⟨(hin x hx).1, hx⟩, fun hx => hx.2⟩
  refine ⟨fun x hx => hsurj x (hin x hx).2, ?_⟩
  obtain ⟨e, he, hez, -⟩ := hbox r ⟨hr.1, hr.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  exact ⟨(Homeomorph.setCongr hset).trans e,
    fun x => ⟨he (Homeomorph.setCongr hset x), hez (Homeomorph.setCongr hset x)⟩⟩

end IsTransversePair

end Piece

end Canon.Sutured

end
