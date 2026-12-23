import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SheetEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# A sheet turned by a small angle

The points where a sheet map takes a value near one on the circle are a sheet homeomorphic to the
first.

## Main definitions

* `Canon.Sutured.turnedMap`

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_turnedMap`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The map turned back by `η` turns. -/
def turnedMap (φ : N → ℂ) (η : ℝ) (x : N) : ℂ := φ x * (Circle.exp (-(2 * π * η)) : ℂ)

variable {φ : N → ℂ} {η : ℝ}

theorem contMDiff_turnedMap (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (η : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (turnedMap φ η) :=
  (contDiff_id.mul contDiff_const).contMDiff.comp hφ

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem turnedMap_eq_one_iff {x : N} :
    turnedMap φ η x = 1 ↔ φ x = (Circle.exp (2 * π * η) : ℂ) := by
  rw [turnedMap, Circle.exp_neg, Circle.coe_inv, ← eq_mul_inv_iff_mul_eq₀ (inv_ne_zero
    (Circle.coe_ne_zero _)), one_mul, inv_inv]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem turn_exp {t : ℝ} (ht : |t| < 1 / 2) : turn (Circle.exp (2 * π * t) : ℂ) = t :=
  turn_eq_of_abs_lt (Circle.coe_ne_zero _) ht (by rw [Circle.norm_coe]; simp)

/-- At a point where the turned map is one its imaginary part moves with the turn of the first. -/
theorem hasMFDerivAt_im_turnedMap (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hη : |η| < 1 / 4) {x : N}
    (hx : turnedMap φ η x = 1) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turnedMap φ η y).im) x
      ((2 * π) • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x) := by
  set ψ := turnedMap φ η
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := contMDiff_turnedMap hφ η
  set I : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x
  have hi := (Complex.imCLM.hasFDerivAt (x := ψ x)).hasMFDerivAt.comp x
    ((hψ x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hI : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x I :=
    hi.mdifferentiableAt.hasMFDerivAt
  have ht : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x ((2 * π)⁻¹ • I) := by
    refine ((hx ▸ hasFDerivAt_turn_one).hasMFDerivAt.comp x
      ((hψ x).mdifferentiableAt (by simp)).hasMFDerivAt).congr_mfderiv ?_
    rw [show I = _ from hi.mfderiv]
    rfl
  have heq : (fun y => turn (φ y)) =ᶠ[𝓝 x] fun y => turn (ψ y) + η := by
    have hc : ContinuousAt (fun y => turn (ψ y)) x := ht.continuousAt
    have h0 : turn (ψ x) = 0 := by simp [show ψ x = 1 from hx, turn]
    filter_upwards [(hc.tendsto.abs).eventually_lt_const
      (show |turn (ψ x)| < 1 / 4 by rw [h0]; norm_num),
      hψ.continuous.continuousAt.eventually_ne
        (show ψ x ≠ 0 by rw [show ψ x = 1 from hx]; exact one_ne_zero)] with y hy hy0
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    obtain ⟨h3, h4⟩ := abs_lt.1 hη
    refine turn_eq_of_abs_lt (fun h => hy0 (by simp [ψ, turnedMap, h]))
      (abs_lt.2 ⟨by linarith, by linarith⟩) ?_
    have := norm_mul_exp_turn (ψ y)
    rw [show ‖ψ y‖ = ‖φ y‖ by
      rw [show ψ y = φ y * _ from rfl, norm_mul, Circle.norm_coe, mul_one]] at this
    rw [mul_add, Circle.exp_add, Circle.coe_mul, ← mul_assoc, this]
    show turnedMap φ η y * _ = _
    rw [turnedMap, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
      Circle.coe_one, mul_one]
  have hs := ((ht.add (hasMFDerivAt_const η x)).congr_of_eventuallyEq heq).mfderiv
  refine hI.congr_mfderiv ?_
  rw [hs]
  ext u
  show I u = (2 * π) * ((2 * π)⁻¹ * I u + 0)
  field_simp
  ring

namespace Piece

variable {P : Piece N} [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- A sheet map turned by a small angle is one, with a sheet homeomorphic to the first. -/
theorem IsSheet.exists_turnedMap (hφ : P.IsSheet φ) :
    ∃ η₁ > (0 : ℝ), η₁ ≤ 1 / 4 ∧ ∀ η, |η| < η₁ → P.IsSheet (turnedMap φ η) ∧
      Nonempty (P.sheet φ ≃ₜ P.sheet (turnedMap φ η)) := by
  set G : N → ℝ := fun y => turn (φ y)
  set W : Set N := {y | 0 < (φ y).re}
  have hW : IsOpen W :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  have hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G W := fun y hy =>
    ((contDiffAt_turn (Complex.mem_slitPlane_iff.2 (Or.inl hy))).contMDiffAt.comp y
      (hφ.contMDiff y)).contMDiffWithinAt
  have hGd : ∀ {y}, y ∈ W → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G y := fun hy =>
    (hG.contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp)
  have hh := fun x => (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
  have hσ := fun x => (P.contMDiff_sign x).mdifferentiableAt (n := ∞) (by simp)
  have hzero : ∀ {x}, φ x = 1 → turnedMap φ 0 x = 1 := fun {x} hx => by simp [turnedMap, hx]
  -- the differentials on the sheet
  have hI : ∀ x, φ x = 1 → ∀ u : TangentSpace (𝓡 3) x,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x u) =
        2 * π * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x u) := fun x hx u => by
    rw [show (fun y => (φ y).im) = fun y => (turnedMap φ 0 y).im by simp [turnedMap],
      (hasMFDerivAt_im_turnedMap hφ.contMDiff (by norm_num) (hzero hx)).mfderiv]
    rfl
  have him := fun x => (hφ.contMDiff_im x).mdifferentiableAt (n := ∞) (by simp)
  have hreg : ∀ x ∈ P.sheet φ, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x) := fun x hx p => by
    obtain ⟨u, hu⟩ := surjective_mfderiv_of_ne_zero (hφ.regular x hx.1 hx.2)
      ((2 * π) * (show ℝ from p) : ℝ)
    have h : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x u) = (show ℝ from p) :=
      mul_left_cancel₀ Real.two_pi_pos.ne' ((hI x hx.2 u).symm.trans hu)
    exact ⟨u, h⟩
  have hregh : ∀ x ∈ P.sheet φ, P.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, P.height y)) x) := fun x hx h0 p => by
    obtain ⟨u, hu⟩ := hφ.transverse x h0 hx.2
      (((show ℝ × ℝ from p).2, 2 * π * (show ℝ × ℝ from p).1) : ℝ × ℝ)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply (hh x) (him x) u).symm.trans hu)
    exact ⟨u, (mfderiv_pair_apply (hGd (by simp [W, hx.2])) (hh x) u).trans (Prod.ext
      (mul_left_cancel₀ Real.two_pi_pos.ne' ((hI x hx.2 u).symm.trans h2)) h1)⟩
  have hsheet : P.sheet φ = {x | x ∈ W ∧ 0 ≤ P.height x ∧ G x = 0} := by
    ext x
    exact ⟨fun hx => ⟨by simp [W, hx.2], hx.1, by simp [G, hx.2, turn]⟩,
      fun ⟨_, h, h0⟩ => ⟨h, eq_one_of_turn_eq_zero (hφ.norm_eq_one x h) h0⟩⟩
  obtain ⟨O, hO, hSO, hOW, r, hr, hbox⟩ := exists_productBox hW hG
    P.isCompactSide.contMDiff.contMDiffOn hsheet hφ.isCompact_sheet hreg hregh
  -- where the conditions on a turned sheet hold
  set J : Set N := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x) ∧
    (P.height x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, P.height y)) x)) ∧
    (P.height x = 0 → P.sign x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, G y)) x)) ∧ x ∉ P.filled}
  obtain ⟨O', hO', hSO', -, hsurj⟩ := exists_open_forall_surjective hW hG
    P.isCompactSide.contMDiff.contMDiffOn hφ.isCompact_sheet (fun x hx => (hsheet.le hx).1) hreg
    hregh fun x _ h0 => surjective_mfderiv_of_ne_zero (P.isCompactSide.regular x h0)
  have hJ : ∀ x ∈ P.sheet φ, ∀ᶠ y in 𝓝 x, y ∈ J := fun x hx => by
    have h3 : ∀ᶠ y in 𝓝 x, P.height y = 0 → P.sign y = 0 → Surjective (mfderiv (𝓡 3)
        𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (P.height z, P.sign z, G z)) y) := by
      by_cases h : P.height x = 0 ∧ P.sign x = 0
      · refine (eventually_surjective_mfderiv_of_contMDiffOn hW
          (P.isCompactSide.contMDiff.contMDiffOn.prodMk_space
            (P.contMDiff_sign.contMDiffOn.prodMk_space hG)) (hsheet.le hx).1 fun p => ?_).mono
          fun _ h _ _ => h
        obtain ⟨q₁, q₂, q₃⟩ := (show ℝ × ℝ × ℝ from p)
        obtain ⟨u, hu⟩ := hφ.transverse_sutures x h.1 h.2 hx.2 ((q₁, q₂, 2 * π * q₃) : ℝ × ℝ × ℝ)
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1
          ((mfderiv_pair_apply (hh x) ((hσ x).prodMk_space (him x)) u).symm.trans hu)
        obtain ⟨e3, e4⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply (hσ x) (him x) u).symm.trans e2)
        exact ⟨u, (mfderiv_pair_apply (hh x) ((hσ x).prodMk_space (hGd (hsheet.le hx).1)) u).trans
          (Prod.ext e1 ((mfderiv_pair_apply (hσ x) (hGd (hsheet.le hx).1) u).trans (Prod.ext e3
            (mul_left_cancel₀ Real.two_pi_pos.ne' ((hI x hx.2 u).symm.trans e4)))))⟩
      · filter_upwards [((isClosed_eq P.continuous_height continuous_const).inter
          (isClosed_eq P.continuous_sign continuous_const)).isOpen_compl.mem_nhds h] with y hy h1 h2
        exact absurd ⟨h1, h2⟩ hy
    have h4 : ∀ᶠ y in 𝓝 x, y ∉ P.filled :=
      P.isClosed_filled.isOpen_compl.mem_nhds fun hf => hφ.ne_one_of_filled x hf hx.2
    filter_upwards [hO'.mem_nhds (hSO' hx), h3, h4] with y hy h3 h4
    exact ⟨(hsurj y hy).1, (hsurj y hy).2, h3, h4⟩
  obtain ⟨O₂, hO₂, hSO₂, hO₂J⟩ : ∃ O₂, IsOpen O₂ ∧ P.sheet φ ⊆ O₂ ∧ O₂ ⊆ O ∩ J :=
    ⟨interior (O ∩ J), isOpen_interior, fun x hx => mem_interior_iff_mem_nhds.2
      (inter_mem (hO.mem_nhds (hSO hx)) (hJ x hx)), interior_subset⟩
  obtain ⟨μ, hμ, hμO⟩ : ∃ μ > (0 : ℝ), ∀ x ∈ P.side, ‖φ x - 1‖ < μ → x ∈ O₂ := by
    have hm : Continuous fun x => ‖φ x - 1‖ := (hφ.contMDiff.continuous.sub continuous_const).norm
    rcases (P.side \ O₂).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun h => (he.le ⟨hx, h⟩ :)⟩
    · obtain ⟨z, hz, hmin⟩ := (P.isCompact_side.diff hO₂).exists_isMinOn hne hm.continuousOn
      exact ⟨‖φ z - 1‖, norm_pos_iff.2 fun h => hz.2 (hSO₂ ⟨hz.1, sub_eq_zero.1 h⟩),
        fun x hx h1 => by_contra fun h => (hmin ⟨hx, h⟩ : ‖φ z - 1‖ ≤ ‖φ x - 1‖).not_gt h1⟩
  refine ⟨min (min r (1 / 4)) (μ / (2 * π)), lt_min (lt_min hr (by norm_num))
    (div_pos hμ Real.two_pi_pos), (min_le_left _ _).trans (min_le_right _ _), fun η hη => ?_⟩
  obtain ⟨hηr, hη4⟩ : |η| < r ∧ |η| < 1 / 4 := lt_min_iff.1 (lt_min_iff.1 hη).1
  have hημ : |η| * (2 * π) < μ := (lt_div_iff₀ Real.two_pi_pos).1 (lt_min_iff.1 hη).2
  set ψ := turnedMap φ η
  have hiff : ∀ x ∈ P.side, ψ x = 1 ↔ x ∈ O ∧ G x = η := fun x hx => by
    rw [turnedMap_eq_one_iff]
    refine ⟨fun h => ⟨(hO₂J (hμO x hx ?_)).1,
      (show G x = _ from congrArg turn h).trans (turn_exp (hη4.trans (by norm_num)))⟩,
      fun ⟨_, h⟩ => ?_⟩
    · rw [h]
      refine (norm_sub_one_le_turn (Circle.norm_coe _)).trans_lt ?_
      rw [turn_exp (hη4.trans (by norm_num))]
      linarith
    · rw [← exp_turn (hφ.norm_eq_one x hx), show turn (φ x) = η from h]
  have hin : ∀ x ∈ P.side, ψ x = 1 → x ∈ J ∧ φ x ≠ 0 := fun x hx h => by
    refine ⟨(hO₂J (hμO x hx ?_)).2, fun h0 => by simpa [h0] using hφ.norm_eq_one x hx⟩
    rw [turnedMap_eq_one_iff.1 h]
    refine (norm_sub_one_le_turn (Circle.norm_coe _)).trans_lt ?_
    rw [turn_exp (hη4.trans (by norm_num))]
    linarith
  have hd : ∀ x, ψ x = 1 → ∀ u : TangentSpace (𝓡 3) x,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x u) =
        2 * π * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x u) := fun x hx u => by
    rw [(hasMFDerivAt_im_turnedMap hφ.contMDiff hη4 hx).mfderiv]
    rfl
  have himψ := fun x => ((Complex.imCLM.contDiff.contMDiff.comp
    (contMDiff_turnedMap hφ.contMDiff η)) x).mdifferentiableAt (n := ∞) (by simp)
  have hGW : ∀ x ∈ P.side, ψ x = 1 → x ∈ W := fun x hx h => hOW ((hiff x hx).1 h).1
  refine ⟨⟨contMDiff_turnedMap hφ.contMDiff η, fun x hx => by
    rw [show ψ x = φ x * _ from rfl, norm_mul, Circle.norm_coe, hφ.norm_eq_one x hx, mul_one],
    fun x hx h1 h0 => ?_, fun x h0 h1 p => ?_,
    fun x h0 hs h1 p => ?_, fun x hx h1 => ?_⟩, ?_⟩
  · obtain ⟨u, hu⟩ := (hin x hx h1).1.1 (1 : ℝ)
    have := (hd x h1 u).symm.trans (show _ = (0 : ℝ) from DFunLike.congr_fun h0 u)
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x u) = 1 from hu] at this
    linarith [Real.two_pi_pos]
  · obtain ⟨u, hu⟩ := (hin x h0.ge h1).1.2.1 h0
      (((show ℝ × ℝ from p).2 * (2 * π)⁻¹, (show ℝ × ℝ from p).1) : ℝ × ℝ)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      ((mfderiv_pair_apply (hGd (hGW x h0.ge h1)) (hh x) u).symm.trans hu)
    refine ⟨u, (mfderiv_pair_apply (hh x) (himψ x) u).trans (Prod.ext e2 ((hd x h1 u).trans ?_))⟩
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x u) = _ from e1]
    field_simp
  · obtain ⟨q₁, q₂, q₃⟩ := (show ℝ × ℝ × ℝ from p)
    have hGx := hGd (hGW x h0.ge h1)
    obtain ⟨u, hu⟩ := (hin x h0.ge h1).1.2.2.1 h0 hs ((q₁, q₂, (2 * π)⁻¹ * q₃) : ℝ × ℝ × ℝ)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      ((mfderiv_pair_apply (hh x) ((hσ x).prodMk_space hGx) u).symm.trans hu)
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply (hσ x) hGx u).symm.trans e2)
    refine ⟨u, (mfderiv_pair_apply (hh x) ((hσ x).prodMk_space (himψ x)) u).trans (Prod.ext e1
      ((mfderiv_pair_apply (hσ x) (himψ x) u).trans (Prod.ext e3 ((hd x h1 u).trans ?_))))⟩
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x u) = _ from e4]
    field_simp
  · exact (hin x (edge_subset_side (P.filled_subset hx).1) h1).1.2.2.2 hx
  · obtain ⟨e, he, -⟩ := hbox r ⟨hr, le_rfl⟩
    have hball : η ∈ ball (0 : ℝ) r := mem_ball_zero_iff.2 hηr
    exact ⟨{
      toFun := fun c => ⟨(e.symm (c, ⟨η, hball⟩)).1, (e.symm (c, ⟨η, hball⟩)).2.2.1,
        (hiff _ (e.symm (c, ⟨η, hball⟩)).2.2.1).2 ⟨(e.symm (c, ⟨η, hball⟩)).2.1, by
          rw [← he, e.apply_symm_apply]⟩⟩
      invFun := fun x => (e ⟨x.1, ((hiff _ x.2.1).1 x.2.2).1, x.2.1,
        by rw [((hiff _ x.2.1).1 x.2.2).2]; exact hball⟩).1
      left_inv := fun c => by simp
      right_inv := fun x => by
        have h : G x.1 ∈ ball (0 : ℝ) r := by rw [((hiff _ x.2.1).1 x.2.2).2]; exact hball
        set z := e ⟨x.1, ((hiff _ x.2.1).1 x.2.2).1, x.2.1, h⟩
        refine Subtype.ext ?_
        show (e.symm (z.1, ⟨η, hball⟩)).1 = x.1
        rw [show (z.1, (⟨η, hball⟩ : ball (0 : ℝ) r)) = z from Prod.ext rfl (Subtype.ext
          ((he _).trans ((hiff _ x.2.1).1 x.2.2).2).symm), e.symm_apply_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

end Piece

end Canon.Sutured
