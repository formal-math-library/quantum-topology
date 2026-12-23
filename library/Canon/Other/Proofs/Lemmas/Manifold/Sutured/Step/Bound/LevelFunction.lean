import Canon.Other.Proofs.Lemmas.Analysis.Staircase
import Canon.Other.Proofs.Lemmas.Analysis.Turn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# The level function of two sheets

If two sheet maps differ on the piece by the exponential of a real function, that function extends
smoothly over a neighbourhood of the piece. The level function adds to it the staircase correction
of the first map and subtracts that of the second. It is a whole number plus the difference of
the rises of the two turns, and where it is a whole number and a half either both turns are in the
window, or one map is one and the other is off the window; its differential is read off there.

## Main definitions

* `Canon.Sutured.Piece.IsLiftedPair`
* `Canon.Sutured.levelFun`

## Main results

* `Canon.Sutured.Piece.exists_isLiftedPair`
* `Canon.Sutured.Piece.IsLiftedPair.exists_levelFun_eq`
* `Canon.Sutured.Piece.IsLiftedPair.mfderiv_levelFun_cases`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The staircase less its argument, of period one. -/
def stairOff (w t : ℝ) : ℝ := stair w t - t

/-- The lift plus the staircase correction of the first map less that of the second. -/
def levelFun (w : ℝ) (v : N → ℝ) (φ ψ : N → ℂ) (x : N) : ℝ :=
  v x + periodicTurn (stairOff w) (φ x) - periodicTurn (stairOff w) (ψ x)

theorem periodic_stairOff (w : ℝ) : (stairOff w).Periodic 1 := fun t => by
  have h := stair_add_intCast (w := w) t 1
  rw [Int.cast_one] at h
  rw [stairOff, stairOff, h]; ring

/-- Two maps to the plane and a smooth lift of the quotient of their directions near the piece. -/
structure Piece.IsLiftedPair (P : Piece N) (φ ψ : N → ℂ) (v : N → ℝ) (V : Set N) : Prop where
  isSheet_left : P.IsSheet φ
  isSheet_right : P.IsSheet ψ
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v
  isOpen : IsOpen V
  side_subset : P.side ⊆ V
  normSq_left : ∀ x ∈ V, 1 / 2 < Complex.normSq (φ x)
  normSq_right : ∀ x ∈ V, 1 / 2 < Complex.normSq (ψ x)
  eq : ∀ x ∈ V, φ x * ‖ψ x‖ = ψ x * ‖φ x‖ * (Circle.exp (2 * π * v x) : ℂ)

namespace Piece

variable {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N} {w : ℝ}

/-- Two continuous angles of one map that agree at a point agree near it. -/
theorem eventuallyEq_of_exp_eq {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {x : X}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hab : a x = b x)
    (h : ∀ᶠ y in 𝓝 x, Circle.exp (2 * π * a y) = Circle.exp (2 * π * b y)) : a =ᶠ[𝓝 x] b := by
  have hlt : ∀ᶠ y in 𝓝 x, |a y - b y| < 1 :=
    (ha.sub hb).abs.eventually_lt continuousAt_const (by simp [hab])
  filter_upwards [hlt, h] with y hy hy'
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq hy'
  rw [hn, add_sub_cancel_left] at hy
  have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hy)
  simpa [hn0] using hn

/-- On the piece two sheet maps differing by the exponential of a continuous function have a
smooth lift near it. -/
theorem exists_isLiftedPair [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ) {u : N → ℝ} (hu : ContinuousOn u P.side)
    (heq : ∀ x ∈ P.side, φ x = ψ x * (Circle.exp (2 * π * u x) : ℂ)) :
    ∃ v V, P.IsLiftedPair φ ψ v V ∧ EqOn v u P.side := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hside : IsClosed P.side := P.isCompact_side.isClosed
  obtain ⟨u₀, hu₀⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) hside
    ⟨P.side.domRestrict u, hu.domRestrict⟩
  replace hu₀ : ∀ x ∈ P.side, u₀ x = u x := fun x hx =>
    DFunLike.congr_fun hu₀ (⟨x, hx⟩ : P.side)
  set R : N → ℂ := fun y => φ y * starRingEnd ℂ (ψ y) / (‖φ y‖ * ‖ψ y‖ : ℝ)
  set T : N → ℂ := fun y => R y * starRingEnd ℂ (Circle.exp (2 * π * u₀ y) : ℂ)
  set V₁ : Set N := {y | 1 / 2 < Complex.normSq (φ y)} ∩ {y | 1 / 2 < Complex.normSq (ψ y)}
  have hV₁ : IsOpen V₁ :=
    (isOpen_lt continuous_const (Complex.continuous_normSq.comp hφ.contMDiff.continuous)).inter
      (isOpen_lt continuous_const (Complex.continuous_normSq.comp hψ.contMDiff.continuous))
  have hne : ∀ y ∈ V₁, φ y ≠ 0 ∧ ψ y ≠ 0 := fun y hy => by
    obtain ⟨h1, h2⟩ := hy
    constructor <;> intro h0
    · simp [h0] at h1; linarith
    · simp [h0] at h2; linarith
  have hRs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ R V₁ := fun y hy => by
    obtain ⟨h1, h2⟩ := hne y hy
    have hK : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1 * starRingEnd ℂ p.2 / (‖p.1‖ * ‖p.2‖ : ℝ))
        (φ y, ψ y) := by
      simp only [div_eq_mul_inv]
      refine (contDiffAt_fst.mul (Complex.conjCLE.contDiff.contDiffAt.comp _ contDiffAt_snd)).mul ?_
      refine ContDiffAt.inv (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiffAt_fst.norm ℝ h1).mul (contDiffAt_snd.norm ℝ h2))) ?_
      simp [h1, h2]
    exact (hK.contMDiffAt.comp y
      ((hφ.contMDiff.prodMk_space hψ.contMDiff) y)).contMDiffWithinAt
  have hRn : ∀ y ∈ V₁, ‖R y‖ = 1 := fun y hy => by
    obtain ⟨h1, h2⟩ := hne y hy
    simp [R, h1, h2]
  have hTc : ContinuousOn T V₁ := hRs.continuousOn.mul
    (Complex.continuous_conj.comp (continuous_subtype_val.comp (Circle.exp.continuous.comp
      (continuous_const.mul u₀.continuous)))).continuousOn
  set V₀ := V₁ ∩ T ⁻¹' Complex.slitPlane
  have hV₀ : IsOpen V₀ := hTc.isOpen_inter_preimage hV₁ Complex.isOpen_slitPlane
  have hone : ∀ x ∈ P.side, x ∈ V₁ ∧ T x = 1 := fun x hx => by
    have h1 := hφ.norm_eq_one x hx
    have h2 := hψ.norm_eq_one x hx
    refine ⟨⟨by simp [Complex.normSq_eq_norm_sq, h1]; norm_num,
      by simp [Complex.normSq_eq_norm_sq, h2]; norm_num⟩, ?_⟩
    simp only [T, R, h1, h2, one_mul, Complex.ofReal_one, div_one, hu₀ x hx]
    rw [mul_assoc, ← map_mul, ← heq x hx, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    norm_num
  set v₀ : N → ℝ := fun y => u₀ y + turn (T y)
  have hexp : ∀ y ∈ V₀, (Circle.exp (2 * π * v₀ y) : ℂ) = R y := fun y hy => by
    have hT : ‖T y‖ = 1 := by
      simp only [T, norm_mul, Complex.norm_conj, Circle.norm_coe, hRn y hy.1, mul_one]
    rw [mul_add, Circle.exp_add, Circle.coe_mul, exp_turn hT]
    show _ * (R y * starRingEnd ℂ _) = R y
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  have hvc : ContinuousOn v₀ V₀ := u₀.continuous.continuousOn.add fun y hy =>
    ((contDiffAt_turn hy.2).continuousAt.comp_continuousWithinAt
      ((hTc y hy.1).mono inter_subset_left))
  have hvs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ v₀ V₀ := fun y hy => by
    set q : ℂ := (Circle.exp (2 * π * v₀ y) : ℂ)
    have hq : R y * starRingEnd ℂ q = 1 := by
      rw [← hexp y hy, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      simp
    have hnear : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => v₀ y + turn (R z * starRingEnd ℂ q)) y :=
      contMDiffAt_const.add (ContDiffAt.contMDiffAt (contDiffAt_turn (by
        rw [hq]; exact Complex.one_mem_slitPlane)) |>.comp y
          (((contDiff_id.mul contDiff_const).contMDiff).contMDiffAt.comp y
            (hRs.contMDiffAt (hV₁.mem_nhds hy.1))))
    refine (hnear.congr_of_eventuallyEq (eventuallyEq_of_exp_eq
      (hvc.continuousAt (hV₀.mem_nhds hy)) hnear.continuousAt ?_ ?_)).contMDiffWithinAt
    · simp [hq, turn]
    · filter_upwards [hV₀.mem_nhds hy] with z hz
      refine Circle.coe_injective ?_
      rw [hexp z hz, mul_add, Circle.exp_add, Circle.coe_mul, exp_turn (by
        simp only [q, norm_mul, Complex.norm_conj, Circle.norm_coe, hRn z hz.1, mul_one])]
      show R z = q * (R z * starRingEnd ℂ q)
      rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      simp
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hV₀.isClosed_compl hside (disjoint_compl_left_iff_subset.2 fun x hx =>
      (⟨(hone x hx).1, by rw [mem_preimage, (hone x hx).2]; exact Complex.one_mem_slitPlane⟩ :
        x ∈ V₀))
  obtain ⟨Z, hZo, hV₀Z, hZ0⟩ := mem_nhdsSet_iff_exists.1 hχ0
  obtain ⟨O, hOo, hsO, hO1⟩ := mem_nhdsSet_iff_exists.1 hχ1
  have hvv : ∀ x ∈ V₀ ∩ O, χ x * v₀ x = v₀ x := fun x hx => by
    rw [show χ x = 1 from hO1 hx.2, one_mul]
  have hmem : ∀ x ∈ P.side, x ∈ V₀ ∩ O := fun x hx =>
    ⟨⟨(hone x hx).1, by rw [mem_preimage, (hone x hx).2]; exact Complex.one_mem_slitPlane⟩, hsO hx⟩
  refine ⟨fun x => χ x * v₀ x, V₀ ∩ O, ⟨hφ, hψ, ?_, hV₀.inter hOo, hmem, fun x hx => hx.1.1.1,
    fun x hx => hx.1.1.2, fun x hx => ?_⟩, fun x hx => ?_⟩
  · refine contMDiff_of_contMDiffOn_union_of_isOpen
      (χ.contMDiff.contMDiffOn.mul hvs) ((contMDiffOn_const (c := (0 : ℝ))).congr fun x hx => ?_)
      (eq_univ_of_forall fun x => (em (x ∈ V₀)).imp id fun h => hV₀Z h) hV₀ hZo
    simp [show χ x = 0 from hZ0 hx]
  · obtain ⟨h1, h2⟩ := hne x hx.1.1
    show _ = _ * (Circle.exp (2 * π * (χ x * v₀ x)) : ℂ)
    rw [hvv x hx, hexp x hx.1]
    have e1 : (‖φ x‖ : ℂ) ≠ 0 := by simpa using h1
    have e2 : (‖ψ x‖ : ℂ) ≠ 0 := by simpa using h2
    simp only [R, Complex.ofReal_mul]
    field_simp
    linear_combination (-1 : ℂ) * Complex.mul_conj' (ψ x)
  · show χ x * v₀ x = u x
    rw [hvv x (hmem x hx)]
    simp only [v₀, (hone x hx).2, hu₀ x hx, turn, Complex.arg_one, zero_div, add_zero]

namespace IsLiftedPair

/-- The directions of the two maps at an angle of the second. -/
theorem exp_add_eq (hd : P.IsLiftedPair φ ψ v V) {x : N} (hx : x ∈ V) {b : ℝ}
    (hb : (‖ψ x‖ : ℂ) * (Circle.exp (2 * π * b) : ℂ) = ψ x) :
    (‖φ x‖ : ℂ) * (Circle.exp (2 * π * (b + v x)) : ℂ) = φ x := by
  have hne : ψ x ≠ 0 := fun h => by
    have := hd.normSq_right x hx
    simp [h] at this; linarith
  have e2 : (‖ψ x‖ : ℂ) ≠ 0 := by simpa using hne
  refine mul_right_cancel₀ e2 ?_
  rw [hd.eq x hx, mul_add, Circle.exp_add, Circle.coe_mul]
  linear_combination ((‖φ x‖ : ℂ) * (Circle.exp (2 * π * v x) : ℂ)) * hb

/-- The level function as a difference of staircases at angles of the two maps. -/
theorem levelFun_eq (hd : P.IsLiftedPair φ ψ v V) {x : N} (hx : x ∈ V) {b : ℝ}
    (hb : (‖ψ x‖ : ℂ) * (Circle.exp (2 * π * b) : ℂ) = ψ x) :
    levelFun w v φ ψ x = stair w (b + v x) - stair w b := by
  rw [levelFun, periodicTurn_eq (periodic_stairOff w) (hd.normSq_left x hx).le
    (hd.exp_add_eq hx hb), periodicTurn_eq (periodic_stairOff w) (hd.normSq_right x hx).le hb,
    stairOff, stairOff]
  ring

theorem contMDiff_levelFun (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hw4 : w ≤ 1 / 4) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (levelFun w v φ ψ) := by
  have hE := contDiff_periodicTurn (periodic_stairOff w) ((contDiff_stair hw hw4).sub contDiff_id)
  exact (hd.contMDiff.add (hE.contMDiff.comp hd.isSheet_left.contMDiff)).sub
    (hE.contMDiff.comp hd.isSheet_right.contMDiff)

/-- The level function is a whole number plus the difference of the rises of the two turns. -/
theorem exists_levelFun_eq (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hw4 : w ≤ 1 / 4) {x : N}
    (hx : x ∈ V) :
    ∃ k : ℤ, levelFun w v φ ψ x =
      k + (riseWindow w (turn (φ x)) - riseWindow w (turn (ψ x))) := by
  have hb := norm_mul_exp_turn (ψ x)
  have hne : φ x ≠ 0 := fun h => by
    have := hd.normSq_left x hx
    simp [h] at this; linarith
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq (Circle.coe_injective (mul_left_cancel₀
    (show (‖φ x‖ : ℂ) ≠ 0 by simpa using hne)
      ((hd.exp_add_eq hx hb).trans (norm_mul_exp_turn (φ x)).symm)))
  have habs : ∀ z, |turn z - ((0 : ℤ) : ℝ)| ≤ 1 - w := fun z => by
    obtain ⟨h1, h2⟩ := turn_mem_Ioc z
    rw [Int.cast_zero, sub_zero, abs_le]
    constructor <;> linarith
  have h0 : ∀ z, stair w (turn z) = riseWindow w (turn z) := fun z => by
    simpa using stair_eq hw hw4 0 (habs z)
  exact ⟨n, by rw [hd.levelFun_eq hx hb, hn, stair_add_intCast, h0, h0]; ring⟩

/-- A smooth angle of the second map near a point. -/
private theorem exists_angle (hd : P.IsLiftedPair φ ψ v V) {x : N} (hx : x ∈ V) :
    ∃ b : N → ℝ, b x = turn (ψ x) ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ b x ∧
      ∀ᶠ y in 𝓝 x, (‖ψ y‖ : ℂ) * (Circle.exp (2 * π * b y) : ℂ) = ψ y := by
  set q : ℂ := (Circle.exp (2 * π * turn (ψ x)) : ℂ)
  have hq : ψ x * starRingEnd ℂ q = (‖ψ x‖ : ℂ) := by
    conv_lhs => rw [← norm_mul_exp_turn (ψ x), mul_assoc]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  have hne : ψ x ≠ 0 := fun h => by
    have := hd.normSq_right x hx
    simp [h] at this; linarith
  refine ⟨fun y => turn (ψ x) + turn (ψ y * starRingEnd ℂ q), ?_, ?_, Eventually.of_forall
    fun y => ?_⟩
  · simp only [hq, add_eq_left, turn, Complex.arg_ofReal_of_nonneg (norm_nonneg _), zero_div]
  · refine contMDiffAt_const.add (ContDiffAt.contMDiffAt (contDiffAt_turn ?_) |>.comp x
      ((contDiff_id.mul contDiff_const).contMDiff.contMDiffAt.comp
        x (hd.isSheet_right.contMDiff x)))
    simp only [hq]
    exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hne)
  · have h := norm_mul_exp_turn (ψ y * starRingEnd ℂ q)
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one] at h
    rw [mul_add, Circle.exp_add, Circle.coe_mul]
    linear_combination q * h + ψ y * (Complex.mul_conj q).trans
      (show ((Complex.normSq q : ℝ) : ℂ) = 1 by
        rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp)

/-- The differentials where the level function is a whole number and a half. -/
theorem mfderiv_levelFun_cases (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hw4 : w ≤ 1 / 4)
    {x : N} (hx : x ∈ P.side) {i : ℤ} (hU : levelFun w v φ ψ x = i + 1 / 2) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ u : TangentSpace (𝓡 3) x,
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFun w v φ ψ) x u) =
          A * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x u) -
            B * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x u)) ∧
      ((|turn (φ x)| < w ∧ |turn (ψ x)| < w ∧ 0 < A ∧ 0 < B) ∨
        (φ x = 1 ∧ w ≤ |turn (ψ x)| ∧ 0 < A ∧ B = 0) ∨
          (ψ x = 1 ∧ w ≤ |turn (φ x)| ∧ A = 0 ∧ 0 < B)) := by
  have hxV := hd.side_subset hx
  obtain ⟨b, hbx, hb, hbe⟩ := hd.exists_angle hxV
  set a : N → ℝ := fun y => b y + v y
  have ha : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ a x := hb.add (hd.contMDiff x)
  have hUeq : levelFun w v φ ψ =ᶠ[𝓝 x] fun y => stair w (a y) - stair w (b y) := by
    filter_upwards [hbe, hd.isOpen.mem_nhds hxV] with y hy hyV using hd.levelFun_eq hyV hy
  have hst : ∀ {c : N → ℝ}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ c x →
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => stair w (c y)) x
        (deriv (stair w) (c x) • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) c x) := fun {c} hc => by
    have h1 := (((contDiff_stair hw hw4).differentiable (by simp) (c x)).hasDerivAt).hasFDerivAt
    refine (h1.hasMFDerivAt.comp x (hc.mdifferentiableAt (by simp)).hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext fun u => ?_)
    exact mul_comm (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) c x u) _
  have hdU : ∀ u : TangentSpace (𝓡 3) x,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFun w v φ ψ) x u) =
        deriv (stair w) (a x) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a x u) -
          deriv (stair w) (b x) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x u) := fun u => by
    rw [(((hst ha).sub (hst hb)).congr_of_eventuallyEq hUeq).mfderiv]
    rfl
  have hexpA : ∀ᶠ y in 𝓝 x, (‖φ y‖ : ℂ) * (Circle.exp (2 * π * a y) : ℂ) = φ y := by
    filter_upwards [hbe, hd.isOpen.mem_nhds hxV] with y hy hyV using hd.exp_add_eq hyV hy
  -- near a whole number an angle is the turn moved by it
  have hnear : ∀ {c : N → ℝ} {χ : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ c x → χ x ≠ 0 →
      (∀ᶠ y in 𝓝 x, (‖χ y‖ : ℂ) * (Circle.exp (2 * π * c y) : ℂ) = χ y) →
      ∀ n : ℤ, |c x - n| < 1 / 2 → turn (χ x) = c x - n ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) c x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (χ y)) x := by
    intro c χ hχ hc hne hce n hn
    have hshift : ∀ t : ℝ, Circle.exp (2 * π * (t - n)) = Circle.exp (2 * π * t) := fun t => by
      rw [Circle.exp_eq_exp]; exact ⟨-n, by push_cast; ring⟩
    have ht : turn (χ x) = c x - n :=
      turn_eq_of_abs_lt hne hn (by rw [hshift]; exact hce.self_of_nhds)
    have hslit : χ x ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun harg => ?_, hne⟩
      rw [← ht, turn, harg, abs_lt] at hn
      have : π / (2 * π) = 1 / 2 := by field_simp
      linarith
    have htc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => turn (χ y)) x :=
      (contDiffAt_turn hslit).contMDiffAt.comp x (hχ x)
    have heq : c =ᶠ[𝓝 x] fun y => (n : ℝ) + turn (χ y) := by
      refine eventuallyEq_of_exp_eq hc.continuousAt
        (continuousAt_const.add htc.continuousAt) (by linarith [ht]) ?_
      filter_upwards [hce, hχ.continuous.continuousAt.eventually_ne hne] with y hy hy0
      refine Circle.coe_injective (mul_left_cancel₀ (show (‖χ y‖ : ℂ) ≠ 0 by simpa using hy0) ?_)
      rw [hy, show Circle.exp (2 * π * ((n : ℝ) + turn (χ y))) =
        Circle.exp (2 * π * turn (χ y)) from by
          rw [Circle.exp_eq_exp]; exact ⟨n, by ring⟩, norm_mul_exp_turn]
    refine ⟨ht, ?_⟩
    rw [heq.mfderiv_eq]
    exact ((hasMFDerivAt_const (n : ℝ) x).add
      (htc.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv.trans (zero_add _)
  have hn1 := hd.isSheet_left.norm_eq_one x hx
  have hn2 := hd.isSheet_right.norm_eq_one x hx
  have hφ0 : φ x ≠ 0 := fun h => by simp [h] at hn1
  have hψ0 : ψ x ≠ 0 := fun h => by simp [h] at hn2
  have hA := hnear hd.isSheet_left.contMDiff ha hφ0 hexpA
  have hB := hnear hd.isSheet_right.contMDiff hb hψ0 hbe
  have hnot : ∀ {c : ℝ} {z : ℂ}, ‖z‖ = 1 → (Circle.exp (2 * π * c) : ℂ) = z →
      (∀ n : ℤ, w ≤ |c - n|) → w ≤ |turn z| := fun {c z} hz hc h => by
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq (s := c) (t := turn z)
      (Circle.coe_injective (hc.trans (exp_turn hz).symm))
    simpa [hn] using h n
  have hea : (Circle.exp (2 * π * a x) : ℂ) = φ x := by simpa [hn1] using hexpA.self_of_nhds
  have heb : (Circle.exp (2 * π * b x) : ℂ) = ψ x := by simpa [hn2] using hbe.self_of_nhds
  have hint : ∀ {c : ℝ} {z : ℂ} (n : ℤ), c = n → (Circle.exp (2 * π * c) : ℂ) = z → z = 1 :=
    fun n hc hz => by
      rw [← hz, hc, show Circle.exp (2 * π * (n : ℝ)) = 1 from
        Circle.exp_eq_one.2 ⟨n, by ring⟩, Circle.coe_one]
  have hcase := stair_sub_stair_cases hw hw4 (p := a x) (q := b x) (i := i)
    (by rw [← hUeq.eq_of_nhds]; exact hU)
  refine ⟨deriv (stair w) (a x), deriv (stair w) (b x), (monotone_stair hw hw4).deriv_nonneg,
    (monotone_stair hw hw4).deriv_nonneg, fun u => ?_, ?_⟩
  · refine (hdU u).trans ?_
    rcases hcase with ⟨⟨n, hn⟩, m, hm⟩ | ⟨hq, n, hn⟩ | ⟨hp, m, hm⟩
    · rw [(hA n (hn.trans_le (by linarith))).2, (hB m (hm.trans_le (by linarith))).2]
      rfl
    · obtain ⟨-, -, h0⟩ := exists_stair_eq_intCast hw hw4 hq
      rw [(hA n (by simp [hn])).2, h0, zero_mul, zero_mul]
      rfl
    · obtain ⟨-, -, h0⟩ := exists_stair_eq_intCast hw hw4 hp
      rw [(hB m (by simp [hm])).2, h0, zero_mul, zero_mul]
      rfl
  rcases hcase with ⟨⟨n, hn⟩, m, hm⟩ | ⟨hq, n, hn⟩ | ⟨hp, m, hm⟩
  · exact .inl ⟨by rw [(hA n (hn.trans_le (by linarith))).1]; exact hn,
      by rw [(hB m (hm.trans_le (by linarith))).1]; exact hm,
      deriv_stair_pos hw hw4 n hn, deriv_stair_pos hw hw4 m hm⟩
  · obtain ⟨-, -, h0⟩ := exists_stair_eq_intCast hw hw4 hq
    exact .inr (.inl ⟨hint n hn hea, hnot hn2 heb hq,
      deriv_stair_pos hw hw4 n (by simp [hn, hw]), h0⟩)
  · obtain ⟨-, -, h0⟩ := exists_stair_eq_intCast hw hw4 hp
    exact .inr (.inr ⟨hint m hm heb, hnot hn1 hea hp, h0,
      deriv_stair_pos hw hw4 m (by simp [hm, hw])⟩)

end IsLiftedPair

end Piece

end Canon.Sutured

end
