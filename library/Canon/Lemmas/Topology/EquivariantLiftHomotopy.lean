/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Homotopy.Contractible

/-!
# Closed curves with equal translations of their lifts

Let a group act on a simply connected space over a map to `X`. If lifts of two closed curves of
`X` are both moved over one turn by the same group element, the curves are freely homotopic.

## Main results

* `Circle.homotopic_of_square`: a square with equal sides gives a homotopy of maps of the circle.
* `Circle.homotopic_of_lifts`: the criterion.
-/

open Set Real
open scoped unitInterval

namespace Circle

variable {X : Type*} [TopologicalSpace X]

/-- A square whose two sides in the second coordinate agree gives a free homotopy between the
closed curves on its other two sides. -/
theorem homotopic_of_square (F : ℝ × ℝ → X) (hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 0) = F (s, 1)) (ζ η : C(Circle, X))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, F (0, t) = ζ (exp (2 * π * t)))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, F (1, t) = η (exp (2 * π * t))) : ζ.Homotopic η := by
  let f : I → ℝ → X := fun s t => F ((s : ℝ), t)
  have hf : Continuous fun q : I × ℝ => f q.1 (Int.fract q.2) :=
    ContinuousOn.comp_fract' (f := f)
      (hF.comp (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).continuousOn
        fun q hq => ⟨q.1.2, hq.2⟩) fun s => h s s.2
  let G : I × Circle → X := fun q => f q.1 (Int.fract (Complex.arg (q.2 : ℂ) / (2 * π)))
  have hG : ∀ (s : I) (t : ℝ), G (s, exp (2 * π * t)) = f s (Int.fract t) := fun s t => by
    obtain ⟨k, hk⟩ := exp_eq_exp.1 (exp_arg (exp (2 * π * t)))
    have e : Complex.arg ((exp (2 * π * t) : Circle) : ℂ) / (2 * π) = t + k := by
      rw [hk]; field_simp
    simp only [G, e, Int.fract_add_intCast]
  have hsurj : Function.Surjective fun t : ℝ => exp (2 * π * t) := fun z =>
    ⟨Complex.arg (z : ℂ) / (2 * π), by simp [mul_div_cancel₀, pi_ne_zero, exp_arg]⟩
  have hq : IsOpenQuotientMap fun t : ℝ => exp (2 * π * t) :=
    ⟨hsurj, exp.continuous.comp (continuous_const.mul continuous_id),
      isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
        (Homeomorph.mulLeft₀ _ two_pi_pos.ne').isOpenMap⟩
  have hGc : Continuous G := by
    rw [← (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff]
    exact hf.congr fun q => (hG q.1 q.2).symm
  refine ⟨⟨⟨G, hGc⟩, fun z => ?_, fun z => ?_⟩⟩
  · obtain ⟨t, rfl⟩ := hsurj z
    show G (0, exp (2 * π * t)) = ζ (exp (2 * π * t))
    rw [hG]
    refine (h0 _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans ?_
    congr 1
    exact exp_eq_exp.2 ⟨-⌊t⌋, by rw [Int.fract]; push_cast; ring⟩
  · obtain ⟨t, rfl⟩ := hsurj z
    show G (1, exp (2 * π * t)) = η (exp (2 * π * t))
    rw [hG]
    refine (h1 _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans ?_
    congr 1
    exact exp_eq_exp.2 ⟨-⌊t⌋, by rw [Int.fract]; push_cast; ring⟩

variable {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {G : Type*}
  [SMul G E] [ContinuousConstSMul G E]

/-- **Closed curves whose lifts are moved by one element are freely homotopic.** -/
theorem homotopic_of_lifts {p : E → X} (hp : Continuous p) (hsmul : ∀ (g : G) e, p (g • e) = p e)
    {g : G} {K K' : ℝ → E} (hK : Continuous K) (hK' : Continuous K') (hg : K 1 = g • K 0)
    (hg' : K' 1 = g • K' 0) (ζ η : C(Circle, X))
    (hζ : ∀ t ∈ Icc (0 : ℝ) 1, p (K t) = ζ (exp (2 * π * t)))
    (hη : ∀ t ∈ Icc (0 : ℝ) 1, p (K' t) = η (exp (2 * π * t))) : ζ.Homotopic η := by
  let P : Path (K 0) (K' 0) := PathConnectedSpace.somePath _ _
  -- from the start of the first lift to that of the second, along it, and back
  let W : ℝ → E := fun t => if t ≤ 1 / 3 then P.extend (3 * t)
    else if t ≤ 2 / 3 then K' (3 * t - 1) else g • P.extend (3 - 3 * t)
  have hW : Continuous W := by
    refine Continuous.if_le (P.continuous_extend.comp (by fun_prop)) (Continuous.if_le
      (hK'.comp (by fun_prop)) ((P.continuous_extend.comp (by fun_prop)).const_smul g)
      continuous_id continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
    · rw [show (3 : ℝ) * t - 1 = 1 by rw [show t = 2 / 3 from ht]; norm_num,
        show (3 : ℝ) - 3 * t = 1 by rw [show t = 2 / 3 from ht]; norm_num, hg', Path.extend_one]
    · obtain rfl : t = 1 / 3 := ht
      norm_num
  have hW0 : W 0 = K 0 := by norm_num [W]
  have hW1 : W 1 = K 1 := by norm_num [W, hg]
  obtain ⟨Φ⟩ := SimplyConnectedSpace.paths_homotopic
    (⟨⟨fun t : I => K t, hK.comp continuous_subtype_val⟩, rfl, rfl⟩ : Path (K 0) (K 1))
    ⟨⟨fun t : I => W t, hW.comp continuous_subtype_val⟩, hW0, hW1⟩
  let φ : ℝ × ℝ → E := fun q => Φ (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2)
  have hφc : Continuous φ := Φ.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  let r : ℝ × ℝ → ℝ := fun q => (2 * q.1 - 1) / 3 + q.2 * (1 - 2 * ((2 * q.1 - 1) / 3))
  let F : ℝ × ℝ → E := fun q => if q.1 ≤ 1 / 2 then φ (2 * q.1, q.2) else W (r q)
  have hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1) := by
    refine ContinuousOn.if (fun q hq => ?_) (hφc.comp (by fun_prop)).continuousOn
      (hW.comp (by fun_prop)).continuousOn
    have e : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq.2
    have h01 : (projIcc (0 : ℝ) 1 zero_le_one q.2 : ℝ) = q.2 := by
      rw [projIcc_of_mem zero_le_one hq.1.2]
    show Φ (projIcc 0 1 zero_le_one (2 * q.1), projIcc 0 1 zero_le_one q.2) = W (r q)
    rw [e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right, show (⟨1, by simp⟩ : I) = 1 from
      rfl, Φ.apply_one]
    show W _ = W _
    rw [h01]
    congr 1
    simp only [r, e]
    ring
  have hends : ∀ s ∈ Icc (0 : ℝ) 1, p (F (s, 0)) = p (F (s, 1)) := by
    intro s hs
    by_cases h : s ≤ 1 / 2
    · simp only [F, φ, if_pos h, projIcc_left, projIcc_right]
      rw [show (⟨0, by simp⟩ : I) = 0 from rfl, show (⟨1, by simp⟩ : I) = 1 from rfl,
        Φ.source, Φ.target, hg, hsmul]
    · simp only [F, if_neg h, r, zero_mul, add_zero, one_mul]
      have ha : (2 * s - 1) / 3 ≤ 1 / 3 := by linarith [hs.2]
      rw [show W ((2 * s - 1) / 3) = P.extend (2 * s - 1) by
        simp only [W, if_pos ha]; congr 1; ring]
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · norm_num [W, hg', hsmul]
      · have h2 : ¬ (2 * s - 1) / 3 + (1 - 2 * ((2 * s - 1) / 3)) ≤ 2 / 3 := by linarith
        have h3 : ¬ (2 * s - 1) / 3 + (1 - 2 * ((2 * s - 1) / 3)) ≤ 1 / 3 := by linarith
        simp only [W, if_neg h2, if_neg h3, hsmul]
        congr 2
        ring
  refine homotopic_of_square (fun q => p (F q)) (hp.comp_continuousOn hF) hends ζ η
    (fun t ht => ?_) fun t ht => ?_
  · simp only [F, φ, show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true, mul_zero, projIcc_left,
      projIcc_of_mem zero_le_one ht]
    rw [show (⟨0, by simp⟩ : I) = 0 from rfl, Φ.apply_zero, ← hζ t ht]
    rfl
  · rw [← hη t ht]
    simp only [F, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false, r]
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · norm_num [W]
    · have h2 : (2 * (1 : ℝ) - 1) / 3 + t * (1 - 2 * ((2 * 1 - 1) / 3)) ≤ 2 / 3 := by
        linarith [ht.2]
      have h3 : ¬ (2 * (1 : ℝ) - 1) / 3 + t * (1 - 2 * ((2 * 1 - 1) / 3)) ≤ 1 / 3 := by linarith
      simp only [W, if_pos h2, if_neg h3]
      congr 2
      ring

/-- A closed curve with a closed lift to a simply connected space contracts. -/
theorem nullhomotopic_of_lift {p : E → X} (hp : Continuous p)
    (hsmul : ∀ (g : G) e, p (g • e) = p e) {g : G} (hg : ∀ e : E, g • e = e) {K : ℝ → E}
    (hK : Continuous K) (hK1 : K 1 = K 0) (ζ : C(Circle, X))
    (hζ : ∀ t ∈ Icc (0 : ℝ) 1, p (K t) = ζ (exp (2 * π * t))) : ζ.Nullhomotopic :=
  ⟨p (K 0), homotopic_of_lifts hp hsmul hK continuous_const (hK1.trans (hg _).symm)
    (hg _).symm ζ (ContinuousMap.const _ (p (K 0))) hζ fun _ _ => rfl⟩

end Circle
