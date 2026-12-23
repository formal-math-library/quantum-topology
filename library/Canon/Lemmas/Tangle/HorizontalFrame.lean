/-
Horizontal framings of the arcs of a Morse tangle: every framing has a horizontal one with the same
framing numbers.
-/
import Canon.Lemmas.Tangle.FramedTurn
import Canon.Lemmas.Tangle.Morse
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# Horizontal framings

A horizontal vector is tangent to an arc only where the height has a critical point. On a Morse
tangle there are finitely many such points, so a horizontal unit field with suitable angles at these
points is a framing. Turning it where the height has no critical point gives every framing number.

## Main results

* `FramedTangleB.exists_horizontal`: a Morse tangle with a framing has a framing that is horizontal
  along the arcs and has the same framing numbers.
-/

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ} {F : FramedTangleB a c}

/-- The horizontal unit field with the angle `θ` from the vector `(0, -1, 0)`. -/
noncomputable def horizontalField (θ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (-Real.sin (θ t), -Real.cos (θ t), 0)

/-- Along an arc of a Morse tangle with a framing there is a horizontal framing. -/
theorem exists_horizontalField (F : FramedTangleB a c) (hM : F.toTangleB.IsMorse) (i : Fin a) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ θ 0 = 0 ∧ θ 1 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, horizontalField θ t ≠ r • deriv (F.arc i) t := by
  classical
  set C := insert 0 (insert 1 (hM.finite_critical_arc i).toFinset) with hC
  set φ : ℝ → ℝ := fun t => if t = 0 ∨ t = 1 then 0 else
    -Complex.arg ⟨(deriv (F.arc i) t).1, (deriv (F.arc i) t).2.1⟩ with hφ
  set P := Lagrange.interpolate C id φ with hP
  have hval : ∀ t ∈ C, P.eval t = φ t := fun t ht =>
    Lagrange.eval_interpolate_at_node φ (injOn_id _) ht
  have h0 : P.eval 0 = 0 := by rw [hval 0 (by simp [hC])]; simp [hφ]
  have h1 : P.eval 1 = 0 := by rw [hval 1 (by simp [hC])]; simp [hφ]
  refine ⟨fun t => P.eval t, P.contDiff_aeval _, h0, h1, fun t ht r hr => ?_⟩
  have e1 : -Real.sin (P.eval t) = r * (deriv (F.arc i) t).1 := congrArg Prod.fst hr
  have e2 : -Real.cos (P.eval t) = r * (deriv (F.arc i) t).2.1 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hr
  have e3 : 0 = r * (deriv (F.arc i) t).2.2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hr
  have hunit := Real.sin_sq_add_cos_sq (P.eval t)
  have hr0 : r ≠ 0 := fun h => by
    rw [h, zero_mul, neg_eq_zero] at e1 e2
    rw [e1, e2] at hunit
    norm_num at hunit
  have hd : deriv (F.arcHeight i) t = (deriv (F.arc i) t).2.2 :=
    (GaussLinking.hasDerivAt_c3
      ((F.arc_contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  have htC : t ∈ C := by
    rw [hC, Finset.mem_insert, Finset.mem_insert, Finite.mem_toFinset]
    refine Or.inr (Or.inr ⟨ht, ?_⟩)
    rw [hd]
    exact (mul_eq_zero.1 e3.symm).resolve_left hr0
  have hv := hval t htC
  by_cases hend : t = 0 ∨ t = 1
  · refine F.arcFrame_not_tangent i t ht r ?_
    rw [← hr]
    rcases hend with rfl | rfl
    · simp [horizontalField, h0, F.arcFrame_zero]
    · simp [horizontalField, h1, F.arcFrame_one]
  · set z : ℂ := ⟨(deriv (F.arc i) t).1, (deriv (F.arc i) t).2.1⟩ with hz
    have hv' : P.eval t = -z.arg := hv.trans (if_neg hend)
    have e4 : ‖z‖ * Real.cos z.arg = (deriv (F.arc i) t).1 := Complex.norm_mul_cos_arg z
    have e5 : ‖z‖ * Real.sin z.arg = (deriv (F.arc i) t).2.1 := Complex.norm_mul_sin_arg z
    rw [hv', Real.sin_neg, neg_neg] at e1
    rw [hv', Real.cos_neg] at e2
    rw [hv', Real.sin_neg, Real.cos_neg, neg_sq] at hunit
    have h2 : (0 : ℝ) = 1 := by
      linear_combination hunit - Real.sin z.arg * e1 + Real.cos z.arg * e2 +
        Real.sin z.arg * r * e4 - Real.cos z.arg * r * e5
    exact zero_ne_one h2

/-- The velocity of an arc, a horizontal vector and the cross product of the two are linearly
independent where the height has no critical point, and this remains true when the horizontal part
of the velocity in the cross product shrinks. -/
theorem det3_cross_shrink_pos {p v : ℝ × ℝ × ℝ} (hp : p.2.2 ≠ 0) (hv : v.2.2 = 0) (hv0 : v ≠ 0)
    {u : ℝ} (hu : u ≤ 1) : 0 < GaussLinking.det3 p v
      (TangleB.cross ((1 - u) * p.1, (1 - u) * p.2.1, p.2.2) v) := by
  have h1 : 0 < v.1 ^ 2 + v.2.1 ^ 2 := by
    by_contra h
    have h2 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
    have h3 : v.2.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
    exact hv0 (Prod.ext h2 (Prod.ext h3 hv))
  have h2 : GaussLinking.det3 p v (TangleB.cross ((1 - u) * p.1, (1 - u) * p.2.1, p.2.2) v) =
      (1 - u) * (p.1 * v.2.1 - p.2.1 * v.1) ^ 2 + p.2.2 ^ 2 * (v.1 ^ 2 + v.2.1 ^ 2) := by
    simp only [GaussLinking.det3, TangleB.cross, hv]
    ring
  rw [h2]
  have h3 : 0 < p.2.2 ^ 2 := by positivity
  have h4 := mul_nonneg (sub_nonneg.2 hu) (sq_nonneg (p.1 * v.2.1 - p.2.1 * v.1))
  positivity

/-- On an arc of a Morse tangle there is an interval of parameters where the height has no critical
point. -/
theorem exists_Ioo_deriv_ne_zero (F : FramedTangleB a c) (hM : F.toTangleB.IsMorse) (i : Fin a) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ ∀ t ∈ Ioo α β, (deriv (F.arc i) t).2.2 ≠ 0 := by
  have hd : ∀ t, deriv (F.arcHeight i) t = (deriv (F.arc i) t).2.2 := fun t =>
    (GaussLinking.hasDerivAt_c3
      ((F.arc_contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  obtain ⟨t, ht, hC⟩ := (Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finite
    (hM.finite_critical_arc i)
  have hc : Continuous fun t => (deriv (F.arc i) t).2.2 :=
    continuous_snd.comp (continuous_snd.comp ((F.arc_contDiff i).continuous_deriv (by simp)))
  have h0 : (deriv (F.arc i) t).2.2 ≠ 0 := fun h =>
    hC ⟨Ioo_subset_Icc_self ht, (hd t).trans h⟩
  obtain ⟨α, β, hαβ, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (Filter.inter_mem (hc.continuousAt.eventually_ne h0) (Ioo_mem_nhds ht.1 ht.2))
  have h1 : α < β := hαβ.1.trans hαβ.2
  obtain ⟨h2, h3⟩ := (Ioo_subset_Ioo_iff h1).1 fun x hx => (hsub hx).2
  exact ⟨α, β, h2, h1, h3, fun x hx => (hsub hx).1⟩

/-- A horizontal framing of an arc, turned by `n` full turns, can be deformed to a horizontal
framing. -/
theorem exists_horizontal_turn (F : FramedTangleB a c) (hM : F.toTangleB.IsMorse) (i : Fin a)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ (horizontalField θ)) (h0 : horizontalField θ 0 = (0, -1, 0))
    (h1 : horizontalField θ 1 = (0, -1, 0))
    (hnt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, horizontalField θ t ≠ r • deriv (F.arc i) t) (n : ℤ) :
    ∃ (ψ : ℝ → ℝ) (ν : ℝ → ℝ → ℝ × ℝ × ℝ), ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ ψ 1 = n * (2 * Real.pi) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => ν q.1 q.2) ∧
      (∀ u ≤ 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν u t ≠ r • deriv (F.arc i) t) ∧
      (∀ u, ν u 0 = (0, -1, 0)) ∧ (∀ u, ν u 1 = (0, -1, 0)) ∧
      (∀ t, ν 0 t = Real.cos (ψ t) • horizontalField θ t +
        Real.sin (ψ t) • TangleB.cross (deriv (F.arc i) t) (horizontalField θ t)) ∧
      ∀ t, (ν 1 t).2.2 = 0 := by
  obtain ⟨α, β, hα, hαβ, hβ, hreg⟩ := F.exists_Ioo_deriv_ne_zero hM i
  have hsin : ∀ t, t ∉ Ioo α β →
      Real.sin (Real.smoothTransition ((t - α) / (β - α)) * (n * (2 * Real.pi))) = 0 ∧
      Real.cos (Real.smoothTransition ((t - α) / (β - α)) * (n * (2 * Real.pi))) = 1 :=
    fun t ht => by
      have h2 : Real.sin (n * (2 * Real.pi)) = 0 :=
        Real.sin_eq_zero_iff.2 ⟨2 * n, by push_cast; ring⟩
      rcases le_or_gt t α with h | h
      · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h)
          (sub_nonneg.2 hαβ.le)), zero_mul, Real.sin_zero, Real.cos_zero]
        exact ⟨rfl, rfl⟩
      · have h3 : β ≤ t := not_lt.1 fun h' => ht ⟨h, h'⟩
        rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hαβ)).2 (by linarith)),
          one_mul, h2, Real.cos_int_mul_two_pi]
        exact ⟨rfl, rfl⟩
  have hψ0 : Real.smoothTransition ((0 - α) / (β - α)) * (n * (2 * Real.pi)) = 0 := by
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_nonneg.2 hαβ.le)), zero_mul]
  have hψ1 : Real.smoothTransition ((1 - α) / (β - α)) * (n * (2 * Real.pi)) =
      n * (2 * Real.pi) := by
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hαβ)).2 (by linarith)), one_mul]
  have hψs : ContDiff ℝ ∞ fun t =>
      Real.smoothTransition ((t - α) / (β - α)) * (n * (2 * Real.pi)) :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul contDiff_const
  generalize hψ : (fun t => Real.smoothTransition ((t - α) / (β - α)) * (n * (2 * Real.pi))) = ψ
    at hψs
  have hψt : ∀ t, Real.smoothTransition ((t - α) / (β - α)) * (n * (2 * Real.pi)) = ψ t :=
    fun t => congrFun hψ t
  simp only [hψt] at hsin hψ0 hψ1
  refine ⟨ψ, fun u t => Real.cos (ψ t) • horizontalField θ t +
    Real.sin (ψ t) • TangleB.cross ((1 - u) * (deriv (F.arc i) t).1,
      (1 - u) * (deriv (F.arc i) t).2.1, (deriv (F.arc i) t).2.2) (horizontalField θ t), hψs, hψ0,
    hψ1, ?_, fun u hu t ht r hr => ?_, fun u => ?_, fun u => ?_, fun t => ?_, fun t => ?_⟩
  · have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (F.arc i) q.2 :=
      (contDiff_infty_iff_deriv.1 (F.arc_contDiff i)).2.comp contDiff_snd
    have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - q.1 := contDiff_const.sub contDiff_fst
    have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => horizontalField θ q.2 := hθ.comp contDiff_snd
    have hψ2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ψ q.2 := hψs.comp contDiff_snd
    exact ((Real.contDiff_cos.comp hψ2).smul hf).add ((Real.contDiff_sin.comp hψ2).smul
      (TangleB.Curve.contDiff_cross_comp ((hu.mul (contDiff_fst.comp hτ)).prodMk
        ((hu.mul (contDiff_fst.comp (contDiff_snd.comp hτ))).prodMk
          (contDiff_snd.comp (contDiff_snd.comp hτ)))) hf))
  · by_cases hreg' : t ∈ Ioo α β
    · have hD := det3_cross_shrink_pos (hreg t hreg') (v := horizontalField θ t) rfl
        (fun h => hnt t ht 0 (by rw [h, zero_smul])) hu
      refine TangleB.Curve.combo_ne_smul hD.ne' (a := Real.cos (ψ t)) (b := Real.sin (ψ t))
        ?_ 0 r (by rw [zero_smul, zero_add]; exact hr)
      by_contra h
      rw [not_or, not_not, not_not] at h
      have hunit := Real.sin_sq_add_cos_sq (ψ t)
      rw [h.1, h.2] at hunit
      norm_num at hunit
    · simp only [hsin t hreg', zero_smul, one_smul, add_zero] at hr
      exact hnt t ht r hr
  · simp only [hψ0, Real.sin_zero, Real.cos_zero, zero_smul, one_smul, add_zero, h0]
  · simp only [hsin 1 fun h => hβ.not_gt h.2, zero_smul, one_smul, add_zero, h1]
  · simp only [sub_zero, one_mul, Prod.mk.eta]
  · simp [horizontalField, TangleB.cross]

/-- **Horizontal framings of a Morse tangle.** A Morse tangle with a framing has a framing that is
horizontal along the arcs and has the same framing numbers. -/
theorem exists_horizontal (F : FramedTangleB a c) (hM : F.toTangleB.IsMorse) :
    ∃ X : FramedTangleB a c, X.toTangleB = F.toTangleB ∧ X.circleFrame = F.circleFrame ∧
      (∀ i t, (X.arcFrame i t).2.2 = 0) ∧ ∀ i, X.framingNumber i = F.framingNumber i := by
  choose θ hθ h0 h1 hnt using F.exists_horizontalField hM
  have hs : ∀ i, ContDiff ℝ ∞ (horizontalField (θ i)) := fun i =>
    (Real.contDiff_sin.comp (hθ i)).neg.prodMk
      ((Real.contDiff_cos.comp (hθ i)).neg.prodMk contDiff_const)
  have hf0 : ∀ i, horizontalField (θ i) 0 = (0, -1, 0) := fun i => by simp [horizontalField, h0]
  have hf1 : ∀ i, horizontalField (θ i) 1 = (0, -1, 0) := fun i => by simp [horizontalField, h1]
  obtain ⟨B, hB, hBf⟩ : ∃ B : FramedTangleB a c, B.toTangleB = F.toTangleB ∧
      ∀ i, B.arcFrame i = horizontalField (θ i) :=
    ⟨{ F with
      arcFrame := fun i => horizontalField (θ i)
      arcFrame_not_tangent := hnt
      arcFrame_zero := hf0
      arcFrame_one := hf1
      arcFrame_contDiff := hs }, rfl, fun _ => rfl⟩
  choose k hk using F.exists_int_framingNumber
  choose l hl using B.exists_int_framingNumber
  choose ψ ν hψ hψ0 hψ1 hν hνt hν0 hν1 hνB hνh using fun i =>
    F.exists_horizontal_turn hM i (hs i) (hf0 i) (hf1 i) (hnt i) (k i - l i)
  obtain ⟨X, hX, hXc, hXf⟩ : ∃ X : FramedTangleB a c, X.toTangleB = F.toTangleB ∧
      X.circleFrame = F.circleFrame ∧ ∀ i, X.arcFrame i = ν i 1 :=
    ⟨{ F with
      arcFrame := fun i => ν i 1
      arcFrame_not_tangent := fun i => hνt i 1 le_rfl
      arcFrame_zero := fun i => hν0 i 1
      arcFrame_one := fun i => hν1 i 1
      arcFrame_contDiff := fun i => (hν i).comp (contDiff_const.prodMk contDiff_id) },
      rfl, rfl, fun _ => rfl⟩
  refine ⟨X, hX, hXc, fun i t => by rw [hXf]; exact hνh i t, fun i => ?_⟩
  have hpi := Real.pi_pos
  have hA0 : ∀ i, ∃ k : ℤ, ψ i 0 = k * (2 * Real.pi) := fun i => ⟨0, by simp [hψ0]⟩
  have hA1 : ∀ i, ∃ k : ℤ, ψ i 1 = k * (2 * Real.pi) := fun i => ⟨_, hψ1 i⟩
  have hC : ∀ j : Fin c, ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ) := fun _ => contDiff_const
  have hCp : ∀ _ : Fin c, ∃ k : ℤ, ∀ t : ℝ, (0 : ℝ) = 0 + k * (2 * Real.pi) :=
    fun _ => ⟨0, fun _ => by simp⟩
  have e1 := B.framingNumber_turn hψ hC hA0 hA1 hCp i
  have e2 : X.framingNumber i = (B.turn ψ _ hψ hC hA0 hA1 hCp).framingNumber i := by
    have hle : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hBa : B.arc i = F.arc i := congrArg (fun S : TangleB a c => S.arc i) hB
    have hFr := F.isFramedArc i
    refine framingNumber_eq_of_arc_family (γ := fun _ => F.arc i) (ν := ν i)
      (((F.arc_contDiff i).comp contDiff_snd).of_le hle) ((hν i).of_le hle) (fun u hu => ?_)
      (fun t _ => congrFun hBa.symm t) (fun t _ => ?_)
      (fun t _ => congrFun (congrArg (fun S : TangleB a c => S.arc i) hX.symm) t)
      fun t _ => congrFun (hXf i).symm t
    · exact ⟨hFr.injOn, fun t ht => (LinearIndependent.pair_iff' (F.arc_deriv_ne_zero i t ht)).2
        fun r hr => hνt i u hu.2 t ht r hr.symm, hν0 i u, hν1 i u, hFr.snd_zero, hFr.snd_one,
        hFr.abs_snd_lt, hFr.eq_of_line⟩
    · rw [turn_arcFrame, hBf, hBa]
      exact hνB i t
  rw [e2, e1, hl, hk, hψ0, hψ1]
  push_cast
  field_simp
  ring

end FramedTangleB
