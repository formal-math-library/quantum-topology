import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Framing
import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact

/-!
# A criterion for the blackboard framing

A framing at right angles to a link with immersed shadow that points up wherever it leaves the side
of the blackboard field is deformed to it, by way of the vertical field.

## Main results

* `Canon.areFramingsHomotopic_of_segment`: framings joined by segments free of tangents.
* `Canon.SpatialFramedLink.isIsotopic_blackboard_of_up`
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace
open Set

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {γ v w : ℝ → E}

/-- Framings are deformed to each other along segments that avoid the tangents. -/
theorem areFramingsHomotopic_of_segment (hv : IsFraming γ v) (hw : IsFraming γ w)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (t c : ℝ), (1 - s) • v t + s • w t ≠ c • deriv γ t) :
    AreFramingsHomotopic γ v w := by
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine ⟨fun u t => (1 - σ u) • v t + σ u • w t, ((contDiff_const.sub hσ).smul
    (hv.smooth.comp contDiff_snd)).add (hσ.smul (hw.smooth.comp contDiff_snd)), fun u => ?_,
    funext fun t => by simp [σ], funext fun t => by simp [σ]⟩
  exact ⟨(hv.smooth.const_smul _).add (hw.smooth.const_smul _),
    fun t => by simp [hv.periodic t, hw.periodic t],
    h (σ u) ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩⟩

/-- A field at right angles to a curve with immersed shadow, pointing up wherever it is at right
angles to the blackboard field, is deformed to the blackboard field. -/
theorem IsShadowImmersed.areFramingsHomotopic_blackboardField (hγ : IsShadowImmersed γ)
    (hv : IsFraming γ v) (horth : ∀ t, ⟪v t, deriv γ t⟫ = 0)
    (hup : ∀ t, ⟪v t, blackboardField γ t⟫ = 0 → 0 < v t 2) :
    AreFramingsHomotopic γ v (blackboardField γ) := by
  have hk : IsFraming γ (normalField γ (fun _ => 0) fun _ => 1) :=
    hγ.isFraming_normalField contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
      fun _ => .inr one_ne_zero
  have hb : IsFraming γ (normalField γ (fun _ => 1) fun _ => 0) :=
    hγ.isFraming_normalField contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
      fun _ => .inl one_ne_zero
  have hbe : normalField γ (fun _ => 1) (fun _ => 0) = blackboardField γ :=
    funext fun t => by simp [normalField]
  refine hbe ▸ (areFramingsHomotopic_of_segment hv hk fun s hs t c he => ?_).trans
    (areFramingsHomotopic_of_segment hk hb fun s hs t c he => ?_)
  · have e0 := congrArg (fun x : E => x 0) he
    have e1 := congrArg (fun x : E => x 1) he
    have e2 := congrArg (fun x : E => x 2) he
    have hp := hγ.sq_pos t
    have ho : v t 0 * deriv γ t 0 + v t 1 * deriv γ t 1 + v t 2 * deriv γ t 2 = 0 := by
      rw [← horth t, PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
    simp [normalField, blackboardField] at e0 e1 e2
    rcases hs.2.lt_or_eq with h1 | rfl
    · have h0 : v t 2 > 0 := hup t <| by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [blackboardField]
        refine (mul_eq_zero.1 (?_ : (1 - s) *
          (-(deriv γ t 1 * v t 0) + deriv γ t 0 * v t 1) = 0)).resolve_left (by linarith)
        linear_combination deriv γ t 0 * e1 - deriv γ t 1 * e0
      have hcz : s * deriv γ t 2 =
          c * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 + deriv γ t 2 ^ 2) := by
        linear_combination deriv γ t 0 * e0 + deriv γ t 1 * e1 + deriv γ t 2 * e2 -
          (1 - s) * ho
      have hz : 0 < (1 - s) * v t 2 * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 + deriv γ t 2 ^ 2) +
          s * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) :=
        add_pos_of_pos_of_nonneg
          (mul_pos (mul_pos (by linarith) h0) (add_pos_of_pos_of_nonneg hp (sq_nonneg _)))
          (mul_nonneg hs.1 hp.le)
      refine hz.ne' ?_
      linear_combination (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 + deriv γ t 2 ^ 2) * e2 -
        deriv γ t 2 * hcz
    · simp at e0 e1 e2
      have hc : c ≠ 0 := fun h => by simp [h] at e2
      exact hp.ne' (by simp [e0.resolve_left hc, e1.resolve_left hc])
  · have e0 := congrArg (fun x : E => x 0) he
    have e1 := congrArg (fun x : E => x 1) he
    have e2 := congrArg (fun x : E => x 2) he
    simp [normalField, blackboardField] at e0 e1 e2
    have hp := hγ.sq_pos t
    have hs0 : s = 0 := by
      refine (mul_eq_zero.1
        (?_ : s * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) = 0)).resolve_right hp.ne'
      linear_combination deriv γ t 0 * e1 - deriv γ t 1 * e0
    subst hs0
    simp at e0 e1 e2
    have hc : c ≠ 0 := fun h => by simp [h] at e2
    exact hp.ne' (by simp [e0.resolve_left hc, e1.resolve_left hc])

/-- A field at right angles to a curve with immersed shadow is deformed to the blackboard field
when, wherever it is at right angles to that field, it points up or stays on its side nearby. -/
theorem IsShadowImmersed.areFramingsHomotopic_blackboardField_of_eventually
    (hγ : IsShadowImmersed γ) (hv : IsFraming γ v) (horth : ∀ t, ⟪v t, deriv γ t⟫ = 0)
    (hup : ∀ t, ⟪v t, blackboardField γ t⟫ = 0 →
      0 < v t 2 ∨ ∀ᶠ s in nhds t, 0 ≤ ⟪v s, blackboardField γ s⟫) :
    AreFramingsHomotopic γ v (blackboardField γ) := by
  have hn : ∀ t, ⟪blackboardField γ t, deriv γ t⟫ = 0 := fun t => by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [blackboardField]
    ring
  have hn2 : ∀ t, blackboardField γ t 2 = 0 := fun t => by simp [blackboardField]
  have hbe : normalField γ (fun _ => 1) (fun _ => 0) = blackboardField γ :=
    funext fun t => by simp [normalField]
  have hb : IsFraming γ (blackboardField γ) :=
    hbe ▸ hγ.isFraming_normalField contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
      fun _ => .inl one_ne_zero
  set a : ℝ → ℝ := fun t => ⟪v t, blackboardField γ t⟫
  set N : ℝ → ℝ := fun t => ⟪blackboardField γ t, blackboardField γ t⟫
  have hca : Continuous a := hv.smooth.continuous.inner hb.smooth.continuous
  have hcN : Continuous N := hb.smooth.continuous.inner hb.smooth.continuous
  have hNpos : ∀ t, 0 < N t := fun t => real_inner_self_pos.2 fun e => by
    have := hγ.sq_pos t
    have e0 := congrArg (fun x : E => x 0) e
    have e1 := congrArg (fun x : E => x 1) e
    simp [blackboardField] at e0 e1
    simp [e0, e1] at this
  set W : Set ℝ := {t | a t < 0 ∧ v t 2 ≤ 0}
  have hlim : ∀ t ∈ closure W, a t < 0 := fun t ht => by
    have h1 : a t ≤ 0 := closure_minimal (fun s hs => hs.1.le) (isClosed_le hca continuous_const) ht
    have h2 : v t 2 ≤ 0 := closure_minimal (fun s hs => hs.2)
      (isClosed_le ((PiLp.continuous_apply 2 _ 2).comp hv.smooth.continuous) continuous_const) ht
    refine h1.lt_of_ne fun h => ?_
    rcases hup t h with h3 | h3
    · linarith
    · obtain ⟨s, hs0, hs1⟩ := mem_closure_iff_nhds.1 ht _ h3
      exact not_lt.2 hs0 hs1.1
  obtain ⟨ε, hε, hbig⟩ : ∃ ε > 0, ∀ t ∈ W, a t + ε * N t < 0 := by
    have hper : ∀ t : ℝ, t ∈ W → Int.fract t ∈ W := fun t ht => by
      have hp : ∀ (s : ℝ) (n : ℤ), v (s - n) = v s ∧
          blackboardField γ (s - n) = blackboardField γ s :=
        fun s n => ⟨by simpa using hv.periodic.sub_int_mul_eq (x := s) n,
          by simpa using hb.periodic.sub_int_mul_eq (x := s) n⟩
      obtain ⟨e1, e2⟩ := hp t ⌊t⌋
      simpa only [W, mem_ofPred_eq, a, Int.fract, e1, e2] using ht
    set K := closure W ∩ Icc (0 : ℝ) 1
    rcases K.eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun t ht => absurd ?_ (h0 ▸ notMem_empty (Int.fract t))⟩
      exact ⟨subset_closure (hper t ht), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc.inter_left isClosed_closure).exists_isMaxOn h0
      (hca.div hcN fun t => (hNpos t).ne').continuousOn
    have hneg : a t₀ / N t₀ < 0 := div_neg_of_neg_of_pos (hlim t₀ ht₀.1) (hNpos t₀)
    refine ⟨-(a t₀ / N t₀) / 2, by linarith, fun t ht => ?_⟩
    have hle : a (Int.fract t) / N (Int.fract t) ≤ a t₀ / N t₀ :=
      hmax ⟨subset_closure (hper t ht), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have e : a (Int.fract t) / N (Int.fract t) = a t / N t := by
      simp only [a, N, Int.fract]
      rw [show v (t - ⌊t⌋) = v t by simpa using hv.periodic.sub_int_mul_eq (x := t) ⌊t⌋,
        show blackboardField γ (t - ⌊t⌋) = blackboardField γ t by
          simpa using hb.periodic.sub_int_mul_eq (x := t) ⌊t⌋]
    rw [e, div_le_iff₀ (hNpos t)] at hle
    nlinarith [hNpos t]
  -- no segment towards the field moved by `ε` times the blackboard field meets a tangent
  have hseg : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t c : ℝ, v t + s • blackboardField γ t ≠ c • deriv γ t := by
    intro s hs t c he
    have hi := congrArg (fun x => ⟪x, deriv γ t⟫) he
    simp only [inner_add_left, real_inner_smul_left, horth, hn, mul_zero, add_zero] at hi
    have hd : ⟪deriv γ t, deriv γ t⟫ ≠ 0 := fun e => by
      have := hγ.sq_pos t
      rw [inner_self_eq_zero.1 e] at this
      simp at this
    obtain rfl : c = 0 := (mul_eq_zero.1 hi.symm).resolve_right hd
    rw [zero_smul] at he
    have h2 : v t 2 = 0 := by simpa [hn2] using congrArg (fun x : E => x 2) he
    have h1 : a t + s * N t = 0 := by
      simpa [a, N, inner_add_left, real_inner_smul_left] using
        congrArg (fun x => ⟪x, blackboardField γ t⟫) he
    rcases (show a t ≤ 0 by nlinarith [hNpos t, hs.1]).lt_or_eq with hlt | h0
    · nlinarith [hbig t ⟨hlt, h2.le⟩, hNpos t, hs.2]
    · have : s = 0 := by
        rw [h0, zero_add, mul_eq_zero] at h1
        exact h1.resolve_right (hNpos t).ne'
      rw [this, zero_smul, add_zero] at he
      exact hv.ne_smul_deriv t 0 (by rw [he, zero_smul])
  have hv' : IsFraming γ fun t => v t + ε • blackboardField γ t :=
    ⟨hv.smooth.add (hb.smooth.const_smul ε), fun t => by simp [hv.periodic t, hb.periodic t],
      fun t c => hseg ε ⟨hε.le, le_rfl⟩ t c⟩
  refine (areFramingsHomotopic_of_segment hv hv' fun s hs t c he => ?_).trans
    (hγ.areFramingsHomotopic_blackboardField hv' (fun t => ?_) fun t h => ?_)
  · refine hseg (s * ε) ⟨mul_nonneg hs.1 hε.le, mul_le_of_le_one_left hε.le hs.2⟩ t c ?_
    rw [← he, mul_smul]
    module
  · rw [inner_add_left, real_inner_smul_left, horth, hn, mul_zero, add_zero]
  · have h1 : a t + ε * N t = 0 := by
      simpa [a, N, inner_add_left, real_inner_smul_left] using h
    have : 0 < v t 2 := by
      by_contra! hle
      exact (hbig t ⟨by nlinarith [hNpos t], hle⟩).ne h1
    simpa [hn2] using this

namespace SpatialFramedLink

/-- A framed link with immersed shadow whose framing is at right angles to it and, wherever it is
at right angles to the blackboard field, points up or stays on its side nearby is isotopic to the
link with the blackboard framing. -/
theorem isIsotopic_blackboard_of_up (F : SpatialFramedLink)
    (h : ∀ i t, deriv (F.toLink.shadow i) t ≠ 0)
    (horth : ∀ i t, ⟪F.framing i t, deriv (F.curve i) t⟫ = 0)
    (hup : ∀ i t, ⟪F.framing i t, blackboardField (F.curve i) t⟫ = 0 → 0 < F.framing i t 2 ∨
      ∀ᶠ s in nhds t, 0 ≤ ⟪F.framing i s, blackboardField (F.curve i) s⟫) :
    F.IsIsotopic (F.toLink.blackboard h) :=
  ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl, fun i => by
    have key := (Link.isShadowImmersed h i).areFramingsHomotopic_blackboardField_of_eventually
      (F.isFraming i) (horth i) (hup i)
    simp only [AmbientIsotopy.refl, CircleReparam.id, Link.blackboard, fderiv_fun_id,
      ContinuousLinearMap.id_apply]
    exact key⟩

end SpatialFramedLink

end Canon

end
