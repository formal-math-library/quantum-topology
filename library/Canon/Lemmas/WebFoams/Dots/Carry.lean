/-
Parallel transport between two times of a smooth curve, as a function of frames.
-/
import Canon.Lemmas.GaugeAnalysis.WebFrameHolonomy

/-!
# Transport between two times

Parallel transport along a smooth curve through a system of frames carries a frame over one time to
a frame over another, up to a unitary factor.  These factors multiply along the curve, they only
depend on the curve up to its parametrisation, and their derivative is given by the potential.

## Main definitions

* `GaugeAnalysis.FrameSystem.IsOver`: a frame over a point.
* `GaugeAnalysis.FrameSystem.carry`: the factor.

## Main results

* `GaugeAnalysis.FrameSystem.IsTransport.eq_carry_mul`: the factor in each transport.
* `GaugeAnalysis.FrameSystem.carry_mul_carry`, `GaugeAnalysis.FrameSystem.carry_comp`.
* `GaugeAnalysis.FrameSystem.hasDerivAt_carry`: the derivative.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.FrameSystem

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]

/-- The point `p.2` of the piece `p.1` lies over `m`. -/
def IsOver (F : FrameSystem n I M ι 𝔸) (m : M) (p : ι × Coord n) : Prop :=
  p.2 ∈ F.dom p.1 ∧ F.chart p.1 p.2 = m

open scoped Classical in
/-- The factor by which transport along `c` from the time `s` to the time `t` carries the frame `p`
to the frame `q`. -/
def carry (F : FrameSystem n I M ι 𝔸) (α : ι → Coord n → Coord n →L[ℝ] 𝔸) (c : ℝ → M) (s t : ℝ)
    (p q : ι × Coord n) : 𝔸 :=
  if h : ∃ g, ∀ a b u, F.IsTransport α c a b u → s ∈ Icc a b → t ∈ Icc a b →
      u t q.1 q.2 = g * u s p.1 p.2 then h.choose else 0

variable {F : FrameSystem n I M ι 𝔸} {α : ι → Coord n → Coord n →L[ℝ] 𝔸} {c : ℝ → M}
  {a b s t r : ℝ} {u : ℝ → ι → Coord n → 𝔸} {p q o : ι × Coord n}

/-- A transport along a curve is one along each curve with the same points. -/
theorem IsTransport.congr_curve (hu : F.IsTransport α c a b u) {e : ℝ → M}
    (h : EqOn e c (Icc a b)) : F.IsTransport α e a b u :=
  ⟨fun t ht j k y hy z hz hj hk => hu.1 t ht j k y hy z hz (hj.trans (h ht)) (hk.trans (h ht)),
    fun a' b' j γ ha hb hγ hl => hu.2 a' b' j γ ha hb hγ fun t ht =>
      ⟨(hl t ht).1, (hl t ht).2.trans (h (Icc_subset_Icc ha hb ht))⟩⟩

/-- **Transport and parametrisations.** -/
theorem IsTransport.comp (hu : F.IsTransport α c a b u) (hc : ContMDiff 𝓘(ℝ) I ∞ c) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {a' b' : ℝ} (hab : MapsTo φ (Icc a' b') (Ioo a b)) :
    F.IsTransport α (c ∘ φ) a' b' fun t => u (φ t) := by
  refine ⟨fun t ht => hu.1 _ (Ioo_subset_Icc_self (hab ht)), fun a₁ b₁ j γ ha hb hγ hl => ?_⟩
  -- near a time the lift of the new curve is one of the old curve with the new parameter
  have key : ∀ t ∈ Icc a₁ b₁, ∃ δ : ℝ → Coord n, ContDiffAt ℝ 1 δ (φ t) ∧
      HasDerivAt (fun s => u s j (δ s)) (-α j (δ (φ t)) (deriv δ (φ t)) * u (φ t) j (δ (φ t)))
        (φ t) ∧ ∀ᶠ r in 𝓝[Icc a₁ b₁] t, γ r = δ (φ r) := by
    intro t ht
    obtain ⟨V, τ, hV, htV, hVd, himo, hτ, hτs⟩ := F.exists_inverse j _ (hl t ht).1
    have hcV : c (φ t) ∈ F.chart j '' V := ⟨_, htV, (hl t ht).2⟩
    have htab := hab (Icc_subset_Icc ha hb ht)
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem ((himo.preimage hc.continuous).mem_nhds hcV) (Ioo_mem_nhds htab.1 htab.2))
    have hs : ∀ r ∈ Icc (φ t - ε) (φ t + ε), c r ∈ F.chart j '' V ∧ r ∈ Ioo a b := fun r hr =>
      hball (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [hr.1, hr.2])
    have hδ : ∀ r ∈ Icc (φ t - ε) (φ t + ε), ContDiffAt ℝ 1 (fun r => τ (c r)) r := fun r hr =>
      (contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds (hs r hr).1)).comp r
        (hc r))).of_le (by simp)
    have hδd : ∀ r ∈ Icc (φ t - ε) (φ t + ε), τ (c r) ∈ F.dom j ∧ F.chart j (τ (c r)) = c r :=
      fun r hr => by
        obtain ⟨z, hz, hzr⟩ := (hs r hr).1
        rw [← hzr, hτ z hz]
        exact ⟨hVd hz, rfl⟩
    refine ⟨fun r => τ (c r), hδ _ ⟨by linarith, by linarith⟩,
      (hu.2 (φ t - ε) (φ t + ε) j _ (hs _ ⟨le_rfl, by linarith⟩).2.1.le
        (hs _ ⟨by linarith, le_rfl⟩).2.2.le (fun r hr => (hδ r hr).contDiffWithinAt) hδd).2 _
          ⟨by linarith, by linarith⟩, ?_⟩
    filter_upwards [(hγ.continuousOn t ht).preimage_mem_nhdsWithin (hV.mem_nhds htV),
      self_mem_nhdsWithin] with r hr hr'
    rw [← show F.chart j (γ r) = c (φ r) from (hl r hr').2, hτ _ hr]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨δ, -, hd, he⟩ := key t ht
    refine ((hd.continuousAt.comp (f := φ) hφ.continuous.continuousAt).continuousWithinAt
      (s := Icc a₁ b₁)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [he] with r hr
      simp [hr]
    · simp [he.self_of_nhdsWithin ht]
  · obtain ⟨δ, hδ, hd, he⟩ := key t (Ioo_subset_Icc_self ht)
    rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht.1 ht.2)] at he
    replace he : γ =ᶠ[𝓝 t] fun r => δ (φ r) := he
    have hφd := (hφ.differentiable (by simp) t).hasDerivAt
    have hγd : deriv γ t = deriv φ t • deriv δ (φ t) := by
      rw [he.deriv_eq]
      exact ((hδ.differentiableAt one_ne_zero).hasDerivAt.scomp t hφd).deriv
    rw [hγd, map_smul, he.self_of_nhds]
    refine ((hd.scomp t hφd).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp
    · filter_upwards [he] with r hr
      simp [hr]

variable [ContinuousStar 𝔸] [StarModule ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormOneClass 𝔸]
  [CompleteSpace 𝔸] (hα : F.IsPotential α) (hc : ContMDiff 𝓘(ℝ) I ∞ c)
  (hcov : ∀ t, ∃ p, F.IsOver (c t) p)

include hα hc hcov

/-- Along a smooth curve through the system there is a transport by unitary factors. -/
theorem exists_unitary_transport (hab : a ≤ b) : ∃ u, F.IsTransport α c a b u ∧
    ∀ t ∈ Icc a b, ∀ p, F.IsOver (c t) p → u t p.1 p.2 ∈ unitary 𝔸 := by
  have hcov' : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t := fun t _ =>
    have ⟨p, hp⟩ := hcov t
    ⟨p.1, p.2, hp⟩
  obtain ⟨p, hp⟩ := hcov a
  obtain ⟨u, hu, hu1⟩ := exists_transport hα hc hab hcov' hp.1 hp.2
  refine ⟨u, hu, fun t ht q hq => ?_⟩
  have h : star (u t q.1 q.2) * u t q.1 q.2 = 1 := by
    rw [hu.star_mul_eq hu hα hc hcov' ht ⟨le_rfl, hab⟩ hq.1 hp.1 hq.2 hp.2, hu1, star_one, one_mul]
  have : IsArtinianRing 𝔸 := IsArtinianRing.of_finite ℝ 𝔸
  exact ⟨h, mul_eq_one_comm.1 h⟩

/-- **The factor in each transport.** -/
theorem IsTransport.eq_carry_mul (hu : F.IsTransport α c a b u) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hp : F.IsOver (c s) p) (hq : F.IsOver (c t) q) :
    u t q.1 q.2 = F.carry α c s t p q * u s p.1 p.2 := by
  have h : ∃ g, ∀ a b u, F.IsTransport α c a b u → s ∈ Icc a b → t ∈ Icc a b →
      u t q.1 q.2 = g * u s p.1 p.2 := by
    obtain ⟨v, hv, hv1⟩ := exists_unitary_transport hα hc hcov (min_le_max (a := s) (b := t))
    have hs' : s ∈ Icc (min s t) (max s t) := ⟨min_le_left _ _, le_max_left _ _⟩
    have ht' : t ∈ Icc (min s t) (max s t) := ⟨min_le_right _ _, le_max_right _ _⟩
    refine ⟨v t q.1 q.2 * star (v s p.1 p.2), fun a b u hu hs ht => ?_⟩
    have e := hv.star_mul_eq (hu.mono (le_min hs.1 ht.1) (max_le hs.2 ht.2)) hα hc (fun t _ =>
      have ⟨p, hp⟩ := hcov t
      ⟨p.1, p.2, hp⟩) hs' ht' hp.1 hq.1 hp.2 hq.2
    rw [mul_assoc, e, ← mul_assoc, (hv1 t ht' q hq).2, one_mul]
  rw [carry, dif_pos h]
  exact h.choose_spec a b u hu hs ht

/-- The factors are unitary. -/
theorem carry_mem_unitary (hp : F.IsOver (c s) p) (hq : F.IsOver (c t) q) :
    F.carry α c s t p q ∈ unitary 𝔸 := by
  obtain ⟨u, hu, hu1⟩ := exists_unitary_transport hα hc hcov (min_le_max (a := s) (b := t))
  have hs : s ∈ Icc (min s t) (max s t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc (min s t) (max s t) := ⟨min_le_right _ _, le_max_right _ _⟩
  have e := hu.eq_carry_mul hα hc hcov hs ht hp hq
  rw [show F.carry α c s t p q = u t q.1 q.2 * star (u s p.1 p.2) by
    rw [e, mul_assoc, (hu1 s hs p hp).2, mul_one]]
  exact mul_mem (hu1 t ht q hq) (Unitary.star_mem (hu1 s hs p hp))

/-- The factor at one time is the change of frames. -/
theorem carry_self (hp : F.IsOver (c s) p) (hq : F.IsOver (c s) q) :
    F.carry α c s s p q = F.trans p.1 q.1 p.2 q.2 := by
  obtain ⟨u, hu, hu1⟩ := exists_unitary_transport hα hc hcov (le_refl s)
  have hs : s ∈ Icc s s := ⟨le_rfl, le_rfl⟩
  have e := hu.eq_carry_mul hα hc hcov hs hs hp hq
  rw [hu.1 s hs p.1 q.1 p.2 hp.1 q.2 hq.1 hp.2 hq.2] at e
  simpa [mul_assoc, (hu1 s hs p hp).2] using congrArg (· * star (u s p.1 p.2)) e.symm

/-- **The factors multiply.** -/
theorem carry_mul_carry (hp : F.IsOver (c s) p) (hq : F.IsOver (c t) q) (ho : F.IsOver (c r) o) :
    F.carry α c t r q o * F.carry α c s t p q = F.carry α c s r p o := by
  obtain ⟨u, hu, hu1⟩ := exists_unitary_transport hα hc hcov
    ((min_le_left (min s t) r).trans ((min_le_left s t).trans
      ((le_max_left s t).trans (le_max_left _ r))))
  have hs : s ∈ Icc (min (min s t) r) (max (max s t) r) := by simp
  have ht : t ∈ Icc (min (min s t) r) (max (max s t) r) := by simp
  have hr : r ∈ Icc (min (min s t) r) (max (max s t) r) := by simp
  have e := (hu.eq_carry_mul hα hc hcov hs hr hp ho).symm
  rw [hu.eq_carry_mul hα hc hcov ht hr hq ho, hu.eq_carry_mul hα hc hcov hs ht hp hq,
    ← mul_assoc] at e
  simpa [mul_assoc, (hu1 s hs p hp).2] using congrArg (· * star (u s p.1 p.2)) e.symm

/-- The factor backwards. -/
theorem star_carry (hp : F.IsOver (c s) p) (hq : F.IsOver (c t) q) :
    star (F.carry α c s t p q) = F.carry α c t s q p := by
  have h := carry_mul_carry hα hc hcov hp hq hp
  rw [carry_self hα hc hcov hp hp, trans_self hp.1] at h
  rw [← one_mul (star _), ← h, mul_assoc, (carry_mem_unitary hα hc hcov hp hq).2, mul_one]

/-- **The factors do not depend on the parametrisation.** -/
theorem carry_of_eqOn {e : ℝ → M} (he : ContMDiff 𝓘(ℝ) I ∞ e) (hcov' : ∀ t, ∃ p, F.IsOver (e t) p)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : EqOn e (c ∘ φ) (uIcc s t)) (hp : F.IsOver (e s) p)
    (hq : F.IsOver (e t) q) : F.carry α e s t p q = F.carry α c (φ s) (φ t) p q := by
  obtain ⟨R, hR⟩ := (isCompact_uIcc.image hφ.continuous).isBounded.subset_ball_lt 0 0
  have hmaps : MapsTo φ (uIcc s t) (Ioo (-R) R) := fun r hr => by
    have := hR.2 ⟨r, hr, rfl⟩
    rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at this
  obtain ⟨u, hu, hu1⟩ := exists_unitary_transport hα hc hcov (show -R ≤ R by linarith [hR.1])
  have hp' : F.IsOver (c (φ s)) p := by rwa [← Function.comp_apply (f := c), ← h left_mem_uIcc]
  have hq' : F.IsOver (c (φ t)) q := by rwa [← Function.comp_apply (f := c), ← h right_mem_uIcc]
  have e₁ := hu.eq_carry_mul hα hc hcov (Ioo_subset_Icc_self (hmaps left_mem_uIcc))
    (Ioo_subset_Icc_self (hmaps right_mem_uIcc)) hp' hq'
  rw [((hu.comp hc hφ hmaps).congr_curve h).eq_carry_mul hα he hcov' left_mem_uIcc right_mem_uIcc
    hp hq] at e₁
  simpa [mul_assoc, (hu1 _ (Ioo_subset_Icc_self (hmaps left_mem_uIcc)) p hp').2] using
    congrArg (· * star (u (φ s) p.1 p.2)) e₁

/-- **The derivative of the factor** along a lift of the curve. -/
theorem hasDerivAt_carry (hp : F.IsOver (c s) p) {i : ι} {γ : ℝ → Coord n} (hγ : ContDiffAt ℝ 1 γ t)
    (hl : ∀ᶠ r in 𝓝 t, F.IsOver (c r) (i, γ r)) :
    HasDerivAt (fun r => F.carry α c s r p (i, γ r))
      (-α i (γ t) (deriv γ t) * F.carry α c s t p (i, γ t)) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hl.and (hγ.eventually (by simp)))
  have hb : ∀ r ∈ Icc (t - ε) (t + ε), F.IsOver (c r) (i, γ r) ∧ ContDiffAt ℝ 1 γ r := fun r hr =>
    hball (by rwa [Real.closedBall_eq_Icc])
  obtain ⟨u, hu, hu1⟩ := exists_unitary_transport hα hc hcov
    ((min_le_left s (t - ε)).trans (le_max_left s (t + ε)))
  have hs : s ∈ Icc (min s (t - ε)) (max s (t + ε)) := ⟨min_le_left _ _, le_max_left _ _⟩
  have he : ∀ r ∈ Icc (t - ε) (t + ε),
      F.carry α c s r p (i, γ r) = u r i (γ r) * star (u s p.1 p.2) := fun r hr => by
    rw [hu.eq_carry_mul hα hc hcov (q := (i, γ r)) hs
      ⟨(min_le_right _ _).trans hr.1, hr.2.trans (le_max_right _ _)⟩ hp (hb r hr).1, mul_assoc,
      (hu1 s hs p hp).2, mul_one]
  have ht : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  refine ((((hu.2 (t - ε) (t + ε) i γ (min_le_right _ _) (le_max_right _ _)
    (fun r hr => (hb r hr).2.contDiffWithinAt) fun r hr => (hb r hr).1).2 t ht).mul_const
      (star (u s p.1 p.2))).congr_deriv ?_).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhds ht.1 ht.2) he)
  rw [he t (Ioo_subset_Icc_self ht), mul_assoc]

end GaugeAnalysis.FrameSystem
