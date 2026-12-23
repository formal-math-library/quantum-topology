/-
Derivatives of functions on a holomorphic curve that are given in charts.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscCover
import Canon.Lemmas.SeibergWitten.VortexSurface.SupBound

/-!
# Derivatives of functions from charts

A function on a holomorphic curve may be given on every chart of a cover. Where the functions of
several charts agree, a partition of unity does not change their derivatives. So the derivatives of
the function on the curve are bounded in terms of those in the charts, and the bound does not depend
on the cover.

## Main results

* `SeibergWitten.VortexSurface.IsDiscChart.eqOn_disc`: the normal discs in two charts agree.
* `SeibergWitten.VortexSurface.exists_pathMean_deriv_sq_le`: the bound in mean square.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d r K : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

section Local

variable (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : IsNormalSection he u v Ω σ P B) (hd : IsRetraction e σ d foot R) (hrd : r ≤ d)
  (hr : 0 < r)
include hn1 hv1 hσ hd hrd hr

/-- The normal discs in two charts with the same constant. -/
theorem IsDiscChart.eqOn_disc {c : ℍ[ℝ]} {A A' : ℝ → Y → ℂ} {V V' : Set (ℝ × Y)}
    {S S' : Set ℂ} {Φ Φ' : ℂ × ℂ → ℝ × Y} (h : IsDiscChart he u v σ foot R r K c A V S Φ)
    (h' : IsDiscChart he u v σ foot R r K c A' V' S' Φ') {q : ℝ × Y} (hq : q ∈ V) (hq' : q ∈ V')
    (h0 : σ q.1 q.2 = 0) : EqOn (fun z => Φ (A q.1 q.2, z)) (fun z => Φ' (A' q.1 q.2, z))
      (Metric.ball 0 r) := by
  intro z hz
  obtain ⟨h1, h2⟩ := h.chart_eq hn1 hv1 hσ hd hrd hr hq h0
  have hx : (A q.1 q.2, z) ∈ S ×ˢ Metric.ball (0 : ℂ) r := ⟨h1, hz⟩
  have h3 : foot (Φ (A q.1 q.2, z)) = q := (h.foot_eq hn1 hv1 hσ hd hrd hx).trans h2
  obtain ⟨x, hx', h4⟩ := h'.bijOn.surjOn (show Φ (A q.1 q.2, z) ∈
    {p : ℝ × Y | ‖σ p.1 p.2‖ < r ∧ foot p ∈ V'} from ⟨(h.bijOn.mapsTo hx).1, by rwa [h3]⟩)
  have h5 := h'.base_eq x hx'
  have h6 := h'.coordinate_eq x hx'
  rw [h4, h3] at h5
  rw [h4, h.coordinate_eq _ hx] at h6
  exact h4.symm.trans (congrArg Φ' (Prod.ext h5.symm h6.symm))

omit hn1 hv1 hσ hd hrd hr in
/-- Continuous functions are integrable on the normal discs of a chart. -/
theorem IsDiscChart.integrableOn_comp {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)}
    {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y} (h : IsDiscChart he u v σ foot R r K c A V S Φ) {s : ℝ}
    (hsr : s < r) {F : ℝ × Y → ℝ} (hF : Continuous F) {b : ℂ} (hb : b ∈ S) :
    IntegrableOn (fun z => F (Φ (b, z))) (Metric.ball 0 s) := by
  have h1 : ContinuousOn (fun z : ℂ => Φ (b, z)) (Metric.closedBall 0 s) :=
    h.contMDiffOn.continuousOn.comp (Continuous.prodMk_right b).continuousOn fun z hz =>
      ⟨hb, Metric.closedBall_subset_ball hsr hz⟩
  exact ((hF.comp_continuousOn h1).integrableOn_compact (isCompact_closedBall 0 s)).mono_set
    Metric.ball_subset_closedBall

/-- The derivatives along the curve of a function that is the same in all charts. -/
private theorem IsDiscCover.norm_pathDeriv_sq_le {ι : Type*} [Fintype ι] {c : ι → ℍ[ℝ]}
    {A : ι → ℝ → Y → ℂ} {O : ι → Set (ℝ × Y)} {S : ι → Set ℂ} {Φ : ι → ℂ × ℂ → ℝ × Y}
    {β : ι → ℝ × Y → ℝ} (h : IsDiscCover he u v σ foot R r K c A O S Φ β) {W : ι → ℂ → ℍ[ℝ]}
    (hW : ∀ i, ContDiffOn ℝ ∞ (W i) (S i)) (hWW : ∀ i j (q : ℝ × Y), σ q.1 q.2 = 0 → q ∈ O i →
      q ∈ O j → W i (A i q.1 q.2) = W j (A j q.1 q.2)) {γ : ℝ → Y → ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => γ p.1 p.2)
    (hγ1 : ∀ t y, |γ t y| ≤ 1) {L D : ℝ} (hL : ∀ t y h, |pathDeriv e γ t y h| ≤ L * ‖h‖)
    (hD : ∀ t y, ‖σ t y‖ < d → ‖R t y‖ ≤ D) {Z : Set (ℝ × Y)} (hZ : IsClosed Z)
    (hZ1 : ∀ p ∈ Z, ∑ i, β i p = 1) (hZ0 : ∀ i (q : ℝ × Y), σ q.1 q.2 = 0 → q ∈ O i → q ∉ Z →
      γ q.1 q.2 • W i (A i q.1 q.2) = 0) {q : ℝ × Y} (h0 : σ q.1 q.2 = 0) (k : Fin 4) :
    ‖pathDeriv e (fun s z => γ (foot (s, z)).1 (foot (s, z)).2 • ∑ i, β i (foot (s, z)) •
        W i (A i (foot (s, z)).1 (foot (s, z)).2)) q.1 q.2 (unit k)‖ ^ 2 ≤
      ((L + K) * D) ^ 2 * ∑ i, β i q * (‖W i (A i q.1 q.2)‖ ^ 2 +
        ‖fderiv ℝ (W i) (A i q.1 q.2)‖ ^ 2) := by
  have hσc := hσ.contMDiff.continuous
  have hq : ‖σ q.1 q.2‖ < d := by rw [h0, norm_zero]; exact hd.pos
  have hfq := hd.eq_self q h0
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσc.norm continuous_const
  have hf : ContinuousAt foot q := hd.contMDiffOn.continuousOn.continuousAt (hU.mem_nhds hq)
  have hβV (i : ι) : tsupport (β i) ⊆ O i := (h.tsupport_subset i).trans inter_subset_left
  set N : ℝ → Y → ℍ[ℝ] := fun s z => γ (foot (s, z)).1 (foot (s, z)).2 • ∑ i, β i (foot (s, z)) •
    W i (A i (foot (s, z)).1 (foot (s, z)).2)
  have hN0 (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) (hpZ : foot p ∉ Z) : N p.1 p.2 = 0 := by
    simp only [N, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : β i (foot p) = 0
    · rw [hi, zero_smul, smul_zero]
    · rw [smul_comm, hZ0 i (foot p) (hd.eq_zero p hp) (hβV i (subset_tsupport _ hi)) hpZ, smul_zero]
  by_cases hqZ : q ∈ Z
  · have hj (j : ι) (hj : β j q ≠ 0) : ‖pathDeriv e N q.1 q.2 (unit k)‖ ^ 2 ≤
        ((L + K) * D) ^ 2 * (‖W j (A j q.1 q.2)‖ ^ 2 + ‖fderiv ℝ (W j) (A j q.1 q.2)‖ ^ 2) := by
      have hqO := hβV j (subset_tsupport _ hj)
      obtain ⟨h5, -⟩ := (h.isDiscChart j).chart_eq hn1 hv1 hσ hd hrd hr hqO h0
      have h6 : ∀ᶠ p : ℝ × Y in 𝓝 (q.1, q.2), N p.1 p.2 =
          γ (foot p).1 (foot p).2 • W j (A j (foot p).1 (foot p).2) := by
        filter_upwards [hU.mem_nhds hq, hf.preimage_mem_nhds ((h.isDiscChart j).isOpen.mem_nhds
          (hfq.symm ▸ hqO))] with p hp hpO
        have hp0 := hd.eq_zero p hp
        by_cases hpZ : foot p ∈ Z
        · refine congrArg (γ (foot p).1 (foot p).2 • ·) ?_
          refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
            (b := ∑ i, β i (foot p) • W j (A j (foot p).1 (foot p).2)) ?_
          · by_cases hi : β i (foot p) = 0
            · rw [hi, zero_smul, zero_smul]
            · exact congrArg (β i (foot p) • ·)
                (hWW i j (foot p) hp0 (hβV i (subset_tsupport _ hi)) hpO)
          · rw [← Finset.sum_smul, hZ1 _ hpZ, one_smul]
        · rw [hN0 p hp hpZ, hZ0 j (foot p) hp0 hpO hpZ]
      have hWd : DifferentiableAt ℝ (W j) (A j q.1 q.2) := ((hW j).contDiffAt
        ((h.isDiscChart j).isOpen_base.mem_nhds h5)).differentiableAt (by simp)
      have hAd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p : ℝ × Y => A j p.1 p.2) q :=
        (h.isDiscChart j).contMDiff.mdifferentiable (by simp) q
      have hγd := hγ.mdifferentiable (by simp) q
      have hWA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
          (fun p : ℝ × Y => W j (A j p.1 p.2)) q :=
        MDifferentiableAt.comp (g := W j) (f := fun p : ℝ × Y => A j p.1 p.2) q
          hWd.mdifferentiableAt hAd
      have h7 := (h.isDiscChart j).norm_pathDeriv_le q (by rwa [h0, norm_zero]) (by rwa [hfq])
      rw [hfq] at h7
      have h8 : ‖R q.1 q.2 (unit k)‖ ≤ D := by
        refine ((R q.1 q.2).le_of_opNorm_le (hD q.1 q.2 hq) _).trans_eq ?_
        rw [norm_unit, mul_one]
      have hD0 := (norm_nonneg _).trans h8
      have hL0 : 0 ≤ L := by simpa using (abs_nonneg _).trans (hL q.1 q.2 1)
      have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (h7 1)
      rw [pathDeriv_congr (g := fun s z => (fun s z => γ s z • W j (A j s z)) (foot (s, z)).1
        (foot (s, z)).2) h6, hd.pathDeriv_comp hσc hq (f := fun s z => γ s z • W j (A j s z))
          (by rw [hfq]; exact hγd.smul hWA), hfq, pathDeriv_smul (f := fun s z => W j (A j s z)) hγd
            hWA, pathDeriv_comp hAd hWd]
      have h9 : ‖pathDeriv e γ q.1 q.2 (R q.1 q.2 (unit k)) • W j (A j q.1 q.2)‖ ≤
          L * D * ‖W j (A j q.1 q.2)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hL _ _ _).trans (mul_le_mul_of_nonneg_left h8 hL0))
          (norm_nonneg _)
      have h10 : ‖γ q.1 q.2 • fderiv ℝ (W j) (A j q.1 q.2) (pathDeriv e (A j) q.1 q.2
          (R q.1 q.2 (unit k)))‖ ≤ K * D * ‖fderiv ℝ (W j) (A j q.1 q.2)‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm (K * D)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hγ1 _ _)).trans
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
            ((h7 _).trans (mul_le_mul_of_nonneg_left h8 hK0)) (norm_nonneg _)))
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h9 h10))
        2).trans ?_
      generalize ‖W j (A j q.1 q.2)‖ = x
      generalize ‖fderiv ℝ (W j) (A j q.1 q.2)‖ = y
      nlinarith [sq_nonneg (L * D * y - K * D * x), mul_nonneg (mul_nonneg (mul_nonneg hL0 hD0)
        (mul_nonneg hK0 hD0)) (add_nonneg (sq_nonneg x) (sq_nonneg y))]
    calc _ = ∑ j, β j q * ‖pathDeriv e N q.1 q.2 (unit k)‖ ^ 2 := by
          rw [← Finset.sum_mul, hZ1 q hqZ, one_mul]
      _ ≤ ∑ j, β j q * (((L + K) * D) ^ 2 * (‖W j (A j q.1 q.2)‖ ^ 2 +
          ‖fderiv ℝ (W j) (A j q.1 q.2)‖ ^ 2)) := Finset.sum_le_sum fun j _ => by
            by_cases hj0 : β j q = 0
            · rw [hj0, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hj j hj0) (h.nonneg j q)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  · have h5 : ∀ᶠ p : ℝ × Y in 𝓝 q, N p.1 p.2 = 0 := by
      filter_upwards [hU.mem_nhds hq, hf.preimage_mem_nhds (hZ.isOpen_compl.mem_nhds
        (hfq.symm ▸ hqZ))] with p hp hpZ using hN0 p hp hpZ
    rw [pathDeriv_eq_zero h5, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (h.nonneg i q) (by positivity))

end Local

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The derivatives of a function that is given in charts.** The functions `W a i` for one
constant agree, so only the partition for the constants has a derivative. -/
theorem exists_pathMean_deriv_sq_le {s : ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
      (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
    (hrd : r ≤ d) (hs : 0 < s) (hsr : s < r) (hsd : s ≤ d / 3) {n : ℕ}
    {γ : Fin n → ℝ → Y → ℝ} (hγ : ∀ a, HasBoundedDerivs e (γ a)) (hγ0 : ∀ a t y, 0 ≤ γ a t y)
    (hγ1 : ∀ t y, ∑ a, γ a t y = 1) : ∃ C, 0 ≤ C ∧
    ∀ {ι : Fin n → Type*} [∀ a, Fintype (ι a)] {c : ∀ a, ι a → ℍ[ℝ]} {A : ∀ a, ι a → ℝ → Y → ℂ}
    {O : ∀ a, ι a → Set (ℝ × Y)} {S : ∀ a, ι a → Set ℂ} {Φ : ∀ a, ι a → ℂ × ℂ → ℝ × Y}
    {β : ∀ a, ι a → ℝ × Y → ℝ} {W : ∀ a, ι a → ℂ → ℍ[ℝ]} {Z : Fin n → Set (ℝ × Y)}
    {η : ℝ → Y → ℍ[ℝ]} {G : ℝ × Y → ℝ},
    (∀ a, IsDiscCover he u v σ foot R r K (c a) (A a) (O a) (S a) (Φ a) (β a)) →
    (∀ a i, ContDiffOn ℝ ∞ (W a i) (S a i)) →
    (∀ a i j (q : ℝ × Y), σ q.1 q.2 = 0 → q ∈ O a i → q ∈ O a j →
      W a i (A a i q.1 q.2) = W a j (A a j q.1 q.2)) →
    (∀ a, IsClosed (Z a)) → (∀ a, ∀ p ∈ Z a, ∑ i, β a i p = 1) →
    (∀ a i (q : ℝ × Y), σ q.1 q.2 = 0 → q ∈ O a i → q ∉ Z a →
      γ a q.1 q.2 • W a i (A a i q.1 q.2) = 0) → IsTestField Ω (spread σ d foot η) →
    (∀ q : ℝ × Y, σ q.1 q.2 = 0 →
      η q.1 q.2 = ∑ a, γ a q.1 q.2 • ∑ i, β a i q • W a i (A a i q.1 q.2)) →
    Continuous G → Integrable G (volume.prod (frameVolume e)) → (∀ p, 0 ≤ G p) →
    (∀ a i, ∀ b ∈ S a i, ‖W a i b‖ ^ 2 + ‖fderiv ℝ (W a i) b‖ ^ 2 ≤
      ∫ z in Metric.ball 0 s, G (Φ a i (b, z))) → ∀ k,
      pathMean e (spread σ d foot fun t y =>
        pathDeriv e (fun s z => η (foot (s, z)).1 (foot (s, z)).2) t y (unit k)) ^ 2 ≤
          C * ∫ p, G p ∂(volume.prod (frameVolume e)) := by
  have hr := hs.trans hsr
  have hd0 := hd.pos
  have hσc := hσ.contMDiff.continuous
  obtain ⟨L, hL⟩ : ∃ L, ∀ a t y h, |pathDeriv e (γ a) t y h| ≤ L * ‖h‖ := by
    choose L hL0 hL using fun a => exists_norm_pathDeriv_le_of_forall (hγ a).exists_norm_le
    exact ⟨∑ a, L a, fun a t y h => (hL a t y h).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun a _ => hL0 a) (Finset.mem_univ a)) (norm_nonneg h))⟩
  obtain ⟨D, hD⟩ := hd.exists_le []
  obtain ⟨C₁, hC₁, h1⟩ :=
    exists_setIntegral_le_of_isDiscCover (K := K) hn hn1 hv hvl hv1 hσ hd hc hrd hsr
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_spread_sq_le hn hn1 hv hvl hv1 hd hc hσ hs hsd
  set M := n * ((L + K) * D) ^ 2
  set m₀ := volume.real (Metric.ball (0 : ℂ) s)
  have hM : 0 ≤ M := by positivity
  have hm₀ : 0 ≤ m₀ := measureReal_nonneg
  refine ⟨C₂ * (C₁ * (m₀ * ((n + 1) * M))), by positivity,
    fun {ι _ c A O S Φ β W Z η G} h hW hWW hZ hZ1 hZ0 hη hηW hG hGi hG0 hWG k => ?_⟩
  set H := spread σ d foot η
  set ζ : ℝ → Y → ℍ[ℝ] := fun t y => pathDeriv e H t y (unit k)
  have hζ : IsTestField Ω ζ := hη.pathDeriv he (unit k)
  have hT : IsTestField Ω (spread σ d foot ζ) := isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd
    hΩ hc hη hζ.1 fun p _ hp => pathDeriv_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hp) _
  have hH (q : ℝ × Y) (hq : σ q.1 q.2 = 0) : ∀ᶠ p : ℝ × Y in 𝓝 (q.1, q.2), H p.1 p.2 =
      η (foot p).1 (foot p).2 ∧ σ (foot p).1 (foot p).2 = 0 := by
    filter_upwards [(isOpen_lt hσc.norm continuous_const).mem_nhds
      (show ‖σ q.1 q.2‖ < d / 3 by rw [hq, norm_zero]; positivity)] with p hp
    have hp' : ‖σ p.1 p.2‖ < d / 3 := hp
    exact ⟨by simp only [H, spread, tubeCutoff_eq_one hd0 hp'.le, one_smul],
      hd.eq_zero p (by linarith)⟩
  have hζ' : spread σ d foot (fun t y =>
      pathDeriv e (fun s z => η (foot (s, z)).1 (foot (s, z)).2) t y (unit k)) =
        spread σ d foot ζ := by
    funext t y
    rcases le_or_gt (2 * d / 3) ‖σ t y‖ with h3 | h3
    · rw [spread, spread, tubeCutoff_eq_zero hd0 h3, zero_smul, zero_smul]
    · rw [spread, spread, ← pathDeriv_congr (f := H) ((hH (foot (t, y))
        (hd.eq_zero (t, y) (by linarith))).mono fun p hp => hp.1)]
  -- the derivatives on the curve
  have hpt (q : ℝ × Y) (hq : σ q.1 q.2 = 0) : ‖ζ q.1 q.2‖ ^ 2 ≤ M * ∑ a, ∑ i, β a i q *
      (‖W a i (A a i q.1 q.2)‖ ^ 2 + ‖fderiv ℝ (W a i) (A a i q.1 q.2)‖ ^ 2) := by
    set f : Fin n → ℝ → Y → ℍ[ℝ] := fun a t y => γ a t y • ∑ i, β a i (t, y) • W a i (A a i t y)
    have h3 (a : Fin n) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : ℝ × Y => f a p.1 p.2 := (hγ a).contMDiff.smul ((h a).isTestField_sum (hW a)).1
    have hq' : ‖σ q.1 q.2‖ < d := by rwa [hq, norm_zero]
    have h4 : ζ q.1 q.2 = ∑ a, pathDeriv e (fun s z => f a (foot (s, z)).1 (foot (s, z)).2) q.1 q.2
        (unit k) := by
      show pathDeriv e H q.1 q.2 (unit k) = _
      have h5 := hd.pathDeriv_comp hσc hq' (f := fun s z => ∑ a, f a s z)
        ((contMDiff_finsetSum fun a _ => h3 a).mdifferentiable (by simp) _) (unit k)
      have h6 := pathDeriv_sum_clm (e := e) (fun _ => ContinuousLinearMap.id ℝ ℍ[ℝ]) h3 (foot q).1
        (foot q).2 (R q.1 q.2 (unit k))
      simp only [ContinuousLinearMap.id_apply] at h6
      rw [pathDeriv_congr (g := fun s z => (fun s z => ∑ a, f a s z) (foot (s, z)).1
        (foot (s, z)).2) ((hH q hq).mono fun p hp => hp.1.trans (hηW (foot p) hp.2)), h5, h6]
      exact Finset.sum_congr rfl fun a _ =>
        (hd.pathDeriv_comp hσc hq' ((h3 a).mdifferentiable (by simp) _) _).symm
    rw [h4]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq.trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, mul_assoc, Finset.mul_sum _ _ (((L + K) * D) ^ 2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg n)
    exact (h a).norm_pathDeriv_sq_le hn1 hv1 hσ hd hrd hr (hW a) (hWW a) (hγ a).contMDiff
      (fun t y => by
        rw [abs_of_nonneg (hγ0 a t y), ← hγ1 t y]
        exact Finset.single_le_sum (fun a _ => hγ0 a t y) (Finset.mem_univ a)) (hL a)
      hD (hZ a) (hZ1 a) (hZ0 a) hq k
  -- the integral
  rw [hζ', pathMean_sq]
  refine (h2 ζ ⟨hζ.1, hζ.2.1, subset_univ _⟩ hT).trans ((mul_le_mul_of_nonneg_left ?_
    hC₂).trans_eq (mul_assoc _ _ _).symm)
  have hΦ (i : Σ a, ι a) := (h i.1).isDiscChart i.2
  refine (h1 (IsDiscCover.sigma h (θ := fun _ _ => 1 / (n + 1)) (fun _ => contMDiff_const)
    (fun _ _ => by positivity) fun _ => ?_) (F := fun i p => (n + 1) * M *
      (‖W i.1 i.2 (A i.1 i.2 (foot p).1 (foot p).2)‖ ^ 2 +
        ‖fderiv ℝ (W i.1 i.2) (A i.1 i.2 (foot p).1 (foot p).2)‖ ^ 2))
    (G := fun p => m₀ * ((n + 1) * M) * G p) (hT.integrable_norm_sq he).integrableOn
      (continuous_const.mul hG) (hGi.const_mul _) (fun p => mul_nonneg (by positivity) (hG0 p))
        (fun i p => by positivity) (fun i => ?_) (fun p hp => ?_) fun i b hb => ?_).trans_eq ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_le_one (by positivity)]
    linarith
  · have h3 : ContinuousOn (fun p => A i.1 i.2 (foot p).1 (foot p).2)
        {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ O i.1 i.2} := (hΦ i).contMDiff.continuous.comp_continuousOn
      (hd.contMDiffOn.continuousOn.mono fun p hp => hp.1.trans_le hrd)
    have h4 : MapsTo (fun p => A i.1 i.2 (foot p).1 (foot p).2)
        {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ O i.1 i.2} (S i.1 i.2) := fun p hp =>
      ((hΦ i).chart_eq hn1 hv1 hσ hd hrd hr hp.2 (hd.eq_zero p (hp.1.trans_le hrd))).1
    exact continuousOn_const.mul ((((hW i.1 i.2).continuousOn.comp h3 h4).norm.pow 2).add
      ((((hW i.1 i.2).continuousOn_fderiv_of_isOpen (hΦ i).isOpen_base (by simp)).comp h3
        h4).norm.pow 2))
  · have hpd : ‖σ p.1 p.2‖ < d := hp.trans (hsr.trans_le hrd)
    have h3 : spread σ d foot ζ p.1 p.2 = ζ (foot p).1 (foot p).2 := by
      rw [spread, tubeCutoff_eq_one hd0 (hp.le.trans hsd), one_smul]
    rw [h3]
    refine (hpt (foot p) (hd.eq_zero p hpd)).trans_eq ?_
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  · have h3 {z : ℂ} (hz : z ∈ Metric.ball 0 s) :
        A i.1 i.2 (foot (Φ i.1 i.2 (b, z))).1 (foot (Φ i.1 i.2 (b, z))).2 = b :=
      (hΦ i).base_eq (b, z) ⟨hb, Metric.ball_subset_ball hsr.le hz⟩
    rw [setIntegral_congr_fun measurableSet_ball fun z hz => by rw [h3 hz], setIntegral_const,
      integral_const_mul, smul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hWG i.1 i.2 b hb) (by positivity)
  · rw [integral_const_mul, ← mul_assoc]

end SeibergWitten.VortexSurface
