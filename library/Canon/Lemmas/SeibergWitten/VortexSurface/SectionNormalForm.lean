/-
The normal form of sections of the spinor line bundle at the ends of a current.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexLine.TubeBump
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionExtension
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOfSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionSmoothing
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeLog

/-!
# The normal form of sections at the ends

At an end of `ℝ × Y` where a current is given by polynomials in the tubes about closed orbits, a
section with zeros on the current can be changed for large times to a section with zeros on the
orbits, multiplied in the tubes by the quotients of the polynomials and the powers.

## Main results

* `SeibergWitten.VortexSurface.exists_section_of_quotient`: zeros in the tubes are replaced by the
  orbits.
* `SeibergWitten.VortexSurface.exists_isOrbitSection_of_quotient`: the section with zeros on the
  orbits.
* `SeibergWitten.VortexSurface.exists_isSectionAt_of_log`: two sections are joined.
* `SeibergWitten.VortexSurface.exists_hasPolynomialEnd`: the normal form at the end.
* `SeibergWitten.VortexSurface.exists_isSectionAt_of_isPolynomialEnd`: a section with normal forms
  at both ends, of which the first is given.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The polynomials near the boundary of the tube. -/
theorem endPolynomial_eq_pow (T : LinearTube e) {m : ℕ} (c : Fin m → ℝ × ℝ → ℂ) (s : ℝ) {p : ℝ × ℂ}
    (hp : T.radius / 3 ≤ ‖p.2‖) : endPolynomial T c s p = p.2 ^ m := by
  rw [endPolynomial, T.cutoff_eq_zero, zero_smul, add_zero]
  rw [norm_mul, Complex.norm_two]
  linarith

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  [T2Space Y] [Finite ι] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hT : ∀ i p, ‖p.2‖ < (T i).radius → v (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
include hd hT

/-- In the tubes the zeros of a section are replaced by those of the powers `z ^ m i`. -/
theorem exists_section_of_quotient {α : Y → ℍ[ℝ]} {m : ι → ℕ} {g : ι → Y → ℂ}
    (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ α)
    (hαv : ∀ y, imQ (v y) * α y = α y * imQ (direction he u y))
    (hg : ∀ i, ∀ y ∈ (T i).image (T i).radius, ContinuousAt (g i) y ∧ g i y ≠ 0)
    (hαg : ∀ i, ∀ p : ℝ × ℂ, (T i).radius / 3 ≤ ‖p.2‖ → ‖p.2‖ < (T i).radius →
      α (T i p) = orbitSpinor (g i (T i p) * p.2 ^ m i)) :
    ∃ (x : Y → ℍ[ℝ]) (d : ι → ℤ) (ℓ : Y → ℂ), Continuous ℓ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x ∧
      (∀ y, imQ (v y) * x y = x y * imQ (direction he u y)) ∧
      (∀ y, (∀ i, y ∉ (T i).image (3 * (T i).radius / 4)) → ℓ y = 0 ∧ x y = α y) ∧
      ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
        x (T i p) = orbitSpinor (g i (T i p) * exp (-ℓ (T i p)) * p.2 ^ m i) ∧
        (‖p.2‖ < (T i).radius / 2 → g i (T i p) * exp (-ℓ (T i p)) =
          exp (2 * Real.pi * I * d i * p.1 / (T i).period)) := by
  have hr (i : ι) := (T i).radius_pos
  have key (i : ι) := exists_log_tube (g := (T i).pull (g i)) (T i).period_pos (hr i)
    (fun p hp => by
      refine ContinuousAt.continuousWithinAt (ContinuousAt.congr (f := fun p => g i (T i p)) ?_ ?_)
      · exact ContinuousAt.comp (g := g i) (hg i _ ⟨p, hp, rfl⟩).1
          (LinearTube.contMDiffAt hp).continuousAt
      · filter_upwards [LinearTube.eventually_lt hp] with q hq using ((T i).pull_apply hq).symm)
    (fun p hp => by
      rw [(T i).pull_apply hp]
      exact (hg i _ ⟨p, hp, rfl⟩).2) (fun t z => (T i).pull_add_period _ _ _) (fun p hp => by
      have h1 : ContDiffAt ℝ ∞ (fun p => α (T i p)) p := contMDiffAt_iff_contDiffAt.1
        (hα.contMDiffAt.comp p (LinearTube.contMDiffAt hp.2))
      have h2 : p.2 ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith [hr i]) hp.1)
      refine (((firstValue.contDiff.contDiffAt.comp p h1).mul (((contDiff_snd.pow
        (m i)).contDiffAt.inv (pow_ne_zero _ h2)))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [LinearTube.eventually_lt hp.2, (isOpen_lt continuous_const
        continuous_snd.norm).mem_nhds hp.1] with q hq hq'
      have h3 : q.2 ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith [hr i]) hq')
      rw [(T i).pull_apply hq, Function.comp_apply, hαg i q (le_of_lt hq') hq,
        Pi.inv_apply, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ h3)]
      exact Complex.ext rfl (neg_neg _).symm)
  choose d G hG hGl hG0 hGd hGs using key
  have hc (i : ι) : Continuous ((T i).extend (G i)) := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ (T i).image (T i).radius
    · obtain ⟨p, hp, rfl⟩ := hy
      have h1 : 𝓝 (T i p) ≤ Filter.map (fun q => T i q) (𝓝 p) := Filter.le_def.2 fun s hs => by
        classical
        have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => if y ∈ s then (1 : ℍ[ℝ]) else 0)
            (T i p) := by
          refine LinearTube.contMDiffAt_of_comp he hp
            ((contDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_)
          filter_upwards [Filter.mem_map.1 hs] with q hq using if_pos (show T i q ∈ s from hq)
        have h3 := mem_of_mem_nhds (Filter.mem_map.1 hs)
        have h4 : ∀ᶠ y in 𝓝 (T i p), (if y ∈ s then (1 : ℍ[ℝ]) else 0) ≠ 0 :=
          h2.continuousAt.eventually_ne (by simp [show T i p ∈ s from h3])
        filter_upwards [h4] with y hy using not_not.1 fun h => hy (if_neg h)
      have h2 : ContinuousAt (G i) p := by
        first
          | exact (hG i).continuousAt
          | exact (hG i).continuousAt (LinearTube.eventually_lt hp)
      have h3 : Tendsto ((T i).extend (G i)) (Filter.map (fun q => T i q) (𝓝 p))
          (𝓝 ((T i).extend (G i) (T i p))) := by
        rw [(T i).extend_apply (hGl i) hp]
        refine tendsto_map' (Tendsto.congr' ?_ h2.tendsto)
        filter_upwards [LinearTube.eventually_lt hp] with q hq
          using ((T i).extend_apply (hGl i) hq).symm
      exact Tendsto.mono_left h3 h1
    · have h1 : 3 * (T i).radius / 4 < (T i).radius := by linarith [hr i]
      refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
      filter_upwards [((T i).isClosed_image_le h1).isOpen_compl.mem_nhds
        fun ⟨q, hq, h⟩ => hy ⟨q, lt_of_le_of_lt hq h1, h⟩] with y' hy'
      by_cases h : y' ∈ (T i).image (T i).radius
      · obtain ⟨q, hq, rfl⟩ := h
        rw [(T i).extend_apply (hGl i) hq, hG0 i q (not_lt.1 fun h =>
          hy' ⟨q, show ‖q.2‖ ≤ _ from le_of_lt h, rfl⟩)]
      · exact ((T i).extend_eq_zero h).symm
  cases nonempty_fintype ι
  set ℓ : Y → ℂ := fun y => ∑ i, (T i).extend (G i) y
  have hℓ (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) : ℓ (T i p) = G i p :=
    sum_extend_apply hd (hGl i) hp
  obtain ⟨x, hx, hx'⟩ := exists_eq_tube hd (r := fun i => (T i).radius) (fun i => le_rfl)
    (f := fun i p => orbitSpinor ((T i).pull (g i) p * exp (-G i p) * p.2 ^ m i))
    (fun i t z => by rw [hGl, (T i).pull_add_period]) α
  have h0 (y : Y) (hy : ∀ i, y ∉ (T i).image (3 * (T i).radius / 4)) : ℓ y = 0 ∧ x y = α y := by
    by_cases hy' : ∃ i, y ∈ (T i).image (T i).radius
    · obtain ⟨i, p, hp, rfl⟩ := hy'
      have h1 : 3 * (T i).radius / 4 ≤ ‖p.2‖ := not_lt.1 fun h => hy i ⟨p, h, rfl⟩
      rw [hℓ i p hp, hx i p hp, hG0 i p h1, neg_zero, exp_zero, mul_one, (T i).pull_apply hp,
        hαg i p (by linarith [hr i]) hp]
      exact ⟨rfl, rfl⟩
    · exact ⟨Finset.sum_eq_zero fun i _ => (T i).extend_eq_zero (not_exists.1 hy' i),
        hx' y (not_exists.1 hy')⟩
  refine ⟨x, d, ℓ, ?_, fun y => ?_, fun y => ?_, h0, fun i p hp => ⟨?_, fun hp' => ?_⟩⟩
  · exact continuous_finsetSum _ fun i _ => hc i
  · by_cases hy : ∃ i, y ∈ (T i).image (T i).radius
    · obtain ⟨i, p, hp, rfl⟩ := hy
      refine LinearTube.contMDiffAt_of_comp he hp ((contDiff_orbitSpinor.contDiffAt.comp p
        (((hGs i).contDiffAt (LinearTube.eventually_lt hp)).mul
          (contDiff_snd.pow (m i)).contDiffAt)).congr_of_eventuallyEq ?_)
      filter_upwards [LinearTube.eventually_lt hp] with q hq using hx i q hq
    · refine hα.contMDiffAt.congr_of_eventuallyEq ?_
      have h1 (i : ι) : 3 * (T i).radius / 4 < (T i).radius := by linarith [hr i]
      filter_upwards [eventually_all.2 fun i => ((T i).isClosed_image_le
        (h1 i)).isOpen_compl.mem_nhds fun ⟨q, hq, h⟩ => hy ⟨i, q, lt_of_le_of_lt hq (h1 i), h⟩]
        with y' hy'
      exact (h0 y' fun i ⟨q, hq, h⟩ => hy' i ⟨q, show ‖q.2‖ ≤ _ from le_of_lt hq, h⟩).2
  · by_cases hy : ∃ i, y ∈ (T i).image (T i).radius
    · obtain ⟨i, p, hp, rfl⟩ := hy
      rw [hx i p hp, (hT i p hp).1, (hT i p hp).2, imQ_mul_orbitSpinor]
    · rw [hx' y (not_exists.1 hy), hαv]
  · rw [hx i p hp, hℓ i p hp, (T i).pull_apply hp]
  · rw [hℓ i p hp, ← (T i).pull_apply (f := g i) hp, hGd i p hp']

/-- A section with zeros on the cores only, from one with other zeros in the tubes. -/
theorem exists_isOrbitSection_of_quotient {α : Y → ℍ[ℝ]} {m : ι → ℕ} {g : ι → Y → ℂ}
    (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ α)
    (hαv : ∀ y, imQ (v y) * α y = α y * imQ (direction he u y))
    (hα0 : ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) → α y ≠ 0)
    (hg : ∀ i, ∀ y ∈ (T i).image (T i).radius, ContinuousAt (g i) y ∧ g i y ≠ 0)
    (hαg : ∀ i, ∀ p : ℝ × ℂ, (T i).radius / 3 ≤ ‖p.2‖ → ‖p.2‖ < (T i).radius →
      α (T i p) = orbitSpinor (g i (T i p) * p.2 ^ m i)) :
    ∃ (x : Y → ℍ[ℝ]) (d : ι → ℤ) (ℓ : Y → ℂ), Continuous ℓ ∧ IsOrbitSection he u v T m x ∧
      (∀ y, (∀ i, y ∉ (T i).image (T i).radius) → ℓ y = 0 ∧ x y = α y) ∧
      ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
        x (T i p) = orbitSpinor (g i (T i p) * exp (-ℓ (T i p)) * p.2 ^ m i) ∧
        (‖p.2‖ < (T i).radius / 2 → g i (T i p) * exp (-ℓ (T i p)) =
          exp (2 * Real.pi * I * d i * p.1 / (T i).period)) := by
  have hr (i : ι) := (T i).radius_pos
  obtain ⟨x, d, ℓ, hℓ, hx, hxv, hx0, hxT⟩ := exists_section_of_quotient hd hT hα hαv hg hαg
  have h0 (y : Y) (hy : ∀ i, y ∉ (T i).image (T i).radius) := hx0 y fun i => notMem_subset
    (image_mono fun q hq => lt_trans hq (show 3 * (T i).radius / 4 < (T i).radius by
      linarith [hr i])) (hy i)
  refine ⟨x, d, ℓ, hℓ, ⟨hx, hxv, fun y hy => ?_, fun i => ⟨(T i).radius / 2, d i, half_pos (hr i),
    fun p hp => ?_⟩⟩, h0, hxT⟩
  · by_cases hy' : ∃ i, y ∈ (T i).image (T i).radius
    · obtain ⟨i, p, hp, rfl⟩ := hy'
      rw [(hxT i p hp).1, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero, mul_eq_zero,
        or_iff_right (mul_ne_zero (hg i _ ⟨p, hp, rfl⟩).2 (exp_ne_zero _)), pow_eq_zero_iff'] at hy
      exact ⟨i, p.1, hy.2, congrArg (T i) (Prod.ext rfl hy.1)⟩
    · rw [(h0 y (not_exists.1 hy')).2] at hy
      exact absurd hy (hα0 y fun i => notMem_subset (image_mono fun q hq => lt_trans hq (show
        (T i).radius / 2 < (T i).radius by linarith [hr i])) (not_exists.1 hy' i))
  · have hp' := hp.trans (half_lt_self (hr i))
    rw [(hxT i p hp').1, (hxT i p hp').2 hp]

variable [CompactSpace Y] {k : ι → ℕ} {C : Set (ℝ × Y)} {σ τ : ℝ → Y → ℍ[ℝ]}
include hn hn1 hv hv1

omit hd in
/-- Two sections can be joined if their quotient at one time has a logarithm. -/
theorem exists_isSectionAt_of_log {S s₁ : ℝ} (hσ : ∀ p, IsSectionAt he u v T k C σ p)
    (hτ : ∀ s > S, ∀ y, IsSectionAt he u v T k C τ (s, y)) (hs₁ : S < s₁) {ℓ : Y → ℂ}
    (hℓ : Continuous ℓ) (h : ∀ y, sectionQuotient he u σ τ (s₁, y) = exp (ℓ y)) :
    ∃ (σ' : ℝ → Y → ℍ[ℝ]) (s₂ : ℝ), (∀ p, IsSectionAt he u v T k C σ' p) ∧
      (∀ s ≤ s₁, σ' s = σ s) ∧ ∀ s ≥ s₂, σ' s = τ s := by
  have hG := prescribesZeros_isMovingSectionAt hn hn1 (hv.comp contMDiff_snd) (fun _ => hv1)
    (fun i _ => hT i) fun p => ⟨σ, hσ p⟩
  set q := sectionQuotient he u σ τ
  have hq (p : ℝ × Y) (hp : S < p.1) : ContinuousAt q p ∧ q p ≠ 0 ∧
      σ p.1 p.2 = spinorSMul (direction he u p.2) (q p) (τ p.1 p.2) := by
    have h1 := hτ p.1 hp p.2
    exact (hG.sectionQuotient_spec hn1 (hG.isComparableAt (hσ p) h1) h1).self_of_nhds
  have hqℓ (p : ℝ × Y) (hp : S < p.1) : ContinuousAt (fun p => q p * exp (-ℓ p.2)) p :=
    (hq p hp).1.mul (hℓ.comp continuous_snd).neg.cexp.continuousAt
  have h1 : ∀ᶠ s in 𝓝 s₁, ∀ y ∈ univ, S < s ∧ q (s, y) * exp (-ℓ y) ∈ slitPlane := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    refine (continuousAt_fst.eventually (lt_mem_nhds hs₁)).and
      ((hqℓ (s₁, y) hs₁).eventually_mem (isOpen_slitPlane.mem_nhds ?_))
    rw [h, ← exp_add, add_neg_cancel, exp_zero]
    exact one_mem_slitPlane
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (3 * (s - s₁) / δ - 1)
  have hχ0 {s : ℝ} (hs : s < s₁ + δ / 3) : χ s = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one hδ).2 ?_))
    linarith
  have hχ1 {s : ℝ} (hs : s₁ + 2 * δ / 3 < s) : χ s = 1 := by
    refine Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.2 ((le_div_iff₀ hδ).2 ?_))
    linarith
  set L : ℝ × Y → ℂ := fun p => exp ((1 - χ p.1) * (ℓ p.2 + log (q p * exp (-ℓ p.2))))
  set σ₀ : ℝ → Y → ℍ[ℝ] := fun s y =>
    if s ≤ s₁ then σ s y else spinorSMul (direction he u y) (L (s, y)) (τ s y)
  have h3 (p : ℝ × Y) (hp : p.1 < s₁ + δ / 3) : σ₀ p.1 p.2 = σ p.1 p.2 := by
    by_cases hp' : p.1 ≤ s₁
    · exact if_pos hp'
    · have hp1 : S < p.1 := hs₁.trans (not_le.1 hp')
      refine (if_neg hp').trans ?_
      rw [(hq p hp1).2.2]
      congr 1
      simp only [L]
      rw [hχ0 hp, ofReal_zero, sub_zero, one_mul, exp_add, exp_log, mul_left_comm, ← exp_add,
        add_neg_cancel, exp_zero, mul_one]
      exact mul_ne_zero (hq p hp1).2.1 (exp_ne_zero _)
  have h4 (p : ℝ × Y) (hp : s₁ + 2 * δ / 3 < p.1) : L p = 1 ∧ σ₀ p.1 p.2 = τ p.1 p.2 := by
    have hL : L p = 1 := by
      simp only [L]
      rw [hχ1 hp, ofReal_one, sub_self, zero_mul, exp_zero]
    refine ⟨hL, (if_neg (by linarith)).trans ?_⟩
    rw [hL]
    simp [spinorSMul]
  have h5 (p : ℝ × Y) (hp : p.1 ≤ s₁) : IsSectionAt he u v T k C σ₀ p := by
    refine (hσ p).congr ?_
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (hp.trans_lt
      (lt_add_of_pos_right s₁ (by positivity : 0 < δ / 3))))] with q hq using h3 q hq
  have h6 (p : ℝ × Y) (hp : s₁ + 2 * δ / 3 < p.1) : IsSectionAt he u v T k C σ₀ p := by
    refine (hτ p.1 (by linarith) p.2).congr ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with q hq using (h4 q hq).2
  have hL (p : ℝ × Y) (hp : s₁ < p.1) : ContinuousAt L p := by
    by_cases hp' : s₁ + 2 * δ / 3 < p.1
    · refine continuousAt_const.congr (f := fun _ => (1 : ℂ)) ?_
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp')] with q hq
        using (h4 q hq).1.symm
    · have h7 := (h2 (y := p.1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) p.2
        (mem_univ _)).2
      refine ContinuousAt.cexp (ContinuousAt.mul ?_ ((hℓ.comp continuous_snd).continuousAt.add
        ((hqℓ p (hs₁.trans hp)).clog h7)))
      exact (continuous_const.sub (continuous_ofReal.comp (Real.smoothTransition.continuous.comp
        (by fun_prop : Continuous fun p : ℝ × Y => 3 * (p.1 - s₁) / δ - 1)))).continuousAt
  have h7 (p : ℝ × Y) : ∃ τ', IsSectionAt he u v T k C τ' p ∧ IsComparableAt he u σ₀ τ' p := by
    by_cases hp : p.1 ≤ s₁
    · exact ⟨σ₀, h5 p hp, hG.isComparableAt (h5 p hp) (h5 p hp)⟩
    · refine ⟨τ, hτ p.1 (hs₁.trans (not_le.1 hp)) p.2, L, ?_⟩
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (not_le.1 hp))] with q hq
      exact ⟨hL q hq, exp_ne_zero _, if_neg (not_le.2 hq)⟩
  obtain ⟨σ', h8, h9⟩ := hG.exists_forall (A := {p | p.1 ≤ s₁} ∪ {p | s₁ + δ ≤ p.1}) hn1 h7
    ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst))
    (fun p hp => hp.elim (h5 p) fun hp => h6 p (lt_of_lt_of_le (by linarith) hp))
  refine ⟨σ', s₁ + δ, h8, fun s hs => funext fun y => ?_, fun s hs => funext fun y => ?_⟩
  · exact (h9 (s, y) (.inl hs)).trans (if_pos hs)
  · exact (h9 (s, y) (.inr hs)).trans (h4 (s, y) (lt_of_lt_of_le (by linarith) hs)).2

/-- **The normal form at the end.** -/
theorem exists_hasPolynomialEnd {m : ι → ℕ} {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ}
    (hE : IsPolynomialEnd he u v T k C 1 c) (hσ : ∀ p, IsSectionAt he u v T k C σ p) (b : ℝ) :
    ∃ (σ' : ℝ → Y → ℍ[ℝ]) (x : Y → ℍ[ℝ]) (d : ι → ℤ), (∀ p, IsSectionAt he u v T k C σ' p) ∧
      IsOrbitSection he u v T m x ∧ HasPolynomialEnd T (m := m) 0 d x (fun _ => x) ∧
      HasPolynomialEnd T c d x σ' ∧ ∀ s ≤ b, σ' s = σ s := by
  have hr (i : ι) := (T i).radius_pos
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((hE.eventually_notMem.and
    (eventually_all.2 hE.eventually_isSectionAt)).and (eventually_ge_atTop b))
  simp only [one_mul] at hS
  set τ : ι → ℝ → Y → ℍ[ℝ] := fun i s =>
    (T i).extend fun q => orbitSpinor (endPolynomial (T i) (c i) s q)
  have hP (i : ι) (s t : ℝ) (z : ℂ) : endPolynomial (T i) (c i) s (t + (T i).period, z) =
      endPolynomial (T i) (c i) s (t, z) := by simp only [endPolynomial, hE.periodic]
  have hτ (i : ι) (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) :
      τ i s (T i p) = orbitSpinor (endPolynomial (T i) (c i) s p) :=
    (T i).extend_apply (fun t z => by rw [hP]) hp
  have hS' : S < S + 1 := lt_add_one S
  have hSτ (i : ι) {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) :
      IsSectionAt he u v T k C (τ i) (S + 1, T i p) := (hS _ hS'.le).1.2 i p hp
  have hG := prescribesZeros_isMovingSectionAt hn hn1 (hv.comp contMDiff_snd) (fun _ => hv1)
    (fun i _ => hT i) fun p => ⟨σ, hσ p⟩
  have hτσ (i : ι) {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) :=
    hG.sectionQuotient_spec hn1 (hG.isComparableAt (hσ _) (hSτ i hp)) (hSτ i hp)
  obtain ⟨x, d, ℓ, hℓ, hx, hx0, hxT⟩ := exists_isOrbitSection_of_quotient (he := he) (u := u)
    (α := σ (S + 1)) (m := m) (g := fun i y => sectionQuotient he u σ (τ i) (S + 1, y)) hd hT
    (fun y => (hσ (S + 1, y)).eventually_contMDiffAt.self_of_nhds.comp y
      (contMDiffAt_const.prodMk contMDiffAt_id))
    (fun y => (hσ (S + 1, y)).eventually_imQ_mul.self_of_nhds)
    (fun y hy h0 => ((hσ (S + 1, y)).eventually_eq_zero_iff.self_of_nhds.1 h0).elim
      ((hS _ hS'.le).1.1 y hy) fun ⟨i, t, _, ht⟩ => hy i ⟨(t, 0), by simpa using hr i, ht.symm⟩)
    (fun i _ ⟨p, hp, h⟩ => h ▸ ⟨(hτσ i hp).self_of_nhds.1.comp (by fun_prop),
      (hτσ i hp).self_of_nhds.2.1⟩)
    (fun i p hp hp' => by
      have h1 := (hτσ i hp').self_of_nhds.2.2
      dsimp only at h1
      rw [h1, (hT i p hp').2, hτ i _ p hp', spinorSMul_orbitSpinor, endPolynomial_eq_pow _ _ _ hp])
  obtain ⟨M, hM, hM0, hMT⟩ := exists_isSectionAt_end (he := he) (u := u) (v := v) (k := k) (C := C)
    hn hn1 hT hd (isOpen_Ioi (a := S)) (P := fun i => endPolynomial (T i) (c i)) hP
    (fun i s p hp => endPolynomial_eq_pow _ _ _ hp) (fun s hs => (hS s (le_of_lt hs)).1.1)
    (fun s hs => (hS s (le_of_lt hs)).1.2) hx (d := d) (fun i p hp => by
      have hp' : ‖p.2‖ < (T i).radius := hp.trans (by linarith [hr i])
      rw [(hxT i p hp').1, (hxT i p hp').2 hp])
  have hMτ (s : ℝ) (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) : M s (T i p) =
      spinorSMul (direction he u (T i p)) (sectionQuotient he u σ (τ i) (S + 1, T i p) *
        exp (-ℓ (T i p))) (τ i s (T i p)) := by
    rw [(hT i p hp).2, hτ i s p hp, spinorSMul_orbitSpinor]
    by_cases hp' : ‖p.2‖ < (T i).radius / 2
    · rw [hMT s i p hp', (hxT i p hp).2 hp']
    · rw [hM0 s _ (notMem_image hd hp (fun j => by linarith [hr j]) (not_lt.1 hp')), (hxT i p hp).1,
        endPolynomial_eq_pow _ _ _ (by linarith [hr i])]
  have hMσ (y : Y) := hG.sectionQuotient_spec hn1
    (hG.isComparableAt (hσ (S + 1, y)) (hM _ hS' y)) (hM _ hS' y)
  have hQ (y : Y) : sectionQuotient he u σ M (S + 1, y) = exp (ℓ y) := by
    by_cases hy : ∃ i, y ∈ (T i).image (T i).radius
    · obtain ⟨i, p, hp, rfl⟩ := hy
      have h1 := (hτσ i hp).self_of_nhds
      have h2 : sectionQuotient he u σ (τ i) (S + 1, T i p) =
          sectionQuotient he u σ (τ i) (S + 1, T i p) * exp (-ℓ (T i p)) *
            sectionQuotient he u σ M (S + 1, T i p) := by
        refine eq_of_spinorSMul_eq (p := (S + 1, T i p)) (g := sectionQuotient he u σ (τ i))
          (g' := fun q => sectionQuotient he u σ (τ i) (S + 1, q.2) * exp (-ℓ q.2) *
            sectionQuotient he u σ M q) hn1 h1.1 ?_ ?_ (hSτ i hp).frequently_ne_zero
        · refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (hMσ _).self_of_nhds.1
          · exact ContinuousAt.comp (x := (S + 1, T i p)) (g := sectionQuotient he u σ (τ i))
              (f := fun q : ℝ × Y => (S + 1, q.2)) h1.1 (by fun_prop)
          · exact (hℓ.comp continuous_snd).neg.cexp.continuousAt
        · filter_upwards [hτσ i hp, hMσ (T i p), continuousAt_snd.eventually_mem
            (((T i).isOpen_image he le_rfl).mem_nhds ⟨p, hp, rfl⟩)]
            with ⟨s, y⟩ h2 h3 ⟨q, hq, (h : T i q = y)⟩
          subst h
          rw [← h2.2.2, h3.2.2, hMτ s i q hq, spinorSMul_spinorSMul (sum_sq_direction hn1 _)]
      rw [mul_assoc, left_eq_mul₀ h1.2.1, exp_neg, inv_mul_eq_one₀ (exp_ne_zero _)] at h2
      exact h2.symm
    · simp only [not_exists] at hy
      have hy' (i : ι) : y ∉ (T i).image ((T i).radius / 2) := fun h => hy i
        (image_mono (fun q hq => lt_trans hq (show (T i).radius / 2 < (T i).radius by
          linarith [hr i])) h)
      have h1 := (hMσ y).self_of_nhds.2.2
      dsimp only at h1
      rw [hM0 _ y hy', ← (hx0 y hy).2] at h1
      have h2 : x y ≠ 0 := fun h => by
        obtain ⟨i, t, -, ht⟩ := hx.exists_eq y h
        exact hy i ⟨(t, 0), by simpa using hr i, ht.symm⟩
      have h3 : spinorSMul (direction he u y) (sectionQuotient he u σ M (S + 1, y) - 1) (x y) =
          0 := by
        rw [Cylinder.spinorSMul_sub_left, ← h1]
        simp [spinorSMul]
      rw [← norm_eq_zero, Cylinder.norm_spinorSMul_eq (sum_sq_direction hn1 y), mul_eq_zero,
        norm_eq_zero, norm_eq_zero, or_iff_left h2, sub_eq_zero] at h3
      rw [h3, (hx0 y hy).1, exp_zero]
  obtain ⟨σ', s₂, h1, h2, h3⟩ := exists_isSectionAt_of_log hn hn1 hv hv1 hT hσ hM hS' hℓ hQ
  refine ⟨σ', x, d, h1, hx, ⟨.of_forall fun s y _ => rfl, fun i => .of_forall fun s p hp => ?_⟩,
    ⟨?_, fun i => ?_⟩, fun s hs => h2 s ?_⟩
  · have hp' : ‖p.2‖ < (T i).radius := hp.trans (by linarith [hr i])
    simp only [(hxT i p hp').1, (hxT i p hp').2 hp, endPolynomial, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, smul_zero, add_zero]
  · filter_upwards [eventually_ge_atTop s₂] with s hs y hy
    rw [h3 s hs, hM0 s y hy]
  · filter_upwards [eventually_ge_atTop s₂] with s hs p hp
    rw [h3 s hs, hMT s i p hp]
  · linarith [(hS S le_rfl).2]

/-- **The section of a current** with polynomial ends that continues a given section at the negative
end. -/
theorem exists_isSectionAt_of_isPolynomialEnd (hC : ∀ p, ∃ τ, IsSectionAt he u v T k C τ p)
    {m m' : ι → ℕ} {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {c' : (i : ι) → Fin (m' i) → ℝ × ℝ → ℂ}
    (h : IsPolynomialEnd he u v T k C (-1) c) (h' : IsPolynomialEnd he u v T k C 1 c')
    {x : Y → ℍ[ℝ]} {d : ι → ℤ} (hx : IsOrbitSection he u v T m x)
    (hx' : HasPolynomialEnd T (m := m) 0 d x fun _ => x) :
    ∃ (σ : ℝ → Y → ℍ[ℝ]) (x' : Y → ℍ[ℝ]) (d' : ι → ℤ), (∀ p, IsSectionAt he u v T k C σ p) ∧
      IsOrbitSection he u v T m' x' ∧ HasPolynomialEnd T (m := m') 0 d' x' (fun _ => x') ∧
      HasPolynomialEnd T c d x (fun s => σ (-s)) ∧ HasPolynomialEnd T c' d' x' σ := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (h.eventually_notMem.and
    (eventually_all.2 h.eventually_isSectionAt))
  have hS' {s : ℝ} (hs : s < -S) := hS (-s) (by linarith)
  simp only [neg_one_mul, neg_neg] at hS'
  obtain ⟨M, hM, hM0, hMT⟩ := exists_isSectionAt_end (he := he) (u := u) (v := v) (k := k) (C := C)
    hn hn1 hT hd (isOpen_Iio (a := -S)) (P := fun i s => endPolynomial (T i) (c i) (-s))
    (fun i s t z => by simp only [endPolynomial, h.periodic])
    (fun i s p hp => endPolynomial_eq_pow _ _ _ hp) (fun s hs => (hS' hs).1)
    (fun s hs => (hS' hs).2) hx (d := d) (fun i p hp => by
      obtain ⟨s, hs⟩ := (hx'.eventually_eq_tube i).exists
      rw [hs p hp]
      simp only [endPolynomial, Pi.zero_apply, zero_mul, Finset.sum_const_zero, smul_zero,
        add_zero])
  have hG := prescribesZeros_isMovingSectionAt hn hn1 (hv.comp contMDiff_snd) (fun _ => hv1)
    (fun i _ => hT i) hC
  obtain ⟨σ₁, h1, h2⟩ := hG.exists_isComparableAt hn1 (a := -S - 1) (σ := M) fun p hp => by
    have h1 := hM p.1 (show p.1 < -S by linarith) p.2
    exact ⟨M, h1, hG.isComparableAt h1 h1⟩
  obtain ⟨σ₂, h3, h4⟩ := hG.exists_forall hn1 h1 (A := {p | p.1 ≤ -S - 2})
    (isClosed_le continuous_fst continuous_const) fun p hp => by
      refine (hM p.1 (show p.1 < -S by linarith [show p.1 ≤ -S - 2 from hp]) p.2).congr ?_
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (show p.1 < -S - 1 by
        linarith [show p.1 ≤ -S - 2 from hp]))] with q hq
      rw [h2 q.1 (le_of_lt hq)]
  obtain ⟨σ, x', d', h5, h6, h7, h8, h9⟩ := exists_hasPolynomialEnd hn hn1 hv hv1 hd hT h' h3
    (-S - 2)
  have h10 {s : ℝ} (hs : S + 2 ≤ s) (y : Y) : σ (-s) y = M (-s) y := by
    rw [h9 _ (by linarith), h4 (-s, y) (show -s ≤ -S - 2 by linarith), h2 _ (by linarith)]
  refine ⟨σ, x', d', h5, h6, h7, ⟨?_, fun i => ?_⟩, h8⟩
  · filter_upwards [eventually_ge_atTop (S + 2)] with s hs y hy
    rw [h10 hs, hM0 _ y hy]
  · filter_upwards [eventually_ge_atTop (S + 2)] with s hs p hp
    rw [h10 hs, hMT _ i p hp, neg_neg]

end SeibergWitten.VortexSurface
