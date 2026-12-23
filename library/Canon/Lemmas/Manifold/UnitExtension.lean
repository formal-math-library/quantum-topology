/-
Maps from tubes in a three-manifold to the unit quaternions.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TubeFunctions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Extension of maps to the unit quaternions

A smooth map from a tube around a closed curve to the unit quaternions misses a point on the curve,
so it can be changed far from the curve into a constant.  Hence maps from disjoint tubes extend to
the manifold, and the extension is homotopic to a constant.

## Main results

* `EmbeddedContact.Flat.exists_unit_homotopy`: maps from disjoint tubes extend, with a homotopy.
* `EmbeddedContact.Flat.exists_unit_eq`: the extension alone.
-/

open Filter Module Set Topology
open scoped ContDiff Manifold Quaternion

namespace EmbeddedContact.Flat

/-- The segment between two unit quaternions that are not opposite does not meet zero. -/
private theorem smul_add_smul_ne_zero {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ -b)
    (s : ℝ) : (1 - s) • a + s • b ≠ 0 := by
  intro h
  have h1 : (1 - s) • a = -(s • b) := eq_neg_of_add_eq_zero_left h
  have h2 := congrArg norm h1
  rw [norm_neg, norm_smul, norm_smul, ha, hb, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_eq_abs] at h2
  obtain h2 | h2 := h2
  · rw [h2, ← smul_neg] at h1
    exact hab (smul_right_injective _ (by linarith : s ≠ 0) h1)
  · linarith

/-- A smooth curve misses a unit quaternion. -/
private theorem exists_forall_ne {γ : ℝ → ℍ[ℝ]} (hγ : ContDiff ℝ 1 γ) :
    ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ c ≠ -1 ∧ ∀ t, γ t ≠ -c := by
  have h1 : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 • γ p.2 :=
    contDiff_fst.smul (hγ.comp contDiff_snd)
  have h2 := h1.dense_compl_range_of_finrank_lt_finrank (by
    rw [finrank_prod, Quaternion.finrank_eq_four]
    simp)
  obtain ⟨q, hq, hq'⟩ := h2.exists_mem_open (isOpen_ne_fun Quaternion.continuous_imI
    (continuous_const (y := (0 : ℝ)))) ⟨⟨0, 1, 0, 0⟩, one_ne_zero⟩
  have hq0 : ‖q‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    rintro rfl
    exact hq' rfl
  refine ⟨-(‖q‖⁻¹ • q), ?_, fun h => ?_, fun t h => hq ⟨(‖q‖, t), ?_⟩⟩
  · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hq0]
  · have h3 := congrArg QuaternionAlgebra.imI h
    simp only [Quaternion.imI_neg, Quaternion.imI_smul, Quaternion.imI_one, neg_zero,
      neg_eq_zero, smul_eq_mul, mul_eq_zero, inv_eq_zero, hq0, false_or] at h3
    exact hq' h3
  · simp only [h, neg_neg, smul_smul, mul_inv_cancel₀ hq0, one_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

section Extension

variable [T2Space M] {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} (hT : ∀ i, 0 < T i)
  (hρ : ∀ i, 0 < ρ i) (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Ψ i) {p | ‖p.2‖ < ρ i})
  (hb : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < ρ i →
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p))
  (hi : ∀ i, ∀ p q : ℝ × ℂ, ‖p.2‖ < ρ i → ‖q.2‖ < ρ i →
    (Ψ i p = Ψ i q ↔ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k * T i))
  (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
  {g : ι → ℝ × ℂ → ℍ[ℝ]} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) {p | ‖p.2‖ < ρ i})
  (hp : ∀ i t z, g i (t + T i, z) = g i (t, z)) (h1 : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < ρ i → ‖g i p‖ = 1)
include hT hρ hΨ hb hi hd hg hp h1

/-- **Maps from disjoint tubes to the unit quaternions extend**, with a homotopy to the constant
map. Off the tubes they are constant. -/
theorem exists_unit_homotopy :
    ∃ (K : ℝ × M → ℍ[ℝ]) (d : ℝ), 0 < d ∧ ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ K ∧
      (∀ p, ‖K p‖ = 1) ∧ (∀ x, K (0, x) = 1) ∧
      (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < d → K (1, Ψ i p) = g i p) ∧
      ∀ s x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < ρ i}) → K (s, x) = 1 := by
  have := Fintype.ofFinite ι
  have hopen (i : ι) : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ i} := isOpen_lt (by fun_prop) continuous_const
  choose c hc hc1 hgc using fun i => exists_forall_ne (γ := fun t => g i (t, 0))
    (contDiff_iff_contDiffAt.2 fun t => (((hg i).contDiffAt ((hopen i).mem_nhds (by
      simpa using hρ i))).comp t (contDiff_id.prodMk contDiff_const).contDiffAt).of_le (by simp))
  have hd' : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t, g i (t, z) ≠ -c i := by
    intro i
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc 0 (T i), g i (t, z) ≠ -c i :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
        (ContinuousAt.comp (f := Prod.swap) (x := ((0 : ℂ), t)) ((hg i).contDiffAt
          ((hopen i).mem_nhds (by simpa using hρ i))).continuousAt
            continuous_swap.continuousAt).eventually_ne (hgc i t)
    filter_upwards [h2] with z hz t
    have h3 : Function.Periodic (fun t => g i (t, z)) (T i) := fun t => hp i t z
    obtain ⟨s, hs, h4⟩ := h3.exists_mem_Ico₀ (hT i) t
    exact fun h => hz s (Ico_subset_Icc_self hs) (h4.symm.trans h)
  choose ε hε hεc using fun i => Metric.eventually_nhds_iff.1 (hd' i)
  obtain ⟨d, hd', hd0 : 0 < d⟩ := ((eventually_all.2 fun i => Ioo_mem_nhdsGT (half_pos
    (lt_min (hρ i) (hε i)))).and self_mem_nhdsWithin).exists
  replace hd' (i : ι) : 2 * d < ρ i ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < 2 * d → g i p ≠ -c i := by
    obtain ⟨h2, h3⟩ := lt_min_iff.1 ((lt_div_iff₀' two_pos).1 (hd' i).2)
    exact ⟨h2, fun p hp => hεc i (by simpa using hp.trans h3) p.1⟩
  let θ (k : ℝ) (p : ℝ × ℂ) : ℝ := 1 - Real.smoothTransition (‖p.2‖ ^ 2 / d ^ 2 - k)
  have hθ (k : ℝ) : ContDiff ℝ ∞ (θ k) := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((((contDiff_norm_sq ℝ).comp contDiff_snd).div_const _).sub contDiff_const))
  have hθ1 (k : ℝ) (p : ℝ × ℂ) (h : ‖p.2‖ ^ 2 ≤ k * d ^ 2) : θ k p = 1 := by
    simp only [θ, sub_eq_self]
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_iff₀ (by positivity)).2 h))
  have hθ0 (k : ℝ) (p : ℝ × ℂ) (h : (1 + k) * d ^ 2 ≤ ‖p.2‖ ^ 2) : θ k p = 0 := by
    simp only [θ, sub_eq_zero]
    exact (Real.smoothTransition.one_of_one_le
      (le_sub_iff_add_le.2 ((le_div_iff₀ (by positivity)).2 h))).symm
  choose F hF hF' hF0 using fun i => exists_contMDiff_of_periodic (hT i) (hd' i).1 (hΨ i)
    (fun p hp => hb i p (hp.trans_lt (hd' i).1)) (hi i)
    (f := fun p => (θ 1 p • g i p, θ 1 p, θ 2 p))
    (((hθ 1).contDiffOn.smul (hg i)).prodMk ((hθ 1).prodMk (hθ 2)).contDiffOn)
    (fun t z => by simp only [θ, hp]) fun p hp => by
      rw [hθ0 1 p (by nlinarith), hθ0 2 p (by nlinarith), zero_smul, Prod.mk_zero_zero,
        Prod.mk_zero_zero]
  let χ (k s : ℝ) : ℝ := Real.smoothTransition (2 * s - k)
  have hχ (k : ℝ) : ContDiff ℝ ∞ (χ k) := Real.smoothTransition.contDiff.comp (by fun_prop)
  let u (i : ι) (q : ℝ × ℍ[ℝ] × ℝ × ℝ) : ℍ[ℝ] := χ 1 q.1 • q.2.1 + (1 - χ 1 q.1 * q.2.2.1) •
    ((χ 0 q.1 * q.2.2.2) • c i + (1 - χ 0 q.1 * q.2.2.2) • 1)
  have hu (i : ι) : ContDiff ℝ ∞ (u i) := by
    have h2 (k : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℍ[ℝ] × ℝ × ℝ => χ k q.1 := (hχ k).comp contDiff_fst
    fun_prop
  let w (q : ℝ × M) : ℍ[ℝ] := 1 + ∑ i, (u i (q.1, F i q.2) - 1)
  have hw : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ w :=
    contMDiff_const.add (contMDiff_finsetSum fun i _ => ((hu i).sub contDiff_const).contMDiff.comp
      (contMDiff_fst.prodMk_space ((hF i).comp contMDiff_snd)))
  have hu0 (i : ι) (s : ℝ) (x : M) (hx : x ∉ Ψ i '' {p | ‖p.2‖ ≤ 2 * d}) : u i (s, F i x) = 1 := by
    simp [u, hF0 i x hx]
  have hwi (i : ι) (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ i) : w (s, Ψ i p) =
      (χ 1 s * θ 1 p) • g i p + (1 - χ 1 s * θ 1 p) •
        ((χ 0 s * θ 2 p) • c i + (1 - χ 0 s * θ 2 p) • 1) := by
    simp only [w]
    rw [Finset.sum_eq_single i, add_sub_cancel, hF' i p hp]
    · simp only [u, smul_smul]
    · intro j _ hj
      refine sub_eq_zero.2 (hu0 j s _ fun ⟨q, hq, h2⟩ => ?_)
      exact (hd hj).le_bot ⟨⟨q, (mem_ofPred.1 hq).trans_lt (hd' j).1, rfl⟩, h2 ▸ ⟨p, hp, rfl⟩⟩
    · exact fun h => absurd (Finset.mem_univ i) h
  have hw1 (s : ℝ) (x : M) (hx : ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < ρ i}) : w (s, x) = 1 := by
    simp only [w]
    rw [Finset.sum_eq_zero, add_zero]
    exact fun i _ => sub_eq_zero.2 (hu0 i s x fun ⟨p, hp, hpx⟩ =>
      hx i ⟨p, (mem_ofPred.1 hp).trans_lt (hd' i).1, hpx⟩)
  have hw0 (q : ℝ × M) : w q ≠ 0 := by
    by_cases hx : ∀ i, q.2 ∉ Ψ i '' {p | ‖p.2‖ < ρ i}
    · exact (hw1 q.1 q.2 hx).trans_ne one_ne_zero
    push Not at hx
    obtain ⟨i, p, hp, hpx⟩ := hx
    rw [← Prod.mk.eta (p := q), ← hpx, hwi i _ p hp]
    by_cases h2 : χ 1 q.1 * θ 1 p = 0
    · rw [h2, zero_smul, zero_add, sub_zero, one_smul, add_comm]
      exact smul_add_smul_ne_zero norm_one (hc i) (fun h3 => hc1 i (neg_eq_iff_eq_neg.1 h3.symm)) _
    · obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h2
      have h5 : ‖p.2‖ ^ 2 < 2 * d ^ 2 := by
        by_contra! h5
        exact h4 (hθ0 1 p (by linarith))
      have h6 : χ 0 q.1 = 1 := by
        refine Real.smoothTransition.one_of_one_le ?_
        by_contra! h6
        exact h3 (Real.smoothTransition.zero_of_nonpos (by linarith))
      rw [h6, hθ1 2 p h5.le, mul_one, sub_self, zero_smul, add_zero, one_smul, add_comm]
      exact smul_add_smul_ne_zero (hc i) (h1 i p hp) (fun h7 => (hd' i).2 p
        (lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith)) (neg_eq_iff_eq_neg.1 h7.symm)) _
  refine ⟨fun q => ‖w q‖⁻¹ • w q, d, hd0, ?_, fun q => ?_, fun x => ?_, fun i p hp => ?_,
    fun s x hx => ?_⟩
  · exact fun q => (((contDiffAt_norm ℝ (hw0 q)).inv (norm_ne_zero_iff.2 (hw0 q))).smul
      contDiffAt_id).contMDiffAt.comp q (hw q)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 q))]
  · have h2 (k : ℝ) (hk : 0 ≤ k) : χ k 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simpa)
    have h3 : w (0, x) = 1 := by simp [w, u, h2]
    simp only [h3, norm_one, inv_one, one_smul]
  · have h2 : ‖p.2‖ < ρ i := by linarith [(hd' i).1]
    have h3 : χ 1 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h4 : w (1, Ψ i p) = g i p := by
      rw [hwi i 1 p h2, h3, hθ1 1 p (by nlinarith [norm_nonneg p.2]), mul_one, one_smul, sub_self,
        zero_smul, add_zero]
    simp only [h4, h1 i p h2, inv_one, one_smul]
  · simp only [hw1 s x hx, norm_one, inv_one, one_smul]

/-- **Maps from disjoint tubes to the unit quaternions extend.** -/
theorem exists_unit_eq :
    ∃ (G : M → ℍ[ℝ]) (d : ℝ), 0 < d ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧ (∀ x, ‖G x‖ = 1) ∧
      (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < d → G (Ψ i p) = g i p) ∧
      ∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < ρ i}) → G x = 1 := by
  obtain ⟨K, d, hd0, hK, hK1, -, h2, h3⟩ := exists_unit_homotopy hT hρ hΨ hb hi hd hg hp h1
  exact ⟨fun x => K (1, x), d, hd0, hK.comp (contMDiff_const.prodMk contMDiff_id), fun x => hK1 _,
    h2, h3 1⟩

end Extension

end EmbeddedContact.Flat
