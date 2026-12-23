/-
Radial pushes of solid tori towards their cores.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ScaledTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMotion
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Radial pushes of tubes

A diffeomorphism isotopic to the identity shrinks the unit discs of disjoint tubes by a positive
factor as small as wanted.  So a field which has a given form on thin tubes is homotopic to one
which has it on the unit tubes.

## Main results

* `Canon.IsTubeSystem.exists_radial_push`: the diffeomorphism.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff NNReal

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {n : ℕ}
  {σ : Fin n → ℝ × ℂ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Radial displacements of the fibres of disjoint tubes give a map isotopic to the identity and
a homotopy to it off the cores. -/
private theorem IsTubeSystem.exists_radial_shift (hσ : IsTubeSystem σ) {d : ℝ × ℂ → ℂ}
    (hdc : ContDiff ℝ ∞ d) (hdp : ∀ t z, d (t + 1, z) = d (t, z))
    (hd0 : ∀ q : ℝ × ℂ, 1 ≤ ‖q.2‖ → d q = 0)
    (hdL : ∀ t, LipschitzWith (3 / 4) fun z => d (t, z))
    (hcore : ∀ (s : unitInterval) (q : ℝ × ℂ), q.2 ≠ 0 → q.2 + (s : ℝ) • d q ≠ 0) :
    ∃ (h : M → M) (F : C(unitInterval × M, M)), IsIsotopicToIdIn (𝓡 3) univ h ∧
      (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = h x) ∧
      (∀ s x, (∀ i t, σ i (t, 0) ≠ x) → ∀ i t, σ i (t, 0) ≠ F (s, x)) ∧
      ∀ i q, h (σ i q) = σ i (fibreShift d q) := by
  classical
  have hσ' : ∀ i p q, σ i p = σ i q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := fun i p q e =>
    ⟨(hσ.eq_imp i i p q e).2.1.symm, (hσ.eq_imp i i p q e).2.2⟩
  choose H₁ hH₁ hf₁ hx₁ using fun i => exists_isIsotopicToIdIn_fibreShift_single
    (fun p => hσ.isLocalDiffeomorph i p) (hσ.periodic i) (hσ' i) hdc hdp hd0 hdL
  choose G hG0 hG hGx using fun i => exists_homotopy_fibreShift_single
    (fun p => hσ.isLocalDiffeomorph i p) (hσ.periodic i) (hσ' i) hdc.continuous hdp hd0 hdL
  have hG1 : ∀ i x, G i (1, x) = H₁ i x := fun i x => by
    by_cases hx : x ∈ σ i '' {q | ‖q.2‖ < 1}
    · obtain ⟨q, -, rfl⟩ := hx
      simp [hG, hf₁]
    · rw [hGx i 1 x hx, hx₁ i x hx]
  have hGc : ∀ i s x, (∀ j t, σ j (t, 0) ≠ x) → ∀ j t, σ j (t, 0) ≠ G i (s, x) := by
    intro i s x hx j t e
    by_cases hxi : x ∈ σ i '' {q | ‖q.2‖ < 1}
    · obtain ⟨q, -, rfl⟩ := hxi
      rw [hG] at e
      refine hcore s q (fun hq => hx i q.1 (congrArg (σ i) (Prod.ext rfl hq.symm))) ?_
      exact (hσ.eq_imp _ _ _ _ e).2.1.symm
    · rw [hGx i s x hxi] at e
      exact hx j t e
  suffices ∀ S : Finset (Fin n), ∃ (h : M → M) (F : C(unitInterval × M, M)),
      IsIsotopicToIdIn (𝓡 3) univ h ∧ (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = h x) ∧
      (∀ s x, (∀ i t, σ i (t, 0) ≠ x) → ∀ i t, σ i (t, 0) ≠ F (s, x)) ∧
      (∀ i ∈ S, ∀ q, h (σ i q) = σ i (fibreShift d q)) ∧
      ∀ x, (∀ i ∈ S, ∀ q, ‖q.2‖ < 1 → σ i q ≠ x) → h x = x by
    obtain ⟨h, F, h1, h2, h3, h4, h5, -⟩ := this Finset.univ
    exact ⟨h, F, h1, h2, h3, h4, fun i => h5 i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨id, ContinuousMap.snd, IsIsotopicToIdIn.id, fun _ => rfl, fun _ => rfl,
      fun _ _ hx => hx, fun i hi => absurd hi (by simp), fun _ _ => rfl⟩
  | insert a S ha ih =>
    obtain ⟨h, F, hh, hF0, hF1, hFc, hf, hx⟩ := ih
    refine ⟨H₁ a ∘ h, (G a).comp (ContinuousMap.fst.prodMk F),
      ((hH₁ a).mono (subset_univ _)).comp hh, fun x => ?_, fun x => ?_,
      fun s x hc => hGc a s _ (hFc s x hc), fun i hi q => ?_, fun x hxs => ?_⟩
    · simp [hF0, hG0]
    · simp [hF1, hG1]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [comp_apply,
          hx _ fun j hj r _ e => ha (by obtain ⟨rfl, -⟩ := hσ.eq_imp _ _ _ _ e; exact hj), hf₁]
      · rw [comp_apply, hf i hi, hx₁ a _ ?_]
        rintro ⟨r, -, e⟩
        exact ha ((hσ.eq_imp _ _ _ _ e).1 ▸ hi)
    · rw [comp_apply, hx x fun i hi => hxs i (Finset.mem_insert_of_mem hi), hx₁ a x]
      rintro ⟨r, hr, e⟩
      exact hxs a (Finset.mem_insert_self a S) r hr e

/-- One push: the unit discs shrink by a factor less than one. -/
private theorem IsTubeSystem.exists_push_step (hσ : IsTubeSystem σ) :
    ∃ (b : ℝ) (h : M → M) (F : C(unitInterval × M, M)), 0 < b ∧ b < 1 ∧
      IsIsotopicToIdIn (𝓡 3) univ h ∧ (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = h x) ∧
      (∀ s x, (∀ i t, σ i (t, 0) ≠ x) → ∀ i t, σ i (t, 0) ≠ F (s, x)) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → h (σ i p) = σ i (p.1, b • p.2) := by
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  set f : ℂ → ℂ := fun z => Real.smoothTransition (2 - 4 * ‖z‖ ^ 2) • z with hf
  have hfs : ContDiff ℝ ∞ f :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))).smul contDiff_id
  have hf0 : ∀ z : ℂ, 1 ≤ ‖z‖ → f z = 0 := fun z hz => by
    simp only [hf]
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_smul]
  obtain ⟨K, hK⟩ := (hfs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz =>
      hf0 z (le_of_lt (by simpa using hz))) one_ne_zero
  obtain ⟨a, ha, ha1, haK⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a * K ≤ 3 / 4 :=
    ⟨1 / (2 * ((K : ℝ) + 1)), by positivity,
      by rw [div_lt_one (by positivity)]; linarith [K.coe_nonneg],
      by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [K.coe_nonneg]⟩
  have hs := hσ.scale h4
  obtain ⟨h, F, hh, hF0, hF1, hFc, hhσ⟩ := hs.exists_radial_shift
    (d := fun q : ℝ × ℂ => -(a • f q.2))
    ((contDiff_const (c := a)).smul (hfs.comp contDiff_snd)).neg (fun _ _ => rfl)
    (fun q hq => by simp [hf0 q.2 hq]) (fun t => LipschitzWith.of_dist_le_mul fun x y => by
      have h1 := hK.dist_le_mul x y
      rw [dist_neg_neg, dist_smul₀, Real.norm_of_nonneg ha.le]
      push_cast
      calc a * dist (f x) (f y) ≤ a * (K * dist x y) := mul_le_mul_of_nonneg_left h1 ha.le
        _ ≤ 3 / 4 * dist x y := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right haK dist_nonneg)
    (fun s q hq h0 => by
      simp only [hf, smul_neg, smul_smul, ← sub_eq_add_neg] at h0
      rw [sub_eq_zero] at h0
      have hk : (s : ℝ) * (a * Real.smoothTransition (2 - 4 * ‖q.2‖ ^ 2)) < 1 :=
        lt_of_le_of_lt ((mul_le_of_le_one_left (mul_nonneg ha.le
          (Real.smoothTransition.nonneg _)) s.2.2).trans
            (mul_le_of_le_one_right ha.le (Real.smoothTransition.le_one _))) ha1
      exact hk.ne (smul_left_injective ℝ hq (h0.symm.trans (one_smul ℝ q.2).symm)))
  have hcores : ∀ x, (∀ i t, σ i (t, 0) ≠ x) ↔ ∀ i t, (σ i ∘ tubeScale 4) (t, 0) ≠ x := fun x => by
    simp
  refine ⟨1 - a, h, F, by linarith, by linarith, hh, hF0, hF1,
    fun s x hx => (hcores _).2 (hFc s x ((hcores x).1 hx)), fun i p hp => ?_⟩
  have hz : ‖(4 : ℝ)⁻¹ • p.2‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have key := hhσ i (p.1, (4 : ℝ)⁻¹ • p.2)
  simp only [comp_apply, fibreShift, tubeScale_apply, smul_inv_smul₀ h4] at key
  rw [key]
  simp only [hf]
  rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg ((4 : ℝ)⁻¹ • p.2)]),
    one_smul, smul_add, smul_neg, smul_comm (4 : ℝ) a, smul_inv_smul₀ h4, sub_smul, one_smul,
    ← sub_eq_add_neg]

/-- **Disjoint tubes shrink into arbitrarily thin ones by an isotopy**, through maps which keep
the points off the cores there. -/
theorem IsTubeSystem.exists_radial_push (hσ : IsTubeSystem σ) {c : ℝ} (hc : 0 < c) :
    ∃ (c' : ℝ) (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (F : C(unitInterval × M, M)), 0 < c' ∧ c' ≤ c ∧ c' ≤ 1 ∧
      IsIsotopicToIdIn (𝓡 3) univ φ ∧ (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = φ x) ∧
      (∀ s x, (∀ i t, σ i (t, 0) ≠ x) → ∀ i t, σ i (t, 0) ≠ F (s, x)) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → φ (σ i p) = σ i (p.1, c' • p.2) := by
  obtain ⟨b, h, F, hb, hb1, hh, hF0, hF1, hFc, hhσ⟩ := hσ.exists_push_step
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hc hb1
  have hit : ∀ N : ℕ, ∃ F' : C(unitInterval × M, M), IsIsotopicToIdIn (𝓡 3) univ (h^[N]) ∧
      (∀ x, F' (0, x) = x) ∧ (∀ x, F' (1, x) = h^[N] x) ∧
      (∀ s x, (∀ i t, σ i (t, 0) ≠ x) → ∀ i t, σ i (t, 0) ≠ F' (s, x)) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → h^[N] (σ i p) = σ i (p.1, b ^ N • p.2) := fun N => by
    induction N with
    | zero => exact ⟨ContinuousMap.snd, IsIsotopicToIdIn.id, fun _ => rfl, fun _ => rfl,
        fun _ _ hx => hx, fun i p _ => by simp⟩
    | succ N ih =>
      obtain ⟨F', h1, h2, h3, h4, h5⟩ := ih
      refine ⟨F.comp (ContinuousMap.fst.prodMk F'), Function.iterate_succ' h N ▸ hh.comp h1,
        fun x => by simp [h2, hF0], fun x => by simp [h3, hF1, Function.iterate_succ_apply'],
        fun s x hx => hFc s _ (h4 s x hx), fun i p hp => ?_⟩
      have hn : ‖b ^ N • p.2‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_one₀ (pow_le_one₀ hb.le hb1.le) (norm_nonneg _) hp
      rw [Function.iterate_succ_apply', h5 i p hp, hhσ i _ hn, smul_smul, pow_succ']
  obtain ⟨F', h1, h2, h3, h4, h5⟩ := hit N
  obtain ⟨φ, hφ⟩ := h1.exists_diffeomorph
  exact ⟨b ^ N, φ, F', pow_pos hb N, hN.le, pow_le_one₀ hb.le hb1.le, hφ ▸ h1, h2,
    fun x => (h3 x).trans (congrFun hφ x).symm, h4,
    fun i p hp => (congrFun hφ _).trans (h5 i p hp)⟩

end Canon

end
