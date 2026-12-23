/-
The compact piece of the zeros with bounded harmonic coordinates along a family of frames.
-/
import Canon.Lemmas.SeibergWitten.Compactness.Poincare
import Canon.Lemmas.SeibergWitten.Compactness.ZeroSet
import Canon.Lemmas.SeibergWitten.MonopoleMap.Map

/-!
# The compact piece

Along a smooth family of frames the monopoles with one-form co-closed in the fixed frame and
with bounded coordinates, for coordinates which separate the harmonic forms, are bounded in
`L²_1` by the a priori bound and the inequality of Poincaré.  So the zeros of the transported
equations with these properties over a compact set of parameters form a compact set.

## Main results

* `SeibergWitten.exists_bound_configuration_of_coordinates`: the bound.
* `SeibergWitten.exists_bound_perturbation`: the perturbation read in the frames of the family.
* `SeibergWitten.isCompact_monopoleFamily_zeros_of_coordinates`: the compact piece.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten

/-- The value of a two-form on two combinations of a frame, in its three components. -/
theorem twoForm_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (η : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → V) (r s : Fin 3 → ℝ) :
    η ![∑ a, r a • v a, ∑ b, s b • v b] = ∑ l : Fin 3,
      (r (l + 1) * s (l + 2) - r (l + 2) * s (l + 1)) * η ![v (l + 1), v (l + 2)] := by
  have hswap : ∀ p w : V, η ![p, w] = -η ![w, p] := fun p w => by
    have := η.toAlternatingMap.map_swap ![w, p] (show (0 : Fin 2) ≠ 1 by decide)
    have hsw : (![w, p] : Fin 2 → V) ∘ Equiv.swap 0 1 = ![p, w] := by
      funext i; fin_cases i <;> simp
    rw [hsw] at this
    exact this
  have hdiag : ∀ p : V, η ![p, p] = 0 := fun p => by linarith [hswap p p]
  rw [alternatingForm_sum_sum]
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, zero_add, e11, e12, e21, e22, hdiag, hswap (v 1) (v 0),
    hswap (v 0) (v 2), hswap (v 2) (v 1)]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [T2Space M] in
/-- An integral for the volume of another frame, by a bound on the ratio. -/
theorem integral_le_mul_integral_of_frameRatio_le {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {C : ℝ}
    (hC : ∀ x, frameRatio he e' x ≤ C) {g : M → ℝ} (hg : Integrable g (frameVolume e))
    (hg0 : ∀ x, 0 ≤ g x) :
    Integrable g (frameVolume e') ∧
      ∫ x, g x ∂frameVolume e' ≤ C * ∫ x, g x ∂frameVolume e := by
  have hi : Integrable (fun x => frameRatio he e' x • g x) (frameVolume e) := by
    refine (hg.const_mul C).mono'
      ((contMDiff_frameRatio he he').continuous.aestronglyMeasurable.smul
        hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (frameRatio_pos he he' x).le (hg0 x))]
    exact mul_le_mul_of_nonneg_right (hC x) (hg0 x)
  refine ⟨(integrable_frameVolume_iff_frameRatio_smul he he').2 hi, ?_⟩
  rw [integral_frameVolume_eq_integral_frameRatio_smul he he', ← integral_const_mul]
  exact integral_mono hi (hg.const_mul C) fun x => mul_le_mul_of_nonneg_right (hC x) (hg0 x)

variable {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)

include he' in
omit [T2Space M] in
/-- A perturbation read in the frames of a family is bounded in square mean by its components in
the fixed frame. -/
theorem exists_bound_perturbation
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j) {S : Set ℝ} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e)) →
      (∀ k : Fin 3, MemLp (fun x => η x ![e' t (k + 1) x, e' t (k + 2) x]) 2
        (frameVolume (e' t))) ∧
      ∫ x, ∑ k : Fin 3, η x ![e' t (k + 1) x, e' t (k + 2) x] ^ 2 ∂frameVolume (e' t) ≤
        C * ∫ x, ∑ k : Fin 3, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_family
    (F := fun t x k l => frameMatrix he (e' t) x (k + 1) (l + 1) *
        frameMatrix he (e' t) x (k + 2) (l + 2)
      - frameMatrix he (e' t) x (k + 1) (l + 2) * frameMatrix he (e' t) x (k + 2) (l + 1))
    (continuous_pi fun k => continuous_pi fun l =>
      (((hA _ _).continuous.mul (hA _ _).continuous).sub
        ((hA _ _).continuous.mul (hA _ _).continuous))) hS
  obtain ⟨Cv, hCv1, hCv⟩ := exists_bound_frameVolume_family he he' hA hS
  refine ⟨Cv * (9 * K ^ 2), mul_nonneg (by linarith) (by positivity), fun t ht η hη => ?_⟩
  set c : Fin 3 → Fin 3 → M → ℝ := fun k l x =>
    frameMatrix he (e' t) x (k + 1) (l + 1) * frameMatrix he (e' t) x (k + 2) (l + 2)
      - frameMatrix he (e' t) x (k + 1) (l + 2) * frameMatrix he (e' t) x (k + 2) (l + 1) with hc
  have hcK : ∀ k l x, |c k l x| ≤ K := fun k l x =>
    ((norm_le_pi_norm (fun l => c k l x) l).trans
      (norm_le_pi_norm (fun k l => c k l x) k)).trans (hK t ht x)
  have hcc : ∀ k l, Continuous (c k l) := fun k l => by
    have hA' : ∀ i j, Continuous fun x => frameMatrix he (e' t) x i j := fun i j =>
      (contMDiff_frameMatrix he (he' t) i j).continuous
    simp only [hc]
    fun_prop
  have heq : ∀ (k : Fin 3) x, η x ![e' t (k + 1) x, e' t (k + 2) x] =
      ∑ l, c k l x * η x ![e (l + 1) x, e (l + 2) x] := fun k x => by
    rw [← sum_frameMatrix_smul he (e' t) (k + 1) x, ← sum_frameMatrix_smul he (e' t) (k + 2) x,
      twoForm_sum_smul]
  have hm : ∀ k, MemLp (fun x => η x ![e' t (k + 1) x, e' t (k + 2) x]) 2 (frameVolume e) :=
    fun k => by
      simp only [heq]
      exact memLp_finsetSum Finset.univ fun l _ => MemLp.of_le_mul (c := K) (hη l)
        ((hcc k l).aestronglyMeasurable.mul (hη l).aestronglyMeasurable) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hcK k l x) (abs_nonneg _))
  have hr := (hCv t ht).1
  have hmt : ∀ k, MemLp (fun x => η x ![e' t (k + 1) x, e' t (k + 2) x]) 2
      (frameVolume (e' t)) := fun k => by
    refine (memLp_two_iff_integrable_sq ((hm k).aestronglyMeasurable.mono_ac
      (frameVolume_absolutelyContinuous_of_frames he (he' t)))).2 ?_
    exact (integral_le_mul_integral_of_frameRatio_le he (he' t) (fun x => (hr x).1)
      (hm k).integrable_sq fun x => sq_nonneg _).1
  refine ⟨hmt, ?_⟩
  have iη : Integrable (fun x => ∑ k : Fin 3, η x ![e (k + 1) x, e (k + 2) x] ^ 2)
      (frameVolume e) := integrable_finsetSum Finset.univ fun k _ => (hη k).integrable_sq
  have i' : Integrable (fun x => ∑ k : Fin 3, η x ![e' t (k + 1) x, e' t (k + 2) x] ^ 2)
      (frameVolume e) := integrable_finsetSum Finset.univ fun k _ => (hm k).integrable_sq
  refine (integral_le_mul_integral_of_frameRatio_le he (he' t) (fun x => (hr x).1) i'
    fun x => Finset.sum_nonneg fun k _ => sq_nonneg _).2.trans ?_
  rw [mul_assoc Cv, ← integral_const_mul (9 * K ^ 2)]
  refine mul_le_mul_of_nonneg_left (integral_mono i' (iη.const_mul _) fun x => ?_) (by linarith)
  have hk : ∀ k : Fin 3, η x ![e' t (k + 1) x, e' t (k + 2) x] ^ 2 ≤
      3 * K ^ 2 * ∑ l : Fin 3, η x ![e (l + 1) x, e (l + 2) x] ^ 2 := fun k => by
    rw [heq, ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2).trans ?_
    have hh : ∀ l : Fin 3, |c k l x * η x ![e (l + 1) x, e (l + 2) x]| ≤
        K * |η x ![e (l + 1) x, e (l + 2) x]| := fun l => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hcK k l x) (abs_nonneg _)
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun l _ => abs_nonneg _)
      (Finset.sum_le_sum fun l _ => hh l) 2).trans ?_
    rw [← Finset.mul_sum, mul_pow, mul_comm 3 (K ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
    refine (sq_sum_le_card_mul_sum_sq).trans_eq ?_
    simp [sq_abs]
  rw [Fin.sum_univ_three (f := fun k : Fin 3 => η x ![e' t (k + 1) x, e' t (k + 2) x] ^ 2)]
  linarith [hk 0, hk 1, hk 2]

variable {u : (x : M) → TangentSpace I x} {u' : ℝ → (x : M) → TangentSpace I x}
  (hdir : ∀ t, direction (he' t) (u' t) = direction he u)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] W}
  (hπ : ∀ J : ↥(frameSobolevJets (Fin 3 → ℝ) he),
    (∀ᵐ x ∂frameVolume e, ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0) →
    (∀ᵐ x ∂frameVolume e, ∀ k : Fin 3, (J.1 x).2 (k + 1) (k + 2) - (J.1 x).2 (k + 2) (k + 1)
      - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m = 0) →
    π J = 0 → J = 0)
  {P : Configuration he →L[ℝ] ↥(frameSobolevJets (Fin 3 → ℝ) he)}
  (hP : ∀ f, ∀ᵐ x ∂frameVolume e,
    (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2))

include hdir hπ hP in
/-- **The bound from coordinates.**  Monopoles of the family whose one-forms read in `e` are
co-closed and have bounded coordinates are bounded in `L²_1` of `e`, uniformly. -/
theorem exists_bound_configuration_of_coordinates (hE : finrank ℝ E = 3)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {S : Set ℝ} (hS : IsCompact S) (R : ℝ) :
    ∃ C : ℝ, ∀ t ∈ S, ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ k : Fin 3, MemLp (fun x => η x ![e' t (k + 1) x, e' t (k + 2) x]) 2
        (frameVolume (e' t))) →
      ∫ x, ∑ k : Fin 3, η x ![e' t (k + 1) x, e' t (k + 2) x] ^ 2 ∂frameVolume (e' t) ≤ R →
      ∀ c : Configuration (he' t), IsMonopole (he' t) (u' t) η c →
      ∀ f : Configuration he,
        (∀ᵐ x ∂frameVolume e, c.1 x = transportJet he (e' t) x (f.1 x)) →
        (∀ᵐ x ∂frameVolume e,
          ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0) →
        ‖π (P f)‖ ≤ R →
        ‖f‖ ≤ C := by
  have := isFiniteMeasure_frameVolume he
  have hd := contMDiff_direction he u hu hu0
  obtain ⟨K, hK0, hK⟩ := exists_bound_coefficients he he' hA hd hdir hS
  have hn : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × M => direction (he' p.1) (u' p.1) p.2 := by
    simp only [hdir]
    exact contMDiff_family_of_point hd
  have hn1 : ∀ t x, ∑ j, direction (he' t) (u' t) x j ^ 2 = 1 := fun t x => by
    rw [hdir t]
    exact sum_sq_direction he u (hu0 x)
  obtain ⟨B, hB⟩ := exists_bound_fields he he' hE hA hn hn1 hS R
  obtain ⟨CP, hCP0, hCP⟩ := exists_integral_sq_le_curl he hπ
  set R' := CP * (3 * 729 * K ^ 4 * B + 9 * K ^ 2 * (frameVolume e).real univ + R ^ 2)
  obtain ⟨C, hC⟩ := exists_bound_configuration he he' hdir hE hA hu hu0 hS (max R R')
  refine ⟨C, fun t ht η hη hηR c hc f hcf hdiv hπR => ?_⟩
  refine hC t ht η hη (hηR.trans (le_max_left _ _)) c hc f hcf hdiv (le_trans ?_ (le_max_right _ _))
  obtain ⟨-, iF, hF⟩ := hB t ht η hη hηR c hc
  have hJdiv : ∀ᵐ x ∂frameVolume e, ∑ i, (((P f).1 x).2 i i
      + frameDivergence he i x * ((P f).1 x).1 i) = 0 := by
    filter_upwards [hP f, hdiv] with x hx h0
    rw [hx]
    exact h0
  have hle := hCP (P f) hJdiv
  have hcongr : ∫ x, ∑ j, (f.1 x).1.2 j ^ 2 ∂frameVolume e =
      ∫ x, ∑ j, ((P f).1 x).1 j ^ 2 ∂frameVolume e := by
    refine integral_congr_ae ?_
    filter_upwards [hP f] with x hx
    rw [hx]
  rw [hcongr]
  refine hle.trans (mul_le_mul_of_nonneg_left (add_le_add ?_
    (pow_le_pow_left₀ (norm_nonneg _) hπR 2)) hCP0)
  obtain ⟨T₀, hT₀⟩ := exists_curlLp he
  have icurl : Integrable (fun x => ∑ k : Fin 3, (((P f).1 x).2 (k + 1) (k + 2)
      - ((P f).1 x).2 (k + 2) (k + 1)
      - ∑ m, structureFunction he (k + 1) (k + 2) m x * ((P f).1 x).1 m) ^ 2) (frameVolume e) := by
    refine (integrable_finsetSum Finset.univ fun j _ =>
      (memLp_component (Lp.memLp (T₀ (P f).1)) j).integrable_sq).congr ?_
    filter_upwards [hT₀ (P f).1] with x hx
    rw [hx]
  have hpt : ∀ᵐ x ∂frameVolume e, ∑ k : Fin 3, (((P f).1 x).2 (k + 1) (k + 2)
      - ((P f).1 x).2 (k + 2) (k + 1)
      - ∑ m, structureFunction he (k + 1) (k + 2) m x * ((P f).1 x).1 m) ^ 2 ≤
        3 * 729 * K ^ 4 * (∑ k : Fin 3, curvature (he' t) (u' t) x (c.1 x).1.2
            (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2) + 9 * K ^ 2 := by
    filter_upwards [hcf, hP f] with x hx hPx
    rw [hx, hPx]
    have hk : ∀ i j : Fin 3, (((f.1 x).2 i).2 j - ((f.1 x).2 j).2 i
        - ∑ m, structureFunction he i j m x * (f.1 x).1.2 m) ^ 2 ≤
        729 * K ^ 4 * (∑ k : Fin 3, curvature (he' t) (u' t) x
          (transportJet he (e' t) x (f.1 x)).1.2
          (fun m => ((transportJet he (e' t) x (f.1 x)).2 m).2) (k + 1) (k + 2) ^ 2)
          + 3 * K ^ 2 := fun i j => by
      have h := sq_sub_le_of_curl_eq (a := 0) (c := 0) hK0 (fun m => by simpa using hK0)
        ((hK t ht x).2.1) (abs_curvature_le_sum (he' t) (u' t) x _ _)
        ((hK t ht x).2.2.2.1 i j)
        (d := ((f.1 x).2 i).2 j - ((f.1 x).2 j).2 i
          - ∑ m, structureFunction he i j m x * (f.1 x).1.2 m)
        (by
          rw [← curvature_eq_sum_transportJet he he' hdir t x (f.1 x) i j]
          simp [curvature]) rfl
      simpa using h
    simp only [Fin.sum_univ_three (f := fun k : Fin 3 => (((f.1 x).2 (k + 1)).2 (k + 2)
      - ((f.1 x).2 (k + 2)).2 (k + 1)
      - ∑ m, structureFunction he (k + 1) (k + 2) m x * (f.1 x).1.2 m) ^ 2)]
    linarith [hk (0 + 1) (0 + 2), hk (1 + 1) (1 + 2), hk (2 + 1) (2 + 2)]
  refine (integral_mono_ae icurl ((iF.const_mul _).add (integrable_const _)) hpt).trans ?_
  rw [integral_add' (iF.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    smul_eq_mul]
  have e2 := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ 3 * 729 * K ^ 4)
  linarith

omit [BoundarylessManifold I M] [T2Space M] in
/-- The components of a perturbation are bounded in square mean by the value at zero of the map. -/
theorem exists_bound_components (hu : ContMDiff I I.tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) :
    ∃ B : ℝ, ∀ (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      (F : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
      (⇑F =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x 0) →
      (∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e)) ∧
      ∫ x, ∑ k : Fin 3, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e ≤
        B + 6 * ‖F‖ ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  have hd := contMDiff_direction he u hu hu0
  set b : Fin 3 → M → ℝ := fun k x => direction he u x ⬝ᵥ
    crossProduct (frameDeriv e (k + 1) (direction he u) x)
      (frameDeriv e (k + 2) (direction he u) x) with hb
  have hbc : ∀ k, Continuous (b k) := fun k => by
    have hdd : ∀ i, Continuous (frameDeriv e i (direction he u)) := fun i =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hd).continuous
    have hdc := hd.continuous
    simp only [hb, dotProduct, cross_apply, Fin.sum_univ_three]
    fun_prop
  have hbm : ∀ k, MemLp (b k) 2 (frameVolume e) := fun k =>
    (hbc k).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨2 * ∫ x, ∑ k, b k x ^ 2 ∂frameVolume e, fun η F hF => ?_⟩
  have hFk : ∀ k, MemLp (fun x => (F x).2 k) 2 (frameVolume e) := fun k =>
    memLp_component ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp_memLp'
      (Lp.memLp F)) k
  have hηe : ∀ k : Fin 3, (fun x => η x ![e (k + 1) x, e (k + 2) x]) =ᵐ[frameVolume e]
      fun x => b k x - (F x).2 k := fun k => by
    filter_upwards [hF] with x hx
    rw [hx, seibergWittenAt_zero]
    simp only [hb]
    ring
  have hηm : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e) :=
    fun k => (memLp_congr_ae (hηe k)).2 ((hbm k).sub (hFk k))
  refine ⟨hηm, ?_⟩
  have ib : Integrable (fun x => ∑ k, b k x ^ 2) (frameVolume e) :=
    integrable_finsetSum Finset.univ fun k _ => (hbm k).integrable_sq
  have iη : Integrable (fun x => ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) (frameVolume e) :=
    integrable_finsetSum Finset.univ fun k _ => (hηm k).integrable_sq
  have iF : Integrable (fun x => ‖F x‖ ^ 2) (frameVolume e) :=
    (Lp.memLp F).norm.integrable_sq
  rw [norm_sq_lp F]
  refine (integral_mono_ae iη ((ib.const_mul 2).add (iF.const_mul 6)) ?_).trans ?_
  · filter_upwards [hηe 0, hηe 1, hηe 2] with x h0 h1 h2
    have hk : ∀ k, (b k x - (F x).2 k) ^ 2 ≤ 2 * b k x ^ 2 + 2 * ‖F x‖ ^ 2 := fun k => by
      have h : (F x).2 k ^ 2 ≤ ‖F x‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((norm_le_pi_norm (F x).2 k).trans (norm_snd_le _)) 2
      nlinarith [sq_nonneg (b k x + (F x).2 k)]
    simp only [Fin.sum_univ_three, Pi.add_apply]
    rw [h0, h1, h2]
    linarith [hk 0, hk 1, hk 2]
  · rw [integral_add' (ib.const_mul 2) (iF.const_mul 6), integral_const_mul, integral_const_mul]

omit [T2Space M] [CompactSpace M] in
/-- The zeros with co-closed one-form and bounded coordinates form a closed set. -/
theorem isClosed_setOf_zeros
    {L : ℝ → Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : Continuous L)
    {Q : ℝ → Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ContDiff ℝ ∞ fun p : ℝ × Configuration he × Configuration he => Q p.1 p.2.1 p.2.2)
    {F₀ : ℝ → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)} (hF₀ : Continuous F₀)
    {S : Set ℝ} (hS : IsCompact S) (R : ℝ) :
    IsClosed {z : ℝ × Configuration he | z.1 ∈ S ∧
      (∀ᵐ x ∂frameVolume e,
        ∑ i, (((z.2.1 x).2 i).2 i + frameDivergence he i x * (z.2.1 x).1.2 i) = 0) ∧
      ‖π (P z.2)‖ ≤ R ∧ F₀ z.1 + L z.1 z.2 + Q z.1 z.2 z.2 = 0} := by
  have h1 := hS.isClosed.preimage (continuous_fst (X := ℝ) (Y := Configuration he))
  have h2 := (isClosed_setOf_coclosed he).preimage (continuous_snd (X := ℝ))
  have h3 : IsClosed {z : ℝ × Configuration he | ‖π (P z.2)‖ ≤ R} :=
    isClosed_le (π.continuous.comp (P.continuous.comp continuous_snd)).norm continuous_const
  have hQc : Continuous fun z : ℝ × Configuration he => Q z.1 z.2 z.2 :=
    hQ.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
  have hLc : Continuous fun z : ℝ × Configuration he => L z.1 z.2 :=
    (hL.comp continuous_fst).clm_apply continuous_snd
  have h4 : IsClosed {z : ℝ × Configuration he | F₀ z.1 + L z.1 z.2 + Q z.1 z.2 z.2 = 0} :=
    isClosed_eq (((hF₀.comp continuous_fst).add hLc).add hQc) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

include hdir hπ hP in
/-- **The compact piece.**  The zeros over a compact set of parameters of the transported
equations whose one-forms are co-closed and have bounded coordinates form a compact set. -/
theorem isCompact_monopoleFamily_zeros_of_coordinates (hE : finrank ℝ E = 3)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    {L : ℝ → Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : Continuous L) (hLe : ∀ t c, ⇑(L t c) =ᵐ[frameVolume e]
      fun x => transportLinear he (he' t) (u' t) x (c.1 x))
    {Q : ℝ → Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ContDiff ℝ ∞ fun p : ℝ × Configuration he × Configuration he => Q p.1 p.2.1 p.2.2)
    (hQe : ∀ t c h, ⇑(Q t c h) =ᵐ[frameVolume e]
      fun x => transportQuadratic he (e' t) (direction he u x) x (c.1 x).1 (h.1 x).1)
    {η : ℝ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {F₀ : ℝ → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)} (hF₀ : Continuous F₀)
    (hF₀e : ∀ t, ⇑(F₀ t) =ᵐ[frameVolume e] fun x => seibergWittenAt he u (η t) x 0)
    (hzero : ∀ t (f : Configuration he) (c : Configuration (he' t)),
      (∀ᵐ x ∂frameVolume (e' t), c.1 x = transportJet he (e' t) x (f.1 x)) →
      F₀ t + L t f + Q t f f = 0 → IsMonopole (he' t) (u' t) (η t) c)
    {S : Set ℝ} (hS : IsCompact S) (R : ℝ) :
    IsCompact {z : ℝ × Configuration he | z.1 ∈ S ∧
      (∀ᵐ x ∂frameVolume e,
        ∑ i, (((z.2.1 x).2 i).2 i + frameDivergence he i x * (z.2.1 x).1.2 i) = 0) ∧
      ‖π (P z.2)‖ ≤ R ∧ F₀ z.1 + L z.1 z.2 + Q z.1 z.2 z.2 = 0} := by
  obtain ⟨B₀, hB₀⟩ := exists_bound_components he hu hu0
  obtain ⟨BF, hBF⟩ := (hS.image hF₀.norm).bddAbove
  obtain ⟨Cη, hCη0, hCη⟩ := exists_bound_perturbation he he' hA hS
  obtain ⟨C, hC⟩ := exists_bound_configuration_of_coordinates he he' hdir hπ hP hE hA hu hu0 hS
    (max R (Cη * (B₀ + 6 * BF ^ 2)))
  refine (isCompact_monopoleFamily_zeros hE he he' hu hu0 hdir hL hLe hQ hQe hF₀
    hS C).of_isClosed_subset
    (isClosed_setOf_zeros he hL hQ hF₀ hS R) fun z hz => ?_
  obtain ⟨hzS, hzd, hzR, hz0⟩ := hz
  refine ⟨hzS, hzd, ?_, hz0⟩
  obtain ⟨T, hT⟩ := exists_configurationTransport he (he' z.1)
  obtain ⟨hηm, hηle⟩ := hB₀ (η z.1) (F₀ z.1) (hF₀e z.1)
  obtain ⟨hm, hle⟩ := hCη z.1 hzS (η z.1) hηm
  refine hC z.1 hzS (η z.1) hm (hle.trans (le_trans ?_ (le_max_right _ _))) (T z.2)
    (hzero z.1 z.2 (T z.2) (hT z.2) hz0) z.2
    (frameVolume_absolutelyContinuous_of_frames (he' z.1) he (hT z.2)) hzd
    (hzR.trans (le_max_left _ _))
  refine mul_le_mul_of_nonneg_left (hηle.trans ?_) hCη0
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hBF ⟨z.1, hzS, rfl⟩) 2
  linarith

end SeibergWitten
