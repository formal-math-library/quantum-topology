/-
The Sobolev embedding of `L²_1` in `L⁶` on a three-manifold with a frame, in a compact set.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Reading
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Manifold.SobolevJets
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The Sobolev embedding on a three-manifold with a frame

On a three-manifold with a smooth frame a function which vanishes outside a compact set and has
square integrable weak derivatives along the frame is of class `L⁶`, with the norm bounded by the
sum of the norms in square mean of the function and its derivatives: cut it off in finitely many
charts and apply the inequality of the model space.  On a closed manifold every function
qualifies, and the same follows for every exponent from `2` to `6`, and for the space of jets.

## Main results

* `Manifold.SobolevEmbedding.exists_eLpNorm_six_le_of_compact`: the embedding in a compact set.
* `Manifold.SobolevEmbedding.exists_eLpNorm_le_sobolev`: the embedding for functions.
* `Manifold.SobolevEmbedding.exists_eLpNorm_fst_le_jet`: the embedding for the space of jets.
-/

open MeasureTheory Set Module Function Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Manifold.SobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The inequality for one cut-off in a chart. -/
theorem exists_eLpNorm_cutoff_six_le [T2Space M] (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ (chartAt H x₀).source) :
    ∃ C : ℝ≥0, ∀ (f : M → ℝ) (g : ι → M → ℝ), MemLp f 2 (frameVolume e) →
      (∀ i, MemLp (g i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i f (g i)) →
      eLpNorm (fun x => χ x * f x) 6 (frameVolume e) ≤
        C * (eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e)) := by
  classical
  choose c C₁ hc hcv hC₁ using fun j => exists_reading he x₀ hχ hχc hχs (finBasis ℝ E j)
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_six_le (finBasis ℝ E).addHaar hE (finBasis ℝ E)
  obtain ⟨C₃, hC₃⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hχc.isCompact hχs
    (p := 6) ENNReal.ofNat_ne_top
  have hK : IsCompact (extChartAt I x₀ '' tsupport χ) :=
    hχc.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt x₀).mono (by rwa [extChartAt_source]))
  refine ⟨C₃ * C₂ * ∑ j, C₁ j, fun f g hf hg hfg => ?_⟩
  have hf0 : ∀ x ∉ tsupport χ, χ x * f x = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨-, -, h3⟩ := hC₃ _ (hχ.continuous.aestronglyMeasurable.mul hf.1) hf0
  have hne : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨-, h2⟩ := hC₂ _ hK _ (hC₁ (Classical.arbitrary _) f g hf hg hfg).1
    (fun y hy => chartExtend_eq_zero x₀ hf0 hy) _
    (fun j => (hC₁ j f g hf hg hfg).2.1) fun j => (hC₁ j f g hf hg hfg).2.2.2
  refine h3.trans ((mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl
    (Finset.sum_le_sum fun j _ => (hC₁ j f g hf hg hfg).2.2.1)))).trans (le_of_eq ?_))
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum, ← Finset.sum_mul]
  ring

variable [T2Space M] [SigmaCompactSpace M]

/-- The embedding of `L²_1` in `L⁶` for real functions which vanish outside a compact set. -/
theorem exists_eLpNorm_six_le_real_of_compact (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ (f : M → ℝ) (g : ι → M → ℝ), MemLp f 2 (frameVolume e) →
      (∀ i, MemLp (g i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i f (g i)) →
      (∀ x ∉ K, f x = 0) → eLpNorm f 6 (frameVolume e) ≤
        C * (eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e)) := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L₀, hL₀, hKL⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ1, hθ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed
    (I := I) (M := M) isClosed_univ
  have hfin : {c | (support (ρ c) ∩ L₀).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hL₀
  set χ : ↥(univ : Set M) → M → ℝ := fun c x => ρ c x * θ x
  have hχ : ∀ c, ContMDiff I 𝓘(ℝ) ∞ (χ c) := fun c => (ρ c).contMDiff.mul θ.contMDiff
  choose C hC using fun c : (univ : Set M) => exists_eLpNorm_cutoff_six_le hE he (c : M) (hχ c)
    (HasCompactSupport.intro hL₀ hθ0).mul_left (tsupport_mul_subset_left.trans (hρ c))
  refine ⟨∑ c ∈ hfin.toFinset, C c, fun f g hf hg hfg hf0 => ?_⟩
  have hsum : f = ∑ c ∈ hfin.toFinset, fun x => χ c x * f x := by
    funext x
    rw [Finset.sum_apply, ← Finset.sum_mul]
    by_cases hx : x ∈ K
    · have hxθ : θ x = 1 := (hθ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
      rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact ⟨x, hc, interior_subset (hKL hx)⟩, ρ.sum_eq_one (mem_univ x), hxθ, one_mul, one_mul]
    · rw [hf0 x hx, mul_zero]
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun c _ => hC c f g hf hg hfg)
  refine le_of_eq_of_le (congrArg (fun h => eLpNorm h 6 _) hsum) ?_
  exact eLpNorm_sum_le (fun c _ => (hχ c).continuous.aestronglyMeasurable.mul hf.1)
    (by norm_num)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Sobolev embedding in a compact set.**  A function with values in a finite-dimensional
space which vanishes outside a compact set and has square integrable weak derivatives along the
frame is of class `L⁶`, with norm bounded by those in square mean of it and its derivatives. -/
theorem exists_eLpNorm_six_le_of_compact (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ (f : M → V) (g : ι → M → V), MemLp f 2 (frameVolume e) →
      (∀ i, MemLp (g i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i f (g i)) →
      (∀ x ∉ K, f x = 0) → eLpNorm f 6 (frameVolume e) ≤
        C * (eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e)) := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_six_le_real_of_compact hE he hK
  set b := finBasis ℝ V
  set L : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun k => (b.coord k).toContinuousLinearMap
  set ν := frameVolume e
  have hLf : ∀ k (f : M → V), eLpNorm (fun x => L k (f x)) 2 ν ≤ (‖L k‖₊ : ℝ≥0∞) * eLpNorm f 2 ν :=
    fun k f => by
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        (ae_of_all _ fun x => (L k).le_opNNNorm _) _).trans (le_of_eq ?_)
      rfl
  refine ⟨∑ k, ‖b k‖₊ * C₀ * ‖L k‖₊, fun f g hf hg hfg hf0 => ?_⟩
  set A := eLpNorm f 2 ν + ∑ i, eLpNorm (g i) 2 ν
  have hk : ∀ k, eLpNorm (fun x => L k (f x) • b k) 6 ν ≤
      (‖b k‖₊ * C₀ * ‖L k‖₊ : ℝ≥0) * A := by
    intro k
    have h := hC₀ _ _ ((L k).comp_memLp' hf) (fun i => (L k).comp_memLp' (hg i))
      (fun i => (hfg i).clm_comp (L k)) fun x hx => by
        rw [Function.comp_apply, hf0 x hx, map_zero]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := fun x => L k (f x)) (c := ‖b k‖₊)
      (ae_of_all _ fun x => by rw [nnnorm_smul, mul_comm]) _).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl (h.trans (mul_le_mul' le_rfl ?_))
    rw [mul_add, Finset.mul_sum]
    exact add_le_add (hLf k f) (Finset.sum_le_sum fun i _ => hLf k (g i))
  have hrepr : f = ∑ k, fun x => L k (f x) • b k := by
    funext x
    simp [L, b.sum_repr]
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine le_trans (le_of_eq_of_le (congrArg (fun h => eLpNorm h 6 ν) hrepr) ?_)
    (Finset.sum_le_sum fun k _ => hk k)
  exact eLpNorm_sum_le (fun k _ => ((L k).continuous.comp_aestronglyMeasurable hf.1).smul_const _)
    (by norm_num)

variable [CompactSpace M]

omit [SigmaCompactSpace M] in
/-- **The Sobolev embedding.**  On a closed three-manifold with a frame, a function with values in
a finite-dimensional space with square integrable weak derivatives along the frame is of class
`Lᵖ` for `p ≤ 6`, with norm bounded by those in square mean of it and its derivatives. -/
theorem exists_eLpNorm_le_sobolev (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {p : ℝ≥0∞} (hp : p ≤ 6) :
    ∃ C : ℝ≥0, ∀ (f : M → V) (g : ι → M → V), MemLp f 2 (frameVolume e) →
      (∀ i, MemLp (g i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i f (g i)) →
      MemLp f p (frameVolume e) ∧ eLpNorm f p (frameVolume e) ≤
        C * (eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e)) := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_six_le_of_compact (V := V) hE he isCompact_univ
  set ν := frameVolume e
  set d : ℝ≥0∞ := (ν univ) ^ (1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal)
  have hpow : p ≠ 0 → d ≠ ⊤ := fun hp0 => by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top ν univ)
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top (by simp) hp))
      (ENNReal.toReal_mono (by simp) hp)
  refine ⟨d.toNNReal * C₀, fun f g hf hg hfg => ?_⟩
  set A := eLpNorm f 2 ν + ∑ i, eLpNorm (g i) 2 ν
  have hAtop : A < ⊤ :=
    ENNReal.add_lt_top.2 ⟨hf.eLpNorm_lt_top, ENNReal.sum_lt_top.2 fun i _ => (hg i).eLpNorm_lt_top⟩
  have h6 : eLpNorm f 6 ν ≤ C₀ * A := hC₀ f g hf hg hfg fun x hx => absurd (mem_univ x) hx
  have hm6 : MemLp f 6 ν :=
    ⟨hf.1, h6.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hAtop)⟩
  refine ⟨hm6.mono_exponent hp, ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.1).trans ?_
  refine (mul_le_mul' h6 le_rfl).trans (le_of_eq ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (hpow hp0)]
  ring

omit [SigmaCompactSpace M] in
/-- **The Sobolev embedding for jets.**  On a closed three-manifold with a frame the function of
a jet of class `L²_1` is of class `Lᵖ` for `p ≤ 6`, with norm bounded by that of the jet. -/
theorem exists_eLpNorm_fst_le_jet (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {p : ℝ≥0∞} (hp : p ≤ 6) :
    ∃ C : ℝ≥0, ∀ J : ↥(frameSobolevJets V he),
      MemLp (fun x => (J.1 x).1) p (frameVolume e) ∧
        eLpNorm (fun x => (J.1 x).1) p (frameVolume e) ≤
          C * eLpNorm (J.1 : M → V × (ι → V)) 2 (frameVolume e) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_sobolev (V := V) hE he hp
  refine ⟨C * (1 + Fintype.card ι), fun J => ?_⟩
  have hJ := Lp.memLp J.1
  have hle : ∀ {q : M → V}, (∀ x, ‖q x‖ ≤ ‖(J.1 : M → V × (ι → V)) x‖) →
      eLpNorm q 2 (frameVolume e) ≤ eLpNorm (J.1 : M → V × (ι → V)) 2 (frameVolume e) :=
    fun h => eLpNorm_mono h
  have hd : ∀ i x, ‖(J.1 x).2 i‖ ≤ ‖(J.1 : M → V × (ι → V)) x‖ := fun i x =>
    (norm_le_pi_norm _ i).trans (norm_snd_le _)
  have h1 : MemLp (fun x => (J.1 x).1) 2 (frameVolume e) :=
    (ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' hJ
  have h2 : ∀ i, MemLp (fun x => (J.1 x).2 i) 2 (frameVolume e) := fun i =>
    ((ContinuousLinearMap.proj i : (ι → V) →L[ℝ] V).comp
      (ContinuousLinearMap.snd ℝ V (ι → V))).comp_memLp' hJ
  obtain ⟨hm, hle'⟩ := hC _ _ h1 h2 J.2
  refine ⟨hm, hle'.trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ((add_le_add (hle fun x => norm_fst_le _)
    (Finset.sum_le_sum fun i _ => hle (hd i))).trans (le_of_eq ?_))
  simp [add_mul]

end Manifold.SobolevEmbedding
