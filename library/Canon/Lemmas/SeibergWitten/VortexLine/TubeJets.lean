/-
The norms of fields supported in a linear tube.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Jets of fields in tubes

A field on the product of a line and the plane that is periodic and vanishes for large `z` extends
to the manifold.  The derivatives of the extension along the frame are extensions of derivatives, so
the square mean norms of its derivatives are bounded by the derivatives of the field.

## Main results

* `SeibergWitten.VortexLine.LinearTube.frameDeriv_extend`: the derivatives along the frame.
* `SeibergWitten.VortexLine.LinearTube.exists_jetNorm_extend_le`: the bound of the norms.
-/

open Complex Manifold MeasureTheory Set
open FarTopology.InstantonClosed (jetNorm meanNorm meanNorm_le_mul)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × ℂ → W} {d : ℝ} {T : LinearTube e}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The frame is periodic. -/
theorem field_add (k : Fin 3) (p : ℝ × ℂ) : T.field k (p + (T.period, 0)) = T.field k p := by
  simp [field, T.rotation_add, T.shear_add]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of a periodic function along the frame is periodic. -/
theorem fderiv_field_add (hl : ∀ t z, f (t + T.period, z) = f (t, z)) (k : Fin 3) (t : ℝ) (z : ℂ) :
    fderiv ℝ f (t + T.period, z) (T.field k (t + T.period, z)) =
      fderiv ℝ f (t, z) (T.field k (t, z)) := by
  have h1 : (fun p => f (p + (T.period, 0))) = f := funext fun p => by
    rw [show p + (T.period, 0) = (p.1 + T.period, p.2) by ext <;> simp, hl]
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (t, z)) (T.period, 0)
  have h3 := field_add (T := T) k (t, z)
  rw [h1] at h2
  simp only [Prod.mk_add_mk, add_zero] at h2 h3
  rw [← h2, h3]

/-- **The derivatives of an extension along the frame** are extensions of derivatives. -/
theorem frameDeriv_extend [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (hf : ContDiff ℝ ∞ f)
    (hl : ∀ t z, f (t + T.period, z) = f (t, z)) (hd : d < T.radius)
    (h0 : ∀ p : ℝ × ℂ, d ≤ ‖p.2‖ → f p = 0) (k : Fin 3) :
    frameDeriv e k (T.extend f) = T.extend fun p => fderiv ℝ f p (T.field k p) := by
  funext y
  by_cases hy : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := hy
    have h : (fun p => T.extend f (T p)) =ᶠ[𝓝 p] f := by
      filter_upwards [eventually_lt hp] with p' hp' using T.extend_apply hl hp'
    rw [frameDeriv_apply ((T.contMDiff_extend he hf hl hd h0).mdifferentiableAt (by simp)) hp,
      h.fderiv_eq, T.extend_apply (fderiv_field_add hl k) hp]
  · obtain ⟨K, hK, hK1, hK2⟩ := T.exists_isCompact hd
    have h : T.extend f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hy (hK1 h)] with x hx
      by_cases hx' : x ∈ T.image T.radius
      · obtain ⟨p, hp, rfl⟩ := hx'
        rw [T.extend_apply hl hp]
        exact h0 p (not_le.1 fun h => hx (hK2 p h)).le
      · exact T.extend_eq_zero hx'
    rw [T.extend_eq_zero hy, frameDeriv, h.mfderiv_eq, mfderiv_const]
    rfl

omit [IsManifold (𝓡 3) ∞ Y] in
variable (T) in
/-- The derivatives of the frame are bounded on a closed tube. -/
theorem exists_norm_iteratedFDeriv_field_le (d : ℝ) (j : ℕ) : ∃ M, 0 ≤ M ∧
    ∀ k, ∀ i ≤ j, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ d → ‖iteratedFDeriv ℝ i (T.field k) p‖ ≤ M := by
  have h (k : Fin 3) (i : ℕ) : ∃ M, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ d →
      ‖iteratedFDeriv ℝ i (T.field k) p‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T.period)).prod (isCompact_closedBall (0 : ℂ) d)
      |>.exists_bound_of_continuousOn ((contDiff_field (T := T) k).continuous_iteratedFDeriv
        (m := i) (by exact_mod_cast le_top)).continuousOn
    refine ⟨M, fun p hp => ?_⟩
    have h1 : Function.Periodic (fun t => iteratedFDeriv ℝ i (T.field k) (t, p.2)) T.period := by
      intro t
      have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := T.field k) i (T.period, 0) (t, p.2)
      simp only [field_add, Prod.mk_add_mk, add_zero] at h2
      exact h2.symm
    obtain ⟨t, ht, h2⟩ := h1.exists_mem_Ico₀ T.period_pos p.1
    exact (congrArg norm h2).trans_le (hM (t, p.2) ⟨Ico_subset_Icc_self ht, by simpa using hp⟩)
  choose M hM using h
  refine ⟨∑ k, ∑ i ∈ Finset.range (j + 1), |M k i|, Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun i _ => abs_nonneg _, fun k i hi p hp => ?_⟩
  calc _ ≤ |M k i| := (hM k i p hp).trans (le_abs_self _)
    _ ≤ ∑ i ∈ Finset.range (j + 1), |M k i| := Finset.single_le_sum (f := fun i => |M k i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    _ ≤ _ := Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range (j + 1), |M k i|)
      (fun _ _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ k)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of the derivative of a function along the frame. -/
theorem norm_iteratedFDeriv_fderiv_field_le (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ p : ℝ × ℂ, d ≤ ‖p.2‖ → f p = 0) {M K : ℝ} {i j : ℕ} (hi : i ≤ j) (k : Fin 3)
    (hM : ∀ i ≤ j, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ d → ‖iteratedFDeriv ℝ i (T.field k) p‖ ≤ M)
    (hK : ∀ i ≤ j + 1, ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ K) (hM0 : 0 ≤ M) (p : ℝ × ℂ) :
    ‖iteratedFDeriv ℝ i (fun p => fderiv ℝ f p (T.field k p)) p‖ ≤ 2 ^ j * K * M := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _) p)
  rcases lt_or_ge d ‖p.2‖ with hp | hp
  · have h1 : (fun p => fderiv ℝ f p (T.field k p)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hp] with q hq
      have h2 : f =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hq] with x hx
          using h0 x hx.le
      rw [h2.fderiv_eq, fderiv_const_apply]
      rfl
    rw [(h1.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity
  · refine (norm_iteratedFDeriv_clm_apply (N := ∞) (hf.fderiv_right le_rfl) (contDiff_field k) p
      (by exact_mod_cast le_top)).trans ?_
    calc _ ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * K * M := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hl' : l ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          rw [norm_iteratedFDeriv_fderiv]
          have h1 := hK (l + 1) (by lia) p
          have h2 := hM (i - l) (by lia) p hp
          gcongr
      _ = 2 ^ i * K * M := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          congr 2
          exact_mod_cast Nat.sum_range_choose i
      _ ≤ _ := by gcongr; exact one_le_two

/-- **Jets of fields in tubes.**  Bounds of the derivatives of a field in the tube bound the norms
of its extension. -/
theorem exists_jetNorm_extend_le [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (T : LinearTube e) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℝ}
    (hd : d < T.radius) (j : ℕ) : ∃ C : ℝ, ∀ f : ℝ × ℂ → W, ContDiff ℝ ∞ f →
      (∀ t z, f (t + T.period, z) = f (t, z)) → (∀ p : ℝ × ℂ, d ≤ ‖p.2‖ → f p = 0) → ∀ K : ℝ,
        (∀ i ≤ j, ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ K) → jetNorm e j (T.extend f) ≤ C * K := by
  set m := meanNorm e fun _ : Y => (1 : ℝ)
  have hm (f : ℝ × ℂ → W) (K : ℝ) (hK : ∀ p, ‖f p‖ ≤ K) : meanNorm e (T.extend f) ≤ K * m := by
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    refine meanNorm_le_mul he continuous_const hK0 fun y => ?_
    rw [norm_one, mul_one, extend]
    split_ifs
    exacts [hK _, norm_zero.trans_le hK0]
  induction j generalizing d with
  | zero =>
    refine ⟨m, fun f _ _ _ K hK => (hm f K fun p => ?_).trans_eq (mul_comm _ _)⟩
    simpa using hK 0 le_rfl p
  | succ j ih =>
    obtain ⟨C, hC⟩ := ih (d := (d + T.radius) / 2) (add_div_two_lt_right.2 hd)
    obtain ⟨M, hM0, hM⟩ := exists_norm_iteratedFDeriv_field_le T d j
    refine ⟨m + 3 * (C * (2 ^ j * M)), fun f hf hl h0 K hK => ?_⟩
    have h1 (k : Fin 3) : jetNorm e j (frameDeriv e k (T.extend f)) ≤ C * (2 ^ j * K * M) := by
      rw [frameDeriv_extend he hf hl hd h0]
      refine hC _ ((hf.fderiv_right le_rfl).clm_apply (contDiff_field k)) (fderiv_field_add hl k)
        (fun p hp => ?_) _ fun i hi => norm_iteratedFDeriv_fderiv_field_le hf h0 hi k
          (hM k) hK hM0
      have h2 : f =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
          (show d < ‖p.2‖ from (left_lt_add_div_two.2 hd).trans_le hp)] with x hx using h0 x hx.le
      rw [h2.fderiv_eq, fderiv_const_apply]
      rfl
    calc jetNorm e (j + 1) (T.extend f) ≤ K * m + ∑ _k : Fin 3, C * (2 ^ j * K * M) :=
          add_le_add (hm f K fun p => by simpa using hK 0 (Nat.zero_le _) p)
            (Finset.sum_le_sum fun k _ => h1 k)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end SeibergWitten.VortexLine.LinearTube
