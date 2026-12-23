/-
Smooth fixed points of maps that contract in one jet norm and are tame in the higher ones.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Limit
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFieldLimit

/-!
# Smooth fixed points

A map of smooth functions on a closed manifold that contracts a ball of one jet norm and, on that
ball, passes each higher order on with a coefficient below one has a smooth fixed point: the
iterates converge in the low order and are bounded in all, so compactness makes the limit smooth.

* `FarTopology.InstantonClosed.exists_fixedPoint_jetNorm`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Manifold Module

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A contraction of one order that is tame in the higher ones has a smooth fixed point.** -/
theorem exists_fixedPoint_jetNorm (he : IsLocalFrameOn I E ∞ e univ) {Φ : (M → V) → M → V}
    (hΦ : ∀ u, ContMDiff I 𝓘(ℝ, V) ∞ u → ContMDiff I 𝓘(ℝ, V) ∞ (Φ u)) {N : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (h0 : jetNorm e N (Φ 0) ≤ r / 2)
    (hlip : ∀ u v, ContMDiff I 𝓘(ℝ, V) ∞ u → ContMDiff I 𝓘(ℝ, V) ∞ v → jetNorm e N u ≤ r →
      jetNorm e N v ≤ r → jetNorm e N (Φ u - Φ v) ≤ 1 / 2 * jetNorm e N (u - v))
    (hgrow : ∀ j, N ≤ j → ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, ∀ u, ContMDiff I 𝓘(ℝ, V) ∞ u →
      jetNorm e N u ≤ r → jetNorm e j u ≤ B →
        jetNorm e (j + 1) (Φ u) ≤ 1 / 2 * jetNorm e (j + 1) u + C) :
    ∃ F, ContMDiff I 𝓘(ℝ, V) ∞ F ∧ jetNorm e N F ≤ r ∧ Φ F = F := by
  have hz : ContMDiff I 𝓘(ℝ, V) ∞ (0 : M → V) := contMDiff_const
  have hz0 : ∀ j, jetNorm e j (0 : M → V) = 0 := fun j => by
    have h := jetNorm_const_smul (0 : ℝ) j hz he
    rwa [zero_smul, abs_zero, zero_mul] at h
  have htri : ∀ j {u v : M → V}, ContMDiff I 𝓘(ℝ, V) ∞ u → ContMDiff I 𝓘(ℝ, V) ∞ v →
      jetNorm e j u ≤ jetNorm e j (u - v) + jetNorm e j v := fun j u v hu hv => by
    simpa [show u - v = fun x => u x - v x from rfl, show (fun x => u x - v x) + v = u from
      sub_add_cancel u v] using jetNorm_add_le he j (hu.sub hv) hv
  set u : ℕ → M → V := fun n => Φ^[n] 0 with hu
  have hsucc : ∀ n, u (n + 1) = Φ (u n) := fun n => Function.iterate_succ_apply' Φ n 0
  have hs : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (u n) := fun n => by
    induction n with
    | zero => exact hz
    | succ n ih => exact (hsucc n).symm ▸ hΦ _ ih
  have hball : ∀ n, jetNorm e N (u n) ≤ r := fun n => by
    induction n with
    | zero => exact (hz0 N).trans_le hr
    | succ n ih =>
      rw [hsucc]
      have h := hlip _ _ (hs n) hz ih ((hz0 N).trans_le hr)
      rw [sub_zero] at h
      linarith [htri N (hΦ _ (hs n)) (hΦ _ hz)]
  have hstep : ∀ n, jetNorm e N (u (n + 1) - u n) ≤ r * (1 / 2) ^ n := fun n => by
    induction n with
    | zero =>
      rw [hsucc]
      show jetNorm e N (Φ 0 - 0) ≤ _
      rw [sub_zero, pow_zero, mul_one]
      linarith
    | succ n ih =>
      rw [hsucc (n + 1), hsucc n, pow_succ]
      have h := hlip _ _ (hs (n + 1)) (hs n) (hball _) (hball _)
      rw [← hsucc n] at h ⊢
      linarith
  have hb : ∀ j, ∃ B, 0 ≤ B ∧ ∀ n, jetNorm e j (u n) ≤ B := fun j => by
    induction j with
    | zero => exact ⟨r, hr, fun n => (jetNorm_mono (Nat.zero_le N) _).trans (hball n)⟩
    | succ j ih =>
      by_cases hj : j + 1 ≤ N
      · exact ⟨r, hr, fun n => (jetNorm_mono hj _).trans (hball n)⟩
      obtain ⟨B, hB, hBb⟩ := ih
      obtain ⟨C, hC⟩ := hgrow j (by omega) B hB
      refine ⟨2 * |C|, by positivity, fun n => ?_⟩
      induction n with
      | zero => exact (hz0 _).trans_le (by positivity)
      | succ n ihn =>
        rw [hsucc]
        linarith [hC _ (hs n) (hball n) (hBb n), le_abs_self C]
  obtain ⟨φ, F, hφ, hF, hlim⟩ :=
    exists_subseq_tendsto_jetNorm he hs fun j => (hb j).imp fun B hB => hB.2
  have hFr : jetNorm e N F ≤ r := by
    refine ge_of_tendsto (x := atTop) (f := fun n => jetNorm e N (u (φ n) - F) + r) ?_
      (Eventually.of_forall fun n => ?_)
    · simpa using (hlim N).add_const r
    · have h := htri N hF (hs (φ n))
      have hn : F - u (φ n) = (-1 : ℝ) • (u (φ n) - F) := by simp
      rw [hn, jetNorm_const_smul (u := u (φ n) - F) _ N ((hs _).sub hF) he] at h
      rw [abs_neg, abs_one, one_mul] at h
      linarith [hball (φ n)]
  refine ⟨F, hF, hFr, ?_⟩
  have hdist : jetNorm e N (Φ F - F) ≤ 0 := by
    refine ge_of_tendsto (x := atTop)
      (f := fun n => 2 * jetNorm e N (u (φ n) - F) + r * (1 / 2) ^ φ n) ?_
      (Eventually.of_forall fun n => ?_)
    · simpa using ((hlim N).const_mul 2).add (((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp hφ.tendsto_atTop).const_mul r)
    · have h1 := hlip _ _ hF (hs (φ n)) hFr (hball _)
      have hn : F - u (φ n) = (-1 : ℝ) • (u (φ n) - F) := by simp
      rw [hn, jetNorm_const_smul (u := u (φ n) - F) _ N ((hs _).sub hF) he, abs_neg, abs_one,
        one_mul, ← hsucc] at h1
      have h2 := htri N (u := Φ F - F) (v := u (φ n) - F) ((hΦ F hF).sub hF) ((hs (φ n)).sub hF)
      have h3 := htri N (u := Φ F - F - (u (φ n) - F)) (v := u (φ n + 1) - u (φ n))
        (((hΦ F hF).sub hF).sub ((hs (φ n)).sub hF)) ((hs (φ n + 1)).sub (hs (φ n)))
      have h4 : Φ F - F - (u (φ n) - F) - (u (φ n + 1) - u (φ n)) = Φ F - u (φ n + 1) := by abel
      rw [h4] at h3
      linarith [hstep (φ n), jetNorm_nonneg (e := e) N (u (φ n) - F)]
  set d : FrameFields he V := FrameFields.mk he (Φ F - F) ((hΦ F hF).sub hF)
  have hd : d = 0 := norm_le_zero_iff.1 <| (FrameFields.norm_eq d).trans_le
    ((meanNorm_le_jetNorm N _).trans hdist)
  exact sub_eq_zero.1 (congrArg (fun v : FrameFields he V => ⇑v) hd)

end FarTopology.InstantonClosed

end
