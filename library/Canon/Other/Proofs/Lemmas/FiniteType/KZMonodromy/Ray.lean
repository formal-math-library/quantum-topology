import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Collapse

/-!
# Clusters shrinking along a ray

Along `x w = q ∘ g + w • η`, with `η` increasing on each fibre of `g`, the KZ equation has at
`w = 0` a simple pole with residue the total chord of the clusters, so a solution whose gauged
value tends to zero there vanishes.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge)

variable {k m l : ℕ} {g : Fin k → Fin m} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {T : Fin k → Fin k → 𝔸}

/-- The sum of the chords inside the clusters of `g`. -/
def clusterChord (g : Fin k → Fin m) (T : Fin k → Fin k → 𝔸) : 𝔸 :=
  (2 : ℝ)⁻¹ • ∑ a, ∑ b, if g a = g b then T a b else 0

/-- Cluster chords lie in any space containing the family. -/
theorem clusterChord_mem {I : Submodule ℂ 𝔸} (hI : ∀ a b, T a b ∈ I) : clusterChord g T ∈ I := by
  refine Submodule.smul_of_tower_mem I _ (I.sum_mem fun a _ => I.sum_mem fun b _ => ?_)
  split_ifs
  · exact hI a b
  · exact I.zero_mem

/-- The chord of the clusters of a composite: those of the finer clustering, and those of the
coarser one in the merged family. -/
theorem clusterChord_comp (g : Fin k → Fin m)
    (h : Fin m → Fin l) :
    clusterChord (h ∘ g) T = clusterChord g T + clusterChord h (merge g T) := by
  simp only [clusterChord, ← smul_add]
  congr 1
  have e : ∑ A, ∑ B, (if h A = h B then merge g T A B else 0) =
      ∑ a, ∑ b, if g a ≠ g b ∧ h (g a) = h (g b) then T a b else 0 := by
    conv_rhs => rw [← Finset.sum_fiberwise (g := g)]
    refine Finset.sum_congr rfl fun A _ => ?_
    calc ∑ B, (if h A = h B then merge g T A B else 0)
        = ∑ B, ∑ a with g a = A, ∑ b with g b = B,
            (if A ≠ B ∧ h A = h B then T a b else 0) := by
          refine Finset.sum_congr rfl fun B _ => ?_
          rcases eq_or_ne A B with rfl | hAB
          · simp [merge]
          · by_cases hh : h A = h B <;> simp [merge, hAB, hh]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a ha => ?_
          conv_rhs => rw [← Finset.sum_fiberwise (g := g)]
          refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun b hb => ?_
          rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h₁ : g a = g b <;> simp [h₁]

/-- The chord of a single pair. -/
theorem clusterChord_pair {n : ℕ} (i : Fin n) {T : Fin (n + 1) → Fin (n + 1) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) : clusterChord i.predAbove T = pairChord i T := by
  have h := innerForm_pair i hT (fun a => ((a : ℕ) : ℝ)) fun a => ((a : ℕ) : ℝ)
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
    div_one, one_smul] at h
  rw [← h, clusterChord, innerForm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · simp [hab, hT.diag]
  · rw [dlogSub, div_self (sub_ne_zero.2 (Nat.cast_injective.ne (Fin.val_injective.ne hab))),
      one_smul]

/-- On a cluster domain a coarser clustering gives the same cross part to vectors that are constant
on the merged clusters. -/
theorem crossForm_eq_of_finer (g : Fin k → Fin m) (h : Fin m → Fin l) {v : Fin k → ℝ}
    (hv : ∀ a b, g a ≠ g b → h (g a) = h (g b) → v a = v b) (x : Fin k → ℝ) :
    crossForm g T x v = crossForm (h ∘ g) T x v := by
  simp only [crossForm, crossSum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h₁ : g a = g b
  · simp [h₁]
  · by_cases h₂ : h (g a) = h (g b) <;> simp [h₁, h₂, dlogSub, hv a b h₁]

variable {η : Fin k → ℝ}

/-- Configurations along a ray at small positive parameters are ordered. -/
theorem exists_ray_interval (hg : Monotone g) (hη : ∀ a b, a < b → g a = g b → η a < η b)
    {q : Fin m → ℝ} (hq : q ∈ orderedConfigs m) :
    ∃ b > (0 : ℝ), (∀ w ∈ Ico 0 b, q ∘ g + w • η ∈ clusterDomain g) ∧
      ∀ w ∈ Ioo 0 b, q ∘ g + w • η ∈ orderedConfigs k := by
  have hc : Continuous fun w : ℝ => q ∘ g + w • η :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_mem
    (x := 0) (isOpen_clusterDomain.mem_nhds (by simpa using comp_mem_clusterDomain (f := g) hq)))
  have hmem : ∀ w ∈ Ico 0 ε, q ∘ g + w • η ∈ clusterDomain g := fun w hw =>
    hball (by simp [abs_of_nonneg hw.1, hw.2])
  refine ⟨ε, hε, hmem, fun w hw a b hab => ?_⟩
  rcases (hg hab.le).lt_or_eq with h | h
  · exact hmem w (Ioo_subset_Ico_self hw) a b h
  · simp only [Pi.add_apply, Function.comp_apply, Pi.smul_apply, h, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_left (hη a b hab h) hw.1

/-- Along a ray the equation has a simple pole with residue the cluster chord. -/
theorem isSolutionOn_ray (hη : ∀ a b, a < b → g a = g b → η a < η b)
    (hT : IsInfinitesimalBraidFamily T) {G : (Fin k → ℝ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs k)) {q : Fin m → ℝ} {s : Set ℝ}
    (hs : ∀ w ∈ s, q ∘ g + w • η ∈ orderedConfigs k) :
    IsSolutionOn (poleCoeff (clusterChord g T) fun w => crossForm g T (q ∘ g + w • η) η)
      (fun w => G (q ∘ g + w • η)) s := by
  intro w hw
  refine ((hG _ (hs w hw)).comp_hasDerivAt w
    (((hasDerivAt_id' w).smul_const η).const_add (q ∘ g))).congr_deriv ?_
  simp only [one_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  congr 1
  rw [configForm_eq_inner_add_cross g, poleCoeff, ← Complex.ofReal_inv, Complex.coe_smul,
    add_left_inj, clusterChord, innerForm, smul_comm w⁻¹, Finset.smul_sum (r := w⁻¹)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : g a = g b
  · rcases eq_or_ne a b with rfl | hab
    · simp [hT.diag]
    have hne : η a - η b ≠ 0 := by
      rcases hab.lt_or_gt with hab | hab
      · exact sub_ne_zero.2 (hη a b hab h).ne
      · exact sub_ne_zero.2 (hη b a hab h.symm).ne'
    rw [if_pos h, if_pos h]
    simp only [dlogSub, Pi.add_apply, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [add_sub_add_left_eq_sub, ← mul_sub, div_mul_eq_div_div_swap, div_self hne, one_div]
  · simp [h]

variable [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸} {N : ℕ}

/-- A solution whose gauged value tends to zero as the clusters shrink vanishes. -/
theorem eqOn_zero_of_tendsto_ray (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) {G : (Fin k → ℝ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs k)) (hg : Monotone g)
    (hη : ∀ a b, a < b → g a = g b → η a < η b) {q : Fin m → ℝ} (hq : q ∈ orderedConfigs m)
    (h0 : Tendsto (fun w => logExp (-clusterChord g T) w * G (q ∘ g + w • η)) (𝓝[>] 0) (𝓝 0)) :
    EqOn G 0 (orderedConfigs k) := by
  obtain ⟨b, hb, -, hord⟩ := exists_ray_interval hg hη hq
  have hm : b / 2 ∈ Ioo 0 b := ⟨half_pos hb, half_lt_self hb⟩
  have hz := (isSolutionOn_ray hη hT hG hord).logGauge.eq_zero hN.pow_eq_bot
    (fun u _ => logConj_mem hN (clusterChord_mem hI) (crossSum_mem hI _)) isOpen_Ioo
    isPreconnected_Ioo (Ioo_mem_nhdsGT hb) h0 _ hm
  refine eqOn_of_eq_at hN.pow_eq_bot hI hG
    (fun x _ => by
      refine (hasFDerivAt_const (0 : 𝔸) x).congr_fderiv ?_
      ext v
      simp)
    (hord _ hm) ?_
  simpa [← mul_assoc, logExp_mul_neg] using congrArg (logExp (clusterChord g T) (b / 2) * ·) hz

end Canon.NilpotentODE
